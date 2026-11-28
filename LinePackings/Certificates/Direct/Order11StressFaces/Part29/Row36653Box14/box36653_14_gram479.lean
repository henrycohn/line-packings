module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

/-! # Gram checks for row 36653 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_14_gram479_run : box36653_14_gram419_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram419_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram419_right

private def box36653_14_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram419_right 0 0 0 5 (176009099206376) false).map Grid.toRows)
private def box36653_14_gram479_left : Option (Grid 11) := box36653_14_gram479_leftRows.map Grid.ofRows
private theorem box36653_14_gram479_left_eq : splitChild? row36653Orientation.signs box36653_14_gram419_right 0 0 0 5 (176009099206376) false = box36653_14_gram479_left := by decide +kernel

private def box36653_14_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram419_right 0 0 0 5 (176009099206376) true).map Grid.toRows)
private def box36653_14_gram479_right : Option (Grid 11) := box36653_14_gram479_rightRows.map Grid.ofRows
private theorem box36653_14_gram479_right_eq : splitChild? row36653Orientation.signs box36653_14_gram419_right 0 0 0 5 (176009099206376) true = box36653_14_gram479_right := by decide +kernel

private def box36653_14_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram479_left.bind (run row36653Orientation.signs 8 0x425140515480531040515480318081502150))).map Grid.toRows)
private def box36653_14_gram480_run0 : Option (Grid 11) := box36653_14_gram480_run0Rows.map Grid.ofRows
private theorem box36653_14_gram480_run0_eq : (box36653_14_gram479_left.bind (run row36653Orientation.signs 8 0x425140515480531040515480318081502150)) = box36653_14_gram480_run0 := by decide +kernel

private def box36653_14_gram480_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram480_run0.bind (run row36653Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36653_14_gram480_run8 : Option (Grid 11) := box36653_14_gram480_run8Rows.map Grid.ofRows
private theorem box36653_14_gram480_run8_eq : (box36653_14_gram480_run0.bind (run row36653Orientation.signs 1 0x4251)) = box36653_14_gram480_run8 := by decide +kernel

private theorem box36653_14_gram480_run : box36653_14_gram479_left.bind (run row36653Orientation.signs 9 0x425140515480531040515480318081502150) = box36653_14_gram480_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x425140515480531040515480318081502150 box36653_14_gram480_run0_eq (box36653_14_gram480_run8_eq)

private def box36653_14_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram480_run8 0 0 0 8 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram480_left : Option (Grid 11) := box36653_14_gram480_leftRows.map Grid.ofRows
private theorem box36653_14_gram480_left_eq : splitChild? row36653Orientation.signs box36653_14_gram480_run8 0 0 0 8 (77382656350752) false = box36653_14_gram480_left := by decide +kernel

private def box36653_14_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram480_run8 0 0 0 8 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram480_right : Option (Grid 11) := box36653_14_gram480_rightRows.map Grid.ofRows
private theorem box36653_14_gram480_right_eq : splitChild? row36653Orientation.signs box36653_14_gram480_run8 0 0 0 8 (77382656350752) true = box36653_14_gram480_right := by decide +kernel

private def box36653_14_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram480_left.bind (run row36653Orientation.signs 8 0x542042634051324054204263643243804250324042866453658240515480538043808250))).map Grid.toRows)
private def box36653_14_gram481_run0 : Option (Grid 11) := box36653_14_gram481_run0Rows.map Grid.ofRows
private theorem box36653_14_gram481_run0_eq : (box36653_14_gram480_left.bind (run row36653Orientation.signs 8 0x542042634051324054204263643243804250324042866453658240515480538043808250)) = box36653_14_gram481_run0 := by decide +kernel

private def box36653_14_gram481_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram481_run0.bind (run row36653Orientation.signs 8 0x5420426340513240542042636432438042503240))).map Grid.toRows)
private def box36653_14_gram481_run8 : Option (Grid 11) := box36653_14_gram481_run8Rows.map Grid.ofRows
private theorem box36653_14_gram481_run8_eq : (box36653_14_gram481_run0.bind (run row36653Orientation.signs 8 0x5420426340513240542042636432438042503240)) = box36653_14_gram481_run8 := by decide +kernel

private def box36653_14_gram481_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram481_run8.bind (run row36653Orientation.signs 2 0x54204263))).map Grid.toRows)
private def box36653_14_gram481_run16 : Option (Grid 11) := box36653_14_gram481_run16Rows.map Grid.ofRows
private theorem box36653_14_gram481_run16_eq : (box36653_14_gram481_run8.bind (run row36653Orientation.signs 2 0x54204263)) = box36653_14_gram481_run16 := by decide +kernel

private theorem box36653_14_gram481_run : box36653_14_gram480_left.bind (run row36653Orientation.signs 18 0x542042634051324054204263643243804250324042866453658240515480538043808250) = box36653_14_gram481_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x542042634051324054204263643243804250324042866453658240515480538043808250 box36653_14_gram481_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x5420426340513240542042636432438042503240 box36653_14_gram481_run8_eq (box36653_14_gram481_run16_eq))

def box36653_14_gram481 : Tree 11 := .close 18 0x542042634051324054204263643243804250324042866453658240515480538043808250
private theorem box36653_14_gram481_checked : box36653_14_gram481.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram480_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram481_run (by decide +kernel)

private def box36653_14_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram480_right.bind (run row36653Orientation.signs 8 0xa34065206043a0524380a2854051548082508150))).map Grid.toRows)
private def box36653_14_gram482_run0 : Option (Grid 11) := box36653_14_gram482_run0Rows.map Grid.ofRows
private theorem box36653_14_gram482_run0_eq : (box36653_14_gram480_right.bind (run row36653Orientation.signs 8 0xa34065206043a0524380a2854051548082508150)) = box36653_14_gram482_run0 := by decide +kernel

private def box36653_14_gram482_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram482_run0.bind (run row36653Orientation.signs 2 0xa3406520))).map Grid.toRows)
private def box36653_14_gram482_run8 : Option (Grid 11) := box36653_14_gram482_run8Rows.map Grid.ofRows
private theorem box36653_14_gram482_run8_eq : (box36653_14_gram482_run0.bind (run row36653Orientation.signs 2 0xa3406520)) = box36653_14_gram482_run8 := by decide +kernel

private theorem box36653_14_gram482_run : box36653_14_gram480_right.bind (run row36653Orientation.signs 10 0xa34065206043a0524380a2854051548082508150) = box36653_14_gram482_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa34065206043a0524380a2854051548082508150 box36653_14_gram482_run0_eq (box36653_14_gram482_run8_eq)

private def box36653_14_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram482_run8 0 0 5 8 (-28069434922940) false).map Grid.toRows)
private def box36653_14_gram482_left : Option (Grid 11) := box36653_14_gram482_leftRows.map Grid.ofRows
private theorem box36653_14_gram482_left_eq : splitChild? row36653Orientation.signs box36653_14_gram482_run8 0 0 5 8 (-28069434922940) false = box36653_14_gram482_left := by decide +kernel

private def box36653_14_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram482_run8 0 0 5 8 (-28069434922940) true).map Grid.toRows)
private def box36653_14_gram482_right : Option (Grid 11) := box36653_14_gram482_rightRows.map Grid.ofRows
private theorem box36653_14_gram482_right_eq : splitChild? row36653Orientation.signs box36653_14_gram482_run8 0 0 5 8 (-28069434922940) true = box36653_14_gram482_right := by decide +kernel

private def box36653_14_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram482_left.bind (run row36653Orientation.signs 8 0x4086608440636052653240513240643054206510618442636453605265323240428664538253654354a153a8a18553808250))).map Grid.toRows)
private def box36653_14_gram483_run0 : Option (Grid 11) := box36653_14_gram483_run0Rows.map Grid.ofRows
private theorem box36653_14_gram483_run0_eq : (box36653_14_gram482_left.bind (run row36653Orientation.signs 8 0x4086608440636052653240513240643054206510618442636453605265323240428664538253654354a153a8a18553808250)) = box36653_14_gram483_run0 := by decide +kernel

private def box36653_14_gram483_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram483_run0.bind (run row36653Orientation.signs 8 0x40866084406360526532405132406430542065106184426364536052653232404286))).map Grid.toRows)
private def box36653_14_gram483_run8 : Option (Grid 11) := box36653_14_gram483_run8Rows.map Grid.ofRows
private theorem box36653_14_gram483_run8_eq : (box36653_14_gram483_run0.bind (run row36653Orientation.signs 8 0x40866084406360526532405132406430542065106184426364536052653232404286)) = box36653_14_gram483_run8 := by decide +kernel

private def box36653_14_gram483_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram483_run8.bind (run row36653Orientation.signs 8 0x408660844063605265324051324064305420))).map Grid.toRows)
private def box36653_14_gram483_run16 : Option (Grid 11) := box36653_14_gram483_run16Rows.map Grid.ofRows
private theorem box36653_14_gram483_run16_eq : (box36653_14_gram483_run8.bind (run row36653Orientation.signs 8 0x408660844063605265324051324064305420)) = box36653_14_gram483_run16 := by decide +kernel

private def box36653_14_gram483_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram483_run16.bind (run row36653Orientation.signs 1 0x4086))).map Grid.toRows)
private def box36653_14_gram483_run24 : Option (Grid 11) := box36653_14_gram483_run24Rows.map Grid.ofRows
private theorem box36653_14_gram483_run24_eq : (box36653_14_gram483_run16.bind (run row36653Orientation.signs 1 0x4086)) = box36653_14_gram483_run24 := by decide +kernel

private theorem box36653_14_gram483_run : box36653_14_gram482_left.bind (run row36653Orientation.signs 25 0x4086608440636052653240513240643054206510618442636453605265323240428664538253654354a153a8a18553808250) = box36653_14_gram483_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x4086608440636052653240513240643054206510618442636453605265323240428664538253654354a153a8a18553808250 box36653_14_gram483_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x40866084406360526532405132406430542065106184426364536052653232404286 box36653_14_gram483_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x408660844063605265324051324064305420 box36653_14_gram483_run16_eq (box36653_14_gram483_run24_eq)))

def box36653_14_gram483 : Tree 11 := .close 25 0x4086608440636052653240513240643054206510618442636453605265323240428664538253654354a153a8a18553808250
private theorem box36653_14_gram483_checked : box36653_14_gram483.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram482_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram483_run (by decide +kernel)

private def box36653_14_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram482_right.bind (run row36653Orientation.signs 8 0x64323261425163213240542021a4618442636432613254a14380425032406120428682a5a18564536582405154805380318082508150))).map Grid.toRows)
private def box36653_14_gram484_run0 : Option (Grid 11) := box36653_14_gram484_run0Rows.map Grid.ofRows
private theorem box36653_14_gram484_run0_eq : (box36653_14_gram482_right.bind (run row36653Orientation.signs 8 0x64323261425163213240542021a4618442636432613254a14380425032406120428682a5a18564536582405154805380318082508150)) = box36653_14_gram484_run0 := by decide +kernel

private def box36653_14_gram484_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram484_run0.bind (run row36653Orientation.signs 8 0x64323261425163213240542021a4618442636432613254a14380425032406120428682a5a185))).map Grid.toRows)
private def box36653_14_gram484_run8 : Option (Grid 11) := box36653_14_gram484_run8Rows.map Grid.ofRows
private theorem box36653_14_gram484_run8_eq : (box36653_14_gram484_run0.bind (run row36653Orientation.signs 8 0x64323261425163213240542021a4618442636432613254a14380425032406120428682a5a185)) = box36653_14_gram484_run8 := by decide +kernel

private def box36653_14_gram484_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram484_run8.bind (run row36653Orientation.signs 8 0x64323261425163213240542021a46184426364326132))).map Grid.toRows)
private def box36653_14_gram484_run16 : Option (Grid 11) := box36653_14_gram484_run16Rows.map Grid.ofRows
private theorem box36653_14_gram484_run16_eq : (box36653_14_gram484_run8.bind (run row36653Orientation.signs 8 0x64323261425163213240542021a46184426364326132)) = box36653_14_gram484_run16 := by decide +kernel

private def box36653_14_gram484_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram484_run16.bind (run row36653Orientation.signs 3 0x643232614251))).map Grid.toRows)
private def box36653_14_gram484_run24 : Option (Grid 11) := box36653_14_gram484_run24Rows.map Grid.ofRows
private theorem box36653_14_gram484_run24_eq : (box36653_14_gram484_run16.bind (run row36653Orientation.signs 3 0x643232614251)) = box36653_14_gram484_run24 := by decide +kernel

private theorem box36653_14_gram484_run : box36653_14_gram482_right.bind (run row36653Orientation.signs 27 0x64323261425163213240542021a4618442636432613254a14380425032406120428682a5a18564536582405154805380318082508150) = box36653_14_gram484_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x64323261425163213240542021a4618442636432613254a14380425032406120428682a5a18564536582405154805380318082508150 box36653_14_gram484_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x64323261425163213240542021a4618442636432613254a14380425032406120428682a5a185 box36653_14_gram484_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x64323261425163213240542021a46184426364326132 box36653_14_gram484_run16_eq (box36653_14_gram484_run24_eq)))

def box36653_14_gram484 : Tree 11 := .close 27 0x64323261425163213240542021a4618442636432613254a14380425032406120428682a5a18564536582405154805380318082508150
private theorem box36653_14_gram484_checked : box36653_14_gram484.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram482_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram484_run (by decide +kernel)

def box36653_14_gram482 : Tree 11 := .split 10 0xa34065206043a0524380a2854051548082508150 5 8 (-28069434922940) box36653_14_gram483 box36653_14_gram484
private theorem box36653_14_gram482_checked : box36653_14_gram482.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram480_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram482_run box36653_14_gram482_left_eq box36653_14_gram482_right_eq box36653_14_gram483_checked box36653_14_gram484_checked

def box36653_14_gram480 : Tree 11 := .split 9 0x425140515480531040515480318081502150 0 8 (77382656350752) box36653_14_gram481 box36653_14_gram482
private theorem box36653_14_gram480_checked : box36653_14_gram480.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram479_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram480_run box36653_14_gram480_left_eq box36653_14_gram480_right_eq box36653_14_gram481_checked box36653_14_gram482_checked

private def box36653_14_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram479_right.bind (run row36653Orientation.signs 4 0x5310318081502150))).map Grid.toRows)
private def box36653_14_gram485_run0 : Option (Grid 11) := box36653_14_gram485_run0Rows.map Grid.ofRows
private theorem box36653_14_gram485_run0_eq : (box36653_14_gram479_right.bind (run row36653Orientation.signs 4 0x5310318081502150)) = box36653_14_gram485_run0 := by decide +kernel

private theorem box36653_14_gram485_run : box36653_14_gram479_right.bind (run row36653Orientation.signs 4 0x5310318081502150) = box36653_14_gram485_run0 :=
  box36653_14_gram485_run0_eq

private def box36653_14_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram485_run0 0 0 0 8 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram485_left : Option (Grid 11) := box36653_14_gram485_leftRows.map Grid.ofRows
private theorem box36653_14_gram485_left_eq : splitChild? row36653Orientation.signs box36653_14_gram485_run0 0 0 0 8 (77382656350752) false = box36653_14_gram485_left := by decide +kernel

private def box36653_14_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram485_run0 0 0 0 8 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram485_right : Option (Grid 11) := box36653_14_gram485_rightRows.map Grid.ofRows
private theorem box36653_14_gram485_right_eq : splitChild? row36653Orientation.signs box36653_14_gram485_run0 0 0 0 8 (77382656350752) true = box36653_14_gram485_right := by decide +kernel

private def box36653_14_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram485_left.bind (run row36653Orientation.signs 8 0x32606043438042104051548054a140515480a185405154808150))).map Grid.toRows)
private def box36653_14_gram486_run0 : Option (Grid 11) := box36653_14_gram486_run0Rows.map Grid.ofRows
private theorem box36653_14_gram486_run0_eq : (box36653_14_gram485_left.bind (run row36653Orientation.signs 8 0x32606043438042104051548054a140515480a185405154808150)) = box36653_14_gram486_run0 := by decide +kernel

private def box36653_14_gram486_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram486_run0.bind (run row36653Orientation.signs 5 0x32606043438042104051))).map Grid.toRows)
private def box36653_14_gram486_run8 : Option (Grid 11) := box36653_14_gram486_run8Rows.map Grid.ofRows
private theorem box36653_14_gram486_run8_eq : (box36653_14_gram486_run0.bind (run row36653Orientation.signs 5 0x32606043438042104051)) = box36653_14_gram486_run8 := by decide +kernel

private theorem box36653_14_gram486_run : box36653_14_gram485_left.bind (run row36653Orientation.signs 13 0x32606043438042104051548054a140515480a185405154808150) = box36653_14_gram486_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x32606043438042104051548054a140515480a185405154808150 box36653_14_gram486_run0_eq (box36653_14_gram486_run8_eq)

private def box36653_14_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram486_run8 0 0 5 8 (-28069434922940) false).map Grid.toRows)
private def box36653_14_gram486_left : Option (Grid 11) := box36653_14_gram486_leftRows.map Grid.ofRows
private theorem box36653_14_gram486_left_eq : splitChild? row36653Orientation.signs box36653_14_gram486_run8 0 0 5 8 (-28069434922940) false = box36653_14_gram486_left := by decide +kernel

private def box36653_14_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram486_run8 0 0 5 8 (-28069434922940) true).map Grid.toRows)
private def box36653_14_gram486_right : Option (Grid 11) := box36653_14_gram486_rightRows.map Grid.ofRows
private theorem box36653_14_gram486_right_eq : splitChild? row36653Orientation.signs box36653_14_gram486_run8 0 0 5 8 (-28069434922940) true = box36653_14_gram486_right := by decide +kernel

private def box36653_14_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram486_left.bind (run row36653Orientation.signs 8 0x50424051504154205410421042634051324054204263643240513240542042866453652060846432324042866453658253808250))).map Grid.toRows)
private def box36653_14_gram487_run0 : Option (Grid 11) := box36653_14_gram487_run0Rows.map Grid.ofRows
private theorem box36653_14_gram487_run0_eq : (box36653_14_gram486_left.bind (run row36653Orientation.signs 8 0x50424051504154205410421042634051324054204263643240513240542042866453652060846432324042866453658253808250)) = box36653_14_gram487_run0 := by decide +kernel

private def box36653_14_gram487_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram487_run0.bind (run row36653Orientation.signs 8 0x504240515041542054104210426340513240542042636432405132405420428664536520))).map Grid.toRows)
private def box36653_14_gram487_run8 : Option (Grid 11) := box36653_14_gram487_run8Rows.map Grid.ofRows
private theorem box36653_14_gram487_run8_eq : (box36653_14_gram487_run0.bind (run row36653Orientation.signs 8 0x504240515041542054104210426340513240542042636432405132405420428664536520)) = box36653_14_gram487_run8 := by decide +kernel

private def box36653_14_gram487_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram487_run8.bind (run row36653Orientation.signs 8 0x5042405150415420541042104263405132405420))).map Grid.toRows)
private def box36653_14_gram487_run16 : Option (Grid 11) := box36653_14_gram487_run16Rows.map Grid.ofRows
private theorem box36653_14_gram487_run16_eq : (box36653_14_gram487_run8.bind (run row36653Orientation.signs 8 0x5042405150415420541042104263405132405420)) = box36653_14_gram487_run16 := by decide +kernel

private def box36653_14_gram487_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram487_run16.bind (run row36653Orientation.signs 2 0x50424051))).map Grid.toRows)
private def box36653_14_gram487_run24 : Option (Grid 11) := box36653_14_gram487_run24Rows.map Grid.ofRows
private theorem box36653_14_gram487_run24_eq : (box36653_14_gram487_run16.bind (run row36653Orientation.signs 2 0x50424051)) = box36653_14_gram487_run24 := by decide +kernel

private theorem box36653_14_gram487_run : box36653_14_gram486_left.bind (run row36653Orientation.signs 26 0x50424051504154205410421042634051324054204263643240513240542042866453652060846432324042866453658253808250) = box36653_14_gram487_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x50424051504154205410421042634051324054204263643240513240542042866453652060846432324042866453658253808250 box36653_14_gram487_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x504240515041542054104210426340513240542042636432405132405420428664536520 box36653_14_gram487_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x5042405150415420541042104263405132405420 box36653_14_gram487_run16_eq (box36653_14_gram487_run24_eq)))

def box36653_14_gram487 : Tree 11 := .close 26 0x50424051504154205410421042634051324054204263643240513240542042866453652060846432324042866453658253808250
private theorem box36653_14_gram487_checked : box36653_14_gram487.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram486_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram487_run (by decide +kernel)

private def box36653_14_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram486_right.bind (run row36653Orientation.signs 8 0x428682656584546365326432438032404210428682a5645365824051548053808250))).map Grid.toRows)
private def box36653_14_gram488_run0 : Option (Grid 11) := box36653_14_gram488_run0Rows.map Grid.ofRows
private theorem box36653_14_gram488_run0_eq : (box36653_14_gram486_right.bind (run row36653Orientation.signs 8 0x428682656584546365326432438032404210428682a5645365824051548053808250)) = box36653_14_gram488_run0 := by decide +kernel

private def box36653_14_gram488_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram488_run0.bind (run row36653Orientation.signs 8 0x428682656584546365326432438032404210))).map Grid.toRows)
private def box36653_14_gram488_run8 : Option (Grid 11) := box36653_14_gram488_run8Rows.map Grid.ofRows
private theorem box36653_14_gram488_run8_eq : (box36653_14_gram488_run0.bind (run row36653Orientation.signs 8 0x428682656584546365326432438032404210)) = box36653_14_gram488_run8 := by decide +kernel

private def box36653_14_gram488_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram488_run8.bind (run row36653Orientation.signs 1 0x4286))).map Grid.toRows)
private def box36653_14_gram488_run16 : Option (Grid 11) := box36653_14_gram488_run16Rows.map Grid.ofRows
private theorem box36653_14_gram488_run16_eq : (box36653_14_gram488_run8.bind (run row36653Orientation.signs 1 0x4286)) = box36653_14_gram488_run16 := by decide +kernel

private theorem box36653_14_gram488_run : box36653_14_gram486_right.bind (run row36653Orientation.signs 17 0x428682656584546365326432438032404210428682a5645365824051548053808250) = box36653_14_gram488_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x428682656584546365326432438032404210428682a5645365824051548053808250 box36653_14_gram488_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x428682656584546365326432438032404210 box36653_14_gram488_run8_eq (box36653_14_gram488_run16_eq))

def box36653_14_gram488 : Tree 11 := .close 17 0x428682656584546365326432438032404210428682a5645365824051548053808250
private theorem box36653_14_gram488_checked : box36653_14_gram488.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram486_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram488_run (by decide +kernel)

def box36653_14_gram486 : Tree 11 := .split 13 0x32606043438042104051548054a140515480a185405154808150 5 8 (-28069434922940) box36653_14_gram487 box36653_14_gram488
private theorem box36653_14_gram486_checked : box36653_14_gram486.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram485_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram486_run box36653_14_gram486_left_eq box36653_14_gram486_right_eq box36653_14_gram487_checked box36653_14_gram488_checked

private theorem box36653_14_gram489_run : box36653_14_gram485_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram485_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram485_right

private def box36653_14_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram485_right 0 0 5 8 (-28069434922940) false).map Grid.toRows)
private def box36653_14_gram489_left : Option (Grid 11) := box36653_14_gram489_leftRows.map Grid.ofRows
private theorem box36653_14_gram489_left_eq : splitChild? row36653Orientation.signs box36653_14_gram485_right 0 0 5 8 (-28069434922940) false = box36653_14_gram489_left := by decide +kernel

private def box36653_14_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram485_right 0 0 5 8 (-28069434922940) true).map Grid.toRows)
private def box36653_14_gram489_right : Option (Grid 11) := box36653_14_gram489_rightRows.map Grid.ofRows
private theorem box36653_14_gram489_right_eq : splitChild? row36653Orientation.signs box36653_14_gram485_right 0 0 5 8 (-28069434922940) true = box36653_14_gram489_right := by decide +kernel

private theorem box36653_14_gram490_run : box36653_14_gram489_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram489_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram489_left

private def box36653_14_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram489_left 0 0 0 5 (188337404563329) false).map Grid.toRows)
private def box36653_14_gram490_left : Option (Grid 11) := box36653_14_gram490_leftRows.map Grid.ofRows
private theorem box36653_14_gram490_left_eq : splitChild? row36653Orientation.signs box36653_14_gram489_left 0 0 0 5 (188337404563329) false = box36653_14_gram490_left := by decide +kernel

private def box36653_14_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram489_left 0 0 0 5 (188337404563329) true).map Grid.toRows)
private def box36653_14_gram490_right : Option (Grid 11) := box36653_14_gram490_rightRows.map Grid.ofRows
private theorem box36653_14_gram490_right_eq : splitChild? row36653Orientation.signs box36653_14_gram489_left 0 0 0 5 (188337404563329) true = box36653_14_gram490_right := by decide +kernel

private def box36653_14_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram490_left.bind (run row36653Orientation.signs 4 0x4081425181502150))).map Grid.toRows)
private def box36653_14_gram491_run0 : Option (Grid 11) := box36653_14_gram491_run0Rows.map Grid.ofRows
private theorem box36653_14_gram491_run0_eq : (box36653_14_gram490_left.bind (run row36653Orientation.signs 4 0x4081425181502150)) = box36653_14_gram491_run0 := by decide +kernel

private theorem box36653_14_gram491_run : box36653_14_gram490_left.bind (run row36653Orientation.signs 4 0x4081425181502150) = box36653_14_gram491_run0 :=
  box36653_14_gram491_run0_eq

private def box36653_14_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram491_run0 0 0 0 8 (89710961707705) false).map Grid.toRows)
private def box36653_14_gram491_left : Option (Grid 11) := box36653_14_gram491_leftRows.map Grid.ofRows
private theorem box36653_14_gram491_left_eq : splitChild? row36653Orientation.signs box36653_14_gram491_run0 0 0 0 8 (89710961707705) false = box36653_14_gram491_left := by decide +kernel

private def box36653_14_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram491_run0 0 0 0 8 (89710961707705) true).map Grid.toRows)
private def box36653_14_gram491_right : Option (Grid 11) := box36653_14_gram491_rightRows.map Grid.ofRows
private theorem box36653_14_gram491_right_eq : splitChild? row36653Orientation.signs box36653_14_gram491_run0 0 0 0 8 (89710961707705) true = box36653_14_gram491_right := by decide +kernel

private def box36653_14_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram491_left.bind (run row36653Orientation.signs 8 0x504154215420421042866453658240515480538043808250))).map Grid.toRows)
private def box36653_14_gram492_run0 : Option (Grid 11) := box36653_14_gram492_run0Rows.map Grid.ofRows
private theorem box36653_14_gram492_run0_eq : (box36653_14_gram491_left.bind (run row36653Orientation.signs 8 0x504154215420421042866453658240515480538043808250)) = box36653_14_gram492_run0 := by decide +kernel

private def box36653_14_gram492_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram492_run0.bind (run row36653Orientation.signs 4 0x5041542154204210))).map Grid.toRows)
private def box36653_14_gram492_run8 : Option (Grid 11) := box36653_14_gram492_run8Rows.map Grid.ofRows
private theorem box36653_14_gram492_run8_eq : (box36653_14_gram492_run0.bind (run row36653Orientation.signs 4 0x5041542154204210)) = box36653_14_gram492_run8 := by decide +kernel

private theorem box36653_14_gram492_run : box36653_14_gram491_left.bind (run row36653Orientation.signs 12 0x504154215420421042866453658240515480538043808250) = box36653_14_gram492_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x504154215420421042866453658240515480538043808250 box36653_14_gram492_run0_eq (box36653_14_gram492_run8_eq)

def box36653_14_gram492 : Tree 11 := .close 12 0x504154215420421042866453658240515480538043808250
private theorem box36653_14_gram492_checked : box36653_14_gram492.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram491_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram492_run (by decide +kernel)

private def box36653_14_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram491_right.bind (run row36653Orientation.signs 8 0x324143213240428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_14_gram493_run0 : Option (Grid 11) := box36653_14_gram493_run0Rows.map Grid.ofRows
private theorem box36653_14_gram493_run0_eq : (box36653_14_gram491_right.bind (run row36653Orientation.signs 8 0x324143213240428664536582408153804380318082508150)) = box36653_14_gram493_run0 := by decide +kernel

private def box36653_14_gram493_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram493_run0.bind (run row36653Orientation.signs 4 0x3241432132404286))).map Grid.toRows)
private def box36653_14_gram493_run8 : Option (Grid 11) := box36653_14_gram493_run8Rows.map Grid.ofRows
private theorem box36653_14_gram493_run8_eq : (box36653_14_gram493_run0.bind (run row36653Orientation.signs 4 0x3241432132404286)) = box36653_14_gram493_run8 := by decide +kernel

private theorem box36653_14_gram493_run : box36653_14_gram491_right.bind (run row36653Orientation.signs 12 0x324143213240428664536582408153804380318082508150) = box36653_14_gram493_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x324143213240428664536582408153804380318082508150 box36653_14_gram493_run0_eq (box36653_14_gram493_run8_eq)

def box36653_14_gram493 : Tree 11 := .close 12 0x324143213240428664536582408153804380318082508150
private theorem box36653_14_gram493_checked : box36653_14_gram493.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram491_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram493_run (by decide +kernel)

def box36653_14_gram491 : Tree 11 := .split 4 0x4081425181502150 0 8 (89710961707705) box36653_14_gram492 box36653_14_gram493
private theorem box36653_14_gram491_checked : box36653_14_gram491.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram490_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram491_run box36653_14_gram491_left_eq box36653_14_gram491_right_eq box36653_14_gram492_checked box36653_14_gram493_checked

private def box36653_14_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram490_right.bind (run row36653Orientation.signs 4 0x4081425181502150))).map Grid.toRows)
private def box36653_14_gram494_run0 : Option (Grid 11) := box36653_14_gram494_run0Rows.map Grid.ofRows
private theorem box36653_14_gram494_run0_eq : (box36653_14_gram490_right.bind (run row36653Orientation.signs 4 0x4081425181502150)) = box36653_14_gram494_run0 := by decide +kernel

private theorem box36653_14_gram494_run : box36653_14_gram490_right.bind (run row36653Orientation.signs 4 0x4081425181502150) = box36653_14_gram494_run0 :=
  box36653_14_gram494_run0_eq

private def box36653_14_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram494_run0 0 0 0 8 (89710961707705) false).map Grid.toRows)
private def box36653_14_gram494_left : Option (Grid 11) := box36653_14_gram494_leftRows.map Grid.ofRows
private theorem box36653_14_gram494_left_eq : splitChild? row36653Orientation.signs box36653_14_gram494_run0 0 0 0 8 (89710961707705) false = box36653_14_gram494_left := by decide +kernel

private def box36653_14_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram494_run0 0 0 0 8 (89710961707705) true).map Grid.toRows)
private def box36653_14_gram494_right : Option (Grid 11) := box36653_14_gram494_rightRows.map Grid.ofRows
private theorem box36653_14_gram494_right_eq : splitChild? row36653Orientation.signs box36653_14_gram494_run0 0 0 0 8 (89710961707705) true = box36653_14_gram494_right := by decide +kernel

private def box36653_14_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram494_left.bind (run row36653Orientation.signs 8 0x4321318021a581a4a142a2414231421032104286a285a1856453658253804380318082508150))).map Grid.toRows)
private def box36653_14_gram495_run0 : Option (Grid 11) := box36653_14_gram495_run0Rows.map Grid.ofRows
private theorem box36653_14_gram495_run0_eq : (box36653_14_gram494_left.bind (run row36653Orientation.signs 8 0x4321318021a581a4a142a2414231421032104286a285a1856453658253804380318082508150)) = box36653_14_gram495_run0 := by decide +kernel

private def box36653_14_gram495_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram495_run0.bind (run row36653Orientation.signs 8 0x4321318021a581a4a142a2414231421032104286a285))).map Grid.toRows)
private def box36653_14_gram495_run8 : Option (Grid 11) := box36653_14_gram495_run8Rows.map Grid.ofRows
private theorem box36653_14_gram495_run8_eq : (box36653_14_gram495_run0.bind (run row36653Orientation.signs 8 0x4321318021a581a4a142a2414231421032104286a285)) = box36653_14_gram495_run8 := by decide +kernel

private def box36653_14_gram495_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram495_run8.bind (run row36653Orientation.signs 3 0x4321318021a5))).map Grid.toRows)
private def box36653_14_gram495_run16 : Option (Grid 11) := box36653_14_gram495_run16Rows.map Grid.ofRows
private theorem box36653_14_gram495_run16_eq : (box36653_14_gram495_run8.bind (run row36653Orientation.signs 3 0x4321318021a5)) = box36653_14_gram495_run16 := by decide +kernel

private theorem box36653_14_gram495_run : box36653_14_gram494_left.bind (run row36653Orientation.signs 19 0x4321318021a581a4a142a2414231421032104286a285a1856453658253804380318082508150) = box36653_14_gram495_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x4321318021a581a4a142a2414231421032104286a285a1856453658253804380318082508150 box36653_14_gram495_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x4321318021a581a4a142a2414231421032104286a285 box36653_14_gram495_run8_eq (box36653_14_gram495_run16_eq))

def box36653_14_gram495 : Tree 11 := .close 19 0x4321318021a581a4a142a2414231421032104286a285a1856453658253804380318082508150
private theorem box36653_14_gram495_checked : box36653_14_gram495.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram494_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram495_run (by decide +kernel)

private def box36653_14_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram494_right.bind (run row36653Orientation.signs 8 0x321031423241423143803210428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_14_gram496_run0 : Option (Grid 11) := box36653_14_gram496_run0Rows.map Grid.ofRows
private theorem box36653_14_gram496_run0_eq : (box36653_14_gram494_right.bind (run row36653Orientation.signs 8 0x321031423241423143803210428664536582408153804380318082508150)) = box36653_14_gram496_run0 := by decide +kernel

private def box36653_14_gram496_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram496_run0.bind (run row36653Orientation.signs 7 0x3210314232414231438032104286))).map Grid.toRows)
private def box36653_14_gram496_run8 : Option (Grid 11) := box36653_14_gram496_run8Rows.map Grid.ofRows
private theorem box36653_14_gram496_run8_eq : (box36653_14_gram496_run0.bind (run row36653Orientation.signs 7 0x3210314232414231438032104286)) = box36653_14_gram496_run8 := by decide +kernel

private theorem box36653_14_gram496_run : box36653_14_gram494_right.bind (run row36653Orientation.signs 15 0x321031423241423143803210428664536582408153804380318082508150) = box36653_14_gram496_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x321031423241423143803210428664536582408153804380318082508150 box36653_14_gram496_run0_eq (box36653_14_gram496_run8_eq)

def box36653_14_gram496 : Tree 11 := .close 15 0x321031423241423143803210428664536582408153804380318082508150
private theorem box36653_14_gram496_checked : box36653_14_gram496.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram494_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram496_run (by decide +kernel)

def box36653_14_gram494 : Tree 11 := .split 4 0x4081425181502150 0 8 (89710961707705) box36653_14_gram495 box36653_14_gram496
private theorem box36653_14_gram494_checked : box36653_14_gram494.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram490_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram494_run box36653_14_gram494_left_eq box36653_14_gram494_right_eq box36653_14_gram495_checked box36653_14_gram496_checked

def box36653_14_gram490 : Tree 11 := .split 0 0x0 0 5 (188337404563329) box36653_14_gram491 box36653_14_gram494
private theorem box36653_14_gram490_checked : box36653_14_gram490.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram489_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram490_run box36653_14_gram490_left_eq box36653_14_gram490_right_eq box36653_14_gram491_checked box36653_14_gram494_checked

private def box36653_14_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram489_right.bind (run row36653Orientation.signs 8 0x60436052405250426532643242514051504143213240542021a44263216365434051438032405420612042104286618464536043658254a14051438054a882a5a285a185405154805380318082508150))).map Grid.toRows)
private def box36653_14_gram497_run0 : Option (Grid 11) := box36653_14_gram497_run0Rows.map Grid.ofRows
private theorem box36653_14_gram497_run0_eq : (box36653_14_gram489_right.bind (run row36653Orientation.signs 8 0x60436052405250426532643242514051504143213240542021a44263216365434051438032405420612042104286618464536043658254a14051438054a882a5a285a185405154805380318082508150)) = box36653_14_gram497_run0 := by decide +kernel

private def box36653_14_gram497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram497_run0.bind (run row36653Orientation.signs 8 0x60436052405250426532643242514051504143213240542021a44263216365434051438032405420612042104286618464536043658254a14051438054a882a5))).map Grid.toRows)
private def box36653_14_gram497_run8 : Option (Grid 11) := box36653_14_gram497_run8Rows.map Grid.ofRows
private theorem box36653_14_gram497_run8_eq : (box36653_14_gram497_run0.bind (run row36653Orientation.signs 8 0x60436052405250426532643242514051504143213240542021a44263216365434051438032405420612042104286618464536043658254a14051438054a882a5)) = box36653_14_gram497_run8 := by decide +kernel

private def box36653_14_gram497_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram497_run8.bind (run row36653Orientation.signs 8 0x60436052405250426532643242514051504143213240542021a442632163654340514380324054206120421042866184))).map Grid.toRows)
private def box36653_14_gram497_run16 : Option (Grid 11) := box36653_14_gram497_run16Rows.map Grid.ofRows
private theorem box36653_14_gram497_run16_eq : (box36653_14_gram497_run8.bind (run row36653Orientation.signs 8 0x60436052405250426532643242514051504143213240542021a442632163654340514380324054206120421042866184)) = box36653_14_gram497_run16 := by decide +kernel

private def box36653_14_gram497_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram497_run16.bind (run row36653Orientation.signs 8 0x60436052405250426532643242514051504143213240542021a4426321636543))).map Grid.toRows)
private def box36653_14_gram497_run24 : Option (Grid 11) := box36653_14_gram497_run24Rows.map Grid.ofRows
private theorem box36653_14_gram497_run24_eq : (box36653_14_gram497_run16.bind (run row36653Orientation.signs 8 0x60436052405250426532643242514051504143213240542021a4426321636543)) = box36653_14_gram497_run24 := by decide +kernel

private def box36653_14_gram497_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram497_run24.bind (run row36653Orientation.signs 8 0x60436052405250426532643242514051))).map Grid.toRows)
private def box36653_14_gram497_run32 : Option (Grid 11) := box36653_14_gram497_run32Rows.map Grid.ofRows
private theorem box36653_14_gram497_run32_eq : (box36653_14_gram497_run24.bind (run row36653Orientation.signs 8 0x60436052405250426532643242514051)) = box36653_14_gram497_run32 := by decide +kernel

private theorem box36653_14_gram497_run : box36653_14_gram489_right.bind (run row36653Orientation.signs 40 0x60436052405250426532643242514051504143213240542021a44263216365434051438032405420612042104286618464536043658254a14051438054a882a5a285a185405154805380318082508150) = box36653_14_gram497_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0x60436052405250426532643242514051504143213240542021a44263216365434051438032405420612042104286618464536043658254a14051438054a882a5a285a185405154805380318082508150 box36653_14_gram497_run0_eq (run_from_eq row36653Orientation.signs 8 24 0x60436052405250426532643242514051504143213240542021a44263216365434051438032405420612042104286618464536043658254a14051438054a882a5 box36653_14_gram497_run8_eq (run_from_eq row36653Orientation.signs 8 16 0x60436052405250426532643242514051504143213240542021a442632163654340514380324054206120421042866184 box36653_14_gram497_run16_eq (run_from_eq row36653Orientation.signs 8 8 0x60436052405250426532643242514051504143213240542021a4426321636543 box36653_14_gram497_run24_eq (box36653_14_gram497_run32_eq))))

def box36653_14_gram497 : Tree 11 := .close 40 0x60436052405250426532643242514051504143213240542021a44263216365434051438032405420612042104286618464536043658254a14051438054a882a5a285a185405154805380318082508150
private theorem box36653_14_gram497_checked : box36653_14_gram497.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram489_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram497_run (by decide +kernel)

def box36653_14_gram489 : Tree 11 := .split 0 0x0 5 8 (-28069434922940) box36653_14_gram490 box36653_14_gram497
private theorem box36653_14_gram489_checked : box36653_14_gram489.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram485_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram489_run box36653_14_gram489_left_eq box36653_14_gram489_right_eq box36653_14_gram490_checked box36653_14_gram497_checked

def box36653_14_gram485 : Tree 11 := .split 4 0x5310318081502150 0 8 (77382656350752) box36653_14_gram486 box36653_14_gram489
private theorem box36653_14_gram485_checked : box36653_14_gram485.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram479_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram485_run box36653_14_gram485_left_eq box36653_14_gram485_right_eq box36653_14_gram486_checked box36653_14_gram489_checked

def box36653_14_gram479 : Tree 11 := .split 0 0x0 0 5 (176009099206376) box36653_14_gram480 box36653_14_gram485
theorem box36653_14_gram479_checked : box36653_14_gram479.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram419_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram479_run box36653_14_gram479_left_eq box36653_14_gram479_right_eq box36653_14_gram480_checked box36653_14_gram485_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
