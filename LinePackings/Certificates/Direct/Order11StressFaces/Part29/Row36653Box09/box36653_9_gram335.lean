module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

/-! # Gram checks for row 36653 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_9_gram335_run : box36653_9_gram281_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram281_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram281_right

private def box36653_9_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram281_right 0 0 0 8 (47626367285479) false).map Grid.toRows)
private def box36653_9_gram335_left : Option (Grid 11) := box36653_9_gram335_leftRows.map Grid.ofRows
private theorem box36653_9_gram335_left_eq : splitChild? row36653Orientation.signs box36653_9_gram281_right 0 0 0 8 (47626367285479) false = box36653_9_gram335_left := by decide +kernel

private def box36653_9_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram281_right 0 0 0 8 (47626367285479) true).map Grid.toRows)
private def box36653_9_gram335_right : Option (Grid 11) := box36653_9_gram335_rightRows.map Grid.ofRows
private theorem box36653_9_gram335_right_eq : splitChild? row36653Orientation.signs box36653_9_gram281_right 0 0 0 8 (47626367285479) true = box36653_9_gram335_right := by decide +kernel

private theorem box36653_9_gram336_run : box36653_9_gram335_left.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram335_left :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram335_left

private def box36653_9_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram335_left 0 0 0 5 (173368048372834) false).map Grid.toRows)
private def box36653_9_gram336_left : Option (Grid 11) := box36653_9_gram336_leftRows.map Grid.ofRows
private theorem box36653_9_gram336_left_eq : splitChild? row36653Orientation.signs box36653_9_gram335_left 0 0 0 5 (173368048372834) false = box36653_9_gram336_left := by decide +kernel

private def box36653_9_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram335_left 0 0 0 5 (173368048372834) true).map Grid.toRows)
private def box36653_9_gram336_right : Option (Grid 11) := box36653_9_gram336_rightRows.map Grid.ofRows
private theorem box36653_9_gram336_right_eq : splitChild? row36653Orientation.signs box36653_9_gram335_left 0 0 0 5 (173368048372834) true = box36653_9_gram336_right := by decide +kernel

private def box36653_9_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram336_left.bind (run row36653Orientation.signs 8 0x504240515460426065206420541042104286608460524051548064506520608565824051548082502150))).map Grid.toRows)
private def box36653_9_gram337_run0 : Option (Grid 11) := box36653_9_gram337_run0Rows.map Grid.ofRows
private theorem box36653_9_gram337_run0_eq : (box36653_9_gram336_left.bind (run row36653Orientation.signs 8 0x504240515460426065206420541042104286608460524051548064506520608565824051548082502150)) = box36653_9_gram337_run0 := by decide +kernel

private def box36653_9_gram337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram337_run0.bind (run row36653Orientation.signs 8 0x5042405154604260652064205410421042866084605240515480))).map Grid.toRows)
private def box36653_9_gram337_run8 : Option (Grid 11) := box36653_9_gram337_run8Rows.map Grid.ofRows
private theorem box36653_9_gram337_run8_eq : (box36653_9_gram337_run0.bind (run row36653Orientation.signs 8 0x5042405154604260652064205410421042866084605240515480)) = box36653_9_gram337_run8 := by decide +kernel

private def box36653_9_gram337_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram337_run8.bind (run row36653Orientation.signs 5 0x50424051546042606520))).map Grid.toRows)
private def box36653_9_gram337_run16 : Option (Grid 11) := box36653_9_gram337_run16Rows.map Grid.ofRows
private theorem box36653_9_gram337_run16_eq : (box36653_9_gram337_run8.bind (run row36653Orientation.signs 5 0x50424051546042606520)) = box36653_9_gram337_run16 := by decide +kernel

private theorem box36653_9_gram337_run : box36653_9_gram336_left.bind (run row36653Orientation.signs 21 0x504240515460426065206420541042104286608460524051548064506520608565824051548082502150) = box36653_9_gram337_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x504240515460426065206420541042104286608460524051548064506520608565824051548082502150 box36653_9_gram337_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x5042405154604260652064205410421042866084605240515480 box36653_9_gram337_run8_eq (box36653_9_gram337_run16_eq))

def box36653_9_gram337 : Tree 11 := .close 21 0x504240515460426065206420541042104286608460524051548064506520608565824051548082502150
private theorem box36653_9_gram337_checked : box36653_9_gram337.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram336_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram337_run (by decide +kernel)

private def box36653_9_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram336_right.bind (run row36653Orientation.signs 8 0xa05260525310a28565824081318082508150))).map Grid.toRows)
private def box36653_9_gram338_run0 : Option (Grid 11) := box36653_9_gram338_run0Rows.map Grid.ofRows
private theorem box36653_9_gram338_run0_eq : (box36653_9_gram336_right.bind (run row36653Orientation.signs 8 0xa05260525310a28565824081318082508150)) = box36653_9_gram338_run0 := by decide +kernel

private def box36653_9_gram338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram338_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_9_gram338_run8 : Option (Grid 11) := box36653_9_gram338_run8Rows.map Grid.ofRows
private theorem box36653_9_gram338_run8_eq : (box36653_9_gram338_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_9_gram338_run8 := by decide +kernel

private theorem box36653_9_gram338_run : box36653_9_gram336_right.bind (run row36653Orientation.signs 9 0xa05260525310a28565824081318082508150) = box36653_9_gram338_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa05260525310a28565824081318082508150 box36653_9_gram338_run0_eq (box36653_9_gram338_run8_eq)

private def box36653_9_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram338_run8 0 0 5 8 (-22478031068009) false).map Grid.toRows)
private def box36653_9_gram338_left : Option (Grid 11) := box36653_9_gram338_leftRows.map Grid.ofRows
private theorem box36653_9_gram338_left_eq : splitChild? row36653Orientation.signs box36653_9_gram338_run8 0 0 5 8 (-22478031068009) false = box36653_9_gram338_left := by decide +kernel

private def box36653_9_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram338_run8 0 0 5 8 (-22478031068009) true).map Grid.toRows)
private def box36653_9_gram338_right : Option (Grid 11) := box36653_9_gram338_rightRows.map Grid.ofRows
private theorem box36653_9_gram338_right_eq : splitChild? row36653Orientation.signs box36653_9_gram338_run8 0 0 5 8 (-22478031068009) true = box36653_9_gram338_right := by decide +kernel

private def box36653_9_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram338_left.bind (run row36653Orientation.signs 8 0x408660846052405164a054806520a685a08560856582405154808250))).map Grid.toRows)
private def box36653_9_gram339_run0 : Option (Grid 11) := box36653_9_gram339_run0Rows.map Grid.ofRows
private theorem box36653_9_gram339_run0_eq : (box36653_9_gram338_left.bind (run row36653Orientation.signs 8 0x408660846052405164a054806520a685a08560856582405154808250)) = box36653_9_gram339_run0 := by decide +kernel

private def box36653_9_gram339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram339_run0.bind (run row36653Orientation.signs 6 0x408660846052405164a05480))).map Grid.toRows)
private def box36653_9_gram339_run8 : Option (Grid 11) := box36653_9_gram339_run8Rows.map Grid.ofRows
private theorem box36653_9_gram339_run8_eq : (box36653_9_gram339_run0.bind (run row36653Orientation.signs 6 0x408660846052405164a05480)) = box36653_9_gram339_run8 := by decide +kernel

private theorem box36653_9_gram339_run : box36653_9_gram338_left.bind (run row36653Orientation.signs 14 0x408660846052405164a054806520a685a08560856582405154808250) = box36653_9_gram339_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x408660846052405164a054806520a685a08560856582405154808250 box36653_9_gram339_run0_eq (box36653_9_gram339_run8_eq)

def box36653_9_gram339 : Tree 11 := .close 14 0x408660846052405164a054806520a685a08560856582405154808250
private theorem box36653_9_gram339_checked : box36653_9_gram339.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram338_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram339_run (by decide +kernel)

private def box36653_9_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram338_right.bind (run row36653Orientation.signs 8 0x2085826565845463645354a165204385608565825380a180))).map Grid.toRows)
private def box36653_9_gram340_run0 : Option (Grid 11) := box36653_9_gram340_run0Rows.map Grid.ofRows
private theorem box36653_9_gram340_run0_eq : (box36653_9_gram338_right.bind (run row36653Orientation.signs 8 0x2085826565845463645354a165204385608565825380a180)) = box36653_9_gram340_run0 := by decide +kernel

private def box36653_9_gram340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram340_run0.bind (run row36653Orientation.signs 4 0x2085826565845463))).map Grid.toRows)
private def box36653_9_gram340_run8 : Option (Grid 11) := box36653_9_gram340_run8Rows.map Grid.ofRows
private theorem box36653_9_gram340_run8_eq : (box36653_9_gram340_run0.bind (run row36653Orientation.signs 4 0x2085826565845463)) = box36653_9_gram340_run8 := by decide +kernel

private theorem box36653_9_gram340_run : box36653_9_gram338_right.bind (run row36653Orientation.signs 12 0x2085826565845463645354a165204385608565825380a180) = box36653_9_gram340_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x2085826565845463645354a165204385608565825380a180 box36653_9_gram340_run0_eq (box36653_9_gram340_run8_eq)

def box36653_9_gram340 : Tree 11 := .close 12 0x2085826565845463645354a165204385608565825380a180
private theorem box36653_9_gram340_checked : box36653_9_gram340.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram338_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram340_run (by decide +kernel)

def box36653_9_gram338 : Tree 11 := .split 9 0xa05260525310a28565824081318082508150 5 8 (-22478031068009) box36653_9_gram339 box36653_9_gram340
private theorem box36653_9_gram338_checked : box36653_9_gram338.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram336_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram338_run box36653_9_gram338_left_eq box36653_9_gram338_right_eq box36653_9_gram339_checked box36653_9_gram340_checked

def box36653_9_gram336 : Tree 11 := .split 0 0x0 0 5 (173368048372834) box36653_9_gram337 box36653_9_gram338
private theorem box36653_9_gram336_checked : box36653_9_gram336.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram335_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram336_run box36653_9_gram336_left_eq box36653_9_gram336_right_eq box36653_9_gram337_checked box36653_9_gram338_checked

private theorem box36653_9_gram341_run : box36653_9_gram335_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram335_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram335_right

private def box36653_9_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram335_right 0 0 0 5 (173368048372834) false).map Grid.toRows)
private def box36653_9_gram341_left : Option (Grid 11) := box36653_9_gram341_leftRows.map Grid.ofRows
private theorem box36653_9_gram341_left_eq : splitChild? row36653Orientation.signs box36653_9_gram335_right 0 0 0 5 (173368048372834) false = box36653_9_gram341_left := by decide +kernel

private def box36653_9_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram335_right 0 0 0 5 (173368048372834) true).map Grid.toRows)
private def box36653_9_gram341_right : Option (Grid 11) := box36653_9_gram341_rightRows.map Grid.ofRows
private theorem box36653_9_gram341_right_eq : splitChild? row36653Orientation.signs box36653_9_gram335_right 0 0 0 5 (173368048372834) true = box36653_9_gram341_right := by decide +kernel

private def box36653_9_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram341_left.bind (run row36653Orientation.signs 8 0x5042425140515420426364323240428664a04380a083a340a052605254a14051548043804210a285a185658240515480825081502150))).map Grid.toRows)
private def box36653_9_gram342_run0 : Option (Grid 11) := box36653_9_gram342_run0Rows.map Grid.ofRows
private theorem box36653_9_gram342_run0_eq : (box36653_9_gram341_left.bind (run row36653Orientation.signs 8 0x5042425140515420426364323240428664a04380a083a340a052605254a14051548043804210a285a185658240515480825081502150)) = box36653_9_gram342_run0 := by decide +kernel

private def box36653_9_gram342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram342_run0.bind (run row36653Orientation.signs 8 0x5042425140515420426364323240428664a04380a083a340a052605254a14051548043804210))).map Grid.toRows)
private def box36653_9_gram342_run8 : Option (Grid 11) := box36653_9_gram342_run8Rows.map Grid.ofRows
private theorem box36653_9_gram342_run8_eq : (box36653_9_gram342_run0.bind (run row36653Orientation.signs 8 0x5042425140515420426364323240428664a04380a083a340a052605254a14051548043804210)) = box36653_9_gram342_run8 := by decide +kernel

private def box36653_9_gram342_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram342_run8.bind (run row36653Orientation.signs 8 0x5042425140515420426364323240428664a04380a083))).map Grid.toRows)
private def box36653_9_gram342_run16 : Option (Grid 11) := box36653_9_gram342_run16Rows.map Grid.ofRows
private theorem box36653_9_gram342_run16_eq : (box36653_9_gram342_run8.bind (run row36653Orientation.signs 8 0x5042425140515420426364323240428664a04380a083)) = box36653_9_gram342_run16 := by decide +kernel

private def box36653_9_gram342_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram342_run16.bind (run row36653Orientation.signs 3 0x504242514051))).map Grid.toRows)
private def box36653_9_gram342_run24 : Option (Grid 11) := box36653_9_gram342_run24Rows.map Grid.ofRows
private theorem box36653_9_gram342_run24_eq : (box36653_9_gram342_run16.bind (run row36653Orientation.signs 3 0x504242514051)) = box36653_9_gram342_run24 := by decide +kernel

private theorem box36653_9_gram342_run : box36653_9_gram341_left.bind (run row36653Orientation.signs 27 0x5042425140515420426364323240428664a04380a083a340a052605254a14051548043804210a285a185658240515480825081502150) = box36653_9_gram342_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x5042425140515420426364323240428664a04380a083a340a052605254a14051548043804210a285a185658240515480825081502150 box36653_9_gram342_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x5042425140515420426364323240428664a04380a083a340a052605254a14051548043804210 box36653_9_gram342_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x5042425140515420426364323240428664a04380a083 box36653_9_gram342_run16_eq (box36653_9_gram342_run24_eq)))

def box36653_9_gram342 : Tree 11 := .close 27 0x5042425140515420426364323240428664a04380a083a340a052605254a14051548043804210a285a185658240515480825081502150
private theorem box36653_9_gram342_checked : box36653_9_gram342.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram341_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram342_run (by decide +kernel)

private def box36653_9_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram341_right.bind (run row36653Orientation.signs 4 0x54a1a18581502150))).map Grid.toRows)
private def box36653_9_gram343_run0 : Option (Grid 11) := box36653_9_gram343_run0Rows.map Grid.ofRows
private theorem box36653_9_gram343_run0_eq : (box36653_9_gram341_right.bind (run row36653Orientation.signs 4 0x54a1a18581502150)) = box36653_9_gram343_run0 := by decide +kernel

private theorem box36653_9_gram343_run : box36653_9_gram341_right.bind (run row36653Orientation.signs 4 0x54a1a18581502150) = box36653_9_gram343_run0 :=
  box36653_9_gram343_run0_eq

private def box36653_9_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram343_run0 0 0 0 8 (72774703502950) false).map Grid.toRows)
private def box36653_9_gram343_left : Option (Grid 11) := box36653_9_gram343_leftRows.map Grid.ofRows
private theorem box36653_9_gram343_left_eq : splitChild? row36653Orientation.signs box36653_9_gram343_run0 0 0 0 8 (72774703502950) false = box36653_9_gram343_left := by decide +kernel

private def box36653_9_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram343_run0 0 0 0 8 (72774703502950) true).map Grid.toRows)
private def box36653_9_gram343_right : Option (Grid 11) := box36653_9_gram343_rightRows.map Grid.ofRows
private theorem box36653_9_gram343_right_eq : splitChild? row36653Orientation.signs box36653_9_gram343_run0 0 0 0 8 (72774703502950) true = box36653_9_gram343_right := by decide +kernel

private def box36653_9_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram343_left.bind (run row36653Orientation.signs 8 0x4210408660844263605265326432405143803240542042104286645354a14051548043805310a1856582405154805380318082508150))).map Grid.toRows)
private def box36653_9_gram344_run0 : Option (Grid 11) := box36653_9_gram344_run0Rows.map Grid.ofRows
private theorem box36653_9_gram344_run0_eq : (box36653_9_gram343_left.bind (run row36653Orientation.signs 8 0x4210408660844263605265326432405143803240542042104286645354a14051548043805310a1856582405154805380318082508150)) = box36653_9_gram344_run0 := by decide +kernel

private def box36653_9_gram344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram344_run0.bind (run row36653Orientation.signs 8 0x4210408660844263605265326432405143803240542042104286645354a14051548043805310))).map Grid.toRows)
private def box36653_9_gram344_run8 : Option (Grid 11) := box36653_9_gram344_run8Rows.map Grid.ofRows
private theorem box36653_9_gram344_run8_eq : (box36653_9_gram344_run0.bind (run row36653Orientation.signs 8 0x4210408660844263605265326432405143803240542042104286645354a14051548043805310)) = box36653_9_gram344_run8 := by decide +kernel

private def box36653_9_gram344_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram344_run8.bind (run row36653Orientation.signs 8 0x42104086608442636052653264324051438032405420))).map Grid.toRows)
private def box36653_9_gram344_run16 : Option (Grid 11) := box36653_9_gram344_run16Rows.map Grid.ofRows
private theorem box36653_9_gram344_run16_eq : (box36653_9_gram344_run8.bind (run row36653Orientation.signs 8 0x42104086608442636052653264324051438032405420)) = box36653_9_gram344_run16 := by decide +kernel

private def box36653_9_gram344_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram344_run16.bind (run row36653Orientation.signs 3 0x421040866084))).map Grid.toRows)
private def box36653_9_gram344_run24 : Option (Grid 11) := box36653_9_gram344_run24Rows.map Grid.ofRows
private theorem box36653_9_gram344_run24_eq : (box36653_9_gram344_run16.bind (run row36653Orientation.signs 3 0x421040866084)) = box36653_9_gram344_run24 := by decide +kernel

private theorem box36653_9_gram344_run : box36653_9_gram343_left.bind (run row36653Orientation.signs 27 0x4210408660844263605265326432405143803240542042104286645354a14051548043805310a1856582405154805380318082508150) = box36653_9_gram344_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x4210408660844263605265326432405143803240542042104286645354a14051548043805310a1856582405154805380318082508150 box36653_9_gram344_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x4210408660844263605265326432405143803240542042104286645354a14051548043805310 box36653_9_gram344_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x42104086608442636052653264324051438032405420 box36653_9_gram344_run16_eq (box36653_9_gram344_run24_eq)))

def box36653_9_gram344 : Tree 11 := .close 27 0x4210408660844263605265326432405143803240542042104286645354a14051548043805310a1856582405154805380318082508150
private theorem box36653_9_gram344_checked : box36653_9_gram344.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram343_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram344_run (by decide +kernel)

private def box36653_9_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram343_right.bind (run row36653Orientation.signs 7 0x4380405154805310405154803180))).map Grid.toRows)
private def box36653_9_gram345_run0 : Option (Grid 11) := box36653_9_gram345_run0Rows.map Grid.ofRows
private theorem box36653_9_gram345_run0_eq : (box36653_9_gram343_right.bind (run row36653Orientation.signs 7 0x4380405154805310405154803180)) = box36653_9_gram345_run0 := by decide +kernel

private theorem box36653_9_gram345_run : box36653_9_gram343_right.bind (run row36653Orientation.signs 7 0x4380405154805310405154803180) = box36653_9_gram345_run0 :=
  box36653_9_gram345_run0_eq

private def box36653_9_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram345_run0 0 0 5 8 (-22478031068009) false).map Grid.toRows)
private def box36653_9_gram345_left : Option (Grid 11) := box36653_9_gram345_leftRows.map Grid.ofRows
private theorem box36653_9_gram345_left_eq : splitChild? row36653Orientation.signs box36653_9_gram345_run0 0 0 5 8 (-22478031068009) false = box36653_9_gram345_left := by decide +kernel

private def box36653_9_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram345_run0 0 0 5 8 (-22478031068009) true).map Grid.toRows)
private def box36653_9_gram345_right : Option (Grid 11) := box36653_9_gram345_rightRows.map Grid.ofRows
private theorem box36653_9_gram345_right_eq : splitChild? row36653Orientation.signs box36653_9_gram345_run0 0 0 5 8 (-22478031068009) true = box36653_9_gram345_right := by decide +kernel

private theorem box36653_9_gram346_run : box36653_9_gram345_left.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram345_left :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram345_left

private def box36653_9_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram345_left 0 0 0 5 (185942216481569) false).map Grid.toRows)
private def box36653_9_gram346_left : Option (Grid 11) := box36653_9_gram346_leftRows.map Grid.ofRows
private theorem box36653_9_gram346_left_eq : splitChild? row36653Orientation.signs box36653_9_gram345_left 0 0 0 5 (185942216481569) false = box36653_9_gram346_left := by decide +kernel

private def box36653_9_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram345_left 0 0 0 5 (185942216481569) true).map Grid.toRows)
private def box36653_9_gram346_right : Option (Grid 11) := box36653_9_gram346_rightRows.map Grid.ofRows
private theorem box36653_9_gram346_right_eq : splitChild? row36653Orientation.signs box36653_9_gram345_left 0 0 0 5 (185942216481569) true = box36653_9_gram346_right := by decide +kernel

private def box36653_9_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram346_left.bind (run row36653Orientation.signs 8 0x32613241432143803240612042104286618464536043658240515480538082502150))).map Grid.toRows)
private def box36653_9_gram347_run0 : Option (Grid 11) := box36653_9_gram347_run0Rows.map Grid.ofRows
private theorem box36653_9_gram347_run0_eq : (box36653_9_gram346_left.bind (run row36653Orientation.signs 8 0x32613241432143803240612042104286618464536043658240515480538082502150)) = box36653_9_gram347_run0 := by decide +kernel

private def box36653_9_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram347_run0.bind (run row36653Orientation.signs 8 0x326132414321438032406120421042866184))).map Grid.toRows)
private def box36653_9_gram347_run8 : Option (Grid 11) := box36653_9_gram347_run8Rows.map Grid.ofRows
private theorem box36653_9_gram347_run8_eq : (box36653_9_gram347_run0.bind (run row36653Orientation.signs 8 0x326132414321438032406120421042866184)) = box36653_9_gram347_run8 := by decide +kernel

private def box36653_9_gram347_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram347_run8.bind (run row36653Orientation.signs 1 0x3261))).map Grid.toRows)
private def box36653_9_gram347_run16 : Option (Grid 11) := box36653_9_gram347_run16Rows.map Grid.ofRows
private theorem box36653_9_gram347_run16_eq : (box36653_9_gram347_run8.bind (run row36653Orientation.signs 1 0x3261)) = box36653_9_gram347_run16 := by decide +kernel

private theorem box36653_9_gram347_run : box36653_9_gram346_left.bind (run row36653Orientation.signs 17 0x32613241432143803240612042104286618464536043658240515480538082502150) = box36653_9_gram347_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x32613241432143803240612042104286618464536043658240515480538082502150 box36653_9_gram347_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x326132414321438032406120421042866184 box36653_9_gram347_run8_eq (box36653_9_gram347_run16_eq))

def box36653_9_gram347 : Tree 11 := .close 17 0x32613241432143803240612042104286618464536043658240515480538082502150
private theorem box36653_9_gram347_checked : box36653_9_gram347.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram346_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram347_run (by decide +kernel)

private def box36653_9_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram346_right.bind (run row36653Orientation.signs 8 0x32414321438032403120428664538253326140515420612053104210428661846453658253803180825081502150))).map Grid.toRows)
private def box36653_9_gram348_run0 : Option (Grid 11) := box36653_9_gram348_run0Rows.map Grid.ofRows
private theorem box36653_9_gram348_run0_eq : (box36653_9_gram346_right.bind (run row36653Orientation.signs 8 0x32414321438032403120428664538253326140515420612053104210428661846453658253803180825081502150)) = box36653_9_gram348_run0 := by decide +kernel

private def box36653_9_gram348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram348_run0.bind (run row36653Orientation.signs 8 0x324143214380324031204286645382533261405154206120531042104286))).map Grid.toRows)
private def box36653_9_gram348_run8 : Option (Grid 11) := box36653_9_gram348_run8Rows.map Grid.ofRows
private theorem box36653_9_gram348_run8_eq : (box36653_9_gram348_run0.bind (run row36653Orientation.signs 8 0x324143214380324031204286645382533261405154206120531042104286)) = box36653_9_gram348_run8 := by decide +kernel

private def box36653_9_gram348_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram348_run8.bind (run row36653Orientation.signs 7 0x3241432143803240312042866453))).map Grid.toRows)
private def box36653_9_gram348_run16 : Option (Grid 11) := box36653_9_gram348_run16Rows.map Grid.ofRows
private theorem box36653_9_gram348_run16_eq : (box36653_9_gram348_run8.bind (run row36653Orientation.signs 7 0x3241432143803240312042866453)) = box36653_9_gram348_run16 := by decide +kernel

private theorem box36653_9_gram348_run : box36653_9_gram346_right.bind (run row36653Orientation.signs 23 0x32414321438032403120428664538253326140515420612053104210428661846453658253803180825081502150) = box36653_9_gram348_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x32414321438032403120428664538253326140515420612053104210428661846453658253803180825081502150 box36653_9_gram348_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x324143214380324031204286645382533261405154206120531042104286 box36653_9_gram348_run8_eq (box36653_9_gram348_run16_eq))

def box36653_9_gram348 : Tree 11 := .close 23 0x32414321438032403120428664538253326140515420612053104210428661846453658253803180825081502150
private theorem box36653_9_gram348_checked : box36653_9_gram348.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram346_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram348_run (by decide +kernel)

def box36653_9_gram346 : Tree 11 := .split 0 0x0 0 5 (185942216481569) box36653_9_gram347 box36653_9_gram348
private theorem box36653_9_gram346_checked : box36653_9_gram346.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram345_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram346_run box36653_9_gram346_left_eq box36653_9_gram346_right_eq box36653_9_gram347_checked box36653_9_gram348_checked

private def box36653_9_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram345_right.bind (run row36653Orientation.signs 8 0x21a4a184816421545463426365326432613243214380324061204210428682a54385a285645360436582405154805380318082508150))).map Grid.toRows)
private def box36653_9_gram349_run0 : Option (Grid 11) := box36653_9_gram349_run0Rows.map Grid.ofRows
private theorem box36653_9_gram349_run0_eq : (box36653_9_gram345_right.bind (run row36653Orientation.signs 8 0x21a4a184816421545463426365326432613243214380324061204210428682a54385a285645360436582405154805380318082508150)) = box36653_9_gram349_run0 := by decide +kernel

private def box36653_9_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram349_run0.bind (run row36653Orientation.signs 8 0x21a4a184816421545463426365326432613243214380324061204210428682a54385a2856453))).map Grid.toRows)
private def box36653_9_gram349_run8 : Option (Grid 11) := box36653_9_gram349_run8Rows.map Grid.ofRows
private theorem box36653_9_gram349_run8_eq : (box36653_9_gram349_run0.bind (run row36653Orientation.signs 8 0x21a4a184816421545463426365326432613243214380324061204210428682a54385a2856453)) = box36653_9_gram349_run8 := by decide +kernel

private def box36653_9_gram349_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram349_run8.bind (run row36653Orientation.signs 8 0x21a4a184816421545463426365326432613243214380))).map Grid.toRows)
private def box36653_9_gram349_run16 : Option (Grid 11) := box36653_9_gram349_run16Rows.map Grid.ofRows
private theorem box36653_9_gram349_run16_eq : (box36653_9_gram349_run8.bind (run row36653Orientation.signs 8 0x21a4a184816421545463426365326432613243214380)) = box36653_9_gram349_run16 := by decide +kernel

private def box36653_9_gram349_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram349_run16.bind (run row36653Orientation.signs 3 0x21a4a1848164))).map Grid.toRows)
private def box36653_9_gram349_run24 : Option (Grid 11) := box36653_9_gram349_run24Rows.map Grid.ofRows
private theorem box36653_9_gram349_run24_eq : (box36653_9_gram349_run16.bind (run row36653Orientation.signs 3 0x21a4a1848164)) = box36653_9_gram349_run24 := by decide +kernel

private theorem box36653_9_gram349_run : box36653_9_gram345_right.bind (run row36653Orientation.signs 27 0x21a4a184816421545463426365326432613243214380324061204210428682a54385a285645360436582405154805380318082508150) = box36653_9_gram349_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x21a4a184816421545463426365326432613243214380324061204210428682a54385a285645360436582405154805380318082508150 box36653_9_gram349_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x21a4a184816421545463426365326432613243214380324061204210428682a54385a2856453 box36653_9_gram349_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x21a4a184816421545463426365326432613243214380 box36653_9_gram349_run16_eq (box36653_9_gram349_run24_eq)))

def box36653_9_gram349 : Tree 11 := .close 27 0x21a4a184816421545463426365326432613243214380324061204210428682a54385a285645360436582405154805380318082508150
private theorem box36653_9_gram349_checked : box36653_9_gram349.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram345_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram349_run (by decide +kernel)

def box36653_9_gram345 : Tree 11 := .split 7 0x4380405154805310405154803180 5 8 (-22478031068009) box36653_9_gram346 box36653_9_gram349
private theorem box36653_9_gram345_checked : box36653_9_gram345.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram343_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram345_run box36653_9_gram345_left_eq box36653_9_gram345_right_eq box36653_9_gram346_checked box36653_9_gram349_checked

def box36653_9_gram343 : Tree 11 := .split 4 0x54a1a18581502150 0 8 (72774703502950) box36653_9_gram344 box36653_9_gram345
private theorem box36653_9_gram343_checked : box36653_9_gram343.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram341_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram343_run box36653_9_gram343_left_eq box36653_9_gram343_right_eq box36653_9_gram344_checked box36653_9_gram345_checked

def box36653_9_gram341 : Tree 11 := .split 0 0x0 0 5 (173368048372834) box36653_9_gram342 box36653_9_gram343
private theorem box36653_9_gram341_checked : box36653_9_gram341.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram335_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram341_run box36653_9_gram341_left_eq box36653_9_gram341_right_eq box36653_9_gram342_checked box36653_9_gram343_checked

def box36653_9_gram335 : Tree 11 := .split 0 0x0 0 8 (47626367285479) box36653_9_gram336 box36653_9_gram341
theorem box36653_9_gram335_checked : box36653_9_gram335.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram281_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram335_run box36653_9_gram335_left_eq box36653_9_gram335_right_eq box36653_9_gram336_checked box36653_9_gram341_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
