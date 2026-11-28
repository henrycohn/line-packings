module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box03.Bounds

/-! # Gram checks for row 26365 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_3_gram50_run : box26365_3_gram0_right.bind (run row26365Orientation.signs 0 0x0) = box26365_3_gram0_right :=
  run_from_zero row26365Orientation.signs 0 box26365_3_gram0_right

private def box26365_3_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram0_right 0 0 2 4 (-110599128996232) false).map Grid.toRows)
private def box26365_3_gram50_left : Option (Grid 12) := box26365_3_gram50_leftRows.map Grid.ofRows
private theorem box26365_3_gram50_left_eq : splitChild? row26365Orientation.signs box26365_3_gram0_right 0 0 2 4 (-110599128996232) false = box26365_3_gram50_left := by decide +kernel

private def box26365_3_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram0_right 0 0 2 4 (-110599128996232) true).map Grid.toRows)
private def box26365_3_gram50_right : Option (Grid 12) := box26365_3_gram50_rightRows.map Grid.ofRows
private theorem box26365_3_gram50_right_eq : splitChild? row26365Orientation.signs box26365_3_gram0_right 0 0 2 4 (-110599128996232) true = box26365_3_gram50_right := by decide +kernel

private def box26365_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram50_left.bind (run row26365Orientation.signs 26 0xa16565a1a261a186a821a16565a1a261a186a821a16565a1a261a186a82192409140a16591329041329490429132423132402140))).map Grid.toRows)
private def box26365_3_gram51_run0 : Option (Grid 12) := box26365_3_gram51_run0Rows.map Grid.ofRows
private theorem box26365_3_gram51_run0_eq : (box26365_3_gram50_left.bind (run row26365Orientation.signs 26 0xa16565a1a261a186a821a16565a1a261a186a821a16565a1a261a186a82192409140a16591329041329490429132423132402140)) = box26365_3_gram51_run0 := by decide +kernel

private theorem box26365_3_gram51_run : box26365_3_gram50_left.bind (run row26365Orientation.signs 26 0xa16565a1a261a186a821a16565a1a261a186a821a16565a1a261a186a82192409140a16591329041329490429132423132402140) = box26365_3_gram51_run0 :=
  box26365_3_gram51_run0_eq

private def box26365_3_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram51_run0 0 0 2 9 (-69107593268656) false).map Grid.toRows)
private def box26365_3_gram51_left : Option (Grid 12) := box26365_3_gram51_leftRows.map Grid.ofRows
private theorem box26365_3_gram51_left_eq : splitChild? row26365Orientation.signs box26365_3_gram51_run0 0 0 2 9 (-69107593268656) false = box26365_3_gram51_left := by decide +kernel

private def box26365_3_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram51_run0 0 0 2 9 (-69107593268656) true).map Grid.toRows)
private def box26365_3_gram51_right : Option (Grid 12) := box26365_3_gram51_rightRows.map Grid.ofRows
private theorem box26365_3_gram51_right_eq : splitChild? row26365Orientation.signs box26365_3_gram51_run0 0 0 2 9 (-69107593268656) true = box26365_3_gram51_right := by decide +kernel

private def box26365_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram51_left.bind (run row26365Orientation.signs 12 0xa186a821a16565a1a251a186a821a2515293609296423290))).map Grid.toRows)
private def box26365_3_gram52_run0 : Option (Grid 12) := box26365_3_gram52_run0Rows.map Grid.ofRows
private theorem box26365_3_gram52_run0_eq : (box26365_3_gram51_left.bind (run row26365Orientation.signs 12 0xa186a821a16565a1a251a186a821a2515293609296423290)) = box26365_3_gram52_run0 := by decide +kernel

private theorem box26365_3_gram52_run : box26365_3_gram51_left.bind (run row26365Orientation.signs 12 0xa186a821a16565a1a251a186a821a2515293609296423290) = box26365_3_gram52_run0 :=
  box26365_3_gram52_run0_eq

private def box26365_3_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram52_run0 0 0 2 4 (-148481922023990) false).map Grid.toRows)
private def box26365_3_gram52_left : Option (Grid 12) := box26365_3_gram52_leftRows.map Grid.ofRows
private theorem box26365_3_gram52_left_eq : splitChild? row26365Orientation.signs box26365_3_gram52_run0 0 0 2 4 (-148481922023990) false = box26365_3_gram52_left := by decide +kernel

private def box26365_3_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram52_run0 0 0 2 4 (-148481922023990) true).map Grid.toRows)
private def box26365_3_gram52_right : Option (Grid 12) := box26365_3_gram52_rightRows.map Grid.ofRows
private theorem box26365_3_gram52_right_eq : splitChild? row26365Orientation.signs box26365_3_gram52_run0 0 0 2 4 (-148481922023990) true = box26365_3_gram52_right := by decide +kernel

private def box26365_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram52_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_3_gram53_run0 : Option (Grid 12) := box26365_3_gram53_run0Rows.map Grid.ofRows
private theorem box26365_3_gram53_run0_eq : (box26365_3_gram52_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_3_gram53_run0 := by decide +kernel

private theorem box26365_3_gram53_run : box26365_3_gram52_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_3_gram53_run0 :=
  box26365_3_gram53_run0_eq

def box26365_3_gram53 : Tree 12 := .close 1 0x4120
private theorem box26365_3_gram53_checked : box26365_3_gram53.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram52_left = true :=
  Tree.checkToFrom_close_eq box26365_3_gram53_run (by decide +kernel)

private def box26365_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram52_right.bind (run row26365Orientation.signs 32 0xa18661a5a195a9628132a251a821652191403210a18691a521a552a3a2935293a953a9628132a251a821a3213210a386a18621a5a165a293529365a1a8213210a386a18621a5a165a2935293a95365a1a8213290a386a18621a5a165a2935293a953907265a1a82132907096a386a18621a5a165a2935293a953907265a1a8213290964063407096a386a18660929072a251a821964063407096a16563942194769260929642904265a1a951a2519640))).map Grid.toRows)
private def box26365_3_gram54_run0 : Option (Grid 12) := box26365_3_gram54_run0Rows.map Grid.ofRows
private theorem box26365_3_gram54_run0_eq : (box26365_3_gram52_right.bind (run row26365Orientation.signs 32 0xa18661a5a195a9628132a251a821652191403210a18691a521a552a3a2935293a953a9628132a251a821a3213210a386a18621a5a165a293529365a1a8213210a386a18621a5a165a2935293a95365a1a8213290a386a18621a5a165a2935293a953907265a1a82132907096a386a18621a5a165a2935293a953907265a1a8213290964063407096a386a18660929072a251a821964063407096a16563942194769260929642904265a1a951a2519640)) = box26365_3_gram54_run0 := by decide +kernel

private def box26365_3_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram54_run0.bind (run row26365Orientation.signs 32 0xa18661a5a195a9628132a251a821652191403210a18691a521a552a3a2935293a953a9628132a251a821a3213210a386a18621a5a165a293529365a1a8213210a386a18621a5a165a2935293a95365a1a8213290a386a18621a5a165a2935293a953907265a1a82132907096a386a186))).map Grid.toRows)
private def box26365_3_gram54_run32 : Option (Grid 12) := box26365_3_gram54_run32Rows.map Grid.ofRows
private theorem box26365_3_gram54_run32_eq : (box26365_3_gram54_run0.bind (run row26365Orientation.signs 32 0xa18661a5a195a9628132a251a821652191403210a18691a521a552a3a2935293a953a9628132a251a821a3213210a386a18621a5a165a293529365a1a8213210a386a18621a5a165a2935293a95365a1a8213290a386a18621a5a165a2935293a953907265a1a82132907096a386a186)) = box26365_3_gram54_run32 := by decide +kernel

private def box26365_3_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram54_run32.bind (run row26365Orientation.signs 24 0xa18661a5a195a9628132a251a821652191403210a18691a521a552a3a2935293a953a9628132a251a821a3213210a386))).map Grid.toRows)
private def box26365_3_gram54_run64 : Option (Grid 12) := box26365_3_gram54_run64Rows.map Grid.ofRows
private theorem box26365_3_gram54_run64_eq : (box26365_3_gram54_run32.bind (run row26365Orientation.signs 24 0xa18661a5a195a9628132a251a821652191403210a18691a521a552a3a2935293a953a9628132a251a821a3213210a386)) = box26365_3_gram54_run64 := by decide +kernel

private theorem box26365_3_gram54_run : box26365_3_gram52_right.bind (run row26365Orientation.signs 88 0xa18661a5a195a9628132a251a821652191403210a18691a521a552a3a2935293a953a9628132a251a821a3213210a386a18621a5a165a293529365a1a8213210a386a18621a5a165a2935293a95365a1a8213290a386a18621a5a165a2935293a953907265a1a82132907096a386a18621a5a165a2935293a953907265a1a8213290964063407096a386a18660929072a251a821964063407096a16563942194769260929642904265a1a951a2519640) = box26365_3_gram54_run64 :=
  run_from_eq row26365Orientation.signs 32 56 0xa18661a5a195a9628132a251a821652191403210a18691a521a552a3a2935293a953a9628132a251a821a3213210a386a18621a5a165a293529365a1a8213210a386a18621a5a165a2935293a95365a1a8213290a386a18621a5a165a2935293a953907265a1a82132907096a386a18621a5a165a2935293a953907265a1a8213290964063407096a386a18660929072a251a821964063407096a16563942194769260929642904265a1a951a2519640 box26365_3_gram54_run0_eq (run_from_eq row26365Orientation.signs 32 24 0xa18661a5a195a9628132a251a821652191403210a18691a521a552a3a2935293a953a9628132a251a821a3213210a386a18621a5a165a293529365a1a8213210a386a18621a5a165a2935293a95365a1a8213290a386a18621a5a165a2935293a953907265a1a82132907096a386a186 box26365_3_gram54_run32_eq (box26365_3_gram54_run64_eq))

def box26365_3_gram54 : Tree 12 := .close 88 0xa18661a5a195a9628132a251a821652191403210a18691a521a552a3a2935293a953a9628132a251a821a3213210a386a18621a5a165a293529365a1a8213210a386a18621a5a165a2935293a95365a1a8213290a386a18621a5a165a2935293a953907265a1a82132907096a386a18621a5a165a2935293a953907265a1a8213290964063407096a386a18660929072a251a821964063407096a16563942194769260929642904265a1a951a2519640
private theorem box26365_3_gram54_checked : box26365_3_gram54.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram52_right = true :=
  Tree.checkToFrom_close_eq box26365_3_gram54_run (by decide +kernel)

def box26365_3_gram52 : Tree 12 := .split 12 0xa186a821a16565a1a251a186a821a2515293609296423290 2 4 (-148481922023990) box26365_3_gram53 box26365_3_gram54
private theorem box26365_3_gram52_checked : box26365_3_gram52.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram51_left = true :=
  Tree.checkToFrom_split_eq box26365_3_gram52_run box26365_3_gram52_left_eq box26365_3_gram52_right_eq box26365_3_gram53_checked box26365_3_gram54_checked

private def box26365_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram51_right.bind (run row26365Orientation.signs 32 0xa53252a1a261a2513210a386a18661a521a5a1656593a29352939342813265a1a9514290329096409340634091406140a386a1866392609296429042a82142903290))).map Grid.toRows)
private def box26365_3_gram55_run0 : Option (Grid 12) := box26365_3_gram55_run0Rows.map Grid.ofRows
private theorem box26365_3_gram55_run0_eq : (box26365_3_gram51_right.bind (run row26365Orientation.signs 32 0xa53252a1a261a2513210a386a18661a521a5a1656593a29352939342813265a1a9514290329096409340634091406140a386a1866392609296429042a82142903290)) = box26365_3_gram55_run0 := by decide +kernel

private def box26365_3_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram55_run0.bind (run row26365Orientation.signs 1 0xa532))).map Grid.toRows)
private def box26365_3_gram55_run32 : Option (Grid 12) := box26365_3_gram55_run32Rows.map Grid.ofRows
private theorem box26365_3_gram55_run32_eq : (box26365_3_gram55_run0.bind (run row26365Orientation.signs 1 0xa532)) = box26365_3_gram55_run32 := by decide +kernel

private theorem box26365_3_gram55_run : box26365_3_gram51_right.bind (run row26365Orientation.signs 33 0xa53252a1a261a2513210a386a18661a521a5a1656593a29352939342813265a1a9514290329096409340634091406140a386a1866392609296429042a82142903290) = box26365_3_gram55_run32 :=
  run_from_eq row26365Orientation.signs 32 1 0xa53252a1a261a2513210a386a18661a521a5a1656593a29352939342813265a1a9514290329096409340634091406140a386a1866392609296429042a82142903290 box26365_3_gram55_run0_eq (box26365_3_gram55_run32_eq)

def box26365_3_gram55 : Tree 12 := .close 33 0xa53252a1a261a2513210a386a18661a521a5a1656593a29352939342813265a1a9514290329096409340634091406140a386a1866392609296429042a82142903290
private theorem box26365_3_gram55_checked : box26365_3_gram55.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram51_right = true :=
  Tree.checkToFrom_close_eq box26365_3_gram55_run (by decide +kernel)

def box26365_3_gram51 : Tree 12 := .split 26 0xa16565a1a261a186a821a16565a1a261a186a821a16565a1a261a186a82192409140a16591329041329490429132423132402140 2 9 (-69107593268656) box26365_3_gram52 box26365_3_gram55
private theorem box26365_3_gram51_checked : box26365_3_gram51.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram50_left = true :=
  Tree.checkToFrom_split_eq box26365_3_gram51_run box26365_3_gram51_left_eq box26365_3_gram51_right_eq box26365_3_gram52_checked box26365_3_gram55_checked

private def box26365_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram50_right.bind (run row26365Orientation.signs 3 0xa1653280a264))).map Grid.toRows)
private def box26365_3_gram56_run0 : Option (Grid 12) := box26365_3_gram56_run0Rows.map Grid.ofRows
private theorem box26365_3_gram56_run0_eq : (box26365_3_gram50_right.bind (run row26365Orientation.signs 3 0xa1653280a264)) = box26365_3_gram56_run0 := by decide +kernel

private theorem box26365_3_gram56_run : box26365_3_gram50_right.bind (run row26365Orientation.signs 3 0xa1653280a264) = box26365_3_gram56_run0 :=
  box26365_3_gram56_run0_eq

private def box26365_3_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram56_run0 0 0 2 9 (-63937605559043) false).map Grid.toRows)
private def box26365_3_gram56_left : Option (Grid 12) := box26365_3_gram56_leftRows.map Grid.ofRows
private theorem box26365_3_gram56_left_eq : splitChild? row26365Orientation.signs box26365_3_gram56_run0 0 0 2 9 (-63937605559043) false = box26365_3_gram56_left := by decide +kernel

private def box26365_3_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram56_run0 0 0 2 9 (-63937605559043) true).map Grid.toRows)
private def box26365_3_gram56_right : Option (Grid 12) := box26365_3_gram56_rightRows.map Grid.ofRows
private theorem box26365_3_gram56_right_eq : splitChild? row26365Orientation.signs box26365_3_gram56_run0 0 0 2 9 (-63937605559043) true = box26365_3_gram56_right := by decide +kernel

private theorem box26365_3_gram57_run : box26365_3_gram56_left.bind (run row26365Orientation.signs 0 0x0) = box26365_3_gram56_left :=
  run_from_zero row26365Orientation.signs 0 box26365_3_gram56_left

private def box26365_3_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram56_left 0 0 2 4 (-66044824685999) false).map Grid.toRows)
private def box26365_3_gram57_left : Option (Grid 12) := box26365_3_gram57_leftRows.map Grid.ofRows
private theorem box26365_3_gram57_left_eq : splitChild? row26365Orientation.signs box26365_3_gram56_left 0 0 2 4 (-66044824685999) false = box26365_3_gram57_left := by decide +kernel

private def box26365_3_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram56_left 0 0 2 4 (-66044824685999) true).map Grid.toRows)
private def box26365_3_gram57_right : Option (Grid 12) := box26365_3_gram57_rightRows.map Grid.ofRows
private theorem box26365_3_gram57_right_eq : splitChild? row26365Orientation.signs box26365_3_gram56_left 0 0 2 4 (-66044824685999) true = box26365_3_gram57_right := by decide +kernel

private def box26365_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram57_left.bind (run row26365Orientation.signs 6 0x216096406092846296429042))).map Grid.toRows)
private def box26365_3_gram58_run0 : Option (Grid 12) := box26365_3_gram58_run0Rows.map Grid.ofRows
private theorem box26365_3_gram58_run0_eq : (box26365_3_gram57_left.bind (run row26365Orientation.signs 6 0x216096406092846296429042)) = box26365_3_gram58_run0 := by decide +kernel

private theorem box26365_3_gram58_run : box26365_3_gram57_left.bind (run row26365Orientation.signs 6 0x216096406092846296429042) = box26365_3_gram58_run0 :=
  box26365_3_gram58_run0_eq

private def box26365_3_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram58_run0 0 0 2 9 (-87492275760244) false).map Grid.toRows)
private def box26365_3_gram58_left : Option (Grid 12) := box26365_3_gram58_leftRows.map Grid.ofRows
private theorem box26365_3_gram58_left_eq : splitChild? row26365Orientation.signs box26365_3_gram58_run0 0 0 2 9 (-87492275760244) false = box26365_3_gram58_left := by decide +kernel

private def box26365_3_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram58_run0 0 0 2 9 (-87492275760244) true).map Grid.toRows)
private def box26365_3_gram58_right : Option (Grid 12) := box26365_3_gram58_rightRows.map Grid.ofRows
private theorem box26365_3_gram58_right_eq : splitChild? row26365Orientation.signs box26365_3_gram58_run0 0 0 2 9 (-87492275760244) true = box26365_3_gram58_right := by decide +kernel

private def box26365_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram58_left.bind (run row26365Orientation.signs 12 0x907290424290924070929072706476927492609296429042))).map Grid.toRows)
private def box26365_3_gram59_run0 : Option (Grid 12) := box26365_3_gram59_run0Rows.map Grid.ofRows
private theorem box26365_3_gram59_run0_eq : (box26365_3_gram58_left.bind (run row26365Orientation.signs 12 0x907290424290924070929072706476927492609296429042)) = box26365_3_gram59_run0 := by decide +kernel

private theorem box26365_3_gram59_run : box26365_3_gram58_left.bind (run row26365Orientation.signs 12 0x907290424290924070929072706476927492609296429042) = box26365_3_gram59_run0 :=
  box26365_3_gram59_run0_eq

def box26365_3_gram59 : Tree 12 := .close 12 0x907290424290924070929072706476927492609296429042
private theorem box26365_3_gram59_checked : box26365_3_gram59.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram58_left = true :=
  Tree.checkToFrom_close_eq box26365_3_gram59_run (by decide +kernel)

private def box26365_3_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram58_right.bind (run row26365Orientation.signs 29 0xa962a951a25196409140214091302130a18652938143214360929072a84284329640324061403210709621947692609290629642904291323290))).map Grid.toRows)
private def box26365_3_gram60_run0 : Option (Grid 12) := box26365_3_gram60_run0Rows.map Grid.ofRows
private theorem box26365_3_gram60_run0_eq : (box26365_3_gram58_right.bind (run row26365Orientation.signs 29 0xa962a951a25196409140214091302130a18652938143214360929072a84284329640324061403210709621947692609290629642904291323290)) = box26365_3_gram60_run0 := by decide +kernel

private theorem box26365_3_gram60_run : box26365_3_gram58_right.bind (run row26365Orientation.signs 29 0xa962a951a25196409140214091302130a18652938143214360929072a84284329640324061403210709621947692609290629642904291323290) = box26365_3_gram60_run0 :=
  box26365_3_gram60_run0_eq

def box26365_3_gram60 : Tree 12 := .close 29 0xa962a951a25196409140214091302130a18652938143214360929072a84284329640324061403210709621947692609290629642904291323290
private theorem box26365_3_gram60_checked : box26365_3_gram60.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram58_right = true :=
  Tree.checkToFrom_close_eq box26365_3_gram60_run (by decide +kernel)

def box26365_3_gram58 : Tree 12 := .split 6 0x216096406092846296429042 2 9 (-87492275760244) box26365_3_gram59 box26365_3_gram60
private theorem box26365_3_gram58_checked : box26365_3_gram58.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram57_left = true :=
  Tree.checkToFrom_split_eq box26365_3_gram58_run box26365_3_gram58_left_eq box26365_3_gram58_right_eq box26365_3_gram59_checked box26365_3_gram60_checked

private def box26365_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram57_right.bind (run row26365Orientation.signs 5 0x84308420804384628042))).map Grid.toRows)
private def box26365_3_gram61_run0 : Option (Grid 12) := box26365_3_gram61_run0Rows.map Grid.ofRows
private theorem box26365_3_gram61_run0_eq : (box26365_3_gram57_right.bind (run row26365Orientation.signs 5 0x84308420804384628042)) = box26365_3_gram61_run0 := by decide +kernel

private theorem box26365_3_gram61_run : box26365_3_gram57_right.bind (run row26365Orientation.signs 5 0x84308420804384628042) = box26365_3_gram61_run0 :=
  box26365_3_gram61_run0_eq

def box26365_3_gram61 : Tree 12 := .close 5 0x84308420804384628042
private theorem box26365_3_gram61_checked : box26365_3_gram61.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram57_right = true :=
  Tree.checkToFrom_close_eq box26365_3_gram61_run (by decide +kernel)

def box26365_3_gram57 : Tree 12 := .split 0 0x0 2 4 (-66044824685999) box26365_3_gram58 box26365_3_gram61
private theorem box26365_3_gram57_checked : box26365_3_gram57.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram56_left = true :=
  Tree.checkToFrom_split_eq box26365_3_gram57_run box26365_3_gram57_left_eq box26365_3_gram57_right_eq box26365_3_gram58_checked box26365_3_gram61_checked

private def box26365_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram56_right.bind (run row26365Orientation.signs 25 0x312021a55293a25132402140213042103210a18621945293a842843291324231324021302194849398329132329098729062))).map Grid.toRows)
private def box26365_3_gram62_run0 : Option (Grid 12) := box26365_3_gram62_run0Rows.map Grid.ofRows
private theorem box26365_3_gram62_run0_eq : (box26365_3_gram56_right.bind (run row26365Orientation.signs 25 0x312021a55293a25132402140213042103210a18621945293a842843291324231324021302194849398329132329098729062)) = box26365_3_gram62_run0 := by decide +kernel

private theorem box26365_3_gram62_run : box26365_3_gram56_right.bind (run row26365Orientation.signs 25 0x312021a55293a25132402140213042103210a18621945293a842843291324231324021302194849398329132329098729062) = box26365_3_gram62_run0 :=
  box26365_3_gram62_run0_eq

def box26365_3_gram62 : Tree 12 := .close 25 0x312021a55293a25132402140213042103210a18621945293a842843291324231324021302194849398329132329098729062
private theorem box26365_3_gram62_checked : box26365_3_gram62.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram56_right = true :=
  Tree.checkToFrom_close_eq box26365_3_gram62_run (by decide +kernel)

def box26365_3_gram56 : Tree 12 := .split 3 0xa1653280a264 2 9 (-63937605559043) box26365_3_gram57 box26365_3_gram62
private theorem box26365_3_gram56_checked : box26365_3_gram56.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram50_right = true :=
  Tree.checkToFrom_split_eq box26365_3_gram56_run box26365_3_gram56_left_eq box26365_3_gram56_right_eq box26365_3_gram57_checked box26365_3_gram62_checked

def box26365_3_gram50 : Tree 12 := .split 0 0x0 2 4 (-110599128996232) box26365_3_gram51 box26365_3_gram56
theorem box26365_3_gram50_checked : box26365_3_gram50.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box26365_3_gram50_run box26365_3_gram50_left_eq box26365_3_gram50_right_eq box26365_3_gram51_checked box26365_3_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
