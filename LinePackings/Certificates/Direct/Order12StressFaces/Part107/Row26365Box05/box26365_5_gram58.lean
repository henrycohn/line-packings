module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box05.Bounds

/-! # Gram checks for row 26365 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_5_gram58_run : box26365_5_gram0_right.bind (run row26365Orientation.signs 0 0x0) = box26365_5_gram0_right :=
  run_from_zero row26365Orientation.signs 0 box26365_5_gram0_right

private def box26365_5_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram0_right 0 0 2 4 (-109941822894591) false).map Grid.toRows)
private def box26365_5_gram58_left : Option (Grid 12) := box26365_5_gram58_leftRows.map Grid.ofRows
private theorem box26365_5_gram58_left_eq : splitChild? row26365Orientation.signs box26365_5_gram0_right 0 0 2 4 (-109941822894591) false = box26365_5_gram58_left := by decide +kernel

private def box26365_5_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram0_right 0 0 2 4 (-109941822894591) true).map Grid.toRows)
private def box26365_5_gram58_right : Option (Grid 12) := box26365_5_gram58_rightRows.map Grid.ofRows
private theorem box26365_5_gram58_right_eq : splitChild? row26365Orientation.signs box26365_5_gram0_right 0 0 2 4 (-109941822894591) true = box26365_5_gram58_right := by decide +kernel

private def box26365_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram58_left.bind (run row26365Orientation.signs 16 0xa186a821a16565a1a261a186a8219240a165a261904190429132423132402140))).map Grid.toRows)
private def box26365_5_gram59_run0 : Option (Grid 12) := box26365_5_gram59_run0Rows.map Grid.ofRows
private theorem box26365_5_gram59_run0_eq : (box26365_5_gram58_left.bind (run row26365Orientation.signs 16 0xa186a821a16565a1a261a186a8219240a165a261904190429132423132402140)) = box26365_5_gram59_run0 := by decide +kernel

private theorem box26365_5_gram59_run : box26365_5_gram58_left.bind (run row26365Orientation.signs 16 0xa186a821a16565a1a261a186a8219240a165a261904190429132423132402140) = box26365_5_gram59_run0 :=
  box26365_5_gram59_run0_eq

private def box26365_5_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram59_run0 0 0 2 9 (-70928180513544) false).map Grid.toRows)
private def box26365_5_gram59_left : Option (Grid 12) := box26365_5_gram59_leftRows.map Grid.ofRows
private theorem box26365_5_gram59_left_eq : splitChild? row26365Orientation.signs box26365_5_gram59_run0 0 0 2 9 (-70928180513544) false = box26365_5_gram59_left := by decide +kernel

private def box26365_5_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram59_run0 0 0 2 9 (-70928180513544) true).map Grid.toRows)
private def box26365_5_gram59_right : Option (Grid 12) := box26365_5_gram59_rightRows.map Grid.ofRows
private theorem box26365_5_gram59_right_eq : splitChild? row26365Orientation.signs box26365_5_gram59_run0 0 0 2 9 (-70928180513544) true = box26365_5_gram59_right := by decide +kernel

private def box26365_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram59_left.bind (run row26365Orientation.signs 8 0xa2519640a16552936092964265a13290))).map Grid.toRows)
private def box26365_5_gram60_run0 : Option (Grid 12) := box26365_5_gram60_run0Rows.map Grid.ofRows
private theorem box26365_5_gram60_run0_eq : (box26365_5_gram59_left.bind (run row26365Orientation.signs 8 0xa2519640a16552936092964265a13290)) = box26365_5_gram60_run0 := by decide +kernel

private theorem box26365_5_gram60_run : box26365_5_gram59_left.bind (run row26365Orientation.signs 8 0xa2519640a16552936092964265a13290) = box26365_5_gram60_run0 :=
  box26365_5_gram60_run0_eq

private def box26365_5_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram60_run0 0 0 2 4 (-146416071061255) false).map Grid.toRows)
private def box26365_5_gram60_left : Option (Grid 12) := box26365_5_gram60_leftRows.map Grid.ofRows
private theorem box26365_5_gram60_left_eq : splitChild? row26365Orientation.signs box26365_5_gram60_run0 0 0 2 4 (-146416071061255) false = box26365_5_gram60_left := by decide +kernel

private def box26365_5_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram60_run0 0 0 2 4 (-146416071061255) true).map Grid.toRows)
private def box26365_5_gram60_right : Option (Grid 12) := box26365_5_gram60_rightRows.map Grid.ofRows
private theorem box26365_5_gram60_right_eq : splitChild? row26365Orientation.signs box26365_5_gram60_run0 0 0 2 4 (-146416071061255) true = box26365_5_gram60_right := by decide +kernel

private def box26365_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram60_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_5_gram61_run0 : Option (Grid 12) := box26365_5_gram61_run0Rows.map Grid.ofRows
private theorem box26365_5_gram61_run0_eq : (box26365_5_gram60_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_5_gram61_run0 := by decide +kernel

private theorem box26365_5_gram61_run : box26365_5_gram60_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_5_gram61_run0 :=
  box26365_5_gram61_run0_eq

def box26365_5_gram61 : Tree 12 := .close 1 0x4120
private theorem box26365_5_gram61_checked : box26365_5_gram61.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram60_left = true :=
  Tree.checkToFrom_close_eq box26365_5_gram61_run (by decide +kernel)

private def box26365_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram60_right.bind (run row26365Orientation.signs 32 0xa186a165a25365a1a821a386a186a16565a1a821a165a25365a1a386a186a16565a1a821a165a25365a1a386a1865293a8213290a165907265a163407096a186a251a821a186a165a2935293a9536092907265a1a821329096407096a386a186a1656092907265a1a951a251a8219640634091407096a186a16563942194769260929642904265a1a821))).map Grid.toRows)
private def box26365_5_gram62_run0 : Option (Grid 12) := box26365_5_gram62_run0Rows.map Grid.ofRows
private theorem box26365_5_gram62_run0_eq : (box26365_5_gram60_right.bind (run row26365Orientation.signs 32 0xa186a165a25365a1a821a386a186a16565a1a821a165a25365a1a386a186a16565a1a821a165a25365a1a386a1865293a8213290a165907265a163407096a186a251a821a186a165a2935293a9536092907265a1a821329096407096a386a186a1656092907265a1a951a251a8219640634091407096a186a16563942194769260929642904265a1a821)) = box26365_5_gram62_run0 := by decide +kernel

private def box26365_5_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram62_run0.bind (run row26365Orientation.signs 32 0xa186a165a25365a1a821a386a186a16565a1a821a165a25365a1a386a186a16565a1a821a165a25365a1a386a1865293a8213290a165907265a163407096a186a251a821a186a165a293))).map Grid.toRows)
private def box26365_5_gram62_run32 : Option (Grid 12) := box26365_5_gram62_run32Rows.map Grid.ofRows
private theorem box26365_5_gram62_run32_eq : (box26365_5_gram62_run0.bind (run row26365Orientation.signs 32 0xa186a165a25365a1a821a386a186a16565a1a821a165a25365a1a386a186a16565a1a821a165a25365a1a386a1865293a8213290a165907265a163407096a186a251a821a186a165a293)) = box26365_5_gram62_run32 := by decide +kernel

private def box26365_5_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram62_run32.bind (run row26365Orientation.signs 5 0xa186a165a25365a1a821))).map Grid.toRows)
private def box26365_5_gram62_run64 : Option (Grid 12) := box26365_5_gram62_run64Rows.map Grid.ofRows
private theorem box26365_5_gram62_run64_eq : (box26365_5_gram62_run32.bind (run row26365Orientation.signs 5 0xa186a165a25365a1a821)) = box26365_5_gram62_run64 := by decide +kernel

private theorem box26365_5_gram62_run : box26365_5_gram60_right.bind (run row26365Orientation.signs 69 0xa186a165a25365a1a821a386a186a16565a1a821a165a25365a1a386a186a16565a1a821a165a25365a1a386a1865293a8213290a165907265a163407096a186a251a821a186a165a2935293a9536092907265a1a821329096407096a386a186a1656092907265a1a951a251a8219640634091407096a186a16563942194769260929642904265a1a821) = box26365_5_gram62_run64 :=
  run_from_eq row26365Orientation.signs 32 37 0xa186a165a25365a1a821a386a186a16565a1a821a165a25365a1a386a186a16565a1a821a165a25365a1a386a1865293a8213290a165907265a163407096a186a251a821a186a165a2935293a9536092907265a1a821329096407096a386a186a1656092907265a1a951a251a8219640634091407096a186a16563942194769260929642904265a1a821 box26365_5_gram62_run0_eq (run_from_eq row26365Orientation.signs 32 5 0xa186a165a25365a1a821a386a186a16565a1a821a165a25365a1a386a186a16565a1a821a165a25365a1a386a1865293a8213290a165907265a163407096a186a251a821a186a165a293 box26365_5_gram62_run32_eq (box26365_5_gram62_run64_eq))

private def box26365_5_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram62_run64 0 0 2 9 (-91711103461221) false).map Grid.toRows)
private def box26365_5_gram62_left : Option (Grid 12) := box26365_5_gram62_leftRows.map Grid.ofRows
private theorem box26365_5_gram62_left_eq : splitChild? row26365Orientation.signs box26365_5_gram62_run64 0 0 2 9 (-91711103461221) false = box26365_5_gram62_left := by decide +kernel

private def box26365_5_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram62_run64 0 0 2 9 (-91711103461221) true).map Grid.toRows)
private def box26365_5_gram62_right : Option (Grid 12) := box26365_5_gram62_rightRows.map Grid.ofRows
private theorem box26365_5_gram62_right_eq : splitChild? row26365Orientation.signs box26365_5_gram62_run64 0 0 2 9 (-91711103461221) true = box26365_5_gram62_right := by decide +kernel

private def box26365_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram62_left.bind (run row26365Orientation.signs 22 0xa186a195a96296a1a261a951a251a821914091a5a19552939072a962a2513290914070965293769290729642))).map Grid.toRows)
private def box26365_5_gram63_run0 : Option (Grid 12) := box26365_5_gram63_run0Rows.map Grid.ofRows
private theorem box26365_5_gram63_run0_eq : (box26365_5_gram62_left.bind (run row26365Orientation.signs 22 0xa186a195a96296a1a261a951a251a821914091a5a19552939072a962a2513290914070965293769290729642)) = box26365_5_gram63_run0 := by decide +kernel

private theorem box26365_5_gram63_run : box26365_5_gram62_left.bind (run row26365Orientation.signs 22 0xa186a195a96296a1a261a951a251a821914091a5a19552939072a962a2513290914070965293769290729642) = box26365_5_gram63_run0 :=
  box26365_5_gram63_run0_eq

def box26365_5_gram63 : Tree 12 := .close 22 0xa186a195a96296a1a261a951a251a821914091a5a19552939072a962a2513290914070965293769290729642
private theorem box26365_5_gram63_checked : box26365_5_gram63.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram62_left = true :=
  Tree.checkToFrom_close_eq box26365_5_gram63_run (by decide +kernel)

private def box26365_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram62_right.bind (run row26365Orientation.signs 23 0x10a3a093a392a192a092a261a061a9519341904191406140a386a18691a5a1956092a962964290429132a8213290))).map Grid.toRows)
private def box26365_5_gram64_run0 : Option (Grid 12) := box26365_5_gram64_run0Rows.map Grid.ofRows
private theorem box26365_5_gram64_run0_eq : (box26365_5_gram62_right.bind (run row26365Orientation.signs 23 0x10a3a093a392a192a092a261a061a9519341904191406140a386a18691a5a1956092a962964290429132a8213290)) = box26365_5_gram64_run0 := by decide +kernel

private theorem box26365_5_gram64_run : box26365_5_gram62_right.bind (run row26365Orientation.signs 23 0x10a3a093a392a192a092a261a061a9519341904191406140a386a18691a5a1956092a962964290429132a8213290) = box26365_5_gram64_run0 :=
  box26365_5_gram64_run0_eq

def box26365_5_gram64 : Tree 12 := .close 23 0x10a3a093a392a192a092a261a061a9519341904191406140a386a18691a5a1956092a962964290429132a8213290
private theorem box26365_5_gram64_checked : box26365_5_gram64.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram62_right = true :=
  Tree.checkToFrom_close_eq box26365_5_gram64_run (by decide +kernel)

def box26365_5_gram62 : Tree 12 := .split 69 0xa186a165a25365a1a821a386a186a16565a1a821a165a25365a1a386a186a16565a1a821a165a25365a1a386a1865293a8213290a165907265a163407096a186a251a821a186a165a2935293a9536092907265a1a821329096407096a386a186a1656092907265a1a951a251a8219640634091407096a186a16563942194769260929642904265a1a821 2 9 (-91711103461221) box26365_5_gram63 box26365_5_gram64
private theorem box26365_5_gram62_checked : box26365_5_gram62.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram60_right = true :=
  Tree.checkToFrom_split_eq box26365_5_gram62_run box26365_5_gram62_left_eq box26365_5_gram62_right_eq box26365_5_gram63_checked box26365_5_gram64_checked

def box26365_5_gram60 : Tree 12 := .split 8 0xa2519640a16552936092964265a13290 2 4 (-146416071061255) box26365_5_gram61 box26365_5_gram62
private theorem box26365_5_gram60_checked : box26365_5_gram60.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram59_left = true :=
  Tree.checkToFrom_split_eq box26365_5_gram60_run box26365_5_gram60_left_eq box26365_5_gram60_right_eq box26365_5_gram61_checked box26365_5_gram62_checked

private def box26365_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram59_right.bind (run row26365Orientation.signs 32 0xa195a194a953a392a962a362a951a2513290964063409140a386a18621a5a165659352936092934290428132a821429032909640934063406140a165639260929642904265a1a26142903290))).map Grid.toRows)
private def box26365_5_gram65_run0 : Option (Grid 12) := box26365_5_gram65_run0Rows.map Grid.ofRows
private theorem box26365_5_gram65_run0_eq : (box26365_5_gram59_right.bind (run row26365Orientation.signs 32 0xa195a194a953a392a962a362a951a2513290964063409140a386a18621a5a165659352936092934290428132a821429032909640934063406140a165639260929642904265a1a26142903290)) = box26365_5_gram65_run0 := by decide +kernel

private def box26365_5_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram65_run0.bind (run row26365Orientation.signs 6 0xa195a194a953a392a962a362))).map Grid.toRows)
private def box26365_5_gram65_run32 : Option (Grid 12) := box26365_5_gram65_run32Rows.map Grid.ofRows
private theorem box26365_5_gram65_run32_eq : (box26365_5_gram65_run0.bind (run row26365Orientation.signs 6 0xa195a194a953a392a962a362)) = box26365_5_gram65_run32 := by decide +kernel

private theorem box26365_5_gram65_run : box26365_5_gram59_right.bind (run row26365Orientation.signs 38 0xa195a194a953a392a962a362a951a2513290964063409140a386a18621a5a165659352936092934290428132a821429032909640934063406140a165639260929642904265a1a26142903290) = box26365_5_gram65_run32 :=
  run_from_eq row26365Orientation.signs 32 6 0xa195a194a953a392a962a362a951a2513290964063409140a386a18621a5a165659352936092934290428132a821429032909640934063406140a165639260929642904265a1a26142903290 box26365_5_gram65_run0_eq (box26365_5_gram65_run32_eq)

def box26365_5_gram65 : Tree 12 := .close 38 0xa195a194a953a392a962a362a951a2513290964063409140a386a18621a5a165659352936092934290428132a821429032909640934063406140a165639260929642904265a1a26142903290
private theorem box26365_5_gram65_checked : box26365_5_gram65.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram59_right = true :=
  Tree.checkToFrom_close_eq box26365_5_gram65_run (by decide +kernel)

def box26365_5_gram59 : Tree 12 := .split 16 0xa186a821a16565a1a261a186a8219240a165a261904190429132423132402140 2 9 (-70928180513544) box26365_5_gram60 box26365_5_gram65
private theorem box26365_5_gram59_checked : box26365_5_gram59.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram58_left = true :=
  Tree.checkToFrom_split_eq box26365_5_gram59_run box26365_5_gram59_left_eq box26365_5_gram59_right_eq box26365_5_gram60_checked box26365_5_gram65_checked

private def box26365_5_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram58_right.bind (run row26365Orientation.signs 1 0x3280))).map Grid.toRows)
private def box26365_5_gram66_run0 : Option (Grid 12) := box26365_5_gram66_run0Rows.map Grid.ofRows
private theorem box26365_5_gram66_run0_eq : (box26365_5_gram58_right.bind (run row26365Orientation.signs 1 0x3280)) = box26365_5_gram66_run0 := by decide +kernel

private theorem box26365_5_gram66_run : box26365_5_gram58_right.bind (run row26365Orientation.signs 1 0x3280) = box26365_5_gram66_run0 :=
  box26365_5_gram66_run0_eq

private def box26365_5_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram66_run0 0 0 2 9 (-65738790323292) false).map Grid.toRows)
private def box26365_5_gram66_left : Option (Grid 12) := box26365_5_gram66_leftRows.map Grid.ofRows
private theorem box26365_5_gram66_left_eq : splitChild? row26365Orientation.signs box26365_5_gram66_run0 0 0 2 9 (-65738790323292) false = box26365_5_gram66_left := by decide +kernel

private def box26365_5_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram66_run0 0 0 2 9 (-65738790323292) true).map Grid.toRows)
private def box26365_5_gram66_right : Option (Grid 12) := box26365_5_gram66_rightRows.map Grid.ofRows
private theorem box26365_5_gram66_right_eq : splitChild? row26365Orientation.signs box26365_5_gram66_run0 0 0 2 9 (-65738790323292) true = box26365_5_gram66_right := by decide +kernel

private theorem box26365_5_gram67_run : box26365_5_gram66_left.bind (run row26365Orientation.signs 0 0x0) = box26365_5_gram66_left :=
  run_from_zero row26365Orientation.signs 0 box26365_5_gram66_left

private def box26365_5_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram66_left 0 0 2 4 (-66724951143955) false).map Grid.toRows)
private def box26365_5_gram67_left : Option (Grid 12) := box26365_5_gram67_leftRows.map Grid.ofRows
private theorem box26365_5_gram67_left_eq : splitChild? row26365Orientation.signs box26365_5_gram66_left 0 0 2 4 (-66724951143955) false = box26365_5_gram67_left := by decide +kernel

private def box26365_5_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram66_left 0 0 2 4 (-66724951143955) true).map Grid.toRows)
private def box26365_5_gram67_right : Option (Grid 12) := box26365_5_gram67_rightRows.map Grid.ofRows
private theorem box26365_5_gram67_right_eq : splitChild? row26365Orientation.signs box26365_5_gram66_left 0 0 2 4 (-66724951143955) true = box26365_5_gram67_right := by decide +kernel

private def box26365_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram67_left.bind (run row26365Orientation.signs 2 0xa8429042))).map Grid.toRows)
private def box26365_5_gram68_run0 : Option (Grid 12) := box26365_5_gram68_run0Rows.map Grid.ofRows
private theorem box26365_5_gram68_run0_eq : (box26365_5_gram67_left.bind (run row26365Orientation.signs 2 0xa8429042)) = box26365_5_gram68_run0 := by decide +kernel

private theorem box26365_5_gram68_run : box26365_5_gram67_left.bind (run row26365Orientation.signs 2 0xa8429042) = box26365_5_gram68_run0 :=
  box26365_5_gram68_run0_eq

private def box26365_5_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram68_run0 0 0 2 9 (-89116408366095) false).map Grid.toRows)
private def box26365_5_gram68_left : Option (Grid 12) := box26365_5_gram68_leftRows.map Grid.ofRows
private theorem box26365_5_gram68_left_eq : splitChild? row26365Orientation.signs box26365_5_gram68_run0 0 0 2 9 (-89116408366095) false = box26365_5_gram68_left := by decide +kernel

private def box26365_5_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram68_run0 0 0 2 9 (-89116408366095) true).map Grid.toRows)
private def box26365_5_gram68_right : Option (Grid 12) := box26365_5_gram68_rightRows.map Grid.ofRows
private theorem box26365_5_gram68_right_eq : splitChild? row26365Orientation.signs box26365_5_gram68_run0 0 0 2 9 (-89116408366095) true = box26365_5_gram68_right := by decide +kernel

private def box26365_5_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram68_left.bind (run row26365Orientation.signs 13 0x2097709290424290924090727096706476927492609296429042))).map Grid.toRows)
private def box26365_5_gram69_run0 : Option (Grid 12) := box26365_5_gram69_run0Rows.map Grid.ofRows
private theorem box26365_5_gram69_run0_eq : (box26365_5_gram68_left.bind (run row26365Orientation.signs 13 0x2097709290424290924090727096706476927492609296429042)) = box26365_5_gram69_run0 := by decide +kernel

private theorem box26365_5_gram69_run : box26365_5_gram68_left.bind (run row26365Orientation.signs 13 0x2097709290424290924090727096706476927492609296429042) = box26365_5_gram69_run0 :=
  box26365_5_gram69_run0_eq

def box26365_5_gram69 : Tree 12 := .close 13 0x2097709290424290924090727096706476927492609296429042
private theorem box26365_5_gram69_checked : box26365_5_gram69.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram68_left = true :=
  Tree.checkToFrom_close_eq box26365_5_gram69_run (by decide +kernel)

private def box26365_5_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram68_right.bind (run row26365Orientation.signs 32 0xa186a195a962a84284328132a951a2519640324091406140214021303210a186a16521945293609290729132329096402130321070962194769260929642904291323290))).map Grid.toRows)
private def box26365_5_gram70_run0 : Option (Grid 12) := box26365_5_gram70_run0Rows.map Grid.ofRows
private theorem box26365_5_gram70_run0_eq : (box26365_5_gram68_right.bind (run row26365Orientation.signs 32 0xa186a195a962a84284328132a951a2519640324091406140214021303210a186a16521945293609290729132329096402130321070962194769260929642904291323290)) = box26365_5_gram70_run0 := by decide +kernel

private def box26365_5_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram70_run0.bind (run row26365Orientation.signs 2 0xa186a195))).map Grid.toRows)
private def box26365_5_gram70_run32 : Option (Grid 12) := box26365_5_gram70_run32Rows.map Grid.ofRows
private theorem box26365_5_gram70_run32_eq : (box26365_5_gram70_run0.bind (run row26365Orientation.signs 2 0xa186a195)) = box26365_5_gram70_run32 := by decide +kernel

private theorem box26365_5_gram70_run : box26365_5_gram68_right.bind (run row26365Orientation.signs 34 0xa186a195a962a84284328132a951a2519640324091406140214021303210a186a16521945293609290729132329096402130321070962194769260929642904291323290) = box26365_5_gram70_run32 :=
  run_from_eq row26365Orientation.signs 32 2 0xa186a195a962a84284328132a951a2519640324091406140214021303210a186a16521945293609290729132329096402130321070962194769260929642904291323290 box26365_5_gram70_run0_eq (box26365_5_gram70_run32_eq)

def box26365_5_gram70 : Tree 12 := .close 34 0xa186a195a962a84284328132a951a2519640324091406140214021303210a186a16521945293609290729132329096402130321070962194769260929642904291323290
private theorem box26365_5_gram70_checked : box26365_5_gram70.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram68_right = true :=
  Tree.checkToFrom_close_eq box26365_5_gram70_run (by decide +kernel)

def box26365_5_gram68 : Tree 12 := .split 2 0xa8429042 2 9 (-89116408366095) box26365_5_gram69 box26365_5_gram70
private theorem box26365_5_gram68_checked : box26365_5_gram68.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram67_left = true :=
  Tree.checkToFrom_split_eq box26365_5_gram68_run box26365_5_gram68_left_eq box26365_5_gram68_right_eq box26365_5_gram69_checked box26365_5_gram70_checked

private def box26365_5_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram67_right.bind (run row26365Orientation.signs 5 0x84308420804384628042))).map Grid.toRows)
private def box26365_5_gram71_run0 : Option (Grid 12) := box26365_5_gram71_run0Rows.map Grid.ofRows
private theorem box26365_5_gram71_run0_eq : (box26365_5_gram67_right.bind (run row26365Orientation.signs 5 0x84308420804384628042)) = box26365_5_gram71_run0 := by decide +kernel

private theorem box26365_5_gram71_run : box26365_5_gram67_right.bind (run row26365Orientation.signs 5 0x84308420804384628042) = box26365_5_gram71_run0 :=
  box26365_5_gram71_run0_eq

def box26365_5_gram71 : Tree 12 := .close 5 0x84308420804384628042
private theorem box26365_5_gram71_checked : box26365_5_gram71.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram67_right = true :=
  Tree.checkToFrom_close_eq box26365_5_gram71_run (by decide +kernel)

def box26365_5_gram67 : Tree 12 := .split 0 0x0 2 4 (-66724951143955) box26365_5_gram68 box26365_5_gram71
private theorem box26365_5_gram67_checked : box26365_5_gram67.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram66_left = true :=
  Tree.checkToFrom_split_eq box26365_5_gram67_run box26365_5_gram67_left_eq box26365_5_gram67_right_eq box26365_5_gram68_checked box26365_5_gram71_checked

private def box26365_5_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram66_right.bind (run row26365Orientation.signs 32 0xa195a9729132a951a25132402140213042103210a186a16521945293a84284329132423132402130421032102194913242313240213032102194913232909062))).map Grid.toRows)
private def box26365_5_gram72_run0 : Option (Grid 12) := box26365_5_gram72_run0Rows.map Grid.ofRows
private theorem box26365_5_gram72_run0_eq : (box26365_5_gram66_right.bind (run row26365Orientation.signs 32 0xa195a9729132a951a25132402140213042103210a186a16521945293a84284329132423132402130421032102194913242313240213032102194913232909062)) = box26365_5_gram72_run0 := by decide +kernel

private theorem box26365_5_gram72_run : box26365_5_gram66_right.bind (run row26365Orientation.signs 32 0xa195a9729132a951a25132402140213042103210a186a16521945293a84284329132423132402130421032102194913242313240213032102194913232909062) = box26365_5_gram72_run0 :=
  box26365_5_gram72_run0_eq

def box26365_5_gram72 : Tree 12 := .close 32 0xa195a9729132a951a25132402140213042103210a186a16521945293a84284329132423132402130421032102194913242313240213032102194913232909062
private theorem box26365_5_gram72_checked : box26365_5_gram72.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram66_right = true :=
  Tree.checkToFrom_close_eq box26365_5_gram72_run (by decide +kernel)

def box26365_5_gram66 : Tree 12 := .split 1 0x3280 2 9 (-65738790323292) box26365_5_gram67 box26365_5_gram72
private theorem box26365_5_gram66_checked : box26365_5_gram66.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram58_right = true :=
  Tree.checkToFrom_split_eq box26365_5_gram66_run box26365_5_gram66_left_eq box26365_5_gram66_right_eq box26365_5_gram67_checked box26365_5_gram72_checked

def box26365_5_gram58 : Tree 12 := .split 0 0x0 2 4 (-109941822894591) box26365_5_gram59 box26365_5_gram66
theorem box26365_5_gram58_checked : box26365_5_gram58.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box26365_5_gram58_run box26365_5_gram58_left_eq box26365_5_gram58_right_eq box26365_5_gram59_checked box26365_5_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
