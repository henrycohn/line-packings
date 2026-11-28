module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box04.Bounds

/-! # Gram checks for row 26365 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_4_gram58_run : box26365_4_gram0_right.bind (run row26365Orientation.signs 0 0x0) = box26365_4_gram0_right :=
  run_from_zero row26365Orientation.signs 0 box26365_4_gram0_right

private def box26365_4_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram0_right 0 0 2 4 (-110273766824022) false).map Grid.toRows)
private def box26365_4_gram58_left : Option (Grid 12) := box26365_4_gram58_leftRows.map Grid.ofRows
private theorem box26365_4_gram58_left_eq : splitChild? row26365Orientation.signs box26365_4_gram0_right 0 0 2 4 (-110273766824022) false = box26365_4_gram58_left := by decide +kernel

private def box26365_4_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram0_right 0 0 2 4 (-110273766824022) true).map Grid.toRows)
private def box26365_4_gram58_right : Option (Grid 12) := box26365_4_gram58_rightRows.map Grid.ofRows
private theorem box26365_4_gram58_right_eq : splitChild? row26365Orientation.signs box26365_4_gram0_right 0 0 2 4 (-110273766824022) true = box26365_4_gram58_right := by decide +kernel

private def box26365_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram58_left.bind (run row26365Orientation.signs 9 0xa186a821a165904190429132924032402140))).map Grid.toRows)
private def box26365_4_gram59_run0 : Option (Grid 12) := box26365_4_gram59_run0Rows.map Grid.ofRows
private theorem box26365_4_gram59_run0_eq : (box26365_4_gram58_left.bind (run row26365Orientation.signs 9 0xa186a821a165904190429132924032402140)) = box26365_4_gram59_run0 := by decide +kernel

private theorem box26365_4_gram59_run : box26365_4_gram58_left.bind (run row26365Orientation.signs 9 0xa186a821a165904190429132924032402140) = box26365_4_gram59_run0 :=
  box26365_4_gram59_run0_eq

private def box26365_4_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram59_run0 0 0 2 9 (-70014739132834) false).map Grid.toRows)
private def box26365_4_gram59_left : Option (Grid 12) := box26365_4_gram59_leftRows.map Grid.ofRows
private theorem box26365_4_gram59_left_eq : splitChild? row26365Orientation.signs box26365_4_gram59_run0 0 0 2 9 (-70014739132834) false = box26365_4_gram59_left := by decide +kernel

private def box26365_4_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram59_run0 0 0 2 9 (-70014739132834) true).map Grid.toRows)
private def box26365_4_gram59_right : Option (Grid 12) := box26365_4_gram59_rightRows.map Grid.ofRows
private theorem box26365_4_gram59_right_eq : splitChild? row26365Orientation.signs box26365_4_gram59_run0 0 0 2 9 (-70014739132834) true = box26365_4_gram59_right := by decide +kernel

private theorem box26365_4_gram60_run : box26365_4_gram59_left.bind (run row26365Orientation.signs 0 0x0) = box26365_4_gram59_left :=
  run_from_zero row26365Orientation.signs 0 box26365_4_gram59_left

private def box26365_4_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram59_left 0 0 2 4 (-147453677689374) false).map Grid.toRows)
private def box26365_4_gram60_left : Option (Grid 12) := box26365_4_gram60_leftRows.map Grid.ofRows
private theorem box26365_4_gram60_left_eq : splitChild? row26365Orientation.signs box26365_4_gram59_left 0 0 2 4 (-147453677689374) false = box26365_4_gram60_left := by decide +kernel

private def box26365_4_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram59_left 0 0 2 4 (-147453677689374) true).map Grid.toRows)
private def box26365_4_gram60_right : Option (Grid 12) := box26365_4_gram60_rightRows.map Grid.ofRows
private theorem box26365_4_gram60_right_eq : splitChild? row26365Orientation.signs box26365_4_gram59_left 0 0 2 4 (-147453677689374) true = box26365_4_gram60_right := by decide +kernel

private def box26365_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram60_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_4_gram61_run0 : Option (Grid 12) := box26365_4_gram61_run0Rows.map Grid.ofRows
private theorem box26365_4_gram61_run0_eq : (box26365_4_gram60_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_4_gram61_run0 := by decide +kernel

private theorem box26365_4_gram61_run : box26365_4_gram60_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_4_gram61_run0 :=
  box26365_4_gram61_run0_eq

def box26365_4_gram61 : Tree 12 := .close 1 0x4120
private theorem box26365_4_gram61_checked : box26365_4_gram61.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram60_left = true :=
  Tree.checkToFrom_close_eq box26365_4_gram61_run (by decide +kernel)

private def box26365_4_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram60_right.bind (run row26365Orientation.signs 32 0xa186a165a293a95365a1a821a386a186a165a293a95365a1a821a386a186a165a293a95365a1a821a386a186a165a293a95365a1a821a386a186a165a293a95365a1a821329091407096a386a186a165907265a1a821a186a165a293a953329063407096a3866092907265a1a821a951a2519640634091407096a18652936092a82132909640a16563942194769260929642904265a1))).map Grid.toRows)
private def box26365_4_gram62_run0 : Option (Grid 12) := box26365_4_gram62_run0Rows.map Grid.ofRows
private theorem box26365_4_gram62_run0_eq : (box26365_4_gram60_right.bind (run row26365Orientation.signs 32 0xa186a165a293a95365a1a821a386a186a165a293a95365a1a821a386a186a165a293a95365a1a821a386a186a165a293a95365a1a821a386a186a165a293a95365a1a821329091407096a386a186a165907265a1a821a186a165a293a953329063407096a3866092907265a1a821a951a2519640634091407096a18652936092a82132909640a16563942194769260929642904265a1)) = box26365_4_gram62_run0 := by decide +kernel

private def box26365_4_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram62_run0.bind (run row26365Orientation.signs 32 0xa186a165a293a95365a1a821a386a186a165a293a95365a1a821a386a186a165a293a95365a1a821a386a186a165a293a95365a1a821a386a186a165a293a95365a1a821329091407096a386a186a165907265a1a821))).map Grid.toRows)
private def box26365_4_gram62_run32 : Option (Grid 12) := box26365_4_gram62_run32Rows.map Grid.ofRows
private theorem box26365_4_gram62_run32_eq : (box26365_4_gram62_run0.bind (run row26365Orientation.signs 32 0xa186a165a293a95365a1a821a386a186a165a293a95365a1a821a386a186a165a293a95365a1a821a386a186a165a293a95365a1a821a386a186a165a293a95365a1a821329091407096a386a186a165907265a1a821)) = box26365_4_gram62_run32 := by decide +kernel

private def box26365_4_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram62_run32.bind (run row26365Orientation.signs 11 0xa186a165a293a95365a1a821a386a186a165a293a953))).map Grid.toRows)
private def box26365_4_gram62_run64 : Option (Grid 12) := box26365_4_gram62_run64Rows.map Grid.ofRows
private theorem box26365_4_gram62_run64_eq : (box26365_4_gram62_run32.bind (run row26365Orientation.signs 11 0xa186a165a293a95365a1a821a386a186a165a293a953)) = box26365_4_gram62_run64 := by decide +kernel

private theorem box26365_4_gram62_run : box26365_4_gram60_right.bind (run row26365Orientation.signs 75 0xa186a165a293a95365a1a821a386a186a165a293a95365a1a821a386a186a165a293a95365a1a821a386a186a165a293a95365a1a821a386a186a165a293a95365a1a821329091407096a386a186a165907265a1a821a186a165a293a953329063407096a3866092907265a1a821a951a2519640634091407096a18652936092a82132909640a16563942194769260929642904265a1) = box26365_4_gram62_run64 :=
  run_from_eq row26365Orientation.signs 32 43 0xa186a165a293a95365a1a821a386a186a165a293a95365a1a821a386a186a165a293a95365a1a821a386a186a165a293a95365a1a821a386a186a165a293a95365a1a821329091407096a386a186a165907265a1a821a186a165a293a953329063407096a3866092907265a1a821a951a2519640634091407096a18652936092a82132909640a16563942194769260929642904265a1 box26365_4_gram62_run0_eq (run_from_eq row26365Orientation.signs 32 11 0xa186a165a293a95365a1a821a386a186a165a293a95365a1a821a386a186a165a293a95365a1a821a386a186a165a293a95365a1a821a386a186a165a293a95365a1a821329091407096a386a186a165907265a1a821 box26365_4_gram62_run32_eq (box26365_4_gram62_run64_eq))

private def box26365_4_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram62_run64 0 0 2 9 (-90892370216689) false).map Grid.toRows)
private def box26365_4_gram62_left : Option (Grid 12) := box26365_4_gram62_leftRows.map Grid.ofRows
private theorem box26365_4_gram62_left_eq : splitChild? row26365Orientation.signs box26365_4_gram62_run64 0 0 2 9 (-90892370216689) false = box26365_4_gram62_left := by decide +kernel

private def box26365_4_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram62_run64 0 0 2 9 (-90892370216689) true).map Grid.toRows)
private def box26365_4_gram62_right : Option (Grid 12) := box26365_4_gram62_rightRows.map Grid.ofRows
private theorem box26365_4_gram62_right_eq : splitChild? row26365Orientation.signs box26365_4_gram62_run64 0 0 2 9 (-90892370216689) true = box26365_4_gram62_right := by decide +kernel

private def box26365_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram62_left.bind (run row26365Orientation.signs 17 0xa195a194a96296a1a261a951a2519140a18691a5a195219452939072a9629642a821))).map Grid.toRows)
private def box26365_4_gram63_run0 : Option (Grid 12) := box26365_4_gram63_run0Rows.map Grid.ofRows
private theorem box26365_4_gram63_run0_eq : (box26365_4_gram62_left.bind (run row26365Orientation.signs 17 0xa195a194a96296a1a261a951a2519140a18691a5a195219452939072a9629642a821)) = box26365_4_gram63_run0 := by decide +kernel

private theorem box26365_4_gram63_run : box26365_4_gram62_left.bind (run row26365Orientation.signs 17 0xa195a194a96296a1a261a951a2519140a18691a5a195219452939072a9629642a821) = box26365_4_gram63_run0 :=
  box26365_4_gram63_run0_eq

def box26365_4_gram63 : Tree 12 := .close 17 0xa195a194a96296a1a261a951a2519140a18691a5a195219452939072a9629642a821
private theorem box26365_4_gram63_checked : box26365_4_gram63.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram62_left = true :=
  Tree.checkToFrom_close_eq box26365_4_gram63_run (by decide +kernel)

private def box26365_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram62_right.bind (run row26365Orientation.signs 5 0x931091a59072a9629642))).map Grid.toRows)
private def box26365_4_gram64_run0 : Option (Grid 12) := box26365_4_gram64_run0Rows.map Grid.ofRows
private theorem box26365_4_gram64_run0_eq : (box26365_4_gram62_right.bind (run row26365Orientation.signs 5 0x931091a59072a9629642)) = box26365_4_gram64_run0 := by decide +kernel

private theorem box26365_4_gram64_run : box26365_4_gram62_right.bind (run row26365Orientation.signs 5 0x931091a59072a9629642) = box26365_4_gram64_run0 :=
  box26365_4_gram64_run0_eq

def box26365_4_gram64 : Tree 12 := .close 5 0x931091a59072a9629642
private theorem box26365_4_gram64_checked : box26365_4_gram64.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram62_right = true :=
  Tree.checkToFrom_close_eq box26365_4_gram64_run (by decide +kernel)

def box26365_4_gram62 : Tree 12 := .split 75 0xa186a165a293a95365a1a821a386a186a165a293a95365a1a821a386a186a165a293a95365a1a821a386a186a165a293a95365a1a821a386a186a165a293a95365a1a821329091407096a386a186a165907265a1a821a186a165a293a953329063407096a3866092907265a1a821a951a2519640634091407096a18652936092a82132909640a16563942194769260929642904265a1 2 9 (-90892370216689) box26365_4_gram63 box26365_4_gram64
private theorem box26365_4_gram62_checked : box26365_4_gram62.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram60_right = true :=
  Tree.checkToFrom_split_eq box26365_4_gram62_run box26365_4_gram62_left_eq box26365_4_gram62_right_eq box26365_4_gram63_checked box26365_4_gram64_checked

def box26365_4_gram60 : Tree 12 := .split 0 0x0 2 4 (-147453677689374) box26365_4_gram61 box26365_4_gram62
private theorem box26365_4_gram60_checked : box26365_4_gram60.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram59_left = true :=
  Tree.checkToFrom_split_eq box26365_4_gram60_run box26365_4_gram60_left_eq box26365_4_gram60_right_eq box26365_4_gram61_checked box26365_4_gram62_checked

private def box26365_4_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram59_right.bind (run row26365Orientation.signs 26 0xa195a962a951a25196409140a18621a552936092934290428132a82142903290964093406140a16560929642904265a1a2614290))).map Grid.toRows)
private def box26365_4_gram65_run0 : Option (Grid 12) := box26365_4_gram65_run0Rows.map Grid.ofRows
private theorem box26365_4_gram65_run0_eq : (box26365_4_gram59_right.bind (run row26365Orientation.signs 26 0xa195a962a951a25196409140a18621a552936092934290428132a82142903290964093406140a16560929642904265a1a2614290)) = box26365_4_gram65_run0 := by decide +kernel

private theorem box26365_4_gram65_run : box26365_4_gram59_right.bind (run row26365Orientation.signs 26 0xa195a962a951a25196409140a18621a552936092934290428132a82142903290964093406140a16560929642904265a1a2614290) = box26365_4_gram65_run0 :=
  box26365_4_gram65_run0_eq

def box26365_4_gram65 : Tree 12 := .close 26 0xa195a962a951a25196409140a18621a552936092934290428132a82142903290964093406140a16560929642904265a1a2614290
private theorem box26365_4_gram65_checked : box26365_4_gram65.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram59_right = true :=
  Tree.checkToFrom_close_eq box26365_4_gram65_run (by decide +kernel)

def box26365_4_gram59 : Tree 12 := .split 9 0xa186a821a165904190429132924032402140 2 9 (-70014739132834) box26365_4_gram60 box26365_4_gram65
private theorem box26365_4_gram59_checked : box26365_4_gram59.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram58_left = true :=
  Tree.checkToFrom_split_eq box26365_4_gram59_run box26365_4_gram59_left_eq box26365_4_gram59_right_eq box26365_4_gram60_checked box26365_4_gram65_checked

private def box26365_4_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram58_right.bind (run row26365Orientation.signs 1 0x3280))).map Grid.toRows)
private def box26365_4_gram66_run0 : Option (Grid 12) := box26365_4_gram66_run0Rows.map Grid.ofRows
private theorem box26365_4_gram66_run0_eq : (box26365_4_gram58_right.bind (run row26365Orientation.signs 1 0x3280)) = box26365_4_gram66_run0 := by decide +kernel

private theorem box26365_4_gram66_run : box26365_4_gram58_right.bind (run row26365Orientation.signs 1 0x3280) = box26365_4_gram66_run0 :=
  box26365_4_gram66_run0_eq

private def box26365_4_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram66_run0 0 0 2 9 (-64837470614227) false).map Grid.toRows)
private def box26365_4_gram66_left : Option (Grid 12) := box26365_4_gram66_leftRows.map Grid.ofRows
private theorem box26365_4_gram66_left_eq : splitChild? row26365Orientation.signs box26365_4_gram66_run0 0 0 2 9 (-64837470614227) false = box26365_4_gram66_left := by decide +kernel

private def box26365_4_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram66_run0 0 0 2 9 (-64837470614227) true).map Grid.toRows)
private def box26365_4_gram66_right : Option (Grid 12) := box26365_4_gram66_rightRows.map Grid.ofRows
private theorem box26365_4_gram66_right_eq : splitChild? row26365Orientation.signs box26365_4_gram66_run0 0 0 2 9 (-64837470614227) true = box26365_4_gram66_right := by decide +kernel

private theorem box26365_4_gram67_run : box26365_4_gram66_left.bind (run row26365Orientation.signs 0 0x0) = box26365_4_gram66_left :=
  run_from_zero row26365Orientation.signs 0 box26365_4_gram66_left

private def box26365_4_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram66_left 0 0 2 4 (-66385871282248) false).map Grid.toRows)
private def box26365_4_gram67_left : Option (Grid 12) := box26365_4_gram67_leftRows.map Grid.ofRows
private theorem box26365_4_gram67_left_eq : splitChild? row26365Orientation.signs box26365_4_gram66_left 0 0 2 4 (-66385871282248) false = box26365_4_gram67_left := by decide +kernel

private def box26365_4_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram66_left 0 0 2 4 (-66385871282248) true).map Grid.toRows)
private def box26365_4_gram67_right : Option (Grid 12) := box26365_4_gram67_rightRows.map Grid.ofRows
private theorem box26365_4_gram67_right_eq : splitChild? row26365Orientation.signs box26365_4_gram66_left 0 0 2 4 (-66385871282248) true = box26365_4_gram67_right := by decide +kernel

private def box26365_4_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram67_left.bind (run row26365Orientation.signs 4 0xa8429640a2649042))).map Grid.toRows)
private def box26365_4_gram68_run0 : Option (Grid 12) := box26365_4_gram68_run0Rows.map Grid.ofRows
private theorem box26365_4_gram68_run0_eq : (box26365_4_gram67_left.bind (run row26365Orientation.signs 4 0xa8429640a2649042)) = box26365_4_gram68_run0 := by decide +kernel

private theorem box26365_4_gram68_run : box26365_4_gram67_left.bind (run row26365Orientation.signs 4 0xa8429640a2649042) = box26365_4_gram68_run0 :=
  box26365_4_gram68_run0_eq

private def box26365_4_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram68_run0 0 0 2 9 (-88303735957386) false).map Grid.toRows)
private def box26365_4_gram68_left : Option (Grid 12) := box26365_4_gram68_leftRows.map Grid.ofRows
private theorem box26365_4_gram68_left_eq : splitChild? row26365Orientation.signs box26365_4_gram68_run0 0 0 2 9 (-88303735957386) false = box26365_4_gram68_left := by decide +kernel

private def box26365_4_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram68_run0 0 0 2 9 (-88303735957386) true).map Grid.toRows)
private def box26365_4_gram68_right : Option (Grid 12) := box26365_4_gram68_rightRows.map Grid.ofRows
private theorem box26365_4_gram68_right_eq : splitChild? row26365Orientation.signs box26365_4_gram68_run0 0 0 2 9 (-88303735957386) true = box26365_4_gram68_right := by decide +kernel

private def box26365_4_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram68_left.bind (run row26365Orientation.signs 13 0x9072904242909240709290727096706476927492609296429042))).map Grid.toRows)
private def box26365_4_gram69_run0 : Option (Grid 12) := box26365_4_gram69_run0Rows.map Grid.ofRows
private theorem box26365_4_gram69_run0_eq : (box26365_4_gram68_left.bind (run row26365Orientation.signs 13 0x9072904242909240709290727096706476927492609296429042)) = box26365_4_gram69_run0 := by decide +kernel

private theorem box26365_4_gram69_run : box26365_4_gram68_left.bind (run row26365Orientation.signs 13 0x9072904242909240709290727096706476927492609296429042) = box26365_4_gram69_run0 :=
  box26365_4_gram69_run0_eq

def box26365_4_gram69 : Tree 12 := .close 13 0x9072904242909240709290727096706476927492609296429042
private theorem box26365_4_gram69_checked : box26365_4_gram69.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram68_left = true :=
  Tree.checkToFrom_close_eq box26365_4_gram69_run (by decide +kernel)

private def box26365_4_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram68_right.bind (run row26365Orientation.signs 30 0xa195a953a962a25196409140214021303210a386a1862194529360929072913232909640634091406140213063107096769260929062964290423290))).map Grid.toRows)
private def box26365_4_gram70_run0 : Option (Grid 12) := box26365_4_gram70_run0Rows.map Grid.ofRows
private theorem box26365_4_gram70_run0_eq : (box26365_4_gram68_right.bind (run row26365Orientation.signs 30 0xa195a953a962a25196409140214021303210a386a1862194529360929072913232909640634091406140213063107096769260929062964290423290)) = box26365_4_gram70_run0 := by decide +kernel

private theorem box26365_4_gram70_run : box26365_4_gram68_right.bind (run row26365Orientation.signs 30 0xa195a953a962a25196409140214021303210a386a1862194529360929072913232909640634091406140213063107096769260929062964290423290) = box26365_4_gram70_run0 :=
  box26365_4_gram70_run0_eq

def box26365_4_gram70 : Tree 12 := .close 30 0xa195a953a962a25196409140214021303210a386a1862194529360929072913232909640634091406140213063107096769260929062964290423290
private theorem box26365_4_gram70_checked : box26365_4_gram70.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram68_right = true :=
  Tree.checkToFrom_close_eq box26365_4_gram70_run (by decide +kernel)

def box26365_4_gram68 : Tree 12 := .split 4 0xa8429640a2649042 2 9 (-88303735957386) box26365_4_gram69 box26365_4_gram70
private theorem box26365_4_gram68_checked : box26365_4_gram68.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram67_left = true :=
  Tree.checkToFrom_split_eq box26365_4_gram68_run box26365_4_gram68_left_eq box26365_4_gram68_right_eq box26365_4_gram69_checked box26365_4_gram70_checked

private def box26365_4_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram67_right.bind (run row26365Orientation.signs 5 0x84308420804384628042))).map Grid.toRows)
private def box26365_4_gram71_run0 : Option (Grid 12) := box26365_4_gram71_run0Rows.map Grid.ofRows
private theorem box26365_4_gram71_run0_eq : (box26365_4_gram67_right.bind (run row26365Orientation.signs 5 0x84308420804384628042)) = box26365_4_gram71_run0 := by decide +kernel

private theorem box26365_4_gram71_run : box26365_4_gram67_right.bind (run row26365Orientation.signs 5 0x84308420804384628042) = box26365_4_gram71_run0 :=
  box26365_4_gram71_run0_eq

def box26365_4_gram71 : Tree 12 := .close 5 0x84308420804384628042
private theorem box26365_4_gram71_checked : box26365_4_gram71.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram67_right = true :=
  Tree.checkToFrom_close_eq box26365_4_gram71_run (by decide +kernel)

def box26365_4_gram67 : Tree 12 := .split 0 0x0 2 4 (-66385871282248) box26365_4_gram68 box26365_4_gram71
private theorem box26365_4_gram67_checked : box26365_4_gram67.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram66_left = true :=
  Tree.checkToFrom_split_eq box26365_4_gram67_run box26365_4_gram67_left_eq box26365_4_gram67_right_eq box26365_4_gram68_checked box26365_4_gram71_checked

private def box26365_4_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram66_right.bind (run row26365Orientation.signs 24 0xa195a9729132a951a2513240214021304210a186a16521945293a8428432324021304210219491323240213032909062))).map Grid.toRows)
private def box26365_4_gram72_run0 : Option (Grid 12) := box26365_4_gram72_run0Rows.map Grid.ofRows
private theorem box26365_4_gram72_run0_eq : (box26365_4_gram66_right.bind (run row26365Orientation.signs 24 0xa195a9729132a951a2513240214021304210a186a16521945293a8428432324021304210219491323240213032909062)) = box26365_4_gram72_run0 := by decide +kernel

private theorem box26365_4_gram72_run : box26365_4_gram66_right.bind (run row26365Orientation.signs 24 0xa195a9729132a951a2513240214021304210a186a16521945293a8428432324021304210219491323240213032909062) = box26365_4_gram72_run0 :=
  box26365_4_gram72_run0_eq

def box26365_4_gram72 : Tree 12 := .close 24 0xa195a9729132a951a2513240214021304210a186a16521945293a8428432324021304210219491323240213032909062
private theorem box26365_4_gram72_checked : box26365_4_gram72.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram66_right = true :=
  Tree.checkToFrom_close_eq box26365_4_gram72_run (by decide +kernel)

def box26365_4_gram66 : Tree 12 := .split 1 0x3280 2 9 (-64837470614227) box26365_4_gram67 box26365_4_gram72
private theorem box26365_4_gram66_checked : box26365_4_gram66.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram58_right = true :=
  Tree.checkToFrom_split_eq box26365_4_gram66_run box26365_4_gram66_left_eq box26365_4_gram66_right_eq box26365_4_gram67_checked box26365_4_gram72_checked

def box26365_4_gram58 : Tree 12 := .split 0 0x0 2 4 (-110273766824022) box26365_4_gram59 box26365_4_gram66
theorem box26365_4_gram58_checked : box26365_4_gram58.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box26365_4_gram58_run box26365_4_gram58_left_eq box26365_4_gram58_right_eq box26365_4_gram59_checked box26365_4_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
