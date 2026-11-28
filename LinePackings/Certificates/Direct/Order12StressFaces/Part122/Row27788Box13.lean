module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27788 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27788_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27788Pattern row27788Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27788_13_start : Option (Grid 12) := box27788_13_startRows.map Grid.ofRows
private theorem box27788_13_start_eq : (some (angleStart row27788Pattern row27788Cuts (208590549928640, 208959985835573))) = box27788_13_start := by decide +kernel

private def box27788_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_13_start.bind (run row27788Orientation.signs 4 0x3210439021303210))).map Grid.toRows)
private def box27788_13_gram0_run0 : Option (Grid 12) := box27788_13_gram0_run0Rows.map Grid.ofRows
private theorem box27788_13_gram0_run0_eq : (box27788_13_start.bind (run row27788Orientation.signs 4 0x3210439021303210)) = box27788_13_gram0_run0 := by decide +kernel

private theorem box27788_13_gram0_run : box27788_13_start.bind (run row27788Orientation.signs 4 0x3210439021303210) = box27788_13_gram0_run0 :=
  box27788_13_gram0_run0_eq

private def box27788_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_13_gram0_run0 0 0 4 8 (-108866415623726) false).map Grid.toRows)
private def box27788_13_gram0_left : Option (Grid 12) := box27788_13_gram0_leftRows.map Grid.ofRows
private theorem box27788_13_gram0_left_eq : splitChild? row27788Orientation.signs box27788_13_gram0_run0 0 0 4 8 (-108866415623726) false = box27788_13_gram0_left := by decide +kernel

private def box27788_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_13_gram0_run0 0 0 4 8 (-108866415623726) true).map Grid.toRows)
private def box27788_13_gram0_right : Option (Grid 12) := box27788_13_gram0_rightRows.map Grid.ofRows
private theorem box27788_13_gram0_right_eq : splitChild? row27788Orientation.signs box27788_13_gram0_run0 0 0 4 8 (-108866415623726) true = box27788_13_gram0_right := by decide +kernel

private def box27788_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_13_gram0_left.bind (run row27788Orientation.signs 6 0x923021303240b49891844381))).map Grid.toRows)
private def box27788_13_gram1_run0 : Option (Grid 12) := box27788_13_gram1_run0Rows.map Grid.ofRows
private theorem box27788_13_gram1_run0_eq : (box27788_13_gram0_left.bind (run row27788Orientation.signs 6 0x923021303240b49891844381)) = box27788_13_gram1_run0 := by decide +kernel

private theorem box27788_13_gram1_run : box27788_13_gram0_left.bind (run row27788Orientation.signs 6 0x923021303240b49891844381) = box27788_13_gram1_run0 :=
  box27788_13_gram1_run0_eq

private def box27788_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_13_gram1_run0 0 0 3 4 (94047221767367) false).map Grid.toRows)
private def box27788_13_gram1_left : Option (Grid 12) := box27788_13_gram1_leftRows.map Grid.ofRows
private theorem box27788_13_gram1_left_eq : splitChild? row27788Orientation.signs box27788_13_gram1_run0 0 0 3 4 (94047221767367) false = box27788_13_gram1_left := by decide +kernel

private def box27788_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_13_gram1_run0 0 0 3 4 (94047221767367) true).map Grid.toRows)
private def box27788_13_gram1_right : Option (Grid 12) := box27788_13_gram1_rightRows.map Grid.ofRows
private theorem box27788_13_gram1_right_eq : splitChild? row27788Orientation.signs box27788_13_gram1_run0 0 0 3 4 (94047221767367) true = box27788_13_gram1_right := by decide +kernel

private def box27788_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_13_gram1_left.bind (run row27788Orientation.signs 11 0xb28192402130b1944031439032409043923140313240))).map Grid.toRows)
private def box27788_13_gram2_run0 : Option (Grid 12) := box27788_13_gram2_run0Rows.map Grid.ofRows
private theorem box27788_13_gram2_run0_eq : (box27788_13_gram1_left.bind (run row27788Orientation.signs 11 0xb28192402130b1944031439032409043923140313240)) = box27788_13_gram2_run0 := by decide +kernel

private theorem box27788_13_gram2_run : box27788_13_gram1_left.bind (run row27788Orientation.signs 11 0xb28192402130b1944031439032409043923140313240) = box27788_13_gram2_run0 :=
  box27788_13_gram2_run0_eq

private def box27788_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_13_gram2_run0 0 0 4 8 (-142494880791942) false).map Grid.toRows)
private def box27788_13_gram2_left : Option (Grid 12) := box27788_13_gram2_leftRows.map Grid.ofRows
private theorem box27788_13_gram2_left_eq : splitChild? row27788Orientation.signs box27788_13_gram2_run0 0 0 4 8 (-142494880791942) false = box27788_13_gram2_left := by decide +kernel

private def box27788_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_13_gram2_run0 0 0 4 8 (-142494880791942) true).map Grid.toRows)
private def box27788_13_gram2_right : Option (Grid 12) := box27788_13_gram2_rightRows.map Grid.ofRows
private theorem box27788_13_gram2_right_eq : splitChild? row27788Orientation.signs box27788_13_gram2_run0 0 0 4 8 (-142494880791942) true = box27788_13_gram2_right := by decide +kernel

private def box27788_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_13_gram2_left.bind (run row27788Orientation.signs 3 0x804343919184))).map Grid.toRows)
private def box27788_13_gram3_run0 : Option (Grid 12) := box27788_13_gram3_run0Rows.map Grid.ofRows
private theorem box27788_13_gram3_run0_eq : (box27788_13_gram2_left.bind (run row27788Orientation.signs 3 0x804343919184)) = box27788_13_gram3_run0 := by decide +kernel

private theorem box27788_13_gram3_run : box27788_13_gram2_left.bind (run row27788Orientation.signs 3 0x804343919184) = box27788_13_gram3_run0 :=
  box27788_13_gram3_run0_eq

def box27788_13_gram3 : Tree 12 := .close 3 0x804343919184
private theorem box27788_13_gram3_checked : box27788_13_gram3.checkToFrom row27788Orientation.signs (fun _ => false) box27788_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box27788_13_gram3_run (by decide +kernel)

private def box27788_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_13_gram2_right.bind (run row27788Orientation.signs 9 0x92b7974292b79742b07192b7709497849742))).map Grid.toRows)
private def box27788_13_gram4_run0 : Option (Grid 12) := box27788_13_gram4_run0Rows.map Grid.ofRows
private theorem box27788_13_gram4_run0_eq : (box27788_13_gram2_right.bind (run row27788Orientation.signs 9 0x92b7974292b79742b07192b7709497849742)) = box27788_13_gram4_run0 := by decide +kernel

private theorem box27788_13_gram4_run : box27788_13_gram2_right.bind (run row27788Orientation.signs 9 0x92b7974292b79742b07192b7709497849742) = box27788_13_gram4_run0 :=
  box27788_13_gram4_run0_eq

private def box27788_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_13_gram4_run0 0 0 3 4 (73728178673833) false).map Grid.toRows)
private def box27788_13_gram4_left : Option (Grid 12) := box27788_13_gram4_leftRows.map Grid.ofRows
private theorem box27788_13_gram4_left_eq : splitChild? row27788Orientation.signs box27788_13_gram4_run0 0 0 3 4 (73728178673833) false = box27788_13_gram4_left := by decide +kernel

private def box27788_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_13_gram4_run0 0 0 3 4 (73728178673833) true).map Grid.toRows)
private def box27788_13_gram4_right : Option (Grid 12) := box27788_13_gram4_rightRows.map Grid.ofRows
private theorem box27788_13_gram4_right_eq : splitChild? row27788Orientation.signs box27788_13_gram4_run0 0 0 3 4 (73728178673833) true = box27788_13_gram4_right := by decide +kernel

private def box27788_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_13_gram4_left.bind (run row27788Orientation.signs 17 0xb490b420b2949043b0727032b281827170418231324021404310b194b09440939143))).map Grid.toRows)
private def box27788_13_gram5_run0 : Option (Grid 12) := box27788_13_gram5_run0Rows.map Grid.ofRows
private theorem box27788_13_gram5_run0_eq : (box27788_13_gram4_left.bind (run row27788Orientation.signs 17 0xb490b420b2949043b0727032b281827170418231324021404310b194b09440939143)) = box27788_13_gram5_run0 := by decide +kernel

private theorem box27788_13_gram5_run : box27788_13_gram4_left.bind (run row27788Orientation.signs 17 0xb490b420b2949043b0727032b281827170418231324021404310b194b09440939143) = box27788_13_gram5_run0 :=
  box27788_13_gram5_run0_eq

def box27788_13_gram5 : Tree 12 := .close 17 0xb490b420b2949043b0727032b281827170418231324021404310b194b09440939143
private theorem box27788_13_gram5_checked : box27788_13_gram5.checkToFrom row27788Orientation.signs (fun _ => false) box27788_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box27788_13_gram5_run (by decide +kernel)

private def box27788_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_13_gram4_right.bind (run row27788Orientation.signs 25 0xb490b42040b9b094b072b420b2947094b243b07297427032b2818271924032402130b394b194b09470949143904340313240))).map Grid.toRows)
private def box27788_13_gram6_run0 : Option (Grid 12) := box27788_13_gram6_run0Rows.map Grid.ofRows
private theorem box27788_13_gram6_run0_eq : (box27788_13_gram4_right.bind (run row27788Orientation.signs 25 0xb490b42040b9b094b072b420b2947094b243b07297427032b2818271924032402130b394b194b09470949143904340313240)) = box27788_13_gram6_run0 := by decide +kernel

private theorem box27788_13_gram6_run : box27788_13_gram4_right.bind (run row27788Orientation.signs 25 0xb490b42040b9b094b072b420b2947094b243b07297427032b2818271924032402130b394b194b09470949143904340313240) = box27788_13_gram6_run0 :=
  box27788_13_gram6_run0_eq

def box27788_13_gram6 : Tree 12 := .close 25 0xb490b42040b9b094b072b420b2947094b243b07297427032b2818271924032402130b394b194b09470949143904340313240
private theorem box27788_13_gram6_checked : box27788_13_gram6.checkToFrom row27788Orientation.signs (fun _ => false) box27788_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box27788_13_gram6_run (by decide +kernel)

def box27788_13_gram4 : Tree 12 := .split 9 0x92b7974292b79742b07192b7709497849742 3 4 (73728178673833) box27788_13_gram5 box27788_13_gram6
private theorem box27788_13_gram4_checked : box27788_13_gram4.checkToFrom row27788Orientation.signs (fun _ => false) box27788_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27788_13_gram4_run box27788_13_gram4_left_eq box27788_13_gram4_right_eq box27788_13_gram5_checked box27788_13_gram6_checked

def box27788_13_gram2 : Tree 12 := .split 11 0xb28192402130b1944031439032409043923140313240 4 8 (-142494880791942) box27788_13_gram3 box27788_13_gram4
private theorem box27788_13_gram2_checked : box27788_13_gram2.checkToFrom row27788Orientation.signs (fun _ => false) box27788_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27788_13_gram2_run box27788_13_gram2_left_eq box27788_13_gram2_right_eq box27788_13_gram3_checked box27788_13_gram4_checked

private def box27788_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_13_gram1_right.bind (run row27788Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27788_13_gram7_run0 : Option (Grid 12) := box27788_13_gram7_run0Rows.map Grid.ofRows
private theorem box27788_13_gram7_run0_eq : (box27788_13_gram1_right.bind (run row27788Orientation.signs 1 0x8043)) = box27788_13_gram7_run0 := by decide +kernel

private theorem box27788_13_gram7_run : box27788_13_gram1_right.bind (run row27788Orientation.signs 1 0x8043) = box27788_13_gram7_run0 :=
  box27788_13_gram7_run0_eq

def box27788_13_gram7 : Tree 12 := .close 1 0x8043
private theorem box27788_13_gram7_checked : box27788_13_gram7.checkToFrom row27788Orientation.signs (fun _ => false) box27788_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box27788_13_gram7_run (by decide +kernel)

def box27788_13_gram1 : Tree 12 := .split 6 0x923021303240b49891844381 3 4 (94047221767367) box27788_13_gram2 box27788_13_gram7
private theorem box27788_13_gram1_checked : box27788_13_gram1.checkToFrom row27788Orientation.signs (fun _ => false) box27788_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27788_13_gram1_run box27788_13_gram1_left_eq box27788_13_gram1_right_eq box27788_13_gram2_checked box27788_13_gram7_checked

private def box27788_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_13_gram0_right.bind (run row27788Orientation.signs 1 0xb487))).map Grid.toRows)
private def box27788_13_gram8_run0 : Option (Grid 12) := box27788_13_gram8_run0Rows.map Grid.ofRows
private theorem box27788_13_gram8_run0_eq : (box27788_13_gram0_right.bind (run row27788Orientation.signs 1 0xb487)) = box27788_13_gram8_run0 := by decide +kernel

private theorem box27788_13_gram8_run : box27788_13_gram0_right.bind (run row27788Orientation.signs 1 0xb487) = box27788_13_gram8_run0 :=
  box27788_13_gram8_run0_eq

private def box27788_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_13_gram8_run0 0 0 3 4 (125274679540669) false).map Grid.toRows)
private def box27788_13_gram8_left : Option (Grid 12) := box27788_13_gram8_leftRows.map Grid.ofRows
private theorem box27788_13_gram8_left_eq : splitChild? row27788Orientation.signs box27788_13_gram8_run0 0 0 3 4 (125274679540669) false = box27788_13_gram8_left := by decide +kernel

private def box27788_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_13_gram8_run0 0 0 3 4 (125274679540669) true).map Grid.toRows)
private def box27788_13_gram8_right : Option (Grid 12) := box27788_13_gram8_rightRows.map Grid.ofRows
private theorem box27788_13_gram8_right_eq : splitChild? row27788Orientation.signs box27788_13_gram8_run0 0 0 3 4 (125274679540669) true = box27788_13_gram8_right := by decide +kernel

private def box27788_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_13_gram8_left.bind (run row27788Orientation.signs 4 0x9230213091433240))).map Grid.toRows)
private def box27788_13_gram9_run0 : Option (Grid 12) := box27788_13_gram9_run0Rows.map Grid.ofRows
private theorem box27788_13_gram9_run0_eq : (box27788_13_gram8_left.bind (run row27788Orientation.signs 4 0x9230213091433240)) = box27788_13_gram9_run0 := by decide +kernel

private theorem box27788_13_gram9_run : box27788_13_gram8_left.bind (run row27788Orientation.signs 4 0x9230213091433240) = box27788_13_gram9_run0 :=
  box27788_13_gram9_run0_eq

private def box27788_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_13_gram9_run0 0 0 4 8 (-70275088882897) false).map Grid.toRows)
private def box27788_13_gram9_left : Option (Grid 12) := box27788_13_gram9_leftRows.map Grid.ofRows
private theorem box27788_13_gram9_left_eq : splitChild? row27788Orientation.signs box27788_13_gram9_run0 0 0 4 8 (-70275088882897) false = box27788_13_gram9_left := by decide +kernel

private def box27788_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_13_gram9_run0 0 0 4 8 (-70275088882897) true).map Grid.toRows)
private def box27788_13_gram9_right : Option (Grid 12) := box27788_13_gram9_rightRows.map Grid.ofRows
private theorem box27788_13_gram9_right_eq : splitChild? row27788Orientation.signs box27788_13_gram9_run0 0 0 4 8 (-70275088882897) true = box27788_13_gram9_right := by decide +kernel

private def box27788_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_13_gram9_left.bind (run row27788Orientation.signs 6 0xba74a287a7849784b2848274))).map Grid.toRows)
private def box27788_13_gram10_run0 : Option (Grid 12) := box27788_13_gram10_run0Rows.map Grid.ofRows
private theorem box27788_13_gram10_run0_eq : (box27788_13_gram9_left.bind (run row27788Orientation.signs 6 0xba74a287a7849784b2848274)) = box27788_13_gram10_run0 := by decide +kernel

private theorem box27788_13_gram10_run : box27788_13_gram9_left.bind (run row27788Orientation.signs 6 0xba74a287a7849784b2848274) = box27788_13_gram10_run0 :=
  box27788_13_gram10_run0_eq

private def box27788_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_13_gram10_run0 0 0 3 4 (87945217853119) false).map Grid.toRows)
private def box27788_13_gram10_left : Option (Grid 12) := box27788_13_gram10_leftRows.map Grid.ofRows
private theorem box27788_13_gram10_left_eq : splitChild? row27788Orientation.signs box27788_13_gram10_run0 0 0 3 4 (87945217853119) false = box27788_13_gram10_left := by decide +kernel

private def box27788_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_13_gram10_run0 0 0 3 4 (87945217853119) true).map Grid.toRows)
private def box27788_13_gram10_right : Option (Grid 12) := box27788_13_gram10_rightRows.map Grid.ofRows
private theorem box27788_13_gram10_right_eq : splitChild? row27788Orientation.signs box27788_13_gram10_run0 0 0 3 4 (87945217853119) true = box27788_13_gram10_right := by decide +kernel

private def box27788_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_13_gram10_left.bind (run row27788Orientation.signs 30 0x92b7b094b072974240314390924092b7b294904397424031439092b790439742403143909240b2a992b7904397424031439092404093924390439231))).map Grid.toRows)
private def box27788_13_gram11_run0 : Option (Grid 12) := box27788_13_gram11_run0Rows.map Grid.ofRows
private theorem box27788_13_gram11_run0_eq : (box27788_13_gram10_left.bind (run row27788Orientation.signs 30 0x92b7b094b072974240314390924092b7b294904397424031439092b790439742403143909240b2a992b7904397424031439092404093924390439231)) = box27788_13_gram11_run0 := by decide +kernel

private theorem box27788_13_gram11_run : box27788_13_gram10_left.bind (run row27788Orientation.signs 30 0x92b7b094b072974240314390924092b7b294904397424031439092b790439742403143909240b2a992b7904397424031439092404093924390439231) = box27788_13_gram11_run0 :=
  box27788_13_gram11_run0_eq

private def box27788_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_13_gram11_run0 0 0 4 8 (-89570752253312) false).map Grid.toRows)
private def box27788_13_gram11_left : Option (Grid 12) := box27788_13_gram11_leftRows.map Grid.ofRows
private theorem box27788_13_gram11_left_eq : splitChild? row27788Orientation.signs box27788_13_gram11_run0 0 0 4 8 (-89570752253312) false = box27788_13_gram11_left := by decide +kernel

private def box27788_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_13_gram11_run0 0 0 4 8 (-89570752253312) true).map Grid.toRows)
private def box27788_13_gram11_right : Option (Grid 12) := box27788_13_gram11_rightRows.map Grid.ofRows
private theorem box27788_13_gram11_right_eq : splitChild? row27788Orientation.signs box27788_13_gram11_run0 0 0 4 8 (-89570752253312) true = box27788_13_gram11_right := by decide +kernel

private def box27788_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_13_gram11_left.bind (run row27788Orientation.signs 14 0x40b9b07270424290b42092b7b2947094b072974292b7b29470949784))).map Grid.toRows)
private def box27788_13_gram12_run0 : Option (Grid 12) := box27788_13_gram12_run0Rows.map Grid.ofRows
private theorem box27788_13_gram12_run0_eq : (box27788_13_gram11_left.bind (run row27788Orientation.signs 14 0x40b9b07270424290b42092b7b2947094b072974292b7b29470949784)) = box27788_13_gram12_run0 := by decide +kernel

private theorem box27788_13_gram12_run : box27788_13_gram11_left.bind (run row27788Orientation.signs 14 0x40b9b07270424290b42092b7b2947094b072974292b7b29470949784) = box27788_13_gram12_run0 :=
  box27788_13_gram12_run0_eq

def box27788_13_gram12 : Tree 12 := .close 14 0x40b9b07270424290b42092b7b2947094b072974292b7b29470949784
private theorem box27788_13_gram12_checked : box27788_13_gram12.checkToFrom row27788Orientation.signs (fun _ => false) box27788_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box27788_13_gram12_run (by decide +kernel)

private def box27788_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_13_gram11_right.bind (run row27788Orientation.signs 5 0x30848043804280328243))).map Grid.toRows)
private def box27788_13_gram13_run0 : Option (Grid 12) := box27788_13_gram13_run0Rows.map Grid.ofRows
private theorem box27788_13_gram13_run0_eq : (box27788_13_gram11_right.bind (run row27788Orientation.signs 5 0x30848043804280328243)) = box27788_13_gram13_run0 := by decide +kernel

private theorem box27788_13_gram13_run : box27788_13_gram11_right.bind (run row27788Orientation.signs 5 0x30848043804280328243) = box27788_13_gram13_run0 :=
  box27788_13_gram13_run0_eq

def box27788_13_gram13 : Tree 12 := .close 5 0x30848043804280328243
private theorem box27788_13_gram13_checked : box27788_13_gram13.checkToFrom row27788Orientation.signs (fun _ => false) box27788_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box27788_13_gram13_run (by decide +kernel)

def box27788_13_gram11 : Tree 12 := .split 30 0x92b7b094b072974240314390924092b7b294904397424031439092b790439742403143909240b2a992b7904397424031439092404093924390439231 4 8 (-89570752253312) box27788_13_gram12 box27788_13_gram13
private theorem box27788_13_gram11_checked : box27788_13_gram11.checkToFrom row27788Orientation.signs (fun _ => false) box27788_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box27788_13_gram11_run box27788_13_gram11_left_eq box27788_13_gram11_right_eq box27788_13_gram12_checked box27788_13_gram13_checked

private def box27788_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_13_gram10_right.bind (run row27788Orientation.signs 23 0x94b0b490b420b294b094b072b420b294b0947094b0729742b2a992b77094b2848273974273429240324092314031))).map Grid.toRows)
private def box27788_13_gram14_run0 : Option (Grid 12) := box27788_13_gram14_run0Rows.map Grid.ofRows
private theorem box27788_13_gram14_run0_eq : (box27788_13_gram10_right.bind (run row27788Orientation.signs 23 0x94b0b490b420b294b094b072b420b294b0947094b0729742b2a992b77094b2848273974273429240324092314031)) = box27788_13_gram14_run0 := by decide +kernel

private theorem box27788_13_gram14_run : box27788_13_gram10_right.bind (run row27788Orientation.signs 23 0x94b0b490b420b294b094b072b420b294b0947094b0729742b2a992b77094b2848273974273429240324092314031) = box27788_13_gram14_run0 :=
  box27788_13_gram14_run0_eq

def box27788_13_gram14 : Tree 12 := .close 23 0x94b0b490b420b294b094b072b420b294b0947094b0729742b2a992b77094b2848273974273429240324092314031
private theorem box27788_13_gram14_checked : box27788_13_gram14.checkToFrom row27788Orientation.signs (fun _ => false) box27788_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box27788_13_gram14_run (by decide +kernel)

def box27788_13_gram10 : Tree 12 := .split 6 0xba74a287a7849784b2848274 3 4 (87945217853119) box27788_13_gram11 box27788_13_gram14
private theorem box27788_13_gram10_checked : box27788_13_gram10.checkToFrom row27788Orientation.signs (fun _ => false) box27788_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box27788_13_gram10_run box27788_13_gram10_left_eq box27788_13_gram10_right_eq box27788_13_gram11_checked box27788_13_gram14_checked

private def box27788_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_13_gram9_right.bind (run row27788Orientation.signs 2 0xa487a784))).map Grid.toRows)
private def box27788_13_gram15_run0 : Option (Grid 12) := box27788_13_gram15_run0Rows.map Grid.ofRows
private theorem box27788_13_gram15_run0_eq : (box27788_13_gram9_right.bind (run row27788Orientation.signs 2 0xa487a784)) = box27788_13_gram15_run0 := by decide +kernel

private theorem box27788_13_gram15_run : box27788_13_gram9_right.bind (run row27788Orientation.signs 2 0xa487a784) = box27788_13_gram15_run0 :=
  box27788_13_gram15_run0_eq

def box27788_13_gram15 : Tree 12 := .close 2 0xa487a784
private theorem box27788_13_gram15_checked : box27788_13_gram15.checkToFrom row27788Orientation.signs (fun _ => false) box27788_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box27788_13_gram15_run (by decide +kernel)

def box27788_13_gram9 : Tree 12 := .split 4 0x9230213091433240 4 8 (-70275088882897) box27788_13_gram10 box27788_13_gram15
private theorem box27788_13_gram9_checked : box27788_13_gram9.checkToFrom row27788Orientation.signs (fun _ => false) box27788_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box27788_13_gram9_run box27788_13_gram9_left_eq box27788_13_gram9_right_eq box27788_13_gram10_checked box27788_13_gram15_checked

private theorem box27788_13_gram16_run : box27788_13_gram8_right.bind (run row27788Orientation.signs 0 0x0) = box27788_13_gram8_right :=
  run_from_zero row27788Orientation.signs 0 box27788_13_gram8_right

private def box27788_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_13_gram8_right 0 0 4 8 (-70275088882897) false).map Grid.toRows)
private def box27788_13_gram16_left : Option (Grid 12) := box27788_13_gram16_leftRows.map Grid.ofRows
private theorem box27788_13_gram16_left_eq : splitChild? row27788Orientation.signs box27788_13_gram8_right 0 0 4 8 (-70275088882897) false = box27788_13_gram16_left := by decide +kernel

private def box27788_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_13_gram8_right 0 0 4 8 (-70275088882897) true).map Grid.toRows)
private def box27788_13_gram16_right : Option (Grid 12) := box27788_13_gram16_rightRows.map Grid.ofRows
private theorem box27788_13_gram16_right_eq : splitChild? row27788Orientation.signs box27788_13_gram8_right 0 0 4 8 (-70275088882897) true = box27788_13_gram16_right := by decide +kernel

private def box27788_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_13_gram16_left.bind (run row27788Orientation.signs 2 0x40314381))).map Grid.toRows)
private def box27788_13_gram17_run0 : Option (Grid 12) := box27788_13_gram17_run0Rows.map Grid.ofRows
private theorem box27788_13_gram17_run0_eq : (box27788_13_gram16_left.bind (run row27788Orientation.signs 2 0x40314381)) = box27788_13_gram17_run0 := by decide +kernel

private theorem box27788_13_gram17_run : box27788_13_gram16_left.bind (run row27788Orientation.signs 2 0x40314381) = box27788_13_gram17_run0 :=
  box27788_13_gram17_run0_eq

private def box27788_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_13_gram17_run0 0 0 3 4 (147977914007570) false).map Grid.toRows)
private def box27788_13_gram17_left : Option (Grid 12) := box27788_13_gram17_leftRows.map Grid.ofRows
private theorem box27788_13_gram17_left_eq : splitChild? row27788Orientation.signs box27788_13_gram17_run0 0 0 3 4 (147977914007570) false = box27788_13_gram17_left := by decide +kernel

private def box27788_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_13_gram17_run0 0 0 3 4 (147977914007570) true).map Grid.toRows)
private def box27788_13_gram17_right : Option (Grid 12) := box27788_13_gram17_rightRows.map Grid.ofRows
private theorem box27788_13_gram17_right_eq : splitChild? row27788Orientation.signs box27788_13_gram17_run0 0 0 3 4 (147977914007570) true = box27788_13_gram17_right := by decide +kernel

private def box27788_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_13_gram17_left.bind (run row27788Orientation.signs 19 0xb193b182b3727342b28142318240324084302130b394b1948274827391438043734240313240))).map Grid.toRows)
private def box27788_13_gram18_run0 : Option (Grid 12) := box27788_13_gram18_run0Rows.map Grid.ofRows
private theorem box27788_13_gram18_run0_eq : (box27788_13_gram17_left.bind (run row27788Orientation.signs 19 0xb193b182b3727342b28142318240324084302130b394b1948274827391438043734240313240)) = box27788_13_gram18_run0 := by decide +kernel

private theorem box27788_13_gram18_run : box27788_13_gram17_left.bind (run row27788Orientation.signs 19 0xb193b182b3727342b28142318240324084302130b394b1948274827391438043734240313240) = box27788_13_gram18_run0 :=
  box27788_13_gram18_run0_eq

def box27788_13_gram18 : Tree 12 := .close 19 0xb193b182b3727342b28142318240324084302130b394b1948274827391438043734240313240
private theorem box27788_13_gram18_checked : box27788_13_gram18.checkToFrom row27788Orientation.signs (fun _ => false) box27788_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box27788_13_gram18_run (by decide +kernel)

private def box27788_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_13_gram17_right.bind (run row27788Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27788_13_gram19_run0 : Option (Grid 12) := box27788_13_gram19_run0Rows.map Grid.ofRows
private theorem box27788_13_gram19_run0_eq : (box27788_13_gram17_right.bind (run row27788Orientation.signs 1 0x8043)) = box27788_13_gram19_run0 := by decide +kernel

private theorem box27788_13_gram19_run : box27788_13_gram17_right.bind (run row27788Orientation.signs 1 0x8043) = box27788_13_gram19_run0 :=
  box27788_13_gram19_run0_eq

def box27788_13_gram19 : Tree 12 := .close 1 0x8043
private theorem box27788_13_gram19_checked : box27788_13_gram19.checkToFrom row27788Orientation.signs (fun _ => false) box27788_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box27788_13_gram19_run (by decide +kernel)

def box27788_13_gram17 : Tree 12 := .split 2 0x40314381 3 4 (147977914007570) box27788_13_gram18 box27788_13_gram19
private theorem box27788_13_gram17_checked : box27788_13_gram17.checkToFrom row27788Orientation.signs (fun _ => false) box27788_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box27788_13_gram17_run box27788_13_gram17_left_eq box27788_13_gram17_right_eq box27788_13_gram18_checked box27788_13_gram19_checked

private def box27788_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_13_gram16_right.bind (run row27788Orientation.signs 2 0xa487a784))).map Grid.toRows)
private def box27788_13_gram20_run0 : Option (Grid 12) := box27788_13_gram20_run0Rows.map Grid.ofRows
private theorem box27788_13_gram20_run0_eq : (box27788_13_gram16_right.bind (run row27788Orientation.signs 2 0xa487a784)) = box27788_13_gram20_run0 := by decide +kernel

private theorem box27788_13_gram20_run : box27788_13_gram16_right.bind (run row27788Orientation.signs 2 0xa487a784) = box27788_13_gram20_run0 :=
  box27788_13_gram20_run0_eq

def box27788_13_gram20 : Tree 12 := .close 2 0xa487a784
private theorem box27788_13_gram20_checked : box27788_13_gram20.checkToFrom row27788Orientation.signs (fun _ => false) box27788_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box27788_13_gram20_run (by decide +kernel)

def box27788_13_gram16 : Tree 12 := .split 0 0x0 4 8 (-70275088882897) box27788_13_gram17 box27788_13_gram20
private theorem box27788_13_gram16_checked : box27788_13_gram16.checkToFrom row27788Orientation.signs (fun _ => false) box27788_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box27788_13_gram16_run box27788_13_gram16_left_eq box27788_13_gram16_right_eq box27788_13_gram17_checked box27788_13_gram20_checked

def box27788_13_gram8 : Tree 12 := .split 1 0xb487 3 4 (125274679540669) box27788_13_gram9 box27788_13_gram16
private theorem box27788_13_gram8_checked : box27788_13_gram8.checkToFrom row27788Orientation.signs (fun _ => false) box27788_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27788_13_gram8_run box27788_13_gram8_left_eq box27788_13_gram8_right_eq box27788_13_gram9_checked box27788_13_gram16_checked

def box27788_13_gram0 : Tree 12 := .split 4 0x3210439021303210 4 8 (-108866415623726) box27788_13_gram1 box27788_13_gram8
private theorem box27788_13_gram0_checked : box27788_13_gram0.checkToFrom row27788Orientation.signs (fun _ => false) box27788_13_start = true :=
  Tree.checkToFrom_split_eq box27788_13_gram0_run box27788_13_gram0_left_eq box27788_13_gram0_right_eq box27788_13_gram1_checked box27788_13_gram8_checked

def box27788_13 : CoherenceTree 12 := .box box27788_13_gram0

theorem box27788_13_checked : box27788_13.withAngles row27788Pattern row27788Orientation.signs row27788Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27788Pattern) (s := row27788Orientation.signs) (cuts := row27788Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27788_13_gram0)
    box27788_13_start_eq box27788_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
