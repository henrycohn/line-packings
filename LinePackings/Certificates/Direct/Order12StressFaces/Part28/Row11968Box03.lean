module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11968 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11968_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11968Pattern row11968Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box11968_3_start : Option (Grid 12) := box11968_3_startRows.map Grid.ofRows
private theorem box11968_3_start_eq : (some (angleStart row11968Pattern row11968Cuts (204896190859312, 205265626766245))) = box11968_3_start := by decide +kernel

private def box11968_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_3_start.bind (run row11968Orientation.signs 6 0x61736592b372976232702130))).map Grid.toRows)
private def box11968_3_gram0_run0 : Option (Grid 12) := box11968_3_gram0_run0Rows.map Grid.ofRows
private theorem box11968_3_gram0_run0_eq : (box11968_3_start.bind (run row11968Orientation.signs 6 0x61736592b372976232702130)) = box11968_3_gram0_run0 := by decide +kernel

private theorem box11968_3_gram0_run : box11968_3_start.bind (run row11968Orientation.signs 6 0x61736592b372976232702130) = box11968_3_gram0_run0 :=
  box11968_3_gram0_run0_eq

private def box11968_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram0_run0 0 0 5 11 (-111046945961444) false).map Grid.toRows)
private def box11968_3_gram0_left : Option (Grid 12) := box11968_3_gram0_leftRows.map Grid.ofRows
private theorem box11968_3_gram0_left_eq : splitChild? row11968Orientation.signs box11968_3_gram0_run0 0 0 5 11 (-111046945961444) false = box11968_3_gram0_left := by decide +kernel

private def box11968_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram0_run0 0 0 5 11 (-111046945961444) true).map Grid.toRows)
private def box11968_3_gram0_right : Option (Grid 12) := box11968_3_gram0_rightRows.map Grid.ofRows
private theorem box11968_3_gram0_right_eq : splitChild? row11968Orientation.signs box11968_3_gram0_run0 0 0 5 11 (-111046945961444) true = box11968_3_gram0_right := by decide +kernel

private def box11968_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_3_gram0_left.bind (run row11968Orientation.signs 3 0x65b853b853b7))).map Grid.toRows)
private def box11968_3_gram1_run0 : Option (Grid 12) := box11968_3_gram1_run0Rows.map Grid.ofRows
private theorem box11968_3_gram1_run0_eq : (box11968_3_gram0_left.bind (run row11968Orientation.signs 3 0x65b853b853b7)) = box11968_3_gram1_run0 := by decide +kernel

private theorem box11968_3_gram1_run : box11968_3_gram0_left.bind (run row11968Orientation.signs 3 0x65b853b853b7) = box11968_3_gram1_run0 :=
  box11968_3_gram1_run0_eq

private def box11968_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram1_run0 0 0 5 6 (92966399310364) false).map Grid.toRows)
private def box11968_3_gram1_left : Option (Grid 12) := box11968_3_gram1_leftRows.map Grid.ofRows
private theorem box11968_3_gram1_left_eq : splitChild? row11968Orientation.signs box11968_3_gram1_run0 0 0 5 6 (92966399310364) false = box11968_3_gram1_left := by decide +kernel

private def box11968_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram1_run0 0 0 5 6 (92966399310364) true).map Grid.toRows)
private def box11968_3_gram1_right : Option (Grid 12) := box11968_3_gram1_rightRows.map Grid.ofRows
private theorem box11968_3_gram1_right_eq : splitChild? row11968Orientation.signs box11968_3_gram1_run0 0 0 5 6 (92966399310364) true = box11968_3_gram1_right := by decide +kernel

private def box11968_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_3_gram1_left.bind (run row11968Orientation.signs 23 0x9172973221302197b5963285b96593659586a19497836592917297328732213053b7b59653869286328693658265))).map Grid.toRows)
private def box11968_3_gram2_run0 : Option (Grid 12) := box11968_3_gram2_run0Rows.map Grid.ofRows
private theorem box11968_3_gram2_run0_eq : (box11968_3_gram1_left.bind (run row11968Orientation.signs 23 0x9172973221302197b5963285b96593659586a19497836592917297328732213053b7b59653869286328693658265)) = box11968_3_gram2_run0 := by decide +kernel

private theorem box11968_3_gram2_run : box11968_3_gram1_left.bind (run row11968Orientation.signs 23 0x9172973221302197b5963285b96593659586a19497836592917297328732213053b7b59653869286328693658265) = box11968_3_gram2_run0 :=
  box11968_3_gram2_run0_eq

private def box11968_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram2_run0 0 0 5 11 (-143697885843663) false).map Grid.toRows)
private def box11968_3_gram2_left : Option (Grid 12) := box11968_3_gram2_leftRows.map Grid.ofRows
private theorem box11968_3_gram2_left_eq : splitChild? row11968Orientation.signs box11968_3_gram2_run0 0 0 5 11 (-143697885843663) false = box11968_3_gram2_left := by decide +kernel

private def box11968_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram2_run0 0 0 5 11 (-143697885843663) true).map Grid.toRows)
private def box11968_3_gram2_right : Option (Grid 12) := box11968_3_gram2_rightRows.map Grid.ofRows
private theorem box11968_3_gram2_right_eq : splitChild? row11968Orientation.signs box11968_3_gram2_run0 0 0 5 11 (-143697885843663) true = box11968_3_gram2_right := by decide +kernel

private def box11968_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_3_gram2_left.bind (run row11968Orientation.signs 11 0xa194a172a952a2712130a2b892863286a7b582b5b285))).map Grid.toRows)
private def box11968_3_gram3_run0 : Option (Grid 12) := box11968_3_gram3_run0Rows.map Grid.ofRows
private theorem box11968_3_gram3_run0_eq : (box11968_3_gram2_left.bind (run row11968Orientation.signs 11 0xa194a172a952a2712130a2b892863286a7b582b5b285)) = box11968_3_gram3_run0 := by decide +kernel

private theorem box11968_3_gram3_run : box11968_3_gram2_left.bind (run row11968Orientation.signs 11 0xa194a172a952a2712130a2b892863286a7b582b5b285) = box11968_3_gram3_run0 :=
  box11968_3_gram3_run0_eq

def box11968_3_gram3 : Tree 12 := .close 11 0xa194a172a952a2712130a2b892863286a7b582b5b285
private theorem box11968_3_gram3_checked : box11968_3_gram3.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box11968_3_gram3_run (by decide +kernel)

private def box11968_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_3_gram2_right.bind (run row11968Orientation.signs 9 0x91a4a172a952a271a194a975a275a7b5a2b5))).map Grid.toRows)
private def box11968_3_gram4_run0 : Option (Grid 12) := box11968_3_gram4_run0Rows.map Grid.ofRows
private theorem box11968_3_gram4_run0_eq : (box11968_3_gram2_right.bind (run row11968Orientation.signs 9 0x91a4a172a952a271a194a975a275a7b5a2b5)) = box11968_3_gram4_run0 := by decide +kernel

private theorem box11968_3_gram4_run : box11968_3_gram2_right.bind (run row11968Orientation.signs 9 0x91a4a172a952a271a194a975a275a7b5a2b5) = box11968_3_gram4_run0 :=
  box11968_3_gram4_run0_eq

def box11968_3_gram4 : Tree 12 := .close 9 0x91a4a172a952a271a194a975a275a7b5a2b5
private theorem box11968_3_gram4_checked : box11968_3_gram4.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box11968_3_gram4_run (by decide +kernel)

def box11968_3_gram2 : Tree 12 := .split 23 0x9172973221302197b5963285b96593659586a19497836592917297328732213053b7b59653869286328693658265 5 11 (-143697885843663) box11968_3_gram3 box11968_3_gram4
private theorem box11968_3_gram2_checked : box11968_3_gram2.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box11968_3_gram2_run box11968_3_gram2_left_eq box11968_3_gram2_right_eq box11968_3_gram3_checked box11968_3_gram4_checked

private def box11968_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_3_gram1_right.bind (run row11968Orientation.signs 2 0xb5969586))).map Grid.toRows)
private def box11968_3_gram5_run0 : Option (Grid 12) := box11968_3_gram5_run0Rows.map Grid.ofRows
private theorem box11968_3_gram5_run0_eq : (box11968_3_gram1_right.bind (run row11968Orientation.signs 2 0xb5969586)) = box11968_3_gram5_run0 := by decide +kernel

private theorem box11968_3_gram5_run : box11968_3_gram1_right.bind (run row11968Orientation.signs 2 0xb5969586) = box11968_3_gram5_run0 :=
  box11968_3_gram5_run0_eq

private def box11968_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram5_run0 0 0 5 6 (115889612154714) false).map Grid.toRows)
private def box11968_3_gram5_left : Option (Grid 12) := box11968_3_gram5_leftRows.map Grid.ofRows
private theorem box11968_3_gram5_left_eq : splitChild? row11968Orientation.signs box11968_3_gram5_run0 0 0 5 6 (115889612154714) false = box11968_3_gram5_left := by decide +kernel

private def box11968_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram5_run0 0 0 5 6 (115889612154714) true).map Grid.toRows)
private def box11968_3_gram5_right : Option (Grid 12) := box11968_3_gram5_rightRows.map Grid.ofRows
private theorem box11968_3_gram5_right_eq : splitChild? row11968Orientation.signs box11968_3_gram5_run0 0 0 5 6 (115889612154714) true = box11968_3_gram5_right := by decide +kernel

private def box11968_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_3_gram5_left.bind (run row11968Orientation.signs 27 0x923193212130321021a72197a7b5a2b57285a19497b291729762a952973287322130a2b8b596958692863285b9659365b265a2658265))).map Grid.toRows)
private def box11968_3_gram6_run0 : Option (Grid 12) := box11968_3_gram6_run0Rows.map Grid.ofRows
private theorem box11968_3_gram6_run0_eq : (box11968_3_gram5_left.bind (run row11968Orientation.signs 27 0x923193212130321021a72197a7b5a2b57285a19497b291729762a952973287322130a2b8b596958692863285b9659365b265a2658265)) = box11968_3_gram6_run0 := by decide +kernel

private theorem box11968_3_gram6_run : box11968_3_gram5_left.bind (run row11968Orientation.signs 27 0x923193212130321021a72197a7b5a2b57285a19497b291729762a952973287322130a2b8b596958692863285b9659365b265a2658265) = box11968_3_gram6_run0 :=
  box11968_3_gram6_run0_eq

def box11968_3_gram6 : Tree 12 := .close 27 0x923193212130321021a72197a7b5a2b57285a19497b291729762a952973287322130a2b8b596958692863285b9659365b265a2658265
private theorem box11968_3_gram6_checked : box11968_3_gram6.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box11968_3_gram6_run (by decide +kernel)

private def box11968_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_3_gram5_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_3_gram7_run0 : Option (Grid 12) := box11968_3_gram7_run0Rows.map Grid.ofRows
private theorem box11968_3_gram7_run0_eq : (box11968_3_gram5_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_3_gram7_run0 := by decide +kernel

private theorem box11968_3_gram7_run : box11968_3_gram5_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_3_gram7_run0 :=
  box11968_3_gram7_run0_eq

def box11968_3_gram7 : Tree 12 := .close 1 0xb065
private theorem box11968_3_gram7_checked : box11968_3_gram7.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box11968_3_gram7_run (by decide +kernel)

def box11968_3_gram5 : Tree 12 := .split 2 0xb5969586 5 6 (115889612154714) box11968_3_gram6 box11968_3_gram7
private theorem box11968_3_gram5_checked : box11968_3_gram5.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box11968_3_gram5_run box11968_3_gram5_left_eq box11968_3_gram5_right_eq box11968_3_gram6_checked box11968_3_gram7_checked

def box11968_3_gram1 : Tree 12 := .split 3 0x65b853b853b7 5 6 (92966399310364) box11968_3_gram2 box11968_3_gram5
private theorem box11968_3_gram1_checked : box11968_3_gram1.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box11968_3_gram1_run box11968_3_gram1_left_eq box11968_3_gram1_right_eq box11968_3_gram2_checked box11968_3_gram5_checked

private theorem box11968_3_gram8_run : box11968_3_gram0_right.bind (run row11968Orientation.signs 0 0x0) = box11968_3_gram0_right :=
  run_from_zero row11968Orientation.signs 0 box11968_3_gram0_right

private def box11968_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram0_right 0 0 5 6 (126192800193955) false).map Grid.toRows)
private def box11968_3_gram8_left : Option (Grid 12) := box11968_3_gram8_leftRows.map Grid.ofRows
private theorem box11968_3_gram8_left_eq : splitChild? row11968Orientation.signs box11968_3_gram0_right 0 0 5 6 (126192800193955) false = box11968_3_gram8_left := by decide +kernel

private def box11968_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram0_right 0 0 5 6 (126192800193955) true).map Grid.toRows)
private def box11968_3_gram8_right : Option (Grid 12) := box11968_3_gram8_rightRows.map Grid.ofRows
private theorem box11968_3_gram8_right_eq : splitChild? row11968Orientation.signs box11968_3_gram0_right 0 0 5 6 (126192800193955) true = box11968_3_gram8_right := by decide +kernel

private def box11968_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_3_gram8_left.bind (run row11968Orientation.signs 2 0x82655362))).map Grid.toRows)
private def box11968_3_gram9_run0 : Option (Grid 12) := box11968_3_gram9_run0Rows.map Grid.ofRows
private theorem box11968_3_gram9_run0_eq : (box11968_3_gram8_left.bind (run row11968Orientation.signs 2 0x82655362)) = box11968_3_gram9_run0 := by decide +kernel

private theorem box11968_3_gram9_run : box11968_3_gram8_left.bind (run row11968Orientation.signs 2 0x82655362) = box11968_3_gram9_run0 :=
  box11968_3_gram9_run0_eq

private def box11968_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram9_run0 0 0 5 11 (-63937605559043) false).map Grid.toRows)
private def box11968_3_gram9_left : Option (Grid 12) := box11968_3_gram9_leftRows.map Grid.ofRows
private theorem box11968_3_gram9_left_eq : splitChild? row11968Orientation.signs box11968_3_gram9_run0 0 0 5 11 (-63937605559043) false = box11968_3_gram9_left := by decide +kernel

private def box11968_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram9_run0 0 0 5 11 (-63937605559043) true).map Grid.toRows)
private def box11968_3_gram9_right : Option (Grid 12) := box11968_3_gram9_rightRows.map Grid.ofRows
private theorem box11968_3_gram9_right_eq : splitChild? row11968Orientation.signs box11968_3_gram9_run0 0 0 5 11 (-63937605559043) true = box11968_3_gram9_right := by decide +kernel

private theorem box11968_3_gram10_run : box11968_3_gram9_left.bind (run row11968Orientation.signs 0 0x0) = box11968_3_gram9_left :=
  run_from_zero row11968Orientation.signs 0 box11968_3_gram9_left

private def box11968_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram9_left 0 0 5 6 (86656386907810) false).map Grid.toRows)
private def box11968_3_gram10_left : Option (Grid 12) := box11968_3_gram10_leftRows.map Grid.ofRows
private theorem box11968_3_gram10_left_eq : splitChild? row11968Orientation.signs box11968_3_gram9_left 0 0 5 6 (86656386907810) false = box11968_3_gram10_left := by decide +kernel

private def box11968_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram9_left 0 0 5 6 (86656386907810) true).map Grid.toRows)
private def box11968_3_gram10_right : Option (Grid 12) := box11968_3_gram10_rightRows.map Grid.ofRows
private theorem box11968_3_gram10_right_eq : splitChild? row11968Orientation.signs box11968_3_gram9_left 0 0 5 6 (86656386907810) true = box11968_3_gram10_right := by decide +kernel

private def box11968_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_3_gram10_left.bind (run row11968Orientation.signs 24 0x923193212130321021979172973297219321213021979286328593659783917297328732213053863286936582655362))).map Grid.toRows)
private def box11968_3_gram11_run0 : Option (Grid 12) := box11968_3_gram11_run0Rows.map Grid.ofRows
private theorem box11968_3_gram11_run0_eq : (box11968_3_gram10_left.bind (run row11968Orientation.signs 24 0x923193212130321021979172973297219321213021979286328593659783917297328732213053863286936582655362)) = box11968_3_gram11_run0 := by decide +kernel

private theorem box11968_3_gram11_run : box11968_3_gram10_left.bind (run row11968Orientation.signs 24 0x923193212130321021979172973297219321213021979286328593659783917297328732213053863286936582655362) = box11968_3_gram11_run0 :=
  box11968_3_gram11_run0_eq

def box11968_3_gram11 : Tree 12 := .close 24 0x923193212130321021979172973297219321213021979286328593659783917297328732213053863286936582655362
private theorem box11968_3_gram11_checked : box11968_3_gram11.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box11968_3_gram11_run (by decide +kernel)

private def box11968_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_3_gram10_right.bind (run row11968Orientation.signs 6 0x917297329586928693658265))).map Grid.toRows)
private def box11968_3_gram12_run0 : Option (Grid 12) := box11968_3_gram12_run0Rows.map Grid.ofRows
private theorem box11968_3_gram12_run0_eq : (box11968_3_gram10_right.bind (run row11968Orientation.signs 6 0x917297329586928693658265)) = box11968_3_gram12_run0 := by decide +kernel

private theorem box11968_3_gram12_run : box11968_3_gram10_right.bind (run row11968Orientation.signs 6 0x917297329586928693658265) = box11968_3_gram12_run0 :=
  box11968_3_gram12_run0_eq

private def box11968_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram12_run0 0 0 5 11 (-87492275760244) false).map Grid.toRows)
private def box11968_3_gram12_left : Option (Grid 12) := box11968_3_gram12_leftRows.map Grid.ofRows
private theorem box11968_3_gram12_left_eq : splitChild? row11968Orientation.signs box11968_3_gram12_run0 0 0 5 11 (-87492275760244) false = box11968_3_gram12_left := by decide +kernel

private def box11968_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram12_run0 0 0 5 11 (-87492275760244) true).map Grid.toRows)
private def box11968_3_gram12_right : Option (Grid 12) := box11968_3_gram12_rightRows.map Grid.ofRows
private theorem box11968_3_gram12_right_eq : splitChild? row11968Orientation.signs box11968_3_gram12_run0 0 0 5 11 (-87492275760244) true = box11968_3_gram12_right := by decide +kernel

private def box11968_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_3_gram12_left.bind (run row11968Orientation.signs 2 0xa7b5a2b5))).map Grid.toRows)
private def box11968_3_gram13_run0 : Option (Grid 12) := box11968_3_gram13_run0Rows.map Grid.ofRows
private theorem box11968_3_gram13_run0_eq : (box11968_3_gram12_left.bind (run row11968Orientation.signs 2 0xa7b5a2b5)) = box11968_3_gram13_run0 := by decide +kernel

private theorem box11968_3_gram13_run : box11968_3_gram12_left.bind (run row11968Orientation.signs 2 0xa7b5a2b5) = box11968_3_gram13_run0 :=
  box11968_3_gram13_run0_eq

private def box11968_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram13_run0 0 0 5 6 (106424593550882) false).map Grid.toRows)
private def box11968_3_gram13_left : Option (Grid 12) := box11968_3_gram13_leftRows.map Grid.ofRows
private theorem box11968_3_gram13_left_eq : splitChild? row11968Orientation.signs box11968_3_gram13_run0 0 0 5 6 (106424593550882) false = box11968_3_gram13_left := by decide +kernel

private def box11968_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram13_run0 0 0 5 6 (106424593550882) true).map Grid.toRows)
private def box11968_3_gram13_right : Option (Grid 12) := box11968_3_gram13_rightRows.map Grid.ofRows
private theorem box11968_3_gram13_right_eq : splitChild? row11968Orientation.signs box11968_3_gram13_run0 0 0 5 6 (106424593550882) true = box11968_3_gram13_right := by decide +kernel

private def box11968_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_3_gram13_left.bind (run row11968Orientation.signs 29 0x923193212130321021a72197a2857285a875a194978391729732213087b53285a975976593659732873295865386928632868765936582655362))).map Grid.toRows)
private def box11968_3_gram14_run0 : Option (Grid 12) := box11968_3_gram14_run0Rows.map Grid.ofRows
private theorem box11968_3_gram14_run0_eq : (box11968_3_gram13_left.bind (run row11968Orientation.signs 29 0x923193212130321021a72197a2857285a875a194978391729732213087b53285a975976593659732873295865386928632868765936582655362)) = box11968_3_gram14_run0 := by decide +kernel

private theorem box11968_3_gram14_run : box11968_3_gram13_left.bind (run row11968Orientation.signs 29 0x923193212130321021a72197a2857285a875a194978391729732213087b53285a975976593659732873295865386928632868765936582655362) = box11968_3_gram14_run0 :=
  box11968_3_gram14_run0_eq

def box11968_3_gram14 : Tree 12 := .close 29 0x923193212130321021a72197a2857285a875a194978391729732213087b53285a975976593659732873295865386928632868765936582655362
private theorem box11968_3_gram14_checked : box11968_3_gram14.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box11968_3_gram14_run (by decide +kernel)

private def box11968_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_3_gram13_right.bind (run row11968Orientation.signs 20 0xa194a97591729732936553b7b372b286b896a285b96597212130958692865376327676b597658265))).map Grid.toRows)
private def box11968_3_gram15_run0 : Option (Grid 12) := box11968_3_gram15_run0Rows.map Grid.ofRows
private theorem box11968_3_gram15_run0_eq : (box11968_3_gram13_right.bind (run row11968Orientation.signs 20 0xa194a97591729732936553b7b372b286b896a285b96597212130958692865376327676b597658265)) = box11968_3_gram15_run0 := by decide +kernel

private theorem box11968_3_gram15_run : box11968_3_gram13_right.bind (run row11968Orientation.signs 20 0xa194a97591729732936553b7b372b286b896a285b96597212130958692865376327676b597658265) = box11968_3_gram15_run0 :=
  box11968_3_gram15_run0_eq

private def box11968_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram15_run0 0 0 5 11 (-99269610860844) false).map Grid.toRows)
private def box11968_3_gram15_left : Option (Grid 12) := box11968_3_gram15_leftRows.map Grid.ofRows
private theorem box11968_3_gram15_left_eq : splitChild? row11968Orientation.signs box11968_3_gram15_run0 0 0 5 11 (-99269610860844) false = box11968_3_gram15_left := by decide +kernel

private def box11968_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram15_run0 0 0 5 11 (-99269610860844) true).map Grid.toRows)
private def box11968_3_gram15_right : Option (Grid 12) := box11968_3_gram15_rightRows.map Grid.ofRows
private theorem box11968_3_gram15_right_eq : splitChild? row11968Orientation.signs box11968_3_gram15_run0 0 0 5 11 (-99269610860844) true = box11968_3_gram15_right := by decide +kernel

private def box11968_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_3_gram15_left.bind (run row11968Orientation.signs 6 0x312021a7a286a7b5a6b5a2b5))).map Grid.toRows)
private def box11968_3_gram16_run0 : Option (Grid 12) := box11968_3_gram16_run0Rows.map Grid.ofRows
private theorem box11968_3_gram16_run0_eq : (box11968_3_gram15_left.bind (run row11968Orientation.signs 6 0x312021a7a286a7b5a6b5a2b5)) = box11968_3_gram16_run0 := by decide +kernel

private theorem box11968_3_gram16_run : box11968_3_gram15_left.bind (run row11968Orientation.signs 6 0x312021a7a286a7b5a6b5a2b5) = box11968_3_gram16_run0 :=
  box11968_3_gram16_run0_eq

def box11968_3_gram16 : Tree 12 := .close 6 0x312021a7a286a7b5a6b5a2b5
private theorem box11968_3_gram16_checked : box11968_3_gram16.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box11968_3_gram16_run (by decide +kernel)

private def box11968_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_3_gram15_right.bind (run row11968Orientation.signs 6 0x91a4a172a952a271a7b5a2b5))).map Grid.toRows)
private def box11968_3_gram17_run0 : Option (Grid 12) := box11968_3_gram17_run0Rows.map Grid.ofRows
private theorem box11968_3_gram17_run0_eq : (box11968_3_gram15_right.bind (run row11968Orientation.signs 6 0x91a4a172a952a271a7b5a2b5)) = box11968_3_gram17_run0 := by decide +kernel

private theorem box11968_3_gram17_run : box11968_3_gram15_right.bind (run row11968Orientation.signs 6 0x91a4a172a952a271a7b5a2b5) = box11968_3_gram17_run0 :=
  box11968_3_gram17_run0_eq

def box11968_3_gram17 : Tree 12 := .close 6 0x91a4a172a952a271a7b5a2b5
private theorem box11968_3_gram17_checked : box11968_3_gram17.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box11968_3_gram17_run (by decide +kernel)

def box11968_3_gram15 : Tree 12 := .split 20 0xa194a97591729732936553b7b372b286b896a285b96597212130958692865376327676b597658265 5 11 (-99269610860844) box11968_3_gram16 box11968_3_gram17
private theorem box11968_3_gram15_checked : box11968_3_gram15.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box11968_3_gram15_run box11968_3_gram15_left_eq box11968_3_gram15_right_eq box11968_3_gram16_checked box11968_3_gram17_checked

def box11968_3_gram13 : Tree 12 := .split 2 0xa7b5a2b5 5 6 (106424593550882) box11968_3_gram14 box11968_3_gram15
private theorem box11968_3_gram13_checked : box11968_3_gram13.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box11968_3_gram13_run box11968_3_gram13_left_eq box11968_3_gram13_right_eq box11968_3_gram14_checked box11968_3_gram15_checked

private def box11968_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_3_gram12_right.bind (run row11968Orientation.signs 3 0x87b587baa7b5))).map Grid.toRows)
private def box11968_3_gram18_run0 : Option (Grid 12) := box11968_3_gram18_run0Rows.map Grid.ofRows
private theorem box11968_3_gram18_run0_eq : (box11968_3_gram12_right.bind (run row11968Orientation.signs 3 0x87b587baa7b5)) = box11968_3_gram18_run0 := by decide +kernel

private theorem box11968_3_gram18_run : box11968_3_gram12_right.bind (run row11968Orientation.signs 3 0x87b587baa7b5) = box11968_3_gram18_run0 :=
  box11968_3_gram18_run0_eq

private def box11968_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram18_run0 0 0 5 6 (106424593550882) false).map Grid.toRows)
private def box11968_3_gram18_left : Option (Grid 12) := box11968_3_gram18_leftRows.map Grid.ofRows
private theorem box11968_3_gram18_left_eq : splitChild? row11968Orientation.signs box11968_3_gram18_run0 0 0 5 6 (106424593550882) false = box11968_3_gram18_left := by decide +kernel

private def box11968_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram18_run0 0 0 5 6 (106424593550882) true).map Grid.toRows)
private def box11968_3_gram18_right : Option (Grid 12) := box11968_3_gram18_rightRows.map Grid.ofRows
private theorem box11968_3_gram18_right_eq : splitChild? row11968Orientation.signs box11968_3_gram18_run0 0 0 5 6 (106424593550882) true = box11968_3_gram18_right := by decide +kernel

private def box11968_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_3_gram18_left.bind (run row11968Orientation.signs 19 0x91a4a1729172213032102197a97597832130958692863286a2b5b28572858765936582655362))).map Grid.toRows)
private def box11968_3_gram19_run0 : Option (Grid 12) := box11968_3_gram19_run0Rows.map Grid.ofRows
private theorem box11968_3_gram19_run0_eq : (box11968_3_gram18_left.bind (run row11968Orientation.signs 19 0x91a4a1729172213032102197a97597832130958692863286a2b5b28572858765936582655362)) = box11968_3_gram19_run0 := by decide +kernel

private theorem box11968_3_gram19_run : box11968_3_gram18_left.bind (run row11968Orientation.signs 19 0x91a4a1729172213032102197a97597832130958692863286a2b5b28572858765936582655362) = box11968_3_gram19_run0 :=
  box11968_3_gram19_run0_eq

def box11968_3_gram19 : Tree 12 := .close 19 0x91a4a1729172213032102197a97597832130958692863286a2b5b28572858765936582655362
private theorem box11968_3_gram19_checked : box11968_3_gram19.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box11968_3_gram19_run (by decide +kernel)

private def box11968_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_3_gram18_right.bind (run row11968Orientation.signs 25 0x91a4a1729172a952a2712130321021979785a1949172a9522130958692863276a2b57685b285a2857285a875976587658265))).map Grid.toRows)
private def box11968_3_gram20_run0 : Option (Grid 12) := box11968_3_gram20_run0Rows.map Grid.ofRows
private theorem box11968_3_gram20_run0_eq : (box11968_3_gram18_right.bind (run row11968Orientation.signs 25 0x91a4a1729172a952a2712130321021979785a1949172a9522130958692863276a2b57685b285a2857285a875976587658265)) = box11968_3_gram20_run0 := by decide +kernel

private theorem box11968_3_gram20_run : box11968_3_gram18_right.bind (run row11968Orientation.signs 25 0x91a4a1729172a952a2712130321021979785a1949172a9522130958692863276a2b57685b285a2857285a875976587658265) = box11968_3_gram20_run0 :=
  box11968_3_gram20_run0_eq

def box11968_3_gram20 : Tree 12 := .close 25 0x91a4a1729172a952a2712130321021979785a1949172a9522130958692863276a2b57685b285a2857285a875976587658265
private theorem box11968_3_gram20_checked : box11968_3_gram20.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box11968_3_gram20_run (by decide +kernel)

def box11968_3_gram18 : Tree 12 := .split 3 0x87b587baa7b5 5 6 (106424593550882) box11968_3_gram19 box11968_3_gram20
private theorem box11968_3_gram18_checked : box11968_3_gram18.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box11968_3_gram18_run box11968_3_gram18_left_eq box11968_3_gram18_right_eq box11968_3_gram19_checked box11968_3_gram20_checked

def box11968_3_gram12 : Tree 12 := .split 6 0x917297329586928693658265 5 11 (-87492275760244) box11968_3_gram13 box11968_3_gram18
private theorem box11968_3_gram12_checked : box11968_3_gram12.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box11968_3_gram12_run box11968_3_gram12_left_eq box11968_3_gram12_right_eq box11968_3_gram13_checked box11968_3_gram18_checked

def box11968_3_gram10 : Tree 12 := .split 0 0x0 5 6 (86656386907810) box11968_3_gram11 box11968_3_gram12
private theorem box11968_3_gram10_checked : box11968_3_gram10.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box11968_3_gram10_run box11968_3_gram10_left_eq box11968_3_gram10_right_eq box11968_3_gram11_checked box11968_3_gram12_checked

private def box11968_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_3_gram9_right.bind (run row11968Orientation.signs 32 0xa194a172a952a271a941213032102197a2b57285a19497839172a94121303210219787b5a975a1949783a1729172a97593659783213053a8a3b7b5a753873276a7b587b5a2b57285a8759365768353a8a3b7b5a75387a7b587b5a875b5a7a7b587b5b5a7a7b5b37287bab5a7a7b5b285))).map Grid.toRows)
private def box11968_3_gram21_run0 : Option (Grid 12) := box11968_3_gram21_run0Rows.map Grid.ofRows
private theorem box11968_3_gram21_run0_eq : (box11968_3_gram9_right.bind (run row11968Orientation.signs 32 0xa194a172a952a271a941213032102197a2b57285a19497839172a94121303210219787b5a975a1949783a1729172a97593659783213053a8a3b7b5a753873276a7b587b5a2b57285a8759365768353a8a3b7b5a75387a7b587b5a875b5a7a7b587b5b5a7a7b5b37287bab5a7a7b5b285)) = box11968_3_gram21_run0 := by decide +kernel

private def box11968_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_3_gram21_run0.bind (run row11968Orientation.signs 24 0xa194a172a952a271a941213032102197a2b57285a19497839172a94121303210219787b5a975a1949783a1729172a975))).map Grid.toRows)
private def box11968_3_gram21_run32 : Option (Grid 12) := box11968_3_gram21_run32Rows.map Grid.ofRows
private theorem box11968_3_gram21_run32_eq : (box11968_3_gram21_run0.bind (run row11968Orientation.signs 24 0xa194a172a952a271a941213032102197a2b57285a19497839172a94121303210219787b5a975a1949783a1729172a975)) = box11968_3_gram21_run32 := by decide +kernel

private theorem box11968_3_gram21_run : box11968_3_gram9_right.bind (run row11968Orientation.signs 56 0xa194a172a952a271a941213032102197a2b57285a19497839172a94121303210219787b5a975a1949783a1729172a97593659783213053a8a3b7b5a753873276a7b587b5a2b57285a8759365768353a8a3b7b5a75387a7b587b5a875b5a7a7b587b5b5a7a7b5b37287bab5a7a7b5b285) = box11968_3_gram21_run32 :=
  run_from_eq row11968Orientation.signs 32 24 0xa194a172a952a271a941213032102197a2b57285a19497839172a94121303210219787b5a975a1949783a1729172a97593659783213053a8a3b7b5a753873276a7b587b5a2b57285a8759365768353a8a3b7b5a75387a7b587b5a875b5a7a7b587b5b5a7a7b5b37287bab5a7a7b5b285 box11968_3_gram21_run0_eq (box11968_3_gram21_run32_eq)

def box11968_3_gram21 : Tree 12 := .close 56 0xa194a172a952a271a941213032102197a2b57285a19497839172a94121303210219787b5a975a1949783a1729172a97593659783213053a8a3b7b5a753873276a7b587b5a2b57285a8759365768353a8a3b7b5a75387a7b587b5a875b5a7a7b587b5b5a7a7b5b37287bab5a7a7b5b285
private theorem box11968_3_gram21_checked : box11968_3_gram21.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box11968_3_gram21_run (by decide +kernel)

def box11968_3_gram9 : Tree 12 := .split 2 0x82655362 5 11 (-63937605559043) box11968_3_gram10 box11968_3_gram21
private theorem box11968_3_gram9_checked : box11968_3_gram9.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box11968_3_gram9_run box11968_3_gram9_left_eq box11968_3_gram9_right_eq box11968_3_gram10_checked box11968_3_gram21_checked

private theorem box11968_3_gram22_run : box11968_3_gram8_right.bind (run row11968Orientation.signs 0 0x0) = box11968_3_gram8_right :=
  run_from_zero row11968Orientation.signs 0 box11968_3_gram8_right

private def box11968_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram8_right 0 0 5 11 (-63937605559043) false).map Grid.toRows)
private def box11968_3_gram22_left : Option (Grid 12) := box11968_3_gram22_leftRows.map Grid.ofRows
private theorem box11968_3_gram22_left_eq : splitChild? row11968Orientation.signs box11968_3_gram8_right 0 0 5 11 (-63937605559043) false = box11968_3_gram22_left := by decide +kernel

private def box11968_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram8_right 0 0 5 11 (-63937605559043) true).map Grid.toRows)
private def box11968_3_gram22_right : Option (Grid 12) := box11968_3_gram22_rightRows.map Grid.ofRows
private theorem box11968_3_gram22_right_eq : splitChild? row11968Orientation.signs box11968_3_gram8_right 0 0 5 11 (-63937605559043) true = box11968_3_gram22_right := by decide +kernel

private theorem box11968_3_gram23_run : box11968_3_gram22_left.bind (run row11968Orientation.signs 0 0x0) = box11968_3_gram22_left :=
  run_from_zero row11968Orientation.signs 0 box11968_3_gram22_left

private def box11968_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram22_left 0 0 5 6 (152155557540377) false).map Grid.toRows)
private def box11968_3_gram23_left : Option (Grid 12) := box11968_3_gram23_leftRows.map Grid.ofRows
private theorem box11968_3_gram23_left_eq : splitChild? row11968Orientation.signs box11968_3_gram22_left 0 0 5 6 (152155557540377) false = box11968_3_gram23_left := by decide +kernel

private def box11968_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram22_left 0 0 5 6 (152155557540377) true).map Grid.toRows)
private def box11968_3_gram23_right : Option (Grid 12) := box11968_3_gram23_rightRows.map Grid.ofRows
private theorem box11968_3_gram23_right_eq : splitChild? row11968Orientation.signs box11968_3_gram22_left 0 0 5 6 (152155557540377) true = box11968_3_gram23_right := by decide +kernel

private def box11968_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_3_gram23_left.bind (run row11968Orientation.signs 4 0x9586b28692868265))).map Grid.toRows)
private def box11968_3_gram24_run0 : Option (Grid 12) := box11968_3_gram24_run0Rows.map Grid.ofRows
private theorem box11968_3_gram24_run0_eq : (box11968_3_gram23_left.bind (run row11968Orientation.signs 4 0x9586b28692868265)) = box11968_3_gram24_run0 := by decide +kernel

private theorem box11968_3_gram24_run : box11968_3_gram23_left.bind (run row11968Orientation.signs 4 0x9586b28692868265) = box11968_3_gram24_run0 :=
  box11968_3_gram24_run0_eq

private def box11968_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram24_run0 0 0 5 11 (-87492275760244) false).map Grid.toRows)
private def box11968_3_gram24_left : Option (Grid 12) := box11968_3_gram24_leftRows.map Grid.ofRows
private theorem box11968_3_gram24_left_eq : splitChild? row11968Orientation.signs box11968_3_gram24_run0 0 0 5 11 (-87492275760244) false = box11968_3_gram24_left := by decide +kernel

private def box11968_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_3_gram24_run0 0 0 5 11 (-87492275760244) true).map Grid.toRows)
private def box11968_3_gram24_right : Option (Grid 12) := box11968_3_gram24_rightRows.map Grid.ofRows
private theorem box11968_3_gram24_right_eq : splitChild? row11968Orientation.signs box11968_3_gram24_run0 0 0 5 11 (-87492275760244) true = box11968_3_gram24_right := by decide +kernel

private def box11968_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_3_gram24_left.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_3_gram25_run0 : Option (Grid 12) := box11968_3_gram25_run0Rows.map Grid.ofRows
private theorem box11968_3_gram25_run0_eq : (box11968_3_gram24_left.bind (run row11968Orientation.signs 1 0xb065)) = box11968_3_gram25_run0 := by decide +kernel

private theorem box11968_3_gram25_run : box11968_3_gram24_left.bind (run row11968Orientation.signs 1 0xb065) = box11968_3_gram25_run0 :=
  box11968_3_gram25_run0_eq

def box11968_3_gram25 : Tree 12 := .close 1 0xb065
private theorem box11968_3_gram25_checked : box11968_3_gram25.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box11968_3_gram25_run (by decide +kernel)

private def box11968_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_3_gram24_right.bind (run row11968Orientation.signs 26 0xa3212130321021a72197a37691a4a194a952a27197857685a285a1949172978687b5213087baa3b7a9863276a7b5a6b576b5a2b5))).map Grid.toRows)
private def box11968_3_gram26_run0 : Option (Grid 12) := box11968_3_gram26_run0Rows.map Grid.ofRows
private theorem box11968_3_gram26_run0_eq : (box11968_3_gram24_right.bind (run row11968Orientation.signs 26 0xa3212130321021a72197a37691a4a194a952a27197857685a285a1949172978687b5213087baa3b7a9863276a7b5a6b576b5a2b5)) = box11968_3_gram26_run0 := by decide +kernel

private theorem box11968_3_gram26_run : box11968_3_gram24_right.bind (run row11968Orientation.signs 26 0xa3212130321021a72197a37691a4a194a952a27197857685a285a1949172978687b5213087baa3b7a9863276a7b5a6b576b5a2b5) = box11968_3_gram26_run0 :=
  box11968_3_gram26_run0_eq

def box11968_3_gram26 : Tree 12 := .close 26 0xa3212130321021a72197a37691a4a194a952a27197857685a285a1949172978687b5213087baa3b7a9863276a7b5a6b576b5a2b5
private theorem box11968_3_gram26_checked : box11968_3_gram26.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box11968_3_gram26_run (by decide +kernel)

def box11968_3_gram24 : Tree 12 := .split 4 0x9586b28692868265 5 11 (-87492275760244) box11968_3_gram25 box11968_3_gram26
private theorem box11968_3_gram24_checked : box11968_3_gram24.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram23_left = true :=
  Tree.checkToFrom_split_eq box11968_3_gram24_run box11968_3_gram24_left_eq box11968_3_gram24_right_eq box11968_3_gram25_checked box11968_3_gram26_checked

private def box11968_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_3_gram23_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_3_gram27_run0 : Option (Grid 12) := box11968_3_gram27_run0Rows.map Grid.ofRows
private theorem box11968_3_gram27_run0_eq : (box11968_3_gram23_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_3_gram27_run0 := by decide +kernel

private theorem box11968_3_gram27_run : box11968_3_gram23_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_3_gram27_run0 :=
  box11968_3_gram27_run0_eq

def box11968_3_gram27 : Tree 12 := .close 1 0xb065
private theorem box11968_3_gram27_checked : box11968_3_gram27.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram23_right = true :=
  Tree.checkToFrom_close_eq box11968_3_gram27_run (by decide +kernel)

def box11968_3_gram23 : Tree 12 := .split 0 0x0 5 6 (152155557540377) box11968_3_gram24 box11968_3_gram27
private theorem box11968_3_gram23_checked : box11968_3_gram23.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram22_left = true :=
  Tree.checkToFrom_split_eq box11968_3_gram23_run box11968_3_gram23_left_eq box11968_3_gram23_right_eq box11968_3_gram24_checked box11968_3_gram27_checked

private def box11968_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_3_gram22_right.bind (run row11968Orientation.signs 32 0xa162a27161a7219771a697869286827687b5a6b57685728597658265a19491726172213065b8b5a7a986978682763276a7b587b5a6b57685a875b5a7a7b587b587ba65b8b5a7a7b5))).map Grid.toRows)
private def box11968_3_gram28_run0 : Option (Grid 12) := box11968_3_gram28_run0Rows.map Grid.ofRows
private theorem box11968_3_gram28_run0_eq : (box11968_3_gram22_right.bind (run row11968Orientation.signs 32 0xa162a27161a7219771a697869286827687b5a6b57685728597658265a19491726172213065b8b5a7a986978682763276a7b587b5a6b57685a875b5a7a7b587b587ba65b8b5a7a7b5)) = box11968_3_gram28_run0 := by decide +kernel

private def box11968_3_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_3_gram28_run0.bind (run row11968Orientation.signs 4 0xa162a27161a72197))).map Grid.toRows)
private def box11968_3_gram28_run32 : Option (Grid 12) := box11968_3_gram28_run32Rows.map Grid.ofRows
private theorem box11968_3_gram28_run32_eq : (box11968_3_gram28_run0.bind (run row11968Orientation.signs 4 0xa162a27161a72197)) = box11968_3_gram28_run32 := by decide +kernel

private theorem box11968_3_gram28_run : box11968_3_gram22_right.bind (run row11968Orientation.signs 36 0xa162a27161a7219771a697869286827687b5a6b57685728597658265a19491726172213065b8b5a7a986978682763276a7b587b5a6b57685a875b5a7a7b587b587ba65b8b5a7a7b5) = box11968_3_gram28_run32 :=
  run_from_eq row11968Orientation.signs 32 4 0xa162a27161a7219771a697869286827687b5a6b57685728597658265a19491726172213065b8b5a7a986978682763276a7b587b5a6b57685a875b5a7a7b587b587ba65b8b5a7a7b5 box11968_3_gram28_run0_eq (box11968_3_gram28_run32_eq)

def box11968_3_gram28 : Tree 12 := .close 36 0xa162a27161a7219771a697869286827687b5a6b57685728597658265a19491726172213065b8b5a7a986978682763276a7b587b5a6b57685a875b5a7a7b587b587ba65b8b5a7a7b5
private theorem box11968_3_gram28_checked : box11968_3_gram28.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box11968_3_gram28_run (by decide +kernel)

def box11968_3_gram22 : Tree 12 := .split 0 0x0 5 11 (-63937605559043) box11968_3_gram23 box11968_3_gram28
private theorem box11968_3_gram22_checked : box11968_3_gram22.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box11968_3_gram22_run box11968_3_gram22_left_eq box11968_3_gram22_right_eq box11968_3_gram23_checked box11968_3_gram28_checked

def box11968_3_gram8 : Tree 12 := .split 0 0x0 5 6 (126192800193955) box11968_3_gram9 box11968_3_gram22
private theorem box11968_3_gram8_checked : box11968_3_gram8.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box11968_3_gram8_run box11968_3_gram8_left_eq box11968_3_gram8_right_eq box11968_3_gram9_checked box11968_3_gram22_checked

def box11968_3_gram0 : Tree 12 := .split 6 0x61736592b372976232702130 5 11 (-111046945961444) box11968_3_gram1 box11968_3_gram8
private theorem box11968_3_gram0_checked : box11968_3_gram0.checkToFrom row11968Orientation.signs (fun _ => false) box11968_3_start = true :=
  Tree.checkToFrom_split_eq box11968_3_gram0_run box11968_3_gram0_left_eq box11968_3_gram0_right_eq box11968_3_gram1_checked box11968_3_gram8_checked

def box11968_3 : CoherenceTree 12 := .box box11968_3_gram0

theorem box11968_3_checked : box11968_3.withAngles row11968Pattern row11968Orientation.signs row11968Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11968Pattern) (s := row11968Orientation.signs) (cuts := row11968Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11968_3_gram0)
    box11968_3_start_eq box11968_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
