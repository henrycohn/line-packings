module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11302Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11302Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11302 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11302_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11302Pattern row11302Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box11302_9_start : Option (Grid 12) := box11302_9_startRows.map Grid.ofRows
private theorem box11302_9_start_eq : (some (angleStart row11302Pattern row11302Cuts (207112806300908, 207482242207841))) = box11302_9_start := by decide +kernel

private def box11302_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_9_start.bind (run row11302Orientation.signs 4 0x3210925465422140))).map Grid.toRows)
private def box11302_9_gram0_run0 : Option (Grid 12) := box11302_9_gram0_run0Rows.map Grid.ofRows
private theorem box11302_9_gram0_run0_eq : (box11302_9_start.bind (run row11302Orientation.signs 4 0x3210925465422140)) = box11302_9_gram0_run0 := by decide +kernel

private theorem box11302_9_gram0_run : box11302_9_start.bind (run row11302Orientation.signs 4 0x3210925465422140) = box11302_9_gram0_run0 :=
  box11302_9_gram0_run0_eq

private def box11302_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_9_gram0_run0 0 0 3 6 (113567028078271) false).map Grid.toRows)
private def box11302_9_gram0_left : Option (Grid 12) := box11302_9_gram0_leftRows.map Grid.ofRows
private theorem box11302_9_gram0_left_eq : splitChild? row11302Orientation.signs box11302_9_gram0_run0 0 0 3 6 (113567028078271) false = box11302_9_gram0_left := by decide +kernel

private def box11302_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_9_gram0_run0 0 0 3 6 (113567028078271) true).map Grid.toRows)
private def box11302_9_gram0_right : Option (Grid 12) := box11302_9_gram0_rightRows.map Grid.ofRows
private theorem box11302_9_gram0_right_eq : splitChild? row11302Orientation.signs box11302_9_gram0_run0 0 0 3 6 (113567028078271) true = box11302_9_gram0_right := by decide +kernel

private def box11302_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_9_gram0_left.bind (run row11302Orientation.signs 1 0x5362))).map Grid.toRows)
private def box11302_9_gram1_run0 : Option (Grid 12) := box11302_9_gram1_run0Rows.map Grid.ofRows
private theorem box11302_9_gram1_run0_eq : (box11302_9_gram0_left.bind (run row11302Orientation.signs 1 0x5362)) = box11302_9_gram1_run0 := by decide +kernel

private theorem box11302_9_gram1_run : box11302_9_gram0_left.bind (run row11302Orientation.signs 1 0x5362) = box11302_9_gram1_run0 :=
  box11302_9_gram1_run0_eq

private def box11302_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_9_gram1_run0 0 0 3 4 (103172542534525) false).map Grid.toRows)
private def box11302_9_gram1_left : Option (Grid 12) := box11302_9_gram1_leftRows.map Grid.ofRows
private theorem box11302_9_gram1_left_eq : splitChild? row11302Orientation.signs box11302_9_gram1_run0 0 0 3 4 (103172542534525) false = box11302_9_gram1_left := by decide +kernel

private def box11302_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_9_gram1_run0 0 0 3 4 (103172542534525) true).map Grid.toRows)
private def box11302_9_gram1_right : Option (Grid 12) := box11302_9_gram1_rightRows.map Grid.ofRows
private theorem box11302_9_gram1_right_eq : splitChild? row11302Orientation.signs box11302_9_gram1_run0 0 0 3 4 (103172542534525) true = box11302_9_gram1_right := by decide +kernel

private def box11302_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_9_gram1_left.bind (run row11302Orientation.signs 2 0x21404031))).map Grid.toRows)
private def box11302_9_gram2_run0 : Option (Grid 12) := box11302_9_gram2_run0Rows.map Grid.ofRows
private theorem box11302_9_gram2_run0_eq : (box11302_9_gram1_left.bind (run row11302Orientation.signs 2 0x21404031)) = box11302_9_gram2_run0 := by decide +kernel

private theorem box11302_9_gram2_run : box11302_9_gram1_left.bind (run row11302Orientation.signs 2 0x21404031) = box11302_9_gram2_run0 :=
  box11302_9_gram2_run0_eq

private def box11302_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_9_gram2_run0 0 0 3 6 (68442217470092) false).map Grid.toRows)
private def box11302_9_gram2_left : Option (Grid 12) := box11302_9_gram2_leftRows.map Grid.ofRows
private theorem box11302_9_gram2_left_eq : splitChild? row11302Orientation.signs box11302_9_gram2_run0 0 0 3 6 (68442217470092) false = box11302_9_gram2_left := by decide +kernel

private def box11302_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_9_gram2_run0 0 0 3 6 (68442217470092) true).map Grid.toRows)
private def box11302_9_gram2_right : Option (Grid 12) := box11302_9_gram2_rightRows.map Grid.ofRows
private theorem box11302_9_gram2_right_eq : splitChild? row11302Orientation.signs box11302_9_gram2_run0 0 0 3 6 (68442217470092) true = box11302_9_gram2_right := by decide +kernel

private def box11302_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_9_gram2_left.bind (run row11302Orientation.signs 8 0x53988295854084319364816350626031))).map Grid.toRows)
private def box11302_9_gram3_run0 : Option (Grid 12) := box11302_9_gram3_run0Rows.map Grid.ofRows
private theorem box11302_9_gram3_run0_eq : (box11302_9_gram2_left.bind (run row11302Orientation.signs 8 0x53988295854084319364816350626031)) = box11302_9_gram3_run0 := by decide +kernel

private theorem box11302_9_gram3_run : box11302_9_gram2_left.bind (run row11302Orientation.signs 8 0x53988295854084319364816350626031) = box11302_9_gram3_run0 :=
  box11302_9_gram3_run0_eq

private def box11302_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_9_gram3_run0 0 0 3 4 (63244974698219) false).map Grid.toRows)
private def box11302_9_gram3_left : Option (Grid 12) := box11302_9_gram3_leftRows.map Grid.ofRows
private theorem box11302_9_gram3_left_eq : splitChild? row11302Orientation.signs box11302_9_gram3_run0 0 0 3 4 (63244974698219) false = box11302_9_gram3_left := by decide +kernel

private def box11302_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_9_gram3_run0 0 0 3 4 (63244974698219) true).map Grid.toRows)
private def box11302_9_gram3_right : Option (Grid 12) := box11302_9_gram3_rightRows.map Grid.ofRows
private theorem box11302_9_gram3_right_eq : splitChild? row11302Orientation.signs box11302_9_gram3_run0 0 0 3 4 (63244974698219) true = box11302_9_gram3_right := by decide +kernel

private def box11302_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_9_gram3_left.bind (run row11302Orientation.signs 8 0x32103284218482548463854353428431))).map Grid.toRows)
private def box11302_9_gram4_run0 : Option (Grid 12) := box11302_9_gram4_run0Rows.map Grid.ofRows
private theorem box11302_9_gram4_run0_eq : (box11302_9_gram3_left.bind (run row11302Orientation.signs 8 0x32103284218482548463854353428431)) = box11302_9_gram4_run0 := by decide +kernel

private theorem box11302_9_gram4_run : box11302_9_gram3_left.bind (run row11302Orientation.signs 8 0x32103284218482548463854353428431) = box11302_9_gram4_run0 :=
  box11302_9_gram4_run0_eq

def box11302_9_gram4 : Tree 12 := .close 8 0x32103284218482548463854353428431
private theorem box11302_9_gram4_checked : box11302_9_gram4.checkToFrom row11302Orientation.signs (fun _ => false) box11302_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box11302_9_gram4_run (by decide +kernel)

private def box11302_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_9_gram3_right.bind (run row11302Orientation.signs 14 0x50848564805465835042804154808450854053405398936450424031))).map Grid.toRows)
private def box11302_9_gram5_run0 : Option (Grid 12) := box11302_9_gram5_run0Rows.map Grid.ofRows
private theorem box11302_9_gram5_run0_eq : (box11302_9_gram3_right.bind (run row11302Orientation.signs 14 0x50848564805465835042804154808450854053405398936450424031)) = box11302_9_gram5_run0 := by decide +kernel

private theorem box11302_9_gram5_run : box11302_9_gram3_right.bind (run row11302Orientation.signs 14 0x50848564805465835042804154808450854053405398936450424031) = box11302_9_gram5_run0 :=
  box11302_9_gram5_run0_eq

def box11302_9_gram5 : Tree 12 := .close 14 0x50848564805465835042804154808450854053405398936450424031
private theorem box11302_9_gram5_checked : box11302_9_gram5.checkToFrom row11302Orientation.signs (fun _ => false) box11302_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box11302_9_gram5_run (by decide +kernel)

def box11302_9_gram3 : Tree 12 := .split 8 0x53988295854084319364816350626031 3 4 (63244974698219) box11302_9_gram4 box11302_9_gram5
private theorem box11302_9_gram3_checked : box11302_9_gram3.checkToFrom row11302Orientation.signs (fun _ => false) box11302_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box11302_9_gram3_run box11302_9_gram3_left_eq box11302_9_gram3_right_eq box11302_9_gram4_checked box11302_9_gram5_checked

private theorem box11302_9_gram6_run : box11302_9_gram2_right.bind (run row11302Orientation.signs 0 0x0) = box11302_9_gram2_right :=
  run_from_zero row11302Orientation.signs 0 box11302_9_gram2_right

private def box11302_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_9_gram2_right 0 0 3 4 (63244974698219) false).map Grid.toRows)
private def box11302_9_gram6_left : Option (Grid 12) := box11302_9_gram6_leftRows.map Grid.ofRows
private theorem box11302_9_gram6_left_eq : splitChild? row11302Orientation.signs box11302_9_gram2_right 0 0 3 4 (63244974698219) false = box11302_9_gram6_left := by decide +kernel

private def box11302_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_9_gram2_right 0 0 3 4 (63244974698219) true).map Grid.toRows)
private def box11302_9_gram6_right : Option (Grid 12) := box11302_9_gram6_rightRows.map Grid.ofRows
private theorem box11302_9_gram6_right_eq : splitChild? row11302Orientation.signs box11302_9_gram2_right 0 0 3 4 (63244974698219) true = box11302_9_gram6_right := by decide +kernel

private def box11302_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_9_gram6_left.bind (run row11302Orientation.signs 5 0x82308540324050424031))).map Grid.toRows)
private def box11302_9_gram7_run0 : Option (Grid 12) := box11302_9_gram7_run0Rows.map Grid.ofRows
private theorem box11302_9_gram7_run0_eq : (box11302_9_gram6_left.bind (run row11302Orientation.signs 5 0x82308540324050424031)) = box11302_9_gram7_run0 := by decide +kernel

private theorem box11302_9_gram7_run : box11302_9_gram6_left.bind (run row11302Orientation.signs 5 0x82308540324050424031) = box11302_9_gram7_run0 :=
  box11302_9_gram7_run0_eq

private def box11302_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_9_gram7_run0 0 0 3 6 (91004622774181) false).map Grid.toRows)
private def box11302_9_gram7_left : Option (Grid 12) := box11302_9_gram7_leftRows.map Grid.ofRows
private theorem box11302_9_gram7_left_eq : splitChild? row11302Orientation.signs box11302_9_gram7_run0 0 0 3 6 (91004622774181) false = box11302_9_gram7_left := by decide +kernel

private def box11302_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_9_gram7_run0 0 0 3 6 (91004622774181) true).map Grid.toRows)
private def box11302_9_gram7_right : Option (Grid 12) := box11302_9_gram7_rightRows.map Grid.ofRows
private theorem box11302_9_gram7_right_eq : splitChild? row11302Orientation.signs box11302_9_gram7_run0 0 0 3 6 (91004622774181) true = box11302_9_gram7_right := by decide +kernel

private def box11302_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_9_gram7_left.bind (run row11302Orientation.signs 7 0x5432326121303254534253989364))).map Grid.toRows)
private def box11302_9_gram8_run0 : Option (Grid 12) := box11302_9_gram8_run0Rows.map Grid.ofRows
private theorem box11302_9_gram8_run0_eq : (box11302_9_gram7_left.bind (run row11302Orientation.signs 7 0x5432326121303254534253989364)) = box11302_9_gram8_run0 := by decide +kernel

private theorem box11302_9_gram8_run : box11302_9_gram7_left.bind (run row11302Orientation.signs 7 0x5432326121303254534253989364) = box11302_9_gram8_run0 :=
  box11302_9_gram8_run0_eq

def box11302_9_gram8 : Tree 12 := .close 7 0x5432326121303254534253989364
private theorem box11302_9_gram8_checked : box11302_9_gram8.checkToFrom row11302Orientation.signs (fun _ => false) box11302_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box11302_9_gram8_run (by decide +kernel)

private def box11302_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_9_gram7_right.bind (run row11302Orientation.signs 25 0x3254539885422130829532545342924121303210916282619241213032108231213032102130325491435398936481635342))).map Grid.toRows)
private def box11302_9_gram9_run0 : Option (Grid 12) := box11302_9_gram9_run0Rows.map Grid.ofRows
private theorem box11302_9_gram9_run0_eq : (box11302_9_gram7_right.bind (run row11302Orientation.signs 25 0x3254539885422130829532545342924121303210916282619241213032108231213032102130325491435398936481635342)) = box11302_9_gram9_run0 := by decide +kernel

private theorem box11302_9_gram9_run : box11302_9_gram7_right.bind (run row11302Orientation.signs 25 0x3254539885422130829532545342924121303210916282619241213032108231213032102130325491435398936481635342) = box11302_9_gram9_run0 :=
  box11302_9_gram9_run0_eq

private def box11302_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_9_gram9_run0 0 0 3 4 (43281190780066) false).map Grid.toRows)
private def box11302_9_gram9_left : Option (Grid 12) := box11302_9_gram9_leftRows.map Grid.ofRows
private theorem box11302_9_gram9_left_eq : splitChild? row11302Orientation.signs box11302_9_gram9_run0 0 0 3 4 (43281190780066) false = box11302_9_gram9_left := by decide +kernel

private def box11302_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_9_gram9_run0 0 0 3 4 (43281190780066) true).map Grid.toRows)
private def box11302_9_gram9_right : Option (Grid 12) := box11302_9_gram9_rightRows.map Grid.ofRows
private theorem box11302_9_gram9_right_eq : splitChild? row11302Orientation.signs box11302_9_gram9_run0 0 0 3 4 (43281190780066) true = box11302_9_gram9_right := by decide +kernel

private def box11302_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_9_gram9_left.bind (run row11302Orientation.signs 3 0x543253989364))).map Grid.toRows)
private def box11302_9_gram10_run0 : Option (Grid 12) := box11302_9_gram10_run0Rows.map Grid.ofRows
private theorem box11302_9_gram10_run0_eq : (box11302_9_gram9_left.bind (run row11302Orientation.signs 3 0x543253989364)) = box11302_9_gram10_run0 := by decide +kernel

private theorem box11302_9_gram10_run : box11302_9_gram9_left.bind (run row11302Orientation.signs 3 0x543253989364) = box11302_9_gram10_run0 :=
  box11302_9_gram10_run0_eq

def box11302_9_gram10 : Tree 12 := .close 3 0x543253989364
private theorem box11302_9_gram10_checked : box11302_9_gram10.checkToFrom row11302Orientation.signs (fun _ => false) box11302_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box11302_9_gram10_run (by decide +kernel)

private def box11302_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_9_gram9_right.bind (run row11302Orientation.signs 6 0x403232414231403121303210))).map Grid.toRows)
private def box11302_9_gram11_run0 : Option (Grid 12) := box11302_9_gram11_run0Rows.map Grid.ofRows
private theorem box11302_9_gram11_run0_eq : (box11302_9_gram9_right.bind (run row11302Orientation.signs 6 0x403232414231403121303210)) = box11302_9_gram11_run0 := by decide +kernel

private theorem box11302_9_gram11_run : box11302_9_gram9_right.bind (run row11302Orientation.signs 6 0x403232414231403121303210) = box11302_9_gram11_run0 :=
  box11302_9_gram11_run0_eq

def box11302_9_gram11 : Tree 12 := .close 6 0x403232414231403121303210
private theorem box11302_9_gram11_checked : box11302_9_gram11.checkToFrom row11302Orientation.signs (fun _ => false) box11302_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box11302_9_gram11_run (by decide +kernel)

def box11302_9_gram9 : Tree 12 := .split 25 0x3254539885422130829532545342924121303210916282619241213032108231213032102130325491435398936481635342 3 4 (43281190780066) box11302_9_gram10 box11302_9_gram11
private theorem box11302_9_gram9_checked : box11302_9_gram9.checkToFrom row11302Orientation.signs (fun _ => false) box11302_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box11302_9_gram9_run box11302_9_gram9_left_eq box11302_9_gram9_right_eq box11302_9_gram10_checked box11302_9_gram11_checked

def box11302_9_gram7 : Tree 12 := .split 5 0x82308540324050424031 3 6 (91004622774181) box11302_9_gram8 box11302_9_gram9
private theorem box11302_9_gram7_checked : box11302_9_gram7.checkToFrom row11302Orientation.signs (fun _ => false) box11302_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box11302_9_gram7_run box11302_9_gram7_left_eq box11302_9_gram7_right_eq box11302_9_gram8_checked box11302_9_gram9_checked

private def box11302_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_9_gram6_right.bind (run row11302Orientation.signs 11 0x42808240823082959243845085403240936450424031))).map Grid.toRows)
private def box11302_9_gram12_run0 : Option (Grid 12) := box11302_9_gram12_run0Rows.map Grid.ofRows
private theorem box11302_9_gram12_run0_eq : (box11302_9_gram6_right.bind (run row11302Orientation.signs 11 0x42808240823082959243845085403240936450424031)) = box11302_9_gram12_run0 := by decide +kernel

private theorem box11302_9_gram12_run : box11302_9_gram6_right.bind (run row11302Orientation.signs 11 0x42808240823082959243845085403240936450424031) = box11302_9_gram12_run0 :=
  box11302_9_gram12_run0_eq

def box11302_9_gram12 : Tree 12 := .close 11 0x42808240823082959243845085403240936450424031
private theorem box11302_9_gram12_checked : box11302_9_gram12.checkToFrom row11302Orientation.signs (fun _ => false) box11302_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box11302_9_gram12_run (by decide +kernel)

def box11302_9_gram6 : Tree 12 := .split 0 0x0 3 4 (63244974698219) box11302_9_gram7 box11302_9_gram12
private theorem box11302_9_gram6_checked : box11302_9_gram6.checkToFrom row11302Orientation.signs (fun _ => false) box11302_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box11302_9_gram6_run box11302_9_gram6_left_eq box11302_9_gram6_right_eq box11302_9_gram7_checked box11302_9_gram12_checked

def box11302_9_gram2 : Tree 12 := .split 2 0x21404031 3 6 (68442217470092) box11302_9_gram3 box11302_9_gram6
private theorem box11302_9_gram2_checked : box11302_9_gram2.checkToFrom row11302Orientation.signs (fun _ => false) box11302_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box11302_9_gram2_run box11302_9_gram2_left_eq box11302_9_gram2_right_eq box11302_9_gram3_checked box11302_9_gram6_checked

private def box11302_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_9_gram1_right.bind (run row11302Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11302_9_gram13_run0 : Option (Grid 12) := box11302_9_gram13_run0Rows.map Grid.ofRows
private theorem box11302_9_gram13_run0_eq : (box11302_9_gram1_right.bind (run row11302Orientation.signs 1 0x3041)) = box11302_9_gram13_run0 := by decide +kernel

private theorem box11302_9_gram13_run : box11302_9_gram1_right.bind (run row11302Orientation.signs 1 0x3041) = box11302_9_gram13_run0 :=
  box11302_9_gram13_run0_eq

def box11302_9_gram13 : Tree 12 := .close 1 0x3041
private theorem box11302_9_gram13_checked : box11302_9_gram13.checkToFrom row11302Orientation.signs (fun _ => false) box11302_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box11302_9_gram13_run (by decide +kernel)

def box11302_9_gram1 : Tree 12 := .split 1 0x5362 3 4 (103172542534525) box11302_9_gram2 box11302_9_gram13
private theorem box11302_9_gram1_checked : box11302_9_gram1.checkToFrom row11302Orientation.signs (fun _ => false) box11302_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box11302_9_gram1_run box11302_9_gram1_left_eq box11302_9_gram1_right_eq box11302_9_gram2_checked box11302_9_gram13_checked

private def box11302_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_9_gram0_right.bind (run row11302Orientation.signs 1 0x4362))).map Grid.toRows)
private def box11302_9_gram14_run0 : Option (Grid 12) := box11302_9_gram14_run0Rows.map Grid.ofRows
private theorem box11302_9_gram14_run0_eq : (box11302_9_gram0_right.bind (run row11302Orientation.signs 1 0x4362)) = box11302_9_gram14_run0 := by decide +kernel

private theorem box11302_9_gram14_run : box11302_9_gram0_right.bind (run row11302Orientation.signs 1 0x4362) = box11302_9_gram14_run0 :=
  box11302_9_gram14_run0_eq

private def box11302_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_9_gram14_run0 0 0 3 4 (75233259064505) false).map Grid.toRows)
private def box11302_9_gram14_left : Option (Grid 12) := box11302_9_gram14_leftRows.map Grid.ofRows
private theorem box11302_9_gram14_left_eq : splitChild? row11302Orientation.signs box11302_9_gram14_run0 0 0 3 4 (75233259064505) false = box11302_9_gram14_left := by decide +kernel

private def box11302_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_9_gram14_run0 0 0 3 4 (75233259064505) true).map Grid.toRows)
private def box11302_9_gram14_right : Option (Grid 12) := box11302_9_gram14_rightRows.map Grid.ofRows
private theorem box11302_9_gram14_right_eq : splitChild? row11302Orientation.signs box11302_9_gram14_run0 0 0 3 4 (75233259064505) true = box11302_9_gram14_right := by decide +kernel

private def box11302_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_9_gram14_left.bind (run row11302Orientation.signs 4 0x5320639450424031))).map Grid.toRows)
private def box11302_9_gram15_run0 : Option (Grid 12) := box11302_9_gram15_run0Rows.map Grid.ofRows
private theorem box11302_9_gram15_run0_eq : (box11302_9_gram14_left.bind (run row11302Orientation.signs 4 0x5320639450424031)) = box11302_9_gram15_run0 := by decide +kernel

private theorem box11302_9_gram15_run : box11302_9_gram14_left.bind (run row11302Orientation.signs 4 0x5320639450424031) = box11302_9_gram15_run0 :=
  box11302_9_gram15_run0_eq

private def box11302_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_9_gram15_run0 0 0 3 6 (141665200439990) false).map Grid.toRows)
private def box11302_9_gram15_left : Option (Grid 12) := box11302_9_gram15_leftRows.map Grid.ofRows
private theorem box11302_9_gram15_left_eq : splitChild? row11302Orientation.signs box11302_9_gram15_run0 0 0 3 6 (141665200439990) false = box11302_9_gram15_left := by decide +kernel

private def box11302_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_9_gram15_run0 0 0 3 6 (141665200439990) true).map Grid.toRows)
private def box11302_9_gram15_right : Option (Grid 12) := box11302_9_gram15_rightRows.map Grid.ofRows
private theorem box11302_9_gram15_right_eq : splitChild? row11302Orientation.signs box11302_9_gram15_run0 0 0 3 6 (141665200439990) true = box11302_9_gram15_right := by decide +kernel

private theorem box11302_9_gram16_run : box11302_9_gram15_left.bind (run row11302Orientation.signs 0 0x0) = box11302_9_gram15_left :=
  run_from_zero row11302Orientation.signs 0 box11302_9_gram15_left

private def box11302_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_9_gram15_left 0 0 3 4 (49275332963209) false).map Grid.toRows)
private def box11302_9_gram16_left : Option (Grid 12) := box11302_9_gram16_leftRows.map Grid.ofRows
private theorem box11302_9_gram16_left_eq : splitChild? row11302Orientation.signs box11302_9_gram15_left 0 0 3 4 (49275332963209) false = box11302_9_gram16_left := by decide +kernel

private def box11302_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_9_gram15_left 0 0 3 4 (49275332963209) true).map Grid.toRows)
private def box11302_9_gram16_right : Option (Grid 12) := box11302_9_gram16_rightRows.map Grid.ofRows
private theorem box11302_9_gram16_right_eq : splitChild? row11302Orientation.signs box11302_9_gram15_left 0 0 3 4 (49275332963209) true = box11302_9_gram16_right := by decide +kernel

private def box11302_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_9_gram16_left.bind (run row11302Orientation.signs 9 0x829590839243854032409364504284314031))).map Grid.toRows)
private def box11302_9_gram17_run0 : Option (Grid 12) := box11302_9_gram17_run0Rows.map Grid.ofRows
private theorem box11302_9_gram17_run0_eq : (box11302_9_gram16_left.bind (run row11302Orientation.signs 9 0x829590839243854032409364504284314031)) = box11302_9_gram17_run0 := by decide +kernel

private theorem box11302_9_gram17_run : box11302_9_gram16_left.bind (run row11302Orientation.signs 9 0x829590839243854032409364504284314031) = box11302_9_gram17_run0 :=
  box11302_9_gram17_run0_eq

private def box11302_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_9_gram17_run0 0 0 3 6 (127616114259130) false).map Grid.toRows)
private def box11302_9_gram17_left : Option (Grid 12) := box11302_9_gram17_leftRows.map Grid.ofRows
private theorem box11302_9_gram17_left_eq : splitChild? row11302Orientation.signs box11302_9_gram17_run0 0 0 3 6 (127616114259130) false = box11302_9_gram17_left := by decide +kernel

private def box11302_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_9_gram17_run0 0 0 3 6 (127616114259130) true).map Grid.toRows)
private def box11302_9_gram17_right : Option (Grid 12) := box11302_9_gram17_rightRows.map Grid.ofRows
private theorem box11302_9_gram17_right_eq : splitChild? row11302Orientation.signs box11302_9_gram17_run0 0 0 3 6 (127616114259130) true = box11302_9_gram17_right := by decide +kernel

private def box11302_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_9_gram17_left.bind (run row11302Orientation.signs 32 0x84508420509842968295928540859084508480545483406384538543824360829062534260328421849021303210829532544063845390628542534260328261213032106082603282618231213032549043539893648163))).map Grid.toRows)
private def box11302_9_gram18_run0 : Option (Grid 12) := box11302_9_gram18_run0Rows.map Grid.ofRows
private theorem box11302_9_gram18_run0_eq : (box11302_9_gram17_left.bind (run row11302Orientation.signs 32 0x84508420509842968295928540859084508480545483406384538543824360829062534260328421849021303210829532544063845390628542534260328261213032106082603282618231213032549043539893648163)) = box11302_9_gram18_run0 := by decide +kernel

private def box11302_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_9_gram18_run0.bind (run row11302Orientation.signs 12 0x845084205098429682959285408590845084805454834063))).map Grid.toRows)
private def box11302_9_gram18_run32 : Option (Grid 12) := box11302_9_gram18_run32Rows.map Grid.ofRows
private theorem box11302_9_gram18_run32_eq : (box11302_9_gram18_run0.bind (run row11302Orientation.signs 12 0x845084205098429682959285408590845084805454834063)) = box11302_9_gram18_run32 := by decide +kernel

private theorem box11302_9_gram18_run : box11302_9_gram17_left.bind (run row11302Orientation.signs 44 0x84508420509842968295928540859084508480545483406384538543824360829062534260328421849021303210829532544063845390628542534260328261213032106082603282618231213032549043539893648163) = box11302_9_gram18_run32 :=
  run_from_eq row11302Orientation.signs 32 12 0x84508420509842968295928540859084508480545483406384538543824360829062534260328421849021303210829532544063845390628542534260328261213032106082603282618231213032549043539893648163 box11302_9_gram18_run0_eq (box11302_9_gram18_run32_eq)

def box11302_9_gram18 : Tree 12 := .close 44 0x84508420509842968295928540859084508480545483406384538543824360829062534260328421849021303210829532544063845390628542534260328261213032106082603282618231213032549043539893648163
private theorem box11302_9_gram18_checked : box11302_9_gram18.checkToFrom row11302Orientation.signs (fun _ => false) box11302_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box11302_9_gram18_run (by decide +kernel)

private def box11302_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_9_gram17_right.bind (run row11302Orientation.signs 32 0x845084208295809554839052405253425042842185908490213032105098829542639062823185602130321065439043608253428261823121305398936432646083846381636031))).map Grid.toRows)
private def box11302_9_gram19_run0 : Option (Grid 12) := box11302_9_gram19_run0Rows.map Grid.ofRows
private theorem box11302_9_gram19_run0_eq : (box11302_9_gram17_right.bind (run row11302Orientation.signs 32 0x845084208295809554839052405253425042842185908490213032105098829542639062823185602130321065439043608253428261823121305398936432646083846381636031)) = box11302_9_gram19_run0 := by decide +kernel

private def box11302_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_9_gram19_run0.bind (run row11302Orientation.signs 4 0x8450842082958095))).map Grid.toRows)
private def box11302_9_gram19_run32 : Option (Grid 12) := box11302_9_gram19_run32Rows.map Grid.ofRows
private theorem box11302_9_gram19_run32_eq : (box11302_9_gram19_run0.bind (run row11302Orientation.signs 4 0x8450842082958095)) = box11302_9_gram19_run32 := by decide +kernel

private theorem box11302_9_gram19_run : box11302_9_gram17_right.bind (run row11302Orientation.signs 36 0x845084208295809554839052405253425042842185908490213032105098829542639062823185602130321065439043608253428261823121305398936432646083846381636031) = box11302_9_gram19_run32 :=
  run_from_eq row11302Orientation.signs 32 4 0x845084208295809554839052405253425042842185908490213032105098829542639062823185602130321065439043608253428261823121305398936432646083846381636031 box11302_9_gram19_run0_eq (box11302_9_gram19_run32_eq)

def box11302_9_gram19 : Tree 12 := .close 36 0x845084208295809554839052405253425042842185908490213032105098829542639062823185602130321065439043608253428261823121305398936432646083846381636031
private theorem box11302_9_gram19_checked : box11302_9_gram19.checkToFrom row11302Orientation.signs (fun _ => false) box11302_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box11302_9_gram19_run (by decide +kernel)

def box11302_9_gram17 : Tree 12 := .split 9 0x829590839243854032409364504284314031 3 6 (127616114259130) box11302_9_gram18 box11302_9_gram19
private theorem box11302_9_gram17_checked : box11302_9_gram17.checkToFrom row11302Orientation.signs (fun _ => false) box11302_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box11302_9_gram17_run box11302_9_gram17_left_eq box11302_9_gram17_right_eq box11302_9_gram18_checked box11302_9_gram19_checked

private def box11302_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_9_gram16_right.bind (run row11302Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11302_9_gram20_run0 : Option (Grid 12) := box11302_9_gram20_run0Rows.map Grid.ofRows
private theorem box11302_9_gram20_run0_eq : (box11302_9_gram16_right.bind (run row11302Orientation.signs 3 0x432032644031)) = box11302_9_gram20_run0 := by decide +kernel

private theorem box11302_9_gram20_run : box11302_9_gram16_right.bind (run row11302Orientation.signs 3 0x432032644031) = box11302_9_gram20_run0 :=
  box11302_9_gram20_run0_eq

def box11302_9_gram20 : Tree 12 := .close 3 0x432032644031
private theorem box11302_9_gram20_checked : box11302_9_gram20.checkToFrom row11302Orientation.signs (fun _ => false) box11302_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box11302_9_gram20_run (by decide +kernel)

def box11302_9_gram16 : Tree 12 := .split 0 0x0 3 4 (49275332963209) box11302_9_gram17 box11302_9_gram20
private theorem box11302_9_gram16_checked : box11302_9_gram16.checkToFrom row11302Orientation.signs (fun _ => false) box11302_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box11302_9_gram16_run box11302_9_gram16_left_eq box11302_9_gram16_right_eq box11302_9_gram17_checked box11302_9_gram20_checked

private def box11302_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_9_gram15_right.bind (run row11302Orientation.signs 18 0x845282418421213032108295854292418241823185402130321032648463916381632163))).map Grid.toRows)
private def box11302_9_gram21_run0 : Option (Grid 12) := box11302_9_gram21_run0Rows.map Grid.ofRows
private theorem box11302_9_gram21_run0_eq : (box11302_9_gram15_right.bind (run row11302Orientation.signs 18 0x845282418421213032108295854292418241823185402130321032648463916381632163)) = box11302_9_gram21_run0 := by decide +kernel

private theorem box11302_9_gram21_run : box11302_9_gram15_right.bind (run row11302Orientation.signs 18 0x845282418421213032108295854292418241823185402130321032648463916381632163) = box11302_9_gram21_run0 :=
  box11302_9_gram21_run0_eq

def box11302_9_gram21 : Tree 12 := .close 18 0x845282418421213032108295854292418241823185402130321032648463916381632163
private theorem box11302_9_gram21_checked : box11302_9_gram21.checkToFrom row11302Orientation.signs (fun _ => false) box11302_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box11302_9_gram21_run (by decide +kernel)

def box11302_9_gram15 : Tree 12 := .split 4 0x5320639450424031 3 6 (141665200439990) box11302_9_gram16 box11302_9_gram21
private theorem box11302_9_gram15_checked : box11302_9_gram15.checkToFrom row11302Orientation.signs (fun _ => false) box11302_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box11302_9_gram15_run box11302_9_gram15_left_eq box11302_9_gram15_right_eq box11302_9_gram16_checked box11302_9_gram21_checked

private def box11302_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_9_gram14_right.bind (run row11302Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11302_9_gram22_run0 : Option (Grid 12) := box11302_9_gram22_run0Rows.map Grid.ofRows
private theorem box11302_9_gram22_run0_eq : (box11302_9_gram14_right.bind (run row11302Orientation.signs 2 0x31203264)) = box11302_9_gram22_run0 := by decide +kernel

private theorem box11302_9_gram22_run : box11302_9_gram14_right.bind (run row11302Orientation.signs 2 0x31203264) = box11302_9_gram22_run0 :=
  box11302_9_gram22_run0_eq

def box11302_9_gram22 : Tree 12 := .close 2 0x31203264
private theorem box11302_9_gram22_checked : box11302_9_gram22.checkToFrom row11302Orientation.signs (fun _ => false) box11302_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box11302_9_gram22_run (by decide +kernel)

def box11302_9_gram14 : Tree 12 := .split 1 0x4362 3 4 (75233259064505) box11302_9_gram15 box11302_9_gram22
private theorem box11302_9_gram14_checked : box11302_9_gram14.checkToFrom row11302Orientation.signs (fun _ => false) box11302_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box11302_9_gram14_run box11302_9_gram14_left_eq box11302_9_gram14_right_eq box11302_9_gram15_checked box11302_9_gram22_checked

def box11302_9_gram0 : Tree 12 := .split 4 0x3210925465422140 3 6 (113567028078271) box11302_9_gram1 box11302_9_gram14
private theorem box11302_9_gram0_checked : box11302_9_gram0.checkToFrom row11302Orientation.signs (fun _ => false) box11302_9_start = true :=
  Tree.checkToFrom_split_eq box11302_9_gram0_run box11302_9_gram0_left_eq box11302_9_gram0_right_eq box11302_9_gram1_checked box11302_9_gram14_checked

def box11302_9 : CoherenceTree 12 := .box box11302_9_gram0

theorem box11302_9_checked : box11302_9.withAngles row11302Pattern row11302Orientation.signs row11302Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11302Pattern) (s := row11302Orientation.signs) (cuts := row11302Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11302_9_gram0)
    box11302_9_start_eq box11302_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
