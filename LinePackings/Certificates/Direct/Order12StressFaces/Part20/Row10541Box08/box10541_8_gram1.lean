module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box08.Bounds

/-! # Gram checks for row 10541 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10541_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram0_left.bind (run row10541Orientation.signs 5 0x40314380431040314380))).map Grid.toRows)
private def box10541_8_gram1_run0 : Option (Grid 12) := box10541_8_gram1_run0Rows.map Grid.ofRows
private theorem box10541_8_gram1_run0_eq : (box10541_8_gram0_left.bind (run row10541Orientation.signs 5 0x40314380431040314380)) = box10541_8_gram1_run0 := by decide +kernel

private theorem box10541_8_gram1_run : box10541_8_gram0_left.bind (run row10541Orientation.signs 5 0x40314380431040314380) = box10541_8_gram1_run0 :=
  box10541_8_gram1_run0_eq

private def box10541_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram1_run0 0 0 4 6 (-114671920349500) false).map Grid.toRows)
private def box10541_8_gram1_left : Option (Grid 12) := box10541_8_gram1_leftRows.map Grid.ofRows
private theorem box10541_8_gram1_left_eq : splitChild? row10541Orientation.signs box10541_8_gram1_run0 0 0 4 6 (-114671920349500) false = box10541_8_gram1_left := by decide +kernel

private def box10541_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram1_run0 0 0 4 6 (-114671920349500) true).map Grid.toRows)
private def box10541_8_gram1_right : Option (Grid 12) := box10541_8_gram1_rightRows.map Grid.ofRows
private theorem box10541_8_gram1_right_eq : splitChild? row10541Orientation.signs box10541_8_gram1_run0 0 0 4 6 (-114671920349500) true = box10541_8_gram1_right := by decide +kernel

private theorem box10541_8_gram2_run : box10541_8_gram1_left.bind (run row10541Orientation.signs 0 0x0) = box10541_8_gram1_left :=
  run_from_zero row10541Orientation.signs 0 box10541_8_gram1_left

private def box10541_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram1_left 0 0 3 4 (94565613716769) false).map Grid.toRows)
private def box10541_8_gram2_left : Option (Grid 12) := box10541_8_gram2_leftRows.map Grid.ofRows
private theorem box10541_8_gram2_left_eq : splitChild? row10541Orientation.signs box10541_8_gram1_left 0 0 3 4 (94565613716769) false = box10541_8_gram2_left := by decide +kernel

private def box10541_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram1_left 0 0 3 4 (94565613716769) true).map Grid.toRows)
private def box10541_8_gram2_right : Option (Grid 12) := box10541_8_gram2_rightRows.map Grid.ofRows
private theorem box10541_8_gram2_right_eq : splitChild? row10541Orientation.signs box10541_8_gram1_left 0 0 3 4 (94565613716769) true = box10541_8_gram2_right := by decide +kernel

private def box10541_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram2_left.bind (run row10541Orientation.signs 7 0x4031438040314380934190414031))).map Grid.toRows)
private def box10541_8_gram3_run0 : Option (Grid 12) := box10541_8_gram3_run0Rows.map Grid.ofRows
private theorem box10541_8_gram3_run0_eq : (box10541_8_gram2_left.bind (run row10541Orientation.signs 7 0x4031438040314380934190414031)) = box10541_8_gram3_run0 := by decide +kernel

private theorem box10541_8_gram3_run : box10541_8_gram2_left.bind (run row10541Orientation.signs 7 0x4031438040314380934190414031) = box10541_8_gram3_run0 :=
  box10541_8_gram3_run0_eq

private def box10541_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram3_run0 0 0 3 6 (68451477373796) false).map Grid.toRows)
private def box10541_8_gram3_left : Option (Grid 12) := box10541_8_gram3_leftRows.map Grid.ofRows
private theorem box10541_8_gram3_left_eq : splitChild? row10541Orientation.signs box10541_8_gram3_run0 0 0 3 6 (68451477373796) false = box10541_8_gram3_left := by decide +kernel

private def box10541_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram3_run0 0 0 3 6 (68451477373796) true).map Grid.toRows)
private def box10541_8_gram3_right : Option (Grid 12) := box10541_8_gram3_rightRows.map Grid.ofRows
private theorem box10541_8_gram3_right_eq : splitChild? row10541Orientation.signs box10541_8_gram3_run0 0 0 3 6 (68451477373796) true = box10541_8_gram3_right := by decide +kernel

private def box10541_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram3_left.bind (run row10541Orientation.signs 1 0x6173))).map Grid.toRows)
private def box10541_8_gram4_run0 : Option (Grid 12) := box10541_8_gram4_run0Rows.map Grid.ofRows
private theorem box10541_8_gram4_run0_eq : (box10541_8_gram3_left.bind (run row10541Orientation.signs 1 0x6173)) = box10541_8_gram4_run0 := by decide +kernel

private theorem box10541_8_gram4_run : box10541_8_gram3_left.bind (run row10541Orientation.signs 1 0x6173) = box10541_8_gram4_run0 :=
  box10541_8_gram4_run0_eq

private def box10541_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram4_run0 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box10541_8_gram4_left : Option (Grid 12) := box10541_8_gram4_leftRows.map Grid.ofRows
private theorem box10541_8_gram4_left_eq : splitChild? row10541Orientation.signs box10541_8_gram4_run0 0 0 4 6 (-160892363325204) false = box10541_8_gram4_left := by decide +kernel

private def box10541_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram4_run0 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box10541_8_gram4_right : Option (Grid 12) := box10541_8_gram4_rightRows.map Grid.ofRows
private theorem box10541_8_gram4_right_eq : splitChild? row10541Orientation.signs box10541_8_gram4_run0 0 0 4 6 (-160892363325204) true = box10541_8_gram4_right := by decide +kernel

private def box10541_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram4_left.bind (run row10541Orientation.signs 4 0x869498a4a964a694))).map Grid.toRows)
private def box10541_8_gram5_run0 : Option (Grid 12) := box10541_8_gram5_run0Rows.map Grid.ofRows
private theorem box10541_8_gram5_run0_eq : (box10541_8_gram4_left.bind (run row10541Orientation.signs 4 0x869498a4a964a694)) = box10541_8_gram5_run0 := by decide +kernel

private theorem box10541_8_gram5_run : box10541_8_gram4_left.bind (run row10541Orientation.signs 4 0x869498a4a964a694) = box10541_8_gram5_run0 :=
  box10541_8_gram5_run0_eq

private def box10541_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram5_run0 0 0 3 4 (71353858593527) false).map Grid.toRows)
private def box10541_8_gram5_left : Option (Grid 12) := box10541_8_gram5_leftRows.map Grid.ofRows
private theorem box10541_8_gram5_left_eq : splitChild? row10541Orientation.signs box10541_8_gram5_run0 0 0 3 4 (71353858593527) false = box10541_8_gram5_left := by decide +kernel

private def box10541_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram5_run0 0 0 3 4 (71353858593527) true).map Grid.toRows)
private def box10541_8_gram5_right : Option (Grid 12) := box10541_8_gram5_rightRows.map Grid.ofRows
private theorem box10541_8_gram5_right_eq : splitChild? row10541Orientation.signs box10541_8_gram5_run0 0 0 3 4 (71353858593527) true = box10541_8_gram5_right := by decide +kernel

private def box10541_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram5_left.bind (run row10541Orientation.signs 9 0x439693769764936474304083706360439341))).map Grid.toRows)
private def box10541_8_gram6_run0 : Option (Grid 12) := box10541_8_gram6_run0Rows.map Grid.ofRows
private theorem box10541_8_gram6_run0_eq : (box10541_8_gram5_left.bind (run row10541Orientation.signs 9 0x439693769764936474304083706360439341)) = box10541_8_gram6_run0 := by decide +kernel

private theorem box10541_8_gram6_run : box10541_8_gram5_left.bind (run row10541Orientation.signs 9 0x439693769764936474304083706360439341) = box10541_8_gram6_run0 :=
  box10541_8_gram6_run0_eq

def box10541_8_gram6 : Tree 12 := .close 9 0x439693769764936474304083706360439341
private theorem box10541_8_gram6_checked : box10541_8_gram6.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box10541_8_gram6_run (by decide +kernel)

private def box10541_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram5_right.bind (run row10541Orientation.signs 2 0x81434031))).map Grid.toRows)
private def box10541_8_gram7_run0 : Option (Grid 12) := box10541_8_gram7_run0Rows.map Grid.ofRows
private theorem box10541_8_gram7_run0_eq : (box10541_8_gram5_right.bind (run row10541Orientation.signs 2 0x81434031)) = box10541_8_gram7_run0 := by decide +kernel

private theorem box10541_8_gram7_run : box10541_8_gram5_right.bind (run row10541Orientation.signs 2 0x81434031) = box10541_8_gram7_run0 :=
  box10541_8_gram7_run0_eq

private def box10541_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram7_run0 0 0 3 6 (45341255885944) false).map Grid.toRows)
private def box10541_8_gram7_left : Option (Grid 12) := box10541_8_gram7_leftRows.map Grid.ofRows
private theorem box10541_8_gram7_left_eq : splitChild? row10541Orientation.signs box10541_8_gram7_run0 0 0 3 6 (45341255885944) false = box10541_8_gram7_left := by decide +kernel

private def box10541_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram7_run0 0 0 3 6 (45341255885944) true).map Grid.toRows)
private def box10541_8_gram7_right : Option (Grid 12) := box10541_8_gram7_rightRows.map Grid.ofRows
private theorem box10541_8_gram7_right_eq : splitChild? row10541Orientation.signs box10541_8_gram7_run0 0 0 3 6 (45341255885944) true = box10541_8_gram7_right := by decide +kernel

private def box10541_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram7_left.bind (run row10541Orientation.signs 9 0x106361436341643161306183867360436032))).map Grid.toRows)
private def box10541_8_gram8_run0 : Option (Grid 12) := box10541_8_gram8_run0Rows.map Grid.ofRows
private theorem box10541_8_gram8_run0_eq : (box10541_8_gram7_left.bind (run row10541Orientation.signs 9 0x106361436341643161306183867360436032)) = box10541_8_gram8_run0 := by decide +kernel

private theorem box10541_8_gram8_run : box10541_8_gram7_left.bind (run row10541Orientation.signs 9 0x106361436341643161306183867360436032) = box10541_8_gram8_run0 :=
  box10541_8_gram8_run0_eq

def box10541_8_gram8 : Tree 12 := .close 9 0x106361436341643161306183867360436032
private theorem box10541_8_gram8_checked : box10541_8_gram8.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box10541_8_gram8_run (by decide +kernel)

private def box10541_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram7_right.bind (run row10541Orientation.signs 16 0x6394936464939362927121307263326060323260976460323260743070636043))).map Grid.toRows)
private def box10541_8_gram9_run0 : Option (Grid 12) := box10541_8_gram9_run0Rows.map Grid.ofRows
private theorem box10541_8_gram9_run0_eq : (box10541_8_gram7_right.bind (run row10541Orientation.signs 16 0x6394936464939362927121307263326060323260976460323260743070636043)) = box10541_8_gram9_run0 := by decide +kernel

private theorem box10541_8_gram9_run : box10541_8_gram7_right.bind (run row10541Orientation.signs 16 0x6394936464939362927121307263326060323260976460323260743070636043) = box10541_8_gram9_run0 :=
  box10541_8_gram9_run0_eq

def box10541_8_gram9 : Tree 12 := .close 16 0x6394936464939362927121307263326060323260976460323260743070636043
private theorem box10541_8_gram9_checked : box10541_8_gram9.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box10541_8_gram9_run (by decide +kernel)

def box10541_8_gram7 : Tree 12 := .split 2 0x81434031 3 6 (45341255885944) box10541_8_gram8 box10541_8_gram9
private theorem box10541_8_gram7_checked : box10541_8_gram7.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box10541_8_gram7_run box10541_8_gram7_left_eq box10541_8_gram7_right_eq box10541_8_gram8_checked box10541_8_gram9_checked

def box10541_8_gram5 : Tree 12 := .split 4 0x869498a4a964a694 3 4 (71353858593527) box10541_8_gram6 box10541_8_gram7
private theorem box10541_8_gram5_checked : box10541_8_gram5.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box10541_8_gram5_run box10541_8_gram5_left_eq box10541_8_gram5_right_eq box10541_8_gram6_checked box10541_8_gram7_checked

private def box10541_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram4_right.bind (run row10541Orientation.signs 6 0x937697647263743070636043))).map Grid.toRows)
private def box10541_8_gram10_run0 : Option (Grid 12) := box10541_8_gram10_run0Rows.map Grid.ofRows
private theorem box10541_8_gram10_run0_eq : (box10541_8_gram4_right.bind (run row10541Orientation.signs 6 0x937697647263743070636043)) = box10541_8_gram10_run0 := by decide +kernel

private theorem box10541_8_gram10_run : box10541_8_gram4_right.bind (run row10541Orientation.signs 6 0x937697647263743070636043) = box10541_8_gram10_run0 :=
  box10541_8_gram10_run0_eq

private def box10541_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram10_run0 0 0 3 4 (71353858593527) false).map Grid.toRows)
private def box10541_8_gram10_left : Option (Grid 12) := box10541_8_gram10_leftRows.map Grid.ofRows
private theorem box10541_8_gram10_left_eq : splitChild? row10541Orientation.signs box10541_8_gram10_run0 0 0 3 4 (71353858593527) false = box10541_8_gram10_left := by decide +kernel

private def box10541_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram10_run0 0 0 3 4 (71353858593527) true).map Grid.toRows)
private def box10541_8_gram10_right : Option (Grid 12) := box10541_8_gram10_rightRows.map Grid.ofRows
private theorem box10541_8_gram10_right_eq : splitChild? row10541Orientation.signs box10541_8_gram10_run0 0 0 3 4 (71353858593527) true = box10541_8_gram10_right := by decide +kernel

private def box10541_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram10_left.bind (run row10541Orientation.signs 7 0x4396937663949764936493417430))).map Grid.toRows)
private def box10541_8_gram11_run0 : Option (Grid 12) := box10541_8_gram11_run0Rows.map Grid.ofRows
private theorem box10541_8_gram11_run0_eq : (box10541_8_gram10_left.bind (run row10541Orientation.signs 7 0x4396937663949764936493417430)) = box10541_8_gram11_run0 := by decide +kernel

private theorem box10541_8_gram11_run : box10541_8_gram10_left.bind (run row10541Orientation.signs 7 0x4396937663949764936493417430) = box10541_8_gram11_run0 :=
  box10541_8_gram11_run0_eq

def box10541_8_gram11 : Tree 12 := .close 7 0x4396937663949764936493417430
private theorem box10541_8_gram11_checked : box10541_8_gram11.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box10541_8_gram11_run (by decide +kernel)

private def box10541_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram10_right.bind (run row10541Orientation.signs 12 0x649393629271976132406140421042766043403174302130))).map Grid.toRows)
private def box10541_8_gram12_run0 : Option (Grid 12) := box10541_8_gram12_run0Rows.map Grid.ofRows
private theorem box10541_8_gram12_run0_eq : (box10541_8_gram10_right.bind (run row10541Orientation.signs 12 0x649393629271976132406140421042766043403174302130)) = box10541_8_gram12_run0 := by decide +kernel

private theorem box10541_8_gram12_run : box10541_8_gram10_right.bind (run row10541Orientation.signs 12 0x649393629271976132406140421042766043403174302130) = box10541_8_gram12_run0 :=
  box10541_8_gram12_run0_eq

def box10541_8_gram12 : Tree 12 := .close 12 0x649393629271976132406140421042766043403174302130
private theorem box10541_8_gram12_checked : box10541_8_gram12.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box10541_8_gram12_run (by decide +kernel)

def box10541_8_gram10 : Tree 12 := .split 6 0x937697647263743070636043 3 4 (71353858593527) box10541_8_gram11 box10541_8_gram12
private theorem box10541_8_gram10_checked : box10541_8_gram10.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box10541_8_gram10_run box10541_8_gram10_left_eq box10541_8_gram10_right_eq box10541_8_gram11_checked box10541_8_gram12_checked

def box10541_8_gram4 : Tree 12 := .split 1 0x6173 4 6 (-160892363325204) box10541_8_gram5 box10541_8_gram10
private theorem box10541_8_gram4_checked : box10541_8_gram4.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box10541_8_gram4_run box10541_8_gram4_left_eq box10541_8_gram4_right_eq box10541_8_gram5_checked box10541_8_gram10_checked

private theorem box10541_8_gram13_run : box10541_8_gram3_right.bind (run row10541Orientation.signs 0 0x0) = box10541_8_gram3_right :=
  run_from_zero row10541Orientation.signs 0 box10541_8_gram3_right

private def box10541_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram3_right 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box10541_8_gram13_left : Option (Grid 12) := box10541_8_gram13_leftRows.map Grid.ofRows
private theorem box10541_8_gram13_left_eq : splitChild? row10541Orientation.signs box10541_8_gram3_right 0 0 4 6 (-160892363325204) false = box10541_8_gram13_left := by decide +kernel

private def box10541_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram3_right 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box10541_8_gram13_right : Option (Grid 12) := box10541_8_gram13_rightRows.map Grid.ofRows
private theorem box10541_8_gram13_right_eq : splitChild? row10541Orientation.signs box10541_8_gram3_right 0 0 4 6 (-160892363325204) true = box10541_8_gram13_right := by decide +kernel

private def box10541_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram13_left.bind (run row10541Orientation.signs 1 0x7496))).map Grid.toRows)
private def box10541_8_gram14_run0 : Option (Grid 12) := box10541_8_gram14_run0Rows.map Grid.ofRows
private theorem box10541_8_gram14_run0_eq : (box10541_8_gram13_left.bind (run row10541Orientation.signs 1 0x7496)) = box10541_8_gram14_run0 := by decide +kernel

private theorem box10541_8_gram14_run : box10541_8_gram13_left.bind (run row10541Orientation.signs 1 0x7496) = box10541_8_gram14_run0 :=
  box10541_8_gram14_run0_eq

private def box10541_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram14_run0 0 0 3 4 (71353858593527) false).map Grid.toRows)
private def box10541_8_gram14_left : Option (Grid 12) := box10541_8_gram14_leftRows.map Grid.ofRows
private theorem box10541_8_gram14_left_eq : splitChild? row10541Orientation.signs box10541_8_gram14_run0 0 0 3 4 (71353858593527) false = box10541_8_gram14_left := by decide +kernel

private def box10541_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram14_run0 0 0 3 4 (71353858593527) true).map Grid.toRows)
private def box10541_8_gram14_right : Option (Grid 12) := box10541_8_gram14_rightRows.map Grid.ofRows
private theorem box10541_8_gram14_right_eq : splitChild? row10541Orientation.signs box10541_8_gram14_run0 0 0 3 4 (71353858593527) true = box10541_8_gram14_right := by decide +kernel

private def box10541_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram14_left.bind (run row10541Orientation.signs 6 0x803181434380408380439341))).map Grid.toRows)
private def box10541_8_gram15_run0 : Option (Grid 12) := box10541_8_gram15_run0Rows.map Grid.ofRows
private theorem box10541_8_gram15_run0_eq : (box10541_8_gram14_left.bind (run row10541Orientation.signs 6 0x803181434380408380439341)) = box10541_8_gram15_run0 := by decide +kernel

private theorem box10541_8_gram15_run : box10541_8_gram14_left.bind (run row10541Orientation.signs 6 0x803181434380408380439341) = box10541_8_gram15_run0 :=
  box10541_8_gram15_run0_eq

private def box10541_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram15_run0 0 0 3 6 (91561698861648) false).map Grid.toRows)
private def box10541_8_gram15_left : Option (Grid 12) := box10541_8_gram15_leftRows.map Grid.ofRows
private theorem box10541_8_gram15_left_eq : splitChild? row10541Orientation.signs box10541_8_gram15_run0 0 0 3 6 (91561698861648) false = box10541_8_gram15_left := by decide +kernel

private def box10541_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram15_run0 0 0 3 6 (91561698861648) true).map Grid.toRows)
private def box10541_8_gram15_right : Option (Grid 12) := box10541_8_gram15_rightRows.map Grid.ofRows
private theorem box10541_8_gram15_right_eq : splitChild? row10541Orientation.signs box10541_8_gram15_run0 0 0 3 6 (91561698861648) true = box10541_8_gram15_right := by decide +kernel

private def box10541_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram15_left.bind (run row10541Orientation.signs 12 0x926393629271976121309764726332607430613070636043))).map Grid.toRows)
private def box10541_8_gram16_run0 : Option (Grid 12) := box10541_8_gram16_run0Rows.map Grid.ofRows
private theorem box10541_8_gram16_run0_eq : (box10541_8_gram15_left.bind (run row10541Orientation.signs 12 0x926393629271976121309764726332607430613070636043)) = box10541_8_gram16_run0 := by decide +kernel

private theorem box10541_8_gram16_run : box10541_8_gram15_left.bind (run row10541Orientation.signs 12 0x926393629271976121309764726332607430613070636043) = box10541_8_gram16_run0 :=
  box10541_8_gram16_run0_eq

def box10541_8_gram16 : Tree 12 := .close 12 0x926393629271976121309764726332607430613070636043
private theorem box10541_8_gram16_checked : box10541_8_gram16.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box10541_8_gram16_run (by decide +kernel)

private def box10541_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram15_right.bind (run row10541Orientation.signs 4 0x7430726370634380))).map Grid.toRows)
private def box10541_8_gram17_run0 : Option (Grid 12) := box10541_8_gram17_run0Rows.map Grid.ofRows
private theorem box10541_8_gram17_run0_eq : (box10541_8_gram15_right.bind (run row10541Orientation.signs 4 0x7430726370634380)) = box10541_8_gram17_run0 := by decide +kernel

private theorem box10541_8_gram17_run : box10541_8_gram15_right.bind (run row10541Orientation.signs 4 0x7430726370634380) = box10541_8_gram17_run0 :=
  box10541_8_gram17_run0_eq

private def box10541_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram17_run0 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box10541_8_gram17_left : Option (Grid 12) := box10541_8_gram17_leftRows.map Grid.ofRows
private theorem box10541_8_gram17_left_eq : splitChild? row10541Orientation.signs box10541_8_gram17_run0 0 0 4 6 (-184002584813056) false = box10541_8_gram17_left := by decide +kernel

private def box10541_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram17_run0 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box10541_8_gram17_right : Option (Grid 12) := box10541_8_gram17_rightRows.map Grid.ofRows
private theorem box10541_8_gram17_right_eq : splitChild? row10541Orientation.signs box10541_8_gram17_run0 0 0 4 6 (-184002584813056) true = box10541_8_gram17_right := by decide +kernel

private def box10541_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram17_left.bind (run row10541Orientation.signs 17 0x926392439362927197613240429661a4a194a964976492717496a694976442636143))).map Grid.toRows)
private def box10541_8_gram18_run0 : Option (Grid 12) := box10541_8_gram18_run0Rows.map Grid.ofRows
private theorem box10541_8_gram18_run0_eq : (box10541_8_gram17_left.bind (run row10541Orientation.signs 17 0x926392439362927197613240429661a4a194a964976492717496a694976442636143)) = box10541_8_gram18_run0 := by decide +kernel

private theorem box10541_8_gram18_run : box10541_8_gram17_left.bind (run row10541Orientation.signs 17 0x926392439362927197613240429661a4a194a964976492717496a694976442636143) = box10541_8_gram18_run0 :=
  box10541_8_gram18_run0_eq

def box10541_8_gram18 : Tree 12 := .close 17 0x926392439362927197613240429661a4a194a964976492717496a694976442636143
private theorem box10541_8_gram18_checked : box10541_8_gram18.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box10541_8_gram18_run (by decide +kernel)

private def box10541_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram17_right.bind (run row10541Orientation.signs 4 0x9376976493647463))).map Grid.toRows)
private def box10541_8_gram19_run0 : Option (Grid 12) := box10541_8_gram19_run0Rows.map Grid.ofRows
private theorem box10541_8_gram19_run0_eq : (box10541_8_gram17_right.bind (run row10541Orientation.signs 4 0x9376976493647463)) = box10541_8_gram19_run0 := by decide +kernel

private theorem box10541_8_gram19_run : box10541_8_gram17_right.bind (run row10541Orientation.signs 4 0x9376976493647463) = box10541_8_gram19_run0 :=
  box10541_8_gram19_run0_eq

def box10541_8_gram19 : Tree 12 := .close 4 0x9376976493647463
private theorem box10541_8_gram19_checked : box10541_8_gram19.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box10541_8_gram19_run (by decide +kernel)

def box10541_8_gram17 : Tree 12 := .split 4 0x7430726370634380 4 6 (-184002584813056) box10541_8_gram18 box10541_8_gram19
private theorem box10541_8_gram17_checked : box10541_8_gram17.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box10541_8_gram17_run box10541_8_gram17_left_eq box10541_8_gram17_right_eq box10541_8_gram18_checked box10541_8_gram19_checked

def box10541_8_gram15 : Tree 12 := .split 6 0x803181434380408380439341 3 6 (91561698861648) box10541_8_gram16 box10541_8_gram17
private theorem box10541_8_gram15_checked : box10541_8_gram15.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box10541_8_gram15_run box10541_8_gram15_left_eq box10541_8_gram15_right_eq box10541_8_gram16_checked box10541_8_gram17_checked

private def box10541_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram14_right.bind (run row10541Orientation.signs 3 0x814340317430))).map Grid.toRows)
private def box10541_8_gram20_run0 : Option (Grid 12) := box10541_8_gram20_run0Rows.map Grid.ofRows
private theorem box10541_8_gram20_run0_eq : (box10541_8_gram14_right.bind (run row10541Orientation.signs 3 0x814340317430)) = box10541_8_gram20_run0 := by decide +kernel

private theorem box10541_8_gram20_run : box10541_8_gram14_right.bind (run row10541Orientation.signs 3 0x814340317430) = box10541_8_gram20_run0 :=
  box10541_8_gram20_run0_eq

private def box10541_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram20_run0 0 0 3 6 (91561698861648) false).map Grid.toRows)
private def box10541_8_gram20_left : Option (Grid 12) := box10541_8_gram20_leftRows.map Grid.ofRows
private theorem box10541_8_gram20_left_eq : splitChild? row10541Orientation.signs box10541_8_gram20_run0 0 0 3 6 (91561698861648) false = box10541_8_gram20_left := by decide +kernel

private def box10541_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram20_run0 0 0 3 6 (91561698861648) true).map Grid.toRows)
private def box10541_8_gram20_right : Option (Grid 12) := box10541_8_gram20_rightRows.map Grid.ofRows
private theorem box10541_8_gram20_right_eq : splitChild? row10541Orientation.signs box10541_8_gram20_run0 0 0 3 6 (91561698861648) true = box10541_8_gram20_right := by decide +kernel

private def box10541_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram20_left.bind (run row10541Orientation.signs 1 0x7263))).map Grid.toRows)
private def box10541_8_gram21_run0 : Option (Grid 12) := box10541_8_gram21_run0Rows.map Grid.ofRows
private theorem box10541_8_gram21_run0_eq : (box10541_8_gram20_left.bind (run row10541Orientation.signs 1 0x7263)) = box10541_8_gram21_run0 := by decide +kernel

private theorem box10541_8_gram21_run : box10541_8_gram20_left.bind (run row10541Orientation.signs 1 0x7263) = box10541_8_gram21_run0 :=
  box10541_8_gram21_run0_eq

private def box10541_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram21_run0 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box10541_8_gram21_left : Option (Grid 12) := box10541_8_gram21_leftRows.map Grid.ofRows
private theorem box10541_8_gram21_left_eq : splitChild? row10541Orientation.signs box10541_8_gram21_run0 0 0 4 6 (-184002584813056) false = box10541_8_gram21_left := by decide +kernel

private def box10541_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram21_run0 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box10541_8_gram21_right : Option (Grid 12) := box10541_8_gram21_rightRows.map Grid.ofRows
private theorem box10541_8_gram21_right_eq : splitChild? row10541Orientation.signs box10541_8_gram21_run0 0 0 4 6 (-184002584813056) true = box10541_8_gram21_right := by decide +kernel

private def box10541_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram21_left.bind (run row10541Orientation.signs 28 0x9263924393629271976172613240429661a49384a6936183927197619831937661a48694a1949384a9649764749698a4a6946194a964a643))).map Grid.toRows)
private def box10541_8_gram22_run0 : Option (Grid 12) := box10541_8_gram22_run0Rows.map Grid.ofRows
private theorem box10541_8_gram22_run0_eq : (box10541_8_gram21_left.bind (run row10541Orientation.signs 28 0x9263924393629271976172613240429661a49384a6936183927197619831937661a48694a1949384a9649764749698a4a6946194a964a643)) = box10541_8_gram22_run0 := by decide +kernel

private theorem box10541_8_gram22_run : box10541_8_gram21_left.bind (run row10541Orientation.signs 28 0x9263924393629271976172613240429661a49384a6936183927197619831937661a48694a1949384a9649764749698a4a6946194a964a643) = box10541_8_gram22_run0 :=
  box10541_8_gram22_run0_eq

def box10541_8_gram22 : Tree 12 := .close 28 0x9263924393629271976172613240429661a49384a6936183927197619831937661a48694a1949384a9649764749698a4a6946194a964a643
private theorem box10541_8_gram22_checked : box10541_8_gram22.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box10541_8_gram22_run (by decide +kernel)

private def box10541_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram21_right.bind (run row10541Orientation.signs 9 0x639493649362927197613260613097646043))).map Grid.toRows)
private def box10541_8_gram23_run0 : Option (Grid 12) := box10541_8_gram23_run0Rows.map Grid.ofRows
private theorem box10541_8_gram23_run0_eq : (box10541_8_gram21_right.bind (run row10541Orientation.signs 9 0x639493649362927197613260613097646043)) = box10541_8_gram23_run0 := by decide +kernel

private theorem box10541_8_gram23_run : box10541_8_gram21_right.bind (run row10541Orientation.signs 9 0x639493649362927197613260613097646043) = box10541_8_gram23_run0 :=
  box10541_8_gram23_run0_eq

def box10541_8_gram23 : Tree 12 := .close 9 0x639493649362927197613260613097646043
private theorem box10541_8_gram23_checked : box10541_8_gram23.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box10541_8_gram23_run (by decide +kernel)

def box10541_8_gram21 : Tree 12 := .split 1 0x7263 4 6 (-184002584813056) box10541_8_gram22 box10541_8_gram23
private theorem box10541_8_gram21_checked : box10541_8_gram21.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box10541_8_gram21_run box10541_8_gram21_left_eq box10541_8_gram21_right_eq box10541_8_gram22_checked box10541_8_gram23_checked

private def box10541_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram20_right.bind (run row10541Orientation.signs 3 0x743072637063))).map Grid.toRows)
private def box10541_8_gram24_run0 : Option (Grid 12) := box10541_8_gram24_run0Rows.map Grid.ofRows
private theorem box10541_8_gram24_run0_eq : (box10541_8_gram20_right.bind (run row10541Orientation.signs 3 0x743072637063)) = box10541_8_gram24_run0 := by decide +kernel

private theorem box10541_8_gram24_run : box10541_8_gram20_right.bind (run row10541Orientation.signs 3 0x743072637063) = box10541_8_gram24_run0 :=
  box10541_8_gram24_run0_eq

private def box10541_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram24_run0 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box10541_8_gram24_left : Option (Grid 12) := box10541_8_gram24_leftRows.map Grid.ofRows
private theorem box10541_8_gram24_left_eq : splitChild? row10541Orientation.signs box10541_8_gram24_run0 0 0 4 6 (-184002584813056) false = box10541_8_gram24_left := by decide +kernel

private def box10541_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram24_run0 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box10541_8_gram24_right : Option (Grid 12) := box10541_8_gram24_rightRows.map Grid.ofRows
private theorem box10541_8_gram24_right_eq : splitChild? row10541Orientation.signs box10541_8_gram24_run0 0 0 4 6 (-184002584813056) true = box10541_8_gram24_right := by decide +kernel

private def box10541_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram24_left.bind (run row10541Orientation.signs 14 0x84909840809490849062603232404296927198a4a96497647496a694))).map Grid.toRows)
private def box10541_8_gram25_run0 : Option (Grid 12) := box10541_8_gram25_run0Rows.map Grid.ofRows
private theorem box10541_8_gram25_run0_eq : (box10541_8_gram24_left.bind (run row10541Orientation.signs 14 0x84909840809490849062603232404296927198a4a96497647496a694)) = box10541_8_gram25_run0 := by decide +kernel

private theorem box10541_8_gram25_run : box10541_8_gram24_left.bind (run row10541Orientation.signs 14 0x84909840809490849062603232404296927198a4a96497647496a694) = box10541_8_gram25_run0 :=
  box10541_8_gram25_run0_eq

def box10541_8_gram25 : Tree 12 := .close 14 0x84909840809490849062603232404296927198a4a96497647496a694
private theorem box10541_8_gram25_checked : box10541_8_gram25.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box10541_8_gram25_run (by decide +kernel)

private def box10541_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram24_right.bind (run row10541Orientation.signs 16 0x906292319031934021309362906260323240429693849084927198a4a9649764))).map Grid.toRows)
private def box10541_8_gram26_run0 : Option (Grid 12) := box10541_8_gram26_run0Rows.map Grid.ofRows
private theorem box10541_8_gram26_run0_eq : (box10541_8_gram24_right.bind (run row10541Orientation.signs 16 0x906292319031934021309362906260323240429693849084927198a4a9649764)) = box10541_8_gram26_run0 := by decide +kernel

private theorem box10541_8_gram26_run : box10541_8_gram24_right.bind (run row10541Orientation.signs 16 0x906292319031934021309362906260323240429693849084927198a4a9649764) = box10541_8_gram26_run0 :=
  box10541_8_gram26_run0_eq

def box10541_8_gram26 : Tree 12 := .close 16 0x906292319031934021309362906260323240429693849084927198a4a9649764
private theorem box10541_8_gram26_checked : box10541_8_gram26.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box10541_8_gram26_run (by decide +kernel)

def box10541_8_gram24 : Tree 12 := .split 3 0x743072637063 4 6 (-184002584813056) box10541_8_gram25 box10541_8_gram26
private theorem box10541_8_gram24_checked : box10541_8_gram24.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box10541_8_gram24_run box10541_8_gram24_left_eq box10541_8_gram24_right_eq box10541_8_gram25_checked box10541_8_gram26_checked

def box10541_8_gram20 : Tree 12 := .split 3 0x814340317430 3 6 (91561698861648) box10541_8_gram21 box10541_8_gram24
private theorem box10541_8_gram20_checked : box10541_8_gram20.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box10541_8_gram20_run box10541_8_gram20_left_eq box10541_8_gram20_right_eq box10541_8_gram21_checked box10541_8_gram24_checked

def box10541_8_gram14 : Tree 12 := .split 1 0x7496 3 4 (71353858593527) box10541_8_gram15 box10541_8_gram20
private theorem box10541_8_gram14_checked : box10541_8_gram14.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box10541_8_gram14_run box10541_8_gram14_left_eq box10541_8_gram14_right_eq box10541_8_gram15_checked box10541_8_gram20_checked

private theorem box10541_8_gram27_run : box10541_8_gram13_right.bind (run row10541Orientation.signs 0 0x0) = box10541_8_gram13_right :=
  run_from_zero row10541Orientation.signs 0 box10541_8_gram13_right

private def box10541_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram13_right 0 0 3 4 (71353858593527) false).map Grid.toRows)
private def box10541_8_gram27_left : Option (Grid 12) := box10541_8_gram27_leftRows.map Grid.ofRows
private theorem box10541_8_gram27_left_eq : splitChild? row10541Orientation.signs box10541_8_gram13_right 0 0 3 4 (71353858593527) false = box10541_8_gram27_left := by decide +kernel

private def box10541_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram13_right 0 0 3 4 (71353858593527) true).map Grid.toRows)
private def box10541_8_gram27_right : Option (Grid 12) := box10541_8_gram27_rightRows.map Grid.ofRows
private theorem box10541_8_gram27_right_eq : splitChild? row10541Orientation.signs box10541_8_gram13_right 0 0 3 4 (71353858593527) true = box10541_8_gram27_right := by decide +kernel

private def box10541_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram27_left.bind (run row10541Orientation.signs 16 0x6493936292719761326061409764726360434380326074306130408360439341))).map Grid.toRows)
private def box10541_8_gram28_run0 : Option (Grid 12) := box10541_8_gram28_run0Rows.map Grid.ofRows
private theorem box10541_8_gram28_run0_eq : (box10541_8_gram27_left.bind (run row10541Orientation.signs 16 0x6493936292719761326061409764726360434380326074306130408360439341)) = box10541_8_gram28_run0 := by decide +kernel

private theorem box10541_8_gram28_run : box10541_8_gram27_left.bind (run row10541Orientation.signs 16 0x6493936292719761326061409764726360434380326074306130408360439341) = box10541_8_gram28_run0 :=
  box10541_8_gram28_run0_eq

def box10541_8_gram28 : Tree 12 := .close 16 0x6493936292719761326061409764726360434380326074306130408360439341
private theorem box10541_8_gram28_checked : box10541_8_gram28.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box10541_8_gram28_run (by decide +kernel)

private def box10541_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram27_right.bind (run row10541Orientation.signs 2 0x81434031))).map Grid.toRows)
private def box10541_8_gram29_run0 : Option (Grid 12) := box10541_8_gram29_run0Rows.map Grid.ofRows
private theorem box10541_8_gram29_run0_eq : (box10541_8_gram27_right.bind (run row10541Orientation.signs 2 0x81434031)) = box10541_8_gram29_run0 := by decide +kernel

private theorem box10541_8_gram29_run : box10541_8_gram27_right.bind (run row10541Orientation.signs 2 0x81434031) = box10541_8_gram29_run0 :=
  box10541_8_gram29_run0_eq

private def box10541_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram29_run0 0 0 3 6 (91561698861648) false).map Grid.toRows)
private def box10541_8_gram29_left : Option (Grid 12) := box10541_8_gram29_leftRows.map Grid.ofRows
private theorem box10541_8_gram29_left_eq : splitChild? row10541Orientation.signs box10541_8_gram29_run0 0 0 3 6 (91561698861648) false = box10541_8_gram29_left := by decide +kernel

private def box10541_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram29_run0 0 0 3 6 (91561698861648) true).map Grid.toRows)
private def box10541_8_gram29_right : Option (Grid 12) := box10541_8_gram29_rightRows.map Grid.ofRows
private theorem box10541_8_gram29_right_eq : splitChild? row10541Orientation.signs box10541_8_gram29_run0 0 0 3 6 (91561698861648) true = box10541_8_gram29_right := by decide +kernel

private def box10541_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram29_left.bind (run row10541Orientation.signs 11 0x64939362927197617260326061309764746370636043))).map Grid.toRows)
private def box10541_8_gram30_run0 : Option (Grid 12) := box10541_8_gram30_run0Rows.map Grid.ofRows
private theorem box10541_8_gram30_run0_eq : (box10541_8_gram29_left.bind (run row10541Orientation.signs 11 0x64939362927197617260326061309764746370636043)) = box10541_8_gram30_run0 := by decide +kernel

private theorem box10541_8_gram30_run : box10541_8_gram29_left.bind (run row10541Orientation.signs 11 0x64939362927197617260326061309764746370636043) = box10541_8_gram30_run0 :=
  box10541_8_gram30_run0_eq

def box10541_8_gram30 : Tree 12 := .close 11 0x64939362927197617260326061309764746370636043
private theorem box10541_8_gram30_checked : box10541_8_gram30.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box10541_8_gram30_run (by decide +kernel)

private def box10541_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram29_right.bind (run row10541Orientation.signs 12 0x908490629871927197617260613097647063604360737463))).map Grid.toRows)
private def box10541_8_gram31_run0 : Option (Grid 12) := box10541_8_gram31_run0Rows.map Grid.ofRows
private theorem box10541_8_gram31_run0_eq : (box10541_8_gram29_right.bind (run row10541Orientation.signs 12 0x908490629871927197617260613097647063604360737463)) = box10541_8_gram31_run0 := by decide +kernel

private theorem box10541_8_gram31_run : box10541_8_gram29_right.bind (run row10541Orientation.signs 12 0x908490629871927197617260613097647063604360737463) = box10541_8_gram31_run0 :=
  box10541_8_gram31_run0_eq

def box10541_8_gram31 : Tree 12 := .close 12 0x908490629871927197617260613097647063604360737463
private theorem box10541_8_gram31_checked : box10541_8_gram31.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box10541_8_gram31_run (by decide +kernel)

def box10541_8_gram29 : Tree 12 := .split 2 0x81434031 3 6 (91561698861648) box10541_8_gram30 box10541_8_gram31
private theorem box10541_8_gram29_checked : box10541_8_gram29.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram27_right = true :=
  Tree.checkToFrom_split_eq box10541_8_gram29_run box10541_8_gram29_left_eq box10541_8_gram29_right_eq box10541_8_gram30_checked box10541_8_gram31_checked

def box10541_8_gram27 : Tree 12 := .split 0 0x0 3 4 (71353858593527) box10541_8_gram28 box10541_8_gram29
private theorem box10541_8_gram27_checked : box10541_8_gram27.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box10541_8_gram27_run box10541_8_gram27_left_eq box10541_8_gram27_right_eq box10541_8_gram28_checked box10541_8_gram29_checked

def box10541_8_gram13 : Tree 12 := .split 0 0x0 4 6 (-160892363325204) box10541_8_gram14 box10541_8_gram27
private theorem box10541_8_gram13_checked : box10541_8_gram13.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box10541_8_gram13_run box10541_8_gram13_left_eq box10541_8_gram13_right_eq box10541_8_gram14_checked box10541_8_gram27_checked

def box10541_8_gram3 : Tree 12 := .split 7 0x4031438040314380934190414031 3 6 (68451477373796) box10541_8_gram4 box10541_8_gram13
private theorem box10541_8_gram3_checked : box10541_8_gram3.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box10541_8_gram3_run box10541_8_gram3_left_eq box10541_8_gram3_right_eq box10541_8_gram4_checked box10541_8_gram13_checked

private def box10541_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram2_right.bind (run row10541Orientation.signs 3 0x403143104031))).map Grid.toRows)
private def box10541_8_gram32_run0 : Option (Grid 12) := box10541_8_gram32_run0Rows.map Grid.ofRows
private theorem box10541_8_gram32_run0_eq : (box10541_8_gram2_right.bind (run row10541Orientation.signs 3 0x403143104031)) = box10541_8_gram32_run0 := by decide +kernel

private theorem box10541_8_gram32_run : box10541_8_gram2_right.bind (run row10541Orientation.signs 3 0x403143104031) = box10541_8_gram32_run0 :=
  box10541_8_gram32_run0_eq

private def box10541_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram32_run0 0 0 3 6 (68451477373796) false).map Grid.toRows)
private def box10541_8_gram32_left : Option (Grid 12) := box10541_8_gram32_leftRows.map Grid.ofRows
private theorem box10541_8_gram32_left_eq : splitChild? row10541Orientation.signs box10541_8_gram32_run0 0 0 3 6 (68451477373796) false = box10541_8_gram32_left := by decide +kernel

private def box10541_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram32_run0 0 0 3 6 (68451477373796) true).map Grid.toRows)
private def box10541_8_gram32_right : Option (Grid 12) := box10541_8_gram32_rightRows.map Grid.ofRows
private theorem box10541_8_gram32_right_eq : splitChild? row10541Orientation.signs box10541_8_gram32_run0 0 0 3 6 (68451477373796) true = box10541_8_gram32_right := by decide +kernel

private def box10541_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram32_left.bind (run row10541Orientation.signs 14 0x81434031431042104031431086736173a04380436032904140314310))).map Grid.toRows)
private def box10541_8_gram33_run0 : Option (Grid 12) := box10541_8_gram33_run0Rows.map Grid.ofRows
private theorem box10541_8_gram33_run0_eq : (box10541_8_gram32_left.bind (run row10541Orientation.signs 14 0x81434031431042104031431086736173a04380436032904140314310)) = box10541_8_gram33_run0 := by decide +kernel

private theorem box10541_8_gram33_run : box10541_8_gram32_left.bind (run row10541Orientation.signs 14 0x81434031431042104031431086736173a04380436032904140314310) = box10541_8_gram33_run0 :=
  box10541_8_gram33_run0_eq

private def box10541_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram33_run0 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box10541_8_gram33_left : Option (Grid 12) := box10541_8_gram33_leftRows.map Grid.ofRows
private theorem box10541_8_gram33_left_eq : splitChild? row10541Orientation.signs box10541_8_gram33_run0 0 0 4 6 (-160892363325204) false = box10541_8_gram33_left := by decide +kernel

private def box10541_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram33_run0 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box10541_8_gram33_right : Option (Grid 12) := box10541_8_gram33_rightRows.map Grid.ofRows
private theorem box10541_8_gram33_right_eq : splitChild? row10541Orientation.signs box10541_8_gram33_run0 0 0 4 6 (-160892363325204) true = box10541_8_gram33_right := by decide +kernel

private def box10541_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram33_left.bind (run row10541Orientation.signs 28 0x90626032927197613240213091849084976442a372639861863132606140743061837063604360a88694a3949384a04198a4a194a964a694))).map Grid.toRows)
private def box10541_8_gram34_run0 : Option (Grid 12) := box10541_8_gram34_run0Rows.map Grid.ofRows
private theorem box10541_8_gram34_run0_eq : (box10541_8_gram33_left.bind (run row10541Orientation.signs 28 0x90626032927197613240213091849084976442a372639861863132606140743061837063604360a88694a3949384a04198a4a194a964a694)) = box10541_8_gram34_run0 := by decide +kernel

private theorem box10541_8_gram34_run : box10541_8_gram33_left.bind (run row10541Orientation.signs 28 0x90626032927197613240213091849084976442a372639861863132606140743061837063604360a88694a3949384a04198a4a194a964a694) = box10541_8_gram34_run0 :=
  box10541_8_gram34_run0_eq

def box10541_8_gram34 : Tree 12 := .close 28 0x90626032927197613240213091849084976442a372639861863132606140743061837063604360a88694a3949384a04198a4a194a964a694
private theorem box10541_8_gram34_checked : box10541_8_gram34.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram33_left = true :=
  Tree.checkToFrom_close_eq box10541_8_gram34_run (by decide +kernel)

private def box10541_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram33_right.bind (run row10541Orientation.signs 5 0x81636143614086946043))).map Grid.toRows)
private def box10541_8_gram35_run0 : Option (Grid 12) := box10541_8_gram35_run0Rows.map Grid.ofRows
private theorem box10541_8_gram35_run0_eq : (box10541_8_gram33_right.bind (run row10541Orientation.signs 5 0x81636143614086946043)) = box10541_8_gram35_run0 := by decide +kernel

private theorem box10541_8_gram35_run : box10541_8_gram33_right.bind (run row10541Orientation.signs 5 0x81636143614086946043) = box10541_8_gram35_run0 :=
  box10541_8_gram35_run0_eq

def box10541_8_gram35 : Tree 12 := .close 5 0x81636143614086946043
private theorem box10541_8_gram35_checked : box10541_8_gram35.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram33_right = true :=
  Tree.checkToFrom_close_eq box10541_8_gram35_run (by decide +kernel)

def box10541_8_gram33 : Tree 12 := .split 14 0x81434031431042104031431086736173a04380436032904140314310 4 6 (-160892363325204) box10541_8_gram34 box10541_8_gram35
private theorem box10541_8_gram33_checked : box10541_8_gram33.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram32_left = true :=
  Tree.checkToFrom_split_eq box10541_8_gram33_run box10541_8_gram33_left_eq box10541_8_gram33_right_eq box10541_8_gram34_checked box10541_8_gram35_checked

private def box10541_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram32_right.bind (run row10541Orientation.signs 12 0x743070838143a04380439041403143104031431040314310))).map Grid.toRows)
private def box10541_8_gram36_run0 : Option (Grid 12) := box10541_8_gram36_run0Rows.map Grid.ofRows
private theorem box10541_8_gram36_run0_eq : (box10541_8_gram32_right.bind (run row10541Orientation.signs 12 0x743070838143a04380439041403143104031431040314310)) = box10541_8_gram36_run0 := by decide +kernel

private theorem box10541_8_gram36_run : box10541_8_gram32_right.bind (run row10541Orientation.signs 12 0x743070838143a04380439041403143104031431040314310) = box10541_8_gram36_run0 :=
  box10541_8_gram36_run0_eq

private def box10541_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram36_run0 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box10541_8_gram36_left : Option (Grid 12) := box10541_8_gram36_leftRows.map Grid.ofRows
private theorem box10541_8_gram36_left_eq : splitChild? row10541Orientation.signs box10541_8_gram36_run0 0 0 4 6 (-160892363325204) false = box10541_8_gram36_left := by decide +kernel

private def box10541_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram36_run0 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box10541_8_gram36_right : Option (Grid 12) := box10541_8_gram36_rightRows.map Grid.ofRows
private theorem box10541_8_gram36_right_eq : splitChild? row10541Orientation.signs box10541_8_gram36_run0 0 0 4 6 (-160892363325204) true = box10541_8_gram36_right := by decide +kernel

private def box10541_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram36_left.bind (run row10541Orientation.signs 5 0x938498a4a9647496a694))).map Grid.toRows)
private def box10541_8_gram37_run0 : Option (Grid 12) := box10541_8_gram37_run0Rows.map Grid.ofRows
private theorem box10541_8_gram37_run0_eq : (box10541_8_gram36_left.bind (run row10541Orientation.signs 5 0x938498a4a9647496a694)) = box10541_8_gram37_run0 := by decide +kernel

private theorem box10541_8_gram37_run : box10541_8_gram36_left.bind (run row10541Orientation.signs 5 0x938498a4a9647496a694) = box10541_8_gram37_run0 :=
  box10541_8_gram37_run0_eq

private def box10541_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram37_run0 0 0 3 6 (91561698861648) false).map Grid.toRows)
private def box10541_8_gram37_left : Option (Grid 12) := box10541_8_gram37_leftRows.map Grid.ofRows
private theorem box10541_8_gram37_left_eq : splitChild? row10541Orientation.signs box10541_8_gram37_run0 0 0 3 6 (91561698861648) false = box10541_8_gram37_left := by decide +kernel

private def box10541_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram37_run0 0 0 3 6 (91561698861648) true).map Grid.toRows)
private def box10541_8_gram37_right : Option (Grid 12) := box10541_8_gram37_rightRows.map Grid.ofRows
private theorem box10541_8_gram37_right_eq : splitChild? row10541Orientation.signs box10541_8_gram37_run0 0 0 3 6 (91561698861648) true = box10541_8_gram37_right := by decide +kernel

private theorem box10541_8_gram38_run : box10541_8_gram37_left.bind (run row10541Orientation.signs 0 0x0) = box10541_8_gram37_left :=
  run_from_zero row10541Orientation.signs 0 box10541_8_gram37_left

private def box10541_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram37_left 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box10541_8_gram38_left : Option (Grid 12) := box10541_8_gram38_leftRows.map Grid.ofRows
private theorem box10541_8_gram38_left_eq : splitChild? row10541Orientation.signs box10541_8_gram37_left 0 0 4 6 (-184002584813056) false = box10541_8_gram38_left := by decide +kernel

private def box10541_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram37_left 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box10541_8_gram38_right : Option (Grid 12) := box10541_8_gram38_rightRows.map Grid.ofRows
private theorem box10541_8_gram38_right_eq : splitChild? row10541Orientation.signs box10541_8_gram37_left 0 0 4 6 (-184002584813056) true = box10541_8_gram38_right := by decide +kernel

private def box10541_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram38_left.bind (run row10541Orientation.signs 15 0x90629231324060a88694a0949184908442a3983193a4a394a9644263a643))).map Grid.toRows)
private def box10541_8_gram39_run0 : Option (Grid 12) := box10541_8_gram39_run0Rows.map Grid.ofRows
private theorem box10541_8_gram39_run0_eq : (box10541_8_gram38_left.bind (run row10541Orientation.signs 15 0x90629231324060a88694a0949184908442a3983193a4a394a9644263a643)) = box10541_8_gram39_run0 := by decide +kernel

private theorem box10541_8_gram39_run : box10541_8_gram38_left.bind (run row10541Orientation.signs 15 0x90629231324060a88694a0949184908442a3983193a4a394a9644263a643) = box10541_8_gram39_run0 :=
  box10541_8_gram39_run0_eq

def box10541_8_gram39 : Tree 12 := .close 15 0x90629231324060a88694a0949184908442a3983193a4a394a9644263a643
private theorem box10541_8_gram39_checked : box10541_8_gram39.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram38_left = true :=
  Tree.checkToFrom_close_eq box10541_8_gram39_run (by decide +kernel)

private def box10541_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram38_right.bind (run row10541Orientation.signs 4 0x9376976493647463))).map Grid.toRows)
private def box10541_8_gram40_run0 : Option (Grid 12) := box10541_8_gram40_run0Rows.map Grid.ofRows
private theorem box10541_8_gram40_run0_eq : (box10541_8_gram38_right.bind (run row10541Orientation.signs 4 0x9376976493647463)) = box10541_8_gram40_run0 := by decide +kernel

private theorem box10541_8_gram40_run : box10541_8_gram38_right.bind (run row10541Orientation.signs 4 0x9376976493647463) = box10541_8_gram40_run0 :=
  box10541_8_gram40_run0_eq

def box10541_8_gram40 : Tree 12 := .close 4 0x9376976493647463
private theorem box10541_8_gram40_checked : box10541_8_gram40.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box10541_8_gram40_run (by decide +kernel)

def box10541_8_gram38 : Tree 12 := .split 0 0x0 4 6 (-184002584813056) box10541_8_gram39 box10541_8_gram40
private theorem box10541_8_gram38_checked : box10541_8_gram38.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram37_left = true :=
  Tree.checkToFrom_split_eq box10541_8_gram38_run box10541_8_gram38_left_eq box10541_8_gram38_right_eq box10541_8_gram39_checked box10541_8_gram40_checked

private def box10541_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram37_right.bind (run row10541Orientation.signs 6 0x6073708387a3a140a3947263))).map Grid.toRows)
private def box10541_8_gram41_run0 : Option (Grid 12) := box10541_8_gram41_run0Rows.map Grid.ofRows
private theorem box10541_8_gram41_run0_eq : (box10541_8_gram37_right.bind (run row10541Orientation.signs 6 0x6073708387a3a140a3947263)) = box10541_8_gram41_run0 := by decide +kernel

private theorem box10541_8_gram41_run : box10541_8_gram37_right.bind (run row10541Orientation.signs 6 0x6073708387a3a140a3947263) = box10541_8_gram41_run0 :=
  box10541_8_gram41_run0_eq

private def box10541_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram41_run0 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box10541_8_gram41_left : Option (Grid 12) := box10541_8_gram41_leftRows.map Grid.ofRows
private theorem box10541_8_gram41_left_eq : splitChild? row10541Orientation.signs box10541_8_gram41_run0 0 0 4 6 (-184002584813056) false = box10541_8_gram41_left := by decide +kernel

private def box10541_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram41_run0 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box10541_8_gram41_right : Option (Grid 12) := box10541_8_gram41_rightRows.map Grid.ofRows
private theorem box10541_8_gram41_right_eq : splitChild? row10541Orientation.signs box10541_8_gram41_run0 0 0 4 6 (-184002584813056) true = box10541_8_gram41_right := by decide +kernel

private def box10541_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram41_left.bind (run row10541Orientation.signs 11 0x9084906298719271976161a4a194a9649764a6436143))).map Grid.toRows)
private def box10541_8_gram42_run0 : Option (Grid 12) := box10541_8_gram42_run0Rows.map Grid.ofRows
private theorem box10541_8_gram42_run0_eq : (box10541_8_gram41_left.bind (run row10541Orientation.signs 11 0x9084906298719271976161a4a194a9649764a6436143)) = box10541_8_gram42_run0 := by decide +kernel

private theorem box10541_8_gram42_run : box10541_8_gram41_left.bind (run row10541Orientation.signs 11 0x9084906298719271976161a4a194a9649764a6436143) = box10541_8_gram42_run0 :=
  box10541_8_gram42_run0_eq

def box10541_8_gram42 : Tree 12 := .close 11 0x9084906298719271976161a4a194a9649764a6436143
private theorem box10541_8_gram42_checked : box10541_8_gram42.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box10541_8_gram42_run (by decide +kernel)

private def box10541_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram41_right.bind (run row10541Orientation.signs 8 0x90849062987192719761614097646043))).map Grid.toRows)
private def box10541_8_gram43_run0 : Option (Grid 12) := box10541_8_gram43_run0Rows.map Grid.ofRows
private theorem box10541_8_gram43_run0_eq : (box10541_8_gram41_right.bind (run row10541Orientation.signs 8 0x90849062987192719761614097646043)) = box10541_8_gram43_run0 := by decide +kernel

private theorem box10541_8_gram43_run : box10541_8_gram41_right.bind (run row10541Orientation.signs 8 0x90849062987192719761614097646043) = box10541_8_gram43_run0 :=
  box10541_8_gram43_run0_eq

def box10541_8_gram43 : Tree 12 := .close 8 0x90849062987192719761614097646043
private theorem box10541_8_gram43_checked : box10541_8_gram43.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box10541_8_gram43_run (by decide +kernel)

def box10541_8_gram41 : Tree 12 := .split 6 0x6073708387a3a140a3947263 4 6 (-184002584813056) box10541_8_gram42 box10541_8_gram43
private theorem box10541_8_gram41_checked : box10541_8_gram41.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram37_right = true :=
  Tree.checkToFrom_split_eq box10541_8_gram41_run box10541_8_gram41_left_eq box10541_8_gram41_right_eq box10541_8_gram42_checked box10541_8_gram43_checked

def box10541_8_gram37 : Tree 12 := .split 5 0x938498a4a9647496a694 3 6 (91561698861648) box10541_8_gram38 box10541_8_gram41
private theorem box10541_8_gram37_checked : box10541_8_gram37.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram36_left = true :=
  Tree.checkToFrom_split_eq box10541_8_gram37_run box10541_8_gram37_left_eq box10541_8_gram37_right_eq box10541_8_gram38_checked box10541_8_gram41_checked

private def box10541_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram36_right.bind (run row10541Orientation.signs 3 0x869498719764))).map Grid.toRows)
private def box10541_8_gram44_run0 : Option (Grid 12) := box10541_8_gram44_run0Rows.map Grid.ofRows
private theorem box10541_8_gram44_run0_eq : (box10541_8_gram36_right.bind (run row10541Orientation.signs 3 0x869498719764)) = box10541_8_gram44_run0 := by decide +kernel

private theorem box10541_8_gram44_run : box10541_8_gram36_right.bind (run row10541Orientation.signs 3 0x869498719764) = box10541_8_gram44_run0 :=
  box10541_8_gram44_run0_eq

private def box10541_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram44_run0 0 0 3 6 (91561698861648) false).map Grid.toRows)
private def box10541_8_gram44_left : Option (Grid 12) := box10541_8_gram44_leftRows.map Grid.ofRows
private theorem box10541_8_gram44_left_eq : splitChild? row10541Orientation.signs box10541_8_gram44_run0 0 0 3 6 (91561698861648) false = box10541_8_gram44_left := by decide +kernel

private def box10541_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram44_run0 0 0 3 6 (91561698861648) true).map Grid.toRows)
private def box10541_8_gram44_right : Option (Grid 12) := box10541_8_gram44_rightRows.map Grid.ofRows
private theorem box10541_8_gram44_right_eq : splitChild? row10541Orientation.signs box10541_8_gram44_run0 0 0 3 6 (91561698861648) true = box10541_8_gram44_right := by decide +kernel

private def box10541_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram44_left.bind (run row10541Orientation.signs 8 0x64316340614064106183867361736043))).map Grid.toRows)
private def box10541_8_gram45_run0 : Option (Grid 12) := box10541_8_gram45_run0Rows.map Grid.ofRows
private theorem box10541_8_gram45_run0_eq : (box10541_8_gram44_left.bind (run row10541Orientation.signs 8 0x64316340614064106183867361736043)) = box10541_8_gram45_run0 := by decide +kernel

private theorem box10541_8_gram45_run : box10541_8_gram44_left.bind (run row10541Orientation.signs 8 0x64316340614064106183867361736043) = box10541_8_gram45_run0 :=
  box10541_8_gram45_run0_eq

def box10541_8_gram45 : Tree 12 := .close 8 0x64316340614064106183867361736043
private theorem box10541_8_gram45_checked : box10541_8_gram45.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram44_left = true :=
  Tree.checkToFrom_close_eq box10541_8_gram45_run (by decide +kernel)

private def box10541_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram44_right.bind (run row10541Orientation.signs 19 0x9043936290629271976172603240614061304296938470636043987192719764607374637263))).map Grid.toRows)
private def box10541_8_gram46_run0 : Option (Grid 12) := box10541_8_gram46_run0Rows.map Grid.ofRows
private theorem box10541_8_gram46_run0_eq : (box10541_8_gram44_right.bind (run row10541Orientation.signs 19 0x9043936290629271976172603240614061304296938470636043987192719764607374637263)) = box10541_8_gram46_run0 := by decide +kernel

private theorem box10541_8_gram46_run : box10541_8_gram44_right.bind (run row10541Orientation.signs 19 0x9043936290629271976172603240614061304296938470636043987192719764607374637263) = box10541_8_gram46_run0 :=
  box10541_8_gram46_run0_eq

def box10541_8_gram46 : Tree 12 := .close 19 0x9043936290629271976172603240614061304296938470636043987192719764607374637263
private theorem box10541_8_gram46_checked : box10541_8_gram46.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram44_right = true :=
  Tree.checkToFrom_close_eq box10541_8_gram46_run (by decide +kernel)

def box10541_8_gram44 : Tree 12 := .split 3 0x869498719764 3 6 (91561698861648) box10541_8_gram45 box10541_8_gram46
private theorem box10541_8_gram44_checked : box10541_8_gram44.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram36_right = true :=
  Tree.checkToFrom_split_eq box10541_8_gram44_run box10541_8_gram44_left_eq box10541_8_gram44_right_eq box10541_8_gram45_checked box10541_8_gram46_checked

def box10541_8_gram36 : Tree 12 := .split 12 0x743070838143a04380439041403143104031431040314310 4 6 (-160892363325204) box10541_8_gram37 box10541_8_gram44
private theorem box10541_8_gram36_checked : box10541_8_gram36.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram32_right = true :=
  Tree.checkToFrom_split_eq box10541_8_gram36_run box10541_8_gram36_left_eq box10541_8_gram36_right_eq box10541_8_gram37_checked box10541_8_gram44_checked

def box10541_8_gram32 : Tree 12 := .split 3 0x403143104031 3 6 (68451477373796) box10541_8_gram33 box10541_8_gram36
private theorem box10541_8_gram32_checked : box10541_8_gram32.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box10541_8_gram32_run box10541_8_gram32_left_eq box10541_8_gram32_right_eq box10541_8_gram33_checked box10541_8_gram36_checked

def box10541_8_gram2 : Tree 12 := .split 0 0x0 3 4 (94565613716769) box10541_8_gram3 box10541_8_gram32
private theorem box10541_8_gram2_checked : box10541_8_gram2.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box10541_8_gram2_run box10541_8_gram2_left_eq box10541_8_gram2_right_eq box10541_8_gram3_checked box10541_8_gram32_checked

private def box10541_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram1_right.bind (run row10541Orientation.signs 4 0x4310403143804310))).map Grid.toRows)
private def box10541_8_gram47_run0 : Option (Grid 12) := box10541_8_gram47_run0Rows.map Grid.ofRows
private theorem box10541_8_gram47_run0_eq : (box10541_8_gram1_right.bind (run row10541Orientation.signs 4 0x4310403143804310)) = box10541_8_gram47_run0 := by decide +kernel

private theorem box10541_8_gram47_run : box10541_8_gram1_right.bind (run row10541Orientation.signs 4 0x4310403143804310) = box10541_8_gram47_run0 :=
  box10541_8_gram47_run0_eq

private def box10541_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram47_run0 0 0 3 4 (94565613716769) false).map Grid.toRows)
private def box10541_8_gram47_left : Option (Grid 12) := box10541_8_gram47_leftRows.map Grid.ofRows
private theorem box10541_8_gram47_left_eq : splitChild? row10541Orientation.signs box10541_8_gram47_run0 0 0 3 4 (94565613716769) false = box10541_8_gram47_left := by decide +kernel

private def box10541_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram47_run0 0 0 3 4 (94565613716769) true).map Grid.toRows)
private def box10541_8_gram47_right : Option (Grid 12) := box10541_8_gram47_rightRows.map Grid.ofRows
private theorem box10541_8_gram47_right_eq : splitChild? row10541Orientation.signs box10541_8_gram47_run0 0 0 3 4 (94565613716769) true = box10541_8_gram47_right := by decide +kernel

private def box10541_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram47_left.bind (run row10541Orientation.signs 10 0x4210604340314380403143808143403143804031))).map Grid.toRows)
private def box10541_8_gram48_run0 : Option (Grid 12) := box10541_8_gram48_run0Rows.map Grid.ofRows
private theorem box10541_8_gram48_run0_eq : (box10541_8_gram47_left.bind (run row10541Orientation.signs 10 0x4210604340314380403143808143403143804031)) = box10541_8_gram48_run0 := by decide +kernel

private theorem box10541_8_gram48_run : box10541_8_gram47_left.bind (run row10541Orientation.signs 10 0x4210604340314380403143808143403143804031) = box10541_8_gram48_run0 :=
  box10541_8_gram48_run0_eq

private def box10541_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram48_run0 0 0 3 6 (68451477373796) false).map Grid.toRows)
private def box10541_8_gram48_left : Option (Grid 12) := box10541_8_gram48_leftRows.map Grid.ofRows
private theorem box10541_8_gram48_left_eq : splitChild? row10541Orientation.signs box10541_8_gram48_run0 0 0 3 6 (68451477373796) false = box10541_8_gram48_left := by decide +kernel

private def box10541_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram48_run0 0 0 3 6 (68451477373796) true).map Grid.toRows)
private def box10541_8_gram48_right : Option (Grid 12) := box10541_8_gram48_rightRows.map Grid.ofRows
private theorem box10541_8_gram48_right_eq : splitChild? row10541Orientation.signs box10541_8_gram48_run0 0 0 3 6 (68451477373796) true = box10541_8_gram48_right := by decide +kernel

private def box10541_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram48_left.bind (run row10541Orientation.signs 31 0x6043406263426032423140316340324021406430213043204210426360323240213042104276726372603240743021304276746372637063604360323260))).map Grid.toRows)
private def box10541_8_gram49_run0 : Option (Grid 12) := box10541_8_gram49_run0Rows.map Grid.ofRows
private theorem box10541_8_gram49_run0_eq : (box10541_8_gram48_left.bind (run row10541Orientation.signs 31 0x6043406263426032423140316340324021406430213043204210426360323240213042104276726372603240743021304276746372637063604360323260)) = box10541_8_gram49_run0 := by decide +kernel

private theorem box10541_8_gram49_run : box10541_8_gram48_left.bind (run row10541Orientation.signs 31 0x6043406263426032423140316340324021406430213043204210426360323240213042104276726372603240743021304276746372637063604360323260) = box10541_8_gram49_run0 :=
  box10541_8_gram49_run0_eq

def box10541_8_gram49 : Tree 12 := .close 31 0x6043406263426032423140316340324021406430213043204210426360323240213042104276726372603240743021304276746372637063604360323260
private theorem box10541_8_gram49_checked : box10541_8_gram49.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram48_left = true :=
  Tree.checkToFrom_close_eq box10541_8_gram49_run (by decide +kernel)

private def box10541_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram48_right.bind (run row10541Orientation.signs 18 0x864186316430613043208694618486734263604332606340643061304276869460436430))).map Grid.toRows)
private def box10541_8_gram50_run0 : Option (Grid 12) := box10541_8_gram50_run0Rows.map Grid.ofRows
private theorem box10541_8_gram50_run0_eq : (box10541_8_gram48_right.bind (run row10541Orientation.signs 18 0x864186316430613043208694618486734263604332606340643061304276869460436430)) = box10541_8_gram50_run0 := by decide +kernel

private theorem box10541_8_gram50_run : box10541_8_gram48_right.bind (run row10541Orientation.signs 18 0x864186316430613043208694618486734263604332606340643061304276869460436430) = box10541_8_gram50_run0 :=
  box10541_8_gram50_run0_eq

def box10541_8_gram50 : Tree 12 := .close 18 0x864186316430613043208694618486734263604332606340643061304276869460436430
private theorem box10541_8_gram50_checked : box10541_8_gram50.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram48_right = true :=
  Tree.checkToFrom_close_eq box10541_8_gram50_run (by decide +kernel)

def box10541_8_gram48 : Tree 12 := .split 10 0x4210604340314380403143808143403143804031 3 6 (68451477373796) box10541_8_gram49 box10541_8_gram50
private theorem box10541_8_gram48_checked : box10541_8_gram48.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram47_left = true :=
  Tree.checkToFrom_split_eq box10541_8_gram48_run box10541_8_gram48_left_eq box10541_8_gram48_right_eq box10541_8_gram49_checked box10541_8_gram50_checked

private def box10541_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram47_right.bind (run row10541Orientation.signs 9 0x617361436340614043106043403143104031))).map Grid.toRows)
private def box10541_8_gram51_run0 : Option (Grid 12) := box10541_8_gram51_run0Rows.map Grid.ofRows
private theorem box10541_8_gram51_run0_eq : (box10541_8_gram47_right.bind (run row10541Orientation.signs 9 0x617361436340614043106043403143104031)) = box10541_8_gram51_run0 := by decide +kernel

private theorem box10541_8_gram51_run : box10541_8_gram47_right.bind (run row10541Orientation.signs 9 0x617361436340614043106043403143104031) = box10541_8_gram51_run0 :=
  box10541_8_gram51_run0_eq

def box10541_8_gram51 : Tree 12 := .close 9 0x617361436340614043106043403143104031
private theorem box10541_8_gram51_checked : box10541_8_gram51.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram47_right = true :=
  Tree.checkToFrom_close_eq box10541_8_gram51_run (by decide +kernel)

def box10541_8_gram47 : Tree 12 := .split 4 0x4310403143804310 3 4 (94565613716769) box10541_8_gram48 box10541_8_gram51
private theorem box10541_8_gram47_checked : box10541_8_gram47.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box10541_8_gram47_run box10541_8_gram47_left_eq box10541_8_gram47_right_eq box10541_8_gram48_checked box10541_8_gram51_checked

def box10541_8_gram1 : Tree 12 := .split 5 0x40314380431040314380 4 6 (-114671920349500) box10541_8_gram2 box10541_8_gram47
theorem box10541_8_gram1_checked : box10541_8_gram1.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box10541_8_gram1_run box10541_8_gram1_left_eq box10541_8_gram1_right_eq box10541_8_gram2_checked box10541_8_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
