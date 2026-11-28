module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box09.Bounds

/-! # Gram checks for row 10541 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10541_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram0_left.bind (run row10541Orientation.signs 10 0x4031438043104031438043104031438040314380))).map Grid.toRows)
private def box10541_9_gram1_run0 : Option (Grid 12) := box10541_9_gram1_run0Rows.map Grid.ofRows
private theorem box10541_9_gram1_run0_eq : (box10541_9_gram0_left.bind (run row10541Orientation.signs 10 0x4031438043104031438043104031438040314380)) = box10541_9_gram1_run0 := by decide +kernel

private theorem box10541_9_gram1_run : box10541_9_gram0_left.bind (run row10541Orientation.signs 10 0x4031438043104031438043104031438040314380) = box10541_9_gram1_run0 :=
  box10541_9_gram1_run0_eq

private def box10541_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram1_run0 0 0 4 6 (-115399824534878) false).map Grid.toRows)
private def box10541_9_gram1_left : Option (Grid 12) := box10541_9_gram1_leftRows.map Grid.ofRows
private theorem box10541_9_gram1_left_eq : splitChild? row10541Orientation.signs box10541_9_gram1_run0 0 0 4 6 (-115399824534878) false = box10541_9_gram1_left := by decide +kernel

private def box10541_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram1_run0 0 0 4 6 (-115399824534878) true).map Grid.toRows)
private def box10541_9_gram1_right : Option (Grid 12) := box10541_9_gram1_rightRows.map Grid.ofRows
private theorem box10541_9_gram1_right_eq : splitChild? row10541Orientation.signs box10541_9_gram1_run0 0 0 4 6 (-115399824534878) true = box10541_9_gram1_right := by decide +kernel

private theorem box10541_9_gram2_run : box10541_9_gram1_left.bind (run row10541Orientation.signs 0 0x0) = box10541_9_gram1_left :=
  run_from_zero row10541Orientation.signs 0 box10541_9_gram1_left

private def box10541_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram1_left 0 0 3 4 (95465928584210) false).map Grid.toRows)
private def box10541_9_gram2_left : Option (Grid 12) := box10541_9_gram2_leftRows.map Grid.ofRows
private theorem box10541_9_gram2_left_eq : splitChild? row10541Orientation.signs box10541_9_gram1_left 0 0 3 4 (95465928584210) false = box10541_9_gram2_left := by decide +kernel

private def box10541_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram1_left 0 0 3 4 (95465928584210) true).map Grid.toRows)
private def box10541_9_gram2_right : Option (Grid 12) := box10541_9_gram2_rightRows.map Grid.ofRows
private theorem box10541_9_gram2_right_eq : splitChild? row10541Orientation.signs box10541_9_gram1_left 0 0 3 4 (95465928584210) true = box10541_9_gram2_right := by decide +kernel

private def box10541_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram2_left.bind (run row10541Orientation.signs 7 0x4031438040314380934190414031))).map Grid.toRows)
private def box10541_9_gram3_run0 : Option (Grid 12) := box10541_9_gram3_run0Rows.map Grid.ofRows
private theorem box10541_9_gram3_run0_eq : (box10541_9_gram2_left.bind (run row10541Orientation.signs 7 0x4031438040314380934190414031)) = box10541_9_gram3_run0 := by decide +kernel

private theorem box10541_9_gram3_run : box10541_9_gram2_left.bind (run row10541Orientation.signs 7 0x4031438040314380934190414031) = box10541_9_gram3_run0 :=
  box10541_9_gram3_run0_eq

private def box10541_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram3_run0 0 0 3 6 (69358615698395) false).map Grid.toRows)
private def box10541_9_gram3_left : Option (Grid 12) := box10541_9_gram3_leftRows.map Grid.ofRows
private theorem box10541_9_gram3_left_eq : splitChild? row10541Orientation.signs box10541_9_gram3_run0 0 0 3 6 (69358615698395) false = box10541_9_gram3_left := by decide +kernel

private def box10541_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram3_run0 0 0 3 6 (69358615698395) true).map Grid.toRows)
private def box10541_9_gram3_right : Option (Grid 12) := box10541_9_gram3_rightRows.map Grid.ofRows
private theorem box10541_9_gram3_right_eq : splitChild? row10541Orientation.signs box10541_9_gram3_run0 0 0 3 6 (69358615698395) true = box10541_9_gram3_right := by decide +kernel

private def box10541_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram3_left.bind (run row10541Orientation.signs 1 0x6173))).map Grid.toRows)
private def box10541_9_gram4_run0 : Option (Grid 12) := box10541_9_gram4_run0Rows.map Grid.ofRows
private theorem box10541_9_gram4_run0_eq : (box10541_9_gram3_left.bind (run row10541Orientation.signs 1 0x6173)) = box10541_9_gram4_run0 := by decide +kernel

private theorem box10541_9_gram4_run : box10541_9_gram3_left.bind (run row10541Orientation.signs 1 0x6173) = box10541_9_gram4_run0 :=
  box10541_9_gram4_run0_eq

private def box10541_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram4_run0 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box10541_9_gram4_left : Option (Grid 12) := box10541_9_gram4_leftRows.map Grid.ofRows
private theorem box10541_9_gram4_left_eq : splitChild? row10541Orientation.signs box10541_9_gram4_run0 0 0 4 6 (-161441033371360) false = box10541_9_gram4_left := by decide +kernel

private def box10541_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram4_run0 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box10541_9_gram4_right : Option (Grid 12) := box10541_9_gram4_rightRows.map Grid.ofRows
private theorem box10541_9_gram4_right_eq : splitChild? row10541Orientation.signs box10541_9_gram4_run0 0 0 4 6 (-161441033371360) true = box10541_9_gram4_right := by decide +kernel

private def box10541_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram4_left.bind (run row10541Orientation.signs 4 0x869498a4a964a694))).map Grid.toRows)
private def box10541_9_gram5_run0 : Option (Grid 12) := box10541_9_gram5_run0Rows.map Grid.ofRows
private theorem box10541_9_gram5_run0_eq : (box10541_9_gram4_left.bind (run row10541Orientation.signs 4 0x869498a4a964a694)) = box10541_9_gram5_run0 := by decide +kernel

private theorem box10541_9_gram5_run : box10541_9_gram4_left.bind (run row10541Orientation.signs 4 0x869498a4a964a694) = box10541_9_gram5_run0 :=
  box10541_9_gram5_run0_eq

private def box10541_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram5_run0 0 0 3 4 (72164008717866) false).map Grid.toRows)
private def box10541_9_gram5_left : Option (Grid 12) := box10541_9_gram5_leftRows.map Grid.ofRows
private theorem box10541_9_gram5_left_eq : splitChild? row10541Orientation.signs box10541_9_gram5_run0 0 0 3 4 (72164008717866) false = box10541_9_gram5_left := by decide +kernel

private def box10541_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram5_run0 0 0 3 4 (72164008717866) true).map Grid.toRows)
private def box10541_9_gram5_right : Option (Grid 12) := box10541_9_gram5_rightRows.map Grid.ofRows
private theorem box10541_9_gram5_right_eq : splitChild? row10541Orientation.signs box10541_9_gram5_run0 0 0 3 4 (72164008717866) true = box10541_9_gram5_right := by decide +kernel

private def box10541_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram5_left.bind (run row10541Orientation.signs 9 0x439693769764743093644083706360439341))).map Grid.toRows)
private def box10541_9_gram6_run0 : Option (Grid 12) := box10541_9_gram6_run0Rows.map Grid.ofRows
private theorem box10541_9_gram6_run0_eq : (box10541_9_gram5_left.bind (run row10541Orientation.signs 9 0x439693769764743093644083706360439341)) = box10541_9_gram6_run0 := by decide +kernel

private theorem box10541_9_gram6_run : box10541_9_gram5_left.bind (run row10541Orientation.signs 9 0x439693769764743093644083706360439341) = box10541_9_gram6_run0 :=
  box10541_9_gram6_run0_eq

def box10541_9_gram6 : Tree 12 := .close 9 0x439693769764743093644083706360439341
private theorem box10541_9_gram6_checked : box10541_9_gram6.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box10541_9_gram6_run (by decide +kernel)

private def box10541_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram5_right.bind (run row10541Orientation.signs 2 0x81434031))).map Grid.toRows)
private def box10541_9_gram7_run0 : Option (Grid 12) := box10541_9_gram7_run0Rows.map Grid.ofRows
private theorem box10541_9_gram7_run0_eq : (box10541_9_gram5_right.bind (run row10541Orientation.signs 2 0x81434031)) = box10541_9_gram7_run0 := by decide +kernel

private theorem box10541_9_gram7_run : box10541_9_gram5_right.bind (run row10541Orientation.signs 2 0x81434031) = box10541_9_gram7_run0 :=
  box10541_9_gram7_run0_eq

private def box10541_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram7_run0 0 0 3 6 (46338011280154) false).map Grid.toRows)
private def box10541_9_gram7_left : Option (Grid 12) := box10541_9_gram7_leftRows.map Grid.ofRows
private theorem box10541_9_gram7_left_eq : splitChild? row10541Orientation.signs box10541_9_gram7_run0 0 0 3 6 (46338011280154) false = box10541_9_gram7_left := by decide +kernel

private def box10541_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram7_run0 0 0 3 6 (46338011280154) true).map Grid.toRows)
private def box10541_9_gram7_right : Option (Grid 12) := box10541_9_gram7_rightRows.map Grid.ofRows
private theorem box10541_9_gram7_right_eq : splitChild? row10541Orientation.signs box10541_9_gram7_run0 0 0 3 6 (46338011280154) true = box10541_9_gram7_right := by decide +kernel

private def box10541_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram7_left.bind (run row10541Orientation.signs 10 0x8164618381638641863161306183867360436032))).map Grid.toRows)
private def box10541_9_gram8_run0 : Option (Grid 12) := box10541_9_gram8_run0Rows.map Grid.ofRows
private theorem box10541_9_gram8_run0_eq : (box10541_9_gram7_left.bind (run row10541Orientation.signs 10 0x8164618381638641863161306183867360436032)) = box10541_9_gram8_run0 := by decide +kernel

private theorem box10541_9_gram8_run : box10541_9_gram7_left.bind (run row10541Orientation.signs 10 0x8164618381638641863161306183867360436032) = box10541_9_gram8_run0 :=
  box10541_9_gram8_run0_eq

def box10541_9_gram8 : Tree 12 := .close 10 0x8164618381638641863161306183867360436032
private theorem box10541_9_gram8_checked : box10541_9_gram8.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box10541_9_gram8_run (by decide +kernel)

private def box10541_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram7_right.bind (run row10541Orientation.signs 10 0x2130726332609376976460323260743070636043))).map Grid.toRows)
private def box10541_9_gram9_run0 : Option (Grid 12) := box10541_9_gram9_run0Rows.map Grid.ofRows
private theorem box10541_9_gram9_run0_eq : (box10541_9_gram7_right.bind (run row10541Orientation.signs 10 0x2130726332609376976460323260743070636043)) = box10541_9_gram9_run0 := by decide +kernel

private theorem box10541_9_gram9_run : box10541_9_gram7_right.bind (run row10541Orientation.signs 10 0x2130726332609376976460323260743070636043) = box10541_9_gram9_run0 :=
  box10541_9_gram9_run0_eq

private def box10541_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram9_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box10541_9_gram9_left : Option (Grid 12) := box10541_9_gram9_leftRows.map Grid.ofRows
private theorem box10541_9_gram9_left_eq : splitChild? row10541Orientation.signs box10541_9_gram9_run0 0 0 4 6 (-184461637789601) false = box10541_9_gram9_left := by decide +kernel

private def box10541_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram9_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box10541_9_gram9_right : Option (Grid 12) := box10541_9_gram9_rightRows.map Grid.ofRows
private theorem box10541_9_gram9_right_eq : splitChild? row10541Orientation.signs box10541_9_gram9_run0 0 0 4 6 (-184461637789601) true = box10541_9_gram9_right := by decide +kernel

private def box10541_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram9_left.bind (run row10541Orientation.signs 7 0x9084906260329271983193769764))).map Grid.toRows)
private def box10541_9_gram10_run0 : Option (Grid 12) := box10541_9_gram10_run0Rows.map Grid.ofRows
private theorem box10541_9_gram10_run0_eq : (box10541_9_gram9_left.bind (run row10541Orientation.signs 7 0x9084906260329271983193769764)) = box10541_9_gram10_run0 := by decide +kernel

private theorem box10541_9_gram10_run : box10541_9_gram9_left.bind (run row10541Orientation.signs 7 0x9084906260329271983193769764) = box10541_9_gram10_run0 :=
  box10541_9_gram10_run0_eq

def box10541_9_gram10 : Tree 12 := .close 7 0x9084906260329271983193769764
private theorem box10541_9_gram10_checked : box10541_9_gram10.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box10541_9_gram10_run (by decide +kernel)

private def box10541_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram9_right.bind (run row10541Orientation.signs 2 0x63949364))).map Grid.toRows)
private def box10541_9_gram11_run0 : Option (Grid 12) := box10541_9_gram11_run0Rows.map Grid.ofRows
private theorem box10541_9_gram11_run0_eq : (box10541_9_gram9_right.bind (run row10541Orientation.signs 2 0x63949364)) = box10541_9_gram11_run0 := by decide +kernel

private theorem box10541_9_gram11_run : box10541_9_gram9_right.bind (run row10541Orientation.signs 2 0x63949364) = box10541_9_gram11_run0 :=
  box10541_9_gram11_run0_eq

def box10541_9_gram11 : Tree 12 := .close 2 0x63949364
private theorem box10541_9_gram11_checked : box10541_9_gram11.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box10541_9_gram11_run (by decide +kernel)

def box10541_9_gram9 : Tree 12 := .split 10 0x2130726332609376976460323260743070636043 4 6 (-184461637789601) box10541_9_gram10 box10541_9_gram11
private theorem box10541_9_gram9_checked : box10541_9_gram9.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box10541_9_gram9_run box10541_9_gram9_left_eq box10541_9_gram9_right_eq box10541_9_gram10_checked box10541_9_gram11_checked

def box10541_9_gram7 : Tree 12 := .split 2 0x81434031 3 6 (46338011280154) box10541_9_gram8 box10541_9_gram9
private theorem box10541_9_gram7_checked : box10541_9_gram7.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box10541_9_gram7_run box10541_9_gram7_left_eq box10541_9_gram7_right_eq box10541_9_gram8_checked box10541_9_gram9_checked

def box10541_9_gram5 : Tree 12 := .split 4 0x869498a4a964a694 3 4 (72164008717866) box10541_9_gram6 box10541_9_gram7
private theorem box10541_9_gram5_checked : box10541_9_gram5.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box10541_9_gram5_run box10541_9_gram5_left_eq box10541_9_gram5_right_eq box10541_9_gram6_checked box10541_9_gram7_checked

private def box10541_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram4_right.bind (run row10541Orientation.signs 12 0x427672636032326060323260937697646032743070636043))).map Grid.toRows)
private def box10541_9_gram12_run0 : Option (Grid 12) := box10541_9_gram12_run0Rows.map Grid.ofRows
private theorem box10541_9_gram12_run0_eq : (box10541_9_gram4_right.bind (run row10541Orientation.signs 12 0x427672636032326060323260937697646032743070636043)) = box10541_9_gram12_run0 := by decide +kernel

private theorem box10541_9_gram12_run : box10541_9_gram4_right.bind (run row10541Orientation.signs 12 0x427672636032326060323260937697646032743070636043) = box10541_9_gram12_run0 :=
  box10541_9_gram12_run0_eq

private def box10541_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram12_run0 0 0 3 4 (72164008717866) false).map Grid.toRows)
private def box10541_9_gram12_left : Option (Grid 12) := box10541_9_gram12_leftRows.map Grid.ofRows
private theorem box10541_9_gram12_left_eq : splitChild? row10541Orientation.signs box10541_9_gram12_run0 0 0 3 4 (72164008717866) false = box10541_9_gram12_left := by decide +kernel

private def box10541_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram12_run0 0 0 3 4 (72164008717866) true).map Grid.toRows)
private def box10541_9_gram12_right : Option (Grid 12) := box10541_9_gram12_rightRows.map Grid.ofRows
private theorem box10541_9_gram12_right_eq : splitChild? row10541Orientation.signs box10541_9_gram12_run0 0 0 3 4 (72164008717866) true = box10541_9_gram12_right := by decide +kernel

private def box10541_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram12_left.bind (run row10541Orientation.signs 20 0x90626032927197617231903132406140214042109376639497649364408342636043934132607430))).map Grid.toRows)
private def box10541_9_gram13_run0 : Option (Grid 12) := box10541_9_gram13_run0Rows.map Grid.ofRows
private theorem box10541_9_gram13_run0_eq : (box10541_9_gram12_left.bind (run row10541Orientation.signs 20 0x90626032927197617231903132406140214042109376639497649364408342636043934132607430)) = box10541_9_gram13_run0 := by decide +kernel

private theorem box10541_9_gram13_run : box10541_9_gram12_left.bind (run row10541Orientation.signs 20 0x90626032927197617231903132406140214042109376639497649364408342636043934132607430) = box10541_9_gram13_run0 :=
  box10541_9_gram13_run0_eq

def box10541_9_gram13 : Tree 12 := .close 20 0x90626032927197617231903132406140214042109376639497649364408342636043934132607430
private theorem box10541_9_gram13_checked : box10541_9_gram13.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box10541_9_gram13_run (by decide +kernel)

private def box10541_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram12_right.bind (run row10541Orientation.signs 12 0x649393629271976132406140421097646043403174302130))).map Grid.toRows)
private def box10541_9_gram14_run0 : Option (Grid 12) := box10541_9_gram14_run0Rows.map Grid.ofRows
private theorem box10541_9_gram14_run0_eq : (box10541_9_gram12_right.bind (run row10541Orientation.signs 12 0x649393629271976132406140421097646043403174302130)) = box10541_9_gram14_run0 := by decide +kernel

private theorem box10541_9_gram14_run : box10541_9_gram12_right.bind (run row10541Orientation.signs 12 0x649393629271976132406140421097646043403174302130) = box10541_9_gram14_run0 :=
  box10541_9_gram14_run0_eq

def box10541_9_gram14 : Tree 12 := .close 12 0x649393629271976132406140421097646043403174302130
private theorem box10541_9_gram14_checked : box10541_9_gram14.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box10541_9_gram14_run (by decide +kernel)

def box10541_9_gram12 : Tree 12 := .split 12 0x427672636032326060323260937697646032743070636043 3 4 (72164008717866) box10541_9_gram13 box10541_9_gram14
private theorem box10541_9_gram12_checked : box10541_9_gram12.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box10541_9_gram12_run box10541_9_gram12_left_eq box10541_9_gram12_right_eq box10541_9_gram13_checked box10541_9_gram14_checked

def box10541_9_gram4 : Tree 12 := .split 1 0x6173 4 6 (-161441033371360) box10541_9_gram5 box10541_9_gram12
private theorem box10541_9_gram4_checked : box10541_9_gram4.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box10541_9_gram4_run box10541_9_gram4_left_eq box10541_9_gram4_right_eq box10541_9_gram5_checked box10541_9_gram12_checked

private theorem box10541_9_gram15_run : box10541_9_gram3_right.bind (run row10541Orientation.signs 0 0x0) = box10541_9_gram3_right :=
  run_from_zero row10541Orientation.signs 0 box10541_9_gram3_right

private def box10541_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram3_right 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box10541_9_gram15_left : Option (Grid 12) := box10541_9_gram15_leftRows.map Grid.ofRows
private theorem box10541_9_gram15_left_eq : splitChild? row10541Orientation.signs box10541_9_gram3_right 0 0 4 6 (-161441033371360) false = box10541_9_gram15_left := by decide +kernel

private def box10541_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram3_right 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box10541_9_gram15_right : Option (Grid 12) := box10541_9_gram15_rightRows.map Grid.ofRows
private theorem box10541_9_gram15_right_eq : splitChild? row10541Orientation.signs box10541_9_gram3_right 0 0 4 6 (-161441033371360) true = box10541_9_gram15_right := by decide +kernel

private def box10541_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram15_left.bind (run row10541Orientation.signs 6 0xa04198a4a194a9647496a694))).map Grid.toRows)
private def box10541_9_gram16_run0 : Option (Grid 12) := box10541_9_gram16_run0Rows.map Grid.ofRows
private theorem box10541_9_gram16_run0_eq : (box10541_9_gram15_left.bind (run row10541Orientation.signs 6 0xa04198a4a194a9647496a694)) = box10541_9_gram16_run0 := by decide +kernel

private theorem box10541_9_gram16_run : box10541_9_gram15_left.bind (run row10541Orientation.signs 6 0xa04198a4a194a9647496a694) = box10541_9_gram16_run0 :=
  box10541_9_gram16_run0_eq

private def box10541_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram16_run0 0 0 3 4 (72164008717866) false).map Grid.toRows)
private def box10541_9_gram16_left : Option (Grid 12) := box10541_9_gram16_leftRows.map Grid.ofRows
private theorem box10541_9_gram16_left_eq : splitChild? row10541Orientation.signs box10541_9_gram16_run0 0 0 3 4 (72164008717866) false = box10541_9_gram16_left := by decide +kernel

private def box10541_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram16_run0 0 0 3 4 (72164008717866) true).map Grid.toRows)
private def box10541_9_gram16_right : Option (Grid 12) := box10541_9_gram16_rightRows.map Grid.ofRows
private theorem box10541_9_gram16_right_eq : splitChild? row10541Orientation.signs box10541_9_gram16_run0 0 0 3 4 (72164008717866) true = box10541_9_gram16_right := by decide +kernel

private def box10541_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram16_left.bind (run row10541Orientation.signs 5 0x80434380408380439341))).map Grid.toRows)
private def box10541_9_gram17_run0 : Option (Grid 12) := box10541_9_gram17_run0Rows.map Grid.ofRows
private theorem box10541_9_gram17_run0_eq : (box10541_9_gram16_left.bind (run row10541Orientation.signs 5 0x80434380408380439341)) = box10541_9_gram17_run0 := by decide +kernel

private theorem box10541_9_gram17_run : box10541_9_gram16_left.bind (run row10541Orientation.signs 5 0x80434380408380439341) = box10541_9_gram17_run0 :=
  box10541_9_gram17_run0_eq

private def box10541_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram17_run0 0 0 3 6 (92379220116636) false).map Grid.toRows)
private def box10541_9_gram17_left : Option (Grid 12) := box10541_9_gram17_leftRows.map Grid.ofRows
private theorem box10541_9_gram17_left_eq : splitChild? row10541Orientation.signs box10541_9_gram17_run0 0 0 3 6 (92379220116636) false = box10541_9_gram17_left := by decide +kernel

private def box10541_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram17_run0 0 0 3 6 (92379220116636) true).map Grid.toRows)
private def box10541_9_gram17_right : Option (Grid 12) := box10541_9_gram17_rightRows.map Grid.ofRows
private theorem box10541_9_gram17_right_eq : splitChild? row10541Orientation.signs box10541_9_gram17_run0 0 0 3 6 (92379220116636) true = box10541_9_gram17_right := by decide +kernel

private def box10541_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram17_left.bind (run row10541Orientation.signs 14 0x62939263936292719761213097647263326074306130706361436043))).map Grid.toRows)
private def box10541_9_gram18_run0 : Option (Grid 12) := box10541_9_gram18_run0Rows.map Grid.ofRows
private theorem box10541_9_gram18_run0_eq : (box10541_9_gram17_left.bind (run row10541Orientation.signs 14 0x62939263936292719761213097647263326074306130706361436043)) = box10541_9_gram18_run0 := by decide +kernel

private theorem box10541_9_gram18_run : box10541_9_gram17_left.bind (run row10541Orientation.signs 14 0x62939263936292719761213097647263326074306130706361436043) = box10541_9_gram18_run0 :=
  box10541_9_gram18_run0_eq

def box10541_9_gram18 : Tree 12 := .close 14 0x62939263936292719761213097647263326074306130706361436043
private theorem box10541_9_gram18_checked : box10541_9_gram18.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box10541_9_gram18_run (by decide +kernel)

private def box10541_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram17_right.bind (run row10541Orientation.signs 4 0x7430726370634380))).map Grid.toRows)
private def box10541_9_gram19_run0 : Option (Grid 12) := box10541_9_gram19_run0Rows.map Grid.ofRows
private theorem box10541_9_gram19_run0_eq : (box10541_9_gram17_right.bind (run row10541Orientation.signs 4 0x7430726370634380)) = box10541_9_gram19_run0 := by decide +kernel

private theorem box10541_9_gram19_run : box10541_9_gram17_right.bind (run row10541Orientation.signs 4 0x7430726370634380) = box10541_9_gram19_run0 :=
  box10541_9_gram19_run0_eq

private def box10541_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram19_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box10541_9_gram19_left : Option (Grid 12) := box10541_9_gram19_leftRows.map Grid.ofRows
private theorem box10541_9_gram19_left_eq : splitChild? row10541Orientation.signs box10541_9_gram19_run0 0 0 4 6 (-184461637789601) false = box10541_9_gram19_left := by decide +kernel

private def box10541_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram19_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box10541_9_gram19_right : Option (Grid 12) := box10541_9_gram19_rightRows.map Grid.ofRows
private theorem box10541_9_gram19_right_eq : splitChild? row10541Orientation.signs box10541_9_gram19_run0 0 0 4 6 (-184461637789601) true = box10541_9_gram19_right := by decide +kernel

private def box10541_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram19_left.bind (run row10541Orientation.signs 11 0x32969243936292713240429697649271749642769764))).map Grid.toRows)
private def box10541_9_gram20_run0 : Option (Grid 12) := box10541_9_gram20_run0Rows.map Grid.ofRows
private theorem box10541_9_gram20_run0_eq : (box10541_9_gram19_left.bind (run row10541Orientation.signs 11 0x32969243936292713240429697649271749642769764)) = box10541_9_gram20_run0 := by decide +kernel

private theorem box10541_9_gram20_run : box10541_9_gram19_left.bind (run row10541Orientation.signs 11 0x32969243936292713240429697649271749642769764) = box10541_9_gram20_run0 :=
  box10541_9_gram20_run0_eq

def box10541_9_gram20 : Tree 12 := .close 11 0x32969243936292713240429697649271749642769764
private theorem box10541_9_gram20_checked : box10541_9_gram20.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box10541_9_gram20_run (by decide +kernel)

private def box10541_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram19_right.bind (run row10541Orientation.signs 4 0x9376976493647463))).map Grid.toRows)
private def box10541_9_gram21_run0 : Option (Grid 12) := box10541_9_gram21_run0Rows.map Grid.ofRows
private theorem box10541_9_gram21_run0_eq : (box10541_9_gram19_right.bind (run row10541Orientation.signs 4 0x9376976493647463)) = box10541_9_gram21_run0 := by decide +kernel

private theorem box10541_9_gram21_run : box10541_9_gram19_right.bind (run row10541Orientation.signs 4 0x9376976493647463) = box10541_9_gram21_run0 :=
  box10541_9_gram21_run0_eq

def box10541_9_gram21 : Tree 12 := .close 4 0x9376976493647463
private theorem box10541_9_gram21_checked : box10541_9_gram21.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box10541_9_gram21_run (by decide +kernel)

def box10541_9_gram19 : Tree 12 := .split 4 0x7430726370634380 4 6 (-184461637789601) box10541_9_gram20 box10541_9_gram21
private theorem box10541_9_gram19_checked : box10541_9_gram19.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box10541_9_gram19_run box10541_9_gram19_left_eq box10541_9_gram19_right_eq box10541_9_gram20_checked box10541_9_gram21_checked

def box10541_9_gram17 : Tree 12 := .split 5 0x80434380408380439341 3 6 (92379220116636) box10541_9_gram18 box10541_9_gram19
private theorem box10541_9_gram17_checked : box10541_9_gram17.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box10541_9_gram17_run box10541_9_gram17_left_eq box10541_9_gram17_right_eq box10541_9_gram18_checked box10541_9_gram19_checked

private def box10541_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram16_right.bind (run row10541Orientation.signs 4 0x74308143a0434031))).map Grid.toRows)
private def box10541_9_gram22_run0 : Option (Grid 12) := box10541_9_gram22_run0Rows.map Grid.ofRows
private theorem box10541_9_gram22_run0_eq : (box10541_9_gram16_right.bind (run row10541Orientation.signs 4 0x74308143a0434031)) = box10541_9_gram22_run0 := by decide +kernel

private theorem box10541_9_gram22_run : box10541_9_gram16_right.bind (run row10541Orientation.signs 4 0x74308143a0434031) = box10541_9_gram22_run0 :=
  box10541_9_gram22_run0_eq

private def box10541_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram22_run0 0 0 3 6 (92379220116636) false).map Grid.toRows)
private def box10541_9_gram22_left : Option (Grid 12) := box10541_9_gram22_leftRows.map Grid.ofRows
private theorem box10541_9_gram22_left_eq : splitChild? row10541Orientation.signs box10541_9_gram22_run0 0 0 3 6 (92379220116636) false = box10541_9_gram22_left := by decide +kernel

private def box10541_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram22_run0 0 0 3 6 (92379220116636) true).map Grid.toRows)
private def box10541_9_gram22_right : Option (Grid 12) := box10541_9_gram22_rightRows.map Grid.ofRows
private theorem box10541_9_gram22_right_eq : splitChild? row10541Orientation.signs box10541_9_gram22_run0 0 0 3 6 (92379220116636) true = box10541_9_gram22_right := by decide +kernel

private def box10541_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram22_left.bind (run row10541Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box10541_9_gram23_run0 : Option (Grid 12) := box10541_9_gram23_run0Rows.map Grid.ofRows
private theorem box10541_9_gram23_run0_eq : (box10541_9_gram22_left.bind (run row10541Orientation.signs 2 0x86737263)) = box10541_9_gram23_run0 := by decide +kernel

private theorem box10541_9_gram23_run : box10541_9_gram22_left.bind (run row10541Orientation.signs 2 0x86737263) = box10541_9_gram23_run0 :=
  box10541_9_gram23_run0_eq

private def box10541_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram23_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box10541_9_gram23_left : Option (Grid 12) := box10541_9_gram23_leftRows.map Grid.ofRows
private theorem box10541_9_gram23_left_eq : splitChild? row10541Orientation.signs box10541_9_gram23_run0 0 0 4 6 (-184461637789601) false = box10541_9_gram23_left := by decide +kernel

private def box10541_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram23_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box10541_9_gram23_right : Option (Grid 12) := box10541_9_gram23_rightRows.map Grid.ofRows
private theorem box10541_9_gram23_right_eq : splitChild? row10541Orientation.signs box10541_9_gram23_run0 0 0 4 6 (-184461637789601) true = box10541_9_gram23_right := by decide +kernel

private def box10541_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram23_left.bind (run row10541Orientation.signs 12 0x429392639362324042969384927198319376427697647496))).map Grid.toRows)
private def box10541_9_gram24_run0 : Option (Grid 12) := box10541_9_gram24_run0Rows.map Grid.ofRows
private theorem box10541_9_gram24_run0_eq : (box10541_9_gram23_left.bind (run row10541Orientation.signs 12 0x429392639362324042969384927198319376427697647496)) = box10541_9_gram24_run0 := by decide +kernel

private theorem box10541_9_gram24_run : box10541_9_gram23_left.bind (run row10541Orientation.signs 12 0x429392639362324042969384927198319376427697647496) = box10541_9_gram24_run0 :=
  box10541_9_gram24_run0_eq

def box10541_9_gram24 : Tree 12 := .close 12 0x429392639362324042969384927198319376427697647496
private theorem box10541_9_gram24_checked : box10541_9_gram24.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box10541_9_gram24_run (by decide +kernel)

private def box10541_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram23_right.bind (run row10541Orientation.signs 13 0x639493649362927197613240613042966043927160a886949764))).map Grid.toRows)
private def box10541_9_gram25_run0 : Option (Grid 12) := box10541_9_gram25_run0Rows.map Grid.ofRows
private theorem box10541_9_gram25_run0_eq : (box10541_9_gram23_right.bind (run row10541Orientation.signs 13 0x639493649362927197613240613042966043927160a886949764)) = box10541_9_gram25_run0 := by decide +kernel

private theorem box10541_9_gram25_run : box10541_9_gram23_right.bind (run row10541Orientation.signs 13 0x639493649362927197613240613042966043927160a886949764) = box10541_9_gram25_run0 :=
  box10541_9_gram25_run0_eq

def box10541_9_gram25 : Tree 12 := .close 13 0x639493649362927197613240613042966043927160a886949764
private theorem box10541_9_gram25_checked : box10541_9_gram25.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box10541_9_gram25_run (by decide +kernel)

def box10541_9_gram23 : Tree 12 := .split 2 0x86737263 4 6 (-184461637789601) box10541_9_gram24 box10541_9_gram25
private theorem box10541_9_gram23_checked : box10541_9_gram23.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box10541_9_gram23_run box10541_9_gram23_left_eq box10541_9_gram23_right_eq box10541_9_gram24_checked box10541_9_gram25_checked

private def box10541_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram22_right.bind (run row10541Orientation.signs 3 0x743072637063))).map Grid.toRows)
private def box10541_9_gram26_run0 : Option (Grid 12) := box10541_9_gram26_run0Rows.map Grid.ofRows
private theorem box10541_9_gram26_run0_eq : (box10541_9_gram22_right.bind (run row10541Orientation.signs 3 0x743072637063)) = box10541_9_gram26_run0 := by decide +kernel

private theorem box10541_9_gram26_run : box10541_9_gram22_right.bind (run row10541Orientation.signs 3 0x743072637063) = box10541_9_gram26_run0 :=
  box10541_9_gram26_run0_eq

private def box10541_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram26_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box10541_9_gram26_left : Option (Grid 12) := box10541_9_gram26_leftRows.map Grid.ofRows
private theorem box10541_9_gram26_left_eq : splitChild? row10541Orientation.signs box10541_9_gram26_run0 0 0 4 6 (-184461637789601) false = box10541_9_gram26_left := by decide +kernel

private def box10541_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram26_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box10541_9_gram26_right : Option (Grid 12) := box10541_9_gram26_rightRows.map Grid.ofRows
private theorem box10541_9_gram26_right_eq : splitChild? row10541Orientation.signs box10541_9_gram26_run0 0 0 4 6 (-184461637789601) true = box10541_9_gram26_right := by decide +kernel

private def box10541_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram26_left.bind (run row10541Orientation.signs 15 0x9062923193402130936290626032324042969084927198a4a96497647496))).map Grid.toRows)
private def box10541_9_gram27_run0 : Option (Grid 12) := box10541_9_gram27_run0Rows.map Grid.ofRows
private theorem box10541_9_gram27_run0_eq : (box10541_9_gram26_left.bind (run row10541Orientation.signs 15 0x9062923193402130936290626032324042969084927198a4a96497647496)) = box10541_9_gram27_run0 := by decide +kernel

private theorem box10541_9_gram27_run : box10541_9_gram26_left.bind (run row10541Orientation.signs 15 0x9062923193402130936290626032324042969084927198a4a96497647496) = box10541_9_gram27_run0 :=
  box10541_9_gram27_run0_eq

def box10541_9_gram27 : Tree 12 := .close 15 0x9062923193402130936290626032324042969084927198a4a96497647496
private theorem box10541_9_gram27_checked : box10541_9_gram27.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box10541_9_gram27_run (by decide +kernel)

private def box10541_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram26_right.bind (run row10541Orientation.signs 19 0x109393629062923193403240213042639362906260323240429693849084927198a4a9649764))).map Grid.toRows)
private def box10541_9_gram28_run0 : Option (Grid 12) := box10541_9_gram28_run0Rows.map Grid.ofRows
private theorem box10541_9_gram28_run0_eq : (box10541_9_gram26_right.bind (run row10541Orientation.signs 19 0x109393629062923193403240213042639362906260323240429693849084927198a4a9649764)) = box10541_9_gram28_run0 := by decide +kernel

private theorem box10541_9_gram28_run : box10541_9_gram26_right.bind (run row10541Orientation.signs 19 0x109393629062923193403240213042639362906260323240429693849084927198a4a9649764) = box10541_9_gram28_run0 :=
  box10541_9_gram28_run0_eq

def box10541_9_gram28 : Tree 12 := .close 19 0x109393629062923193403240213042639362906260323240429693849084927198a4a9649764
private theorem box10541_9_gram28_checked : box10541_9_gram28.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box10541_9_gram28_run (by decide +kernel)

def box10541_9_gram26 : Tree 12 := .split 3 0x743072637063 4 6 (-184461637789601) box10541_9_gram27 box10541_9_gram28
private theorem box10541_9_gram26_checked : box10541_9_gram26.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box10541_9_gram26_run box10541_9_gram26_left_eq box10541_9_gram26_right_eq box10541_9_gram27_checked box10541_9_gram28_checked

def box10541_9_gram22 : Tree 12 := .split 4 0x74308143a0434031 3 6 (92379220116636) box10541_9_gram23 box10541_9_gram26
private theorem box10541_9_gram22_checked : box10541_9_gram22.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box10541_9_gram22_run box10541_9_gram22_left_eq box10541_9_gram22_right_eq box10541_9_gram23_checked box10541_9_gram26_checked

def box10541_9_gram16 : Tree 12 := .split 6 0xa04198a4a194a9647496a694 3 4 (72164008717866) box10541_9_gram17 box10541_9_gram22
private theorem box10541_9_gram16_checked : box10541_9_gram16.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box10541_9_gram16_run box10541_9_gram16_left_eq box10541_9_gram16_right_eq box10541_9_gram17_checked box10541_9_gram22_checked

private theorem box10541_9_gram29_run : box10541_9_gram15_right.bind (run row10541Orientation.signs 0 0x0) = box10541_9_gram15_right :=
  run_from_zero row10541Orientation.signs 0 box10541_9_gram15_right

private def box10541_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram15_right 0 0 3 4 (72164008717866) false).map Grid.toRows)
private def box10541_9_gram29_left : Option (Grid 12) := box10541_9_gram29_leftRows.map Grid.ofRows
private theorem box10541_9_gram29_left_eq : splitChild? row10541Orientation.signs box10541_9_gram15_right 0 0 3 4 (72164008717866) false = box10541_9_gram29_left := by decide +kernel

private def box10541_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram15_right 0 0 3 4 (72164008717866) true).map Grid.toRows)
private def box10541_9_gram29_right : Option (Grid 12) := box10541_9_gram29_rightRows.map Grid.ofRows
private theorem box10541_9_gram29_right_eq : splitChild? row10541Orientation.signs box10541_9_gram15_right 0 0 3 4 (72164008717866) true = box10541_9_gram29_right := by decide +kernel

private def box10541_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram29_left.bind (run row10541Orientation.signs 16 0x6493936292719761326061406130213097647263604332607430408360439341))).map Grid.toRows)
private def box10541_9_gram30_run0 : Option (Grid 12) := box10541_9_gram30_run0Rows.map Grid.ofRows
private theorem box10541_9_gram30_run0_eq : (box10541_9_gram29_left.bind (run row10541Orientation.signs 16 0x6493936292719761326061406130213097647263604332607430408360439341)) = box10541_9_gram30_run0 := by decide +kernel

private theorem box10541_9_gram30_run : box10541_9_gram29_left.bind (run row10541Orientation.signs 16 0x6493936292719761326061406130213097647263604332607430408360439341) = box10541_9_gram30_run0 :=
  box10541_9_gram30_run0_eq

def box10541_9_gram30 : Tree 12 := .close 16 0x6493936292719761326061406130213097647263604332607430408360439341
private theorem box10541_9_gram30_checked : box10541_9_gram30.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box10541_9_gram30_run (by decide +kernel)

private def box10541_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram29_right.bind (run row10541Orientation.signs 2 0x81434031))).map Grid.toRows)
private def box10541_9_gram31_run0 : Option (Grid 12) := box10541_9_gram31_run0Rows.map Grid.ofRows
private theorem box10541_9_gram31_run0_eq : (box10541_9_gram29_right.bind (run row10541Orientation.signs 2 0x81434031)) = box10541_9_gram31_run0 := by decide +kernel

private theorem box10541_9_gram31_run : box10541_9_gram29_right.bind (run row10541Orientation.signs 2 0x81434031) = box10541_9_gram31_run0 :=
  box10541_9_gram31_run0_eq

private def box10541_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram31_run0 0 0 3 6 (92379220116636) false).map Grid.toRows)
private def box10541_9_gram31_left : Option (Grid 12) := box10541_9_gram31_leftRows.map Grid.ofRows
private theorem box10541_9_gram31_left_eq : splitChild? row10541Orientation.signs box10541_9_gram31_run0 0 0 3 6 (92379220116636) false = box10541_9_gram31_left := by decide +kernel

private def box10541_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram31_run0 0 0 3 6 (92379220116636) true).map Grid.toRows)
private def box10541_9_gram31_right : Option (Grid 12) := box10541_9_gram31_rightRows.map Grid.ofRows
private theorem box10541_9_gram31_right_eq : splitChild? row10541Orientation.signs box10541_9_gram31_run0 0 0 3 6 (92379220116636) true = box10541_9_gram31_right := by decide +kernel

private def box10541_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram31_left.bind (run row10541Orientation.signs 11 0x93646493936292719761326061309764746372636043))).map Grid.toRows)
private def box10541_9_gram32_run0 : Option (Grid 12) := box10541_9_gram32_run0Rows.map Grid.ofRows
private theorem box10541_9_gram32_run0_eq : (box10541_9_gram31_left.bind (run row10541Orientation.signs 11 0x93646493936292719761326061309764746372636043)) = box10541_9_gram32_run0 := by decide +kernel

private theorem box10541_9_gram32_run : box10541_9_gram31_left.bind (run row10541Orientation.signs 11 0x93646493936292719761326061309764746372636043) = box10541_9_gram32_run0 :=
  box10541_9_gram32_run0_eq

def box10541_9_gram32 : Tree 12 := .close 11 0x93646493936292719761326061309764746372636043
private theorem box10541_9_gram32_checked : box10541_9_gram32.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box10541_9_gram32_run (by decide +kernel)

private def box10541_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram31_right.bind (run row10541Orientation.signs 14 0x20966094908490629871927197617260613097647063604374306073))).map Grid.toRows)
private def box10541_9_gram33_run0 : Option (Grid 12) := box10541_9_gram33_run0Rows.map Grid.ofRows
private theorem box10541_9_gram33_run0_eq : (box10541_9_gram31_right.bind (run row10541Orientation.signs 14 0x20966094908490629871927197617260613097647063604374306073)) = box10541_9_gram33_run0 := by decide +kernel

private theorem box10541_9_gram33_run : box10541_9_gram31_right.bind (run row10541Orientation.signs 14 0x20966094908490629871927197617260613097647063604374306073) = box10541_9_gram33_run0 :=
  box10541_9_gram33_run0_eq

def box10541_9_gram33 : Tree 12 := .close 14 0x20966094908490629871927197617260613097647063604374306073
private theorem box10541_9_gram33_checked : box10541_9_gram33.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box10541_9_gram33_run (by decide +kernel)

def box10541_9_gram31 : Tree 12 := .split 2 0x81434031 3 6 (92379220116636) box10541_9_gram32 box10541_9_gram33
private theorem box10541_9_gram31_checked : box10541_9_gram31.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box10541_9_gram31_run box10541_9_gram31_left_eq box10541_9_gram31_right_eq box10541_9_gram32_checked box10541_9_gram33_checked

def box10541_9_gram29 : Tree 12 := .split 0 0x0 3 4 (72164008717866) box10541_9_gram30 box10541_9_gram31
private theorem box10541_9_gram29_checked : box10541_9_gram29.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box10541_9_gram29_run box10541_9_gram29_left_eq box10541_9_gram29_right_eq box10541_9_gram30_checked box10541_9_gram31_checked

def box10541_9_gram15 : Tree 12 := .split 0 0x0 4 6 (-161441033371360) box10541_9_gram16 box10541_9_gram29
private theorem box10541_9_gram15_checked : box10541_9_gram15.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box10541_9_gram15_run box10541_9_gram15_left_eq box10541_9_gram15_right_eq box10541_9_gram16_checked box10541_9_gram29_checked

def box10541_9_gram3 : Tree 12 := .split 7 0x4031438040314380934190414031 3 6 (69358615698395) box10541_9_gram4 box10541_9_gram15
private theorem box10541_9_gram3_checked : box10541_9_gram3.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box10541_9_gram3_run box10541_9_gram3_left_eq box10541_9_gram3_right_eq box10541_9_gram4_checked box10541_9_gram15_checked

private def box10541_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram2_right.bind (run row10541Orientation.signs 5 0x40314310403143104031))).map Grid.toRows)
private def box10541_9_gram34_run0 : Option (Grid 12) := box10541_9_gram34_run0Rows.map Grid.ofRows
private theorem box10541_9_gram34_run0_eq : (box10541_9_gram2_right.bind (run row10541Orientation.signs 5 0x40314310403143104031)) = box10541_9_gram34_run0 := by decide +kernel

private theorem box10541_9_gram34_run : box10541_9_gram2_right.bind (run row10541Orientation.signs 5 0x40314310403143104031) = box10541_9_gram34_run0 :=
  box10541_9_gram34_run0_eq

private def box10541_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram34_run0 0 0 3 6 (69358615698395) false).map Grid.toRows)
private def box10541_9_gram34_left : Option (Grid 12) := box10541_9_gram34_leftRows.map Grid.ofRows
private theorem box10541_9_gram34_left_eq : splitChild? row10541Orientation.signs box10541_9_gram34_run0 0 0 3 6 (69358615698395) false = box10541_9_gram34_left := by decide +kernel

private def box10541_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram34_run0 0 0 3 6 (69358615698395) true).map Grid.toRows)
private def box10541_9_gram34_right : Option (Grid 12) := box10541_9_gram34_rightRows.map Grid.ofRows
private theorem box10541_9_gram34_right_eq : splitChild? row10541Orientation.signs box10541_9_gram34_run0 0 0 3 6 (69358615698395) true = box10541_9_gram34_right := by decide +kernel

private def box10541_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram34_left.bind (run row10541Orientation.signs 11 0x814340314310421086736173a0438043603240314310))).map Grid.toRows)
private def box10541_9_gram35_run0 : Option (Grid 12) := box10541_9_gram35_run0Rows.map Grid.ofRows
private theorem box10541_9_gram35_run0_eq : (box10541_9_gram34_left.bind (run row10541Orientation.signs 11 0x814340314310421086736173a0438043603240314310)) = box10541_9_gram35_run0 := by decide +kernel

private theorem box10541_9_gram35_run : box10541_9_gram34_left.bind (run row10541Orientation.signs 11 0x814340314310421086736173a0438043603240314310) = box10541_9_gram35_run0 :=
  box10541_9_gram35_run0_eq

private def box10541_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram35_run0 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box10541_9_gram35_left : Option (Grid 12) := box10541_9_gram35_leftRows.map Grid.ofRows
private theorem box10541_9_gram35_left_eq : splitChild? row10541Orientation.signs box10541_9_gram35_run0 0 0 4 6 (-161441033371360) false = box10541_9_gram35_left := by decide +kernel

private def box10541_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram35_run0 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box10541_9_gram35_right : Option (Grid 12) := box10541_9_gram35_rightRows.map Grid.ofRows
private theorem box10541_9_gram35_right_eq : splitChild? row10541Orientation.signs box10541_9_gram35_run0 0 0 4 6 (-161441033371360) true = box10541_9_gram35_right := by decide +kernel

private def box10541_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram35_left.bind (run row10541Orientation.signs 31 0x90849062603298719271976132406140213091849764726360329861863132606140743042a361837063604360a88694a3949384a04198a4a194a964a694))).map Grid.toRows)
private def box10541_9_gram36_run0 : Option (Grid 12) := box10541_9_gram36_run0Rows.map Grid.ofRows
private theorem box10541_9_gram36_run0_eq : (box10541_9_gram35_left.bind (run row10541Orientation.signs 31 0x90849062603298719271976132406140213091849764726360329861863132606140743042a361837063604360a88694a3949384a04198a4a194a964a694)) = box10541_9_gram36_run0 := by decide +kernel

private theorem box10541_9_gram36_run : box10541_9_gram35_left.bind (run row10541Orientation.signs 31 0x90849062603298719271976132406140213091849764726360329861863132606140743042a361837063604360a88694a3949384a04198a4a194a964a694) = box10541_9_gram36_run0 :=
  box10541_9_gram36_run0_eq

def box10541_9_gram36 : Tree 12 := .close 31 0x90849062603298719271976132406140213091849764726360329861863132606140743042a361837063604360a88694a3949384a04198a4a194a964a694
private theorem box10541_9_gram36_checked : box10541_9_gram36.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box10541_9_gram36_run (by decide +kernel)

private def box10541_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram35_right.bind (run row10541Orientation.signs 5 0x81636143614086946043))).map Grid.toRows)
private def box10541_9_gram37_run0 : Option (Grid 12) := box10541_9_gram37_run0Rows.map Grid.ofRows
private theorem box10541_9_gram37_run0_eq : (box10541_9_gram35_right.bind (run row10541Orientation.signs 5 0x81636143614086946043)) = box10541_9_gram37_run0 := by decide +kernel

private theorem box10541_9_gram37_run : box10541_9_gram35_right.bind (run row10541Orientation.signs 5 0x81636143614086946043) = box10541_9_gram37_run0 :=
  box10541_9_gram37_run0_eq

def box10541_9_gram37 : Tree 12 := .close 5 0x81636143614086946043
private theorem box10541_9_gram37_checked : box10541_9_gram37.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box10541_9_gram37_run (by decide +kernel)

def box10541_9_gram35 : Tree 12 := .split 11 0x814340314310421086736173a0438043603240314310 4 6 (-161441033371360) box10541_9_gram36 box10541_9_gram37
private theorem box10541_9_gram35_checked : box10541_9_gram35.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box10541_9_gram35_run box10541_9_gram35_left_eq box10541_9_gram35_right_eq box10541_9_gram36_checked box10541_9_gram37_checked

private def box10541_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram34_right.bind (run row10541Orientation.signs 13 0x743070838143a043804390414031431040314310403143104210))).map Grid.toRows)
private def box10541_9_gram38_run0 : Option (Grid 12) := box10541_9_gram38_run0Rows.map Grid.ofRows
private theorem box10541_9_gram38_run0_eq : (box10541_9_gram34_right.bind (run row10541Orientation.signs 13 0x743070838143a043804390414031431040314310403143104210)) = box10541_9_gram38_run0 := by decide +kernel

private theorem box10541_9_gram38_run : box10541_9_gram34_right.bind (run row10541Orientation.signs 13 0x743070838143a043804390414031431040314310403143104210) = box10541_9_gram38_run0 :=
  box10541_9_gram38_run0_eq

private def box10541_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram38_run0 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box10541_9_gram38_left : Option (Grid 12) := box10541_9_gram38_leftRows.map Grid.ofRows
private theorem box10541_9_gram38_left_eq : splitChild? row10541Orientation.signs box10541_9_gram38_run0 0 0 4 6 (-161441033371360) false = box10541_9_gram38_left := by decide +kernel

private def box10541_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram38_run0 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box10541_9_gram38_right : Option (Grid 12) := box10541_9_gram38_rightRows.map Grid.ofRows
private theorem box10541_9_gram38_right_eq : splitChild? row10541Orientation.signs box10541_9_gram38_run0 0 0 4 6 (-161441033371360) true = box10541_9_gram38_right := by decide +kernel

private def box10541_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram38_left.bind (run row10541Orientation.signs 5 0x9384749698a4a964a643))).map Grid.toRows)
private def box10541_9_gram39_run0 : Option (Grid 12) := box10541_9_gram39_run0Rows.map Grid.ofRows
private theorem box10541_9_gram39_run0_eq : (box10541_9_gram38_left.bind (run row10541Orientation.signs 5 0x9384749698a4a964a643)) = box10541_9_gram39_run0 := by decide +kernel

private theorem box10541_9_gram39_run : box10541_9_gram38_left.bind (run row10541Orientation.signs 5 0x9384749698a4a964a643) = box10541_9_gram39_run0 :=
  box10541_9_gram39_run0_eq

private def box10541_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram39_run0 0 0 3 6 (92379220116636) false).map Grid.toRows)
private def box10541_9_gram39_left : Option (Grid 12) := box10541_9_gram39_leftRows.map Grid.ofRows
private theorem box10541_9_gram39_left_eq : splitChild? row10541Orientation.signs box10541_9_gram39_run0 0 0 3 6 (92379220116636) false = box10541_9_gram39_left := by decide +kernel

private def box10541_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram39_run0 0 0 3 6 (92379220116636) true).map Grid.toRows)
private def box10541_9_gram39_right : Option (Grid 12) := box10541_9_gram39_rightRows.map Grid.ofRows
private theorem box10541_9_gram39_right_eq : splitChild? row10541Orientation.signs box10541_9_gram39_run0 0 0 3 6 (92379220116636) true = box10541_9_gram39_right := by decide +kernel

private theorem box10541_9_gram40_run : box10541_9_gram39_left.bind (run row10541Orientation.signs 0 0x0) = box10541_9_gram39_left :=
  run_from_zero row10541Orientation.signs 0 box10541_9_gram39_left

private def box10541_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram39_left 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box10541_9_gram40_left : Option (Grid 12) := box10541_9_gram40_leftRows.map Grid.ofRows
private theorem box10541_9_gram40_left_eq : splitChild? row10541Orientation.signs box10541_9_gram39_left 0 0 4 6 (-184461637789601) false = box10541_9_gram40_left := by decide +kernel

private def box10541_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram39_left 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box10541_9_gram40_right : Option (Grid 12) := box10541_9_gram40_rightRows.map Grid.ofRows
private theorem box10541_9_gram40_right_eq : splitChild? row10541Orientation.signs box10541_9_gram39_left 0 0 4 6 (-184461637789601) true = box10541_9_gram40_right := by decide +kernel

private def box10541_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram40_left.bind (run row10541Orientation.signs 18 0x90629231324060a8937691849084976442a3a0419831749693a48694a394a194a964a643))).map Grid.toRows)
private def box10541_9_gram41_run0 : Option (Grid 12) := box10541_9_gram41_run0Rows.map Grid.ofRows
private theorem box10541_9_gram41_run0_eq : (box10541_9_gram40_left.bind (run row10541Orientation.signs 18 0x90629231324060a8937691849084976442a3a0419831749693a48694a394a194a964a643)) = box10541_9_gram41_run0 := by decide +kernel

private theorem box10541_9_gram41_run : box10541_9_gram40_left.bind (run row10541Orientation.signs 18 0x90629231324060a8937691849084976442a3a0419831749693a48694a394a194a964a643) = box10541_9_gram41_run0 :=
  box10541_9_gram41_run0_eq

def box10541_9_gram41 : Tree 12 := .close 18 0x90629231324060a8937691849084976442a3a0419831749693a48694a394a194a964a643
private theorem box10541_9_gram41_checked : box10541_9_gram41.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box10541_9_gram41_run (by decide +kernel)

private def box10541_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram40_right.bind (run row10541Orientation.signs 4 0x9376976493647463))).map Grid.toRows)
private def box10541_9_gram42_run0 : Option (Grid 12) := box10541_9_gram42_run0Rows.map Grid.ofRows
private theorem box10541_9_gram42_run0_eq : (box10541_9_gram40_right.bind (run row10541Orientation.signs 4 0x9376976493647463)) = box10541_9_gram42_run0 := by decide +kernel

private theorem box10541_9_gram42_run : box10541_9_gram40_right.bind (run row10541Orientation.signs 4 0x9376976493647463) = box10541_9_gram42_run0 :=
  box10541_9_gram42_run0_eq

def box10541_9_gram42 : Tree 12 := .close 4 0x9376976493647463
private theorem box10541_9_gram42_checked : box10541_9_gram42.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram40_right = true :=
  Tree.checkToFrom_close_eq box10541_9_gram42_run (by decide +kernel)

def box10541_9_gram40 : Tree 12 := .split 0 0x0 4 6 (-184461637789601) box10541_9_gram41 box10541_9_gram42
private theorem box10541_9_gram40_checked : box10541_9_gram40.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram39_left = true :=
  Tree.checkToFrom_split_eq box10541_9_gram40_run box10541_9_gram40_left_eq box10541_9_gram40_right_eq box10541_9_gram41_checked box10541_9_gram42_checked

private def box10541_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram39_right.bind (run row10541Orientation.signs 6 0x6073708387a3a140a3947263))).map Grid.toRows)
private def box10541_9_gram43_run0 : Option (Grid 12) := box10541_9_gram43_run0Rows.map Grid.ofRows
private theorem box10541_9_gram43_run0_eq : (box10541_9_gram39_right.bind (run row10541Orientation.signs 6 0x6073708387a3a140a3947263)) = box10541_9_gram43_run0 := by decide +kernel

private theorem box10541_9_gram43_run : box10541_9_gram39_right.bind (run row10541Orientation.signs 6 0x6073708387a3a140a3947263) = box10541_9_gram43_run0 :=
  box10541_9_gram43_run0_eq

private def box10541_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram43_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box10541_9_gram43_left : Option (Grid 12) := box10541_9_gram43_leftRows.map Grid.ofRows
private theorem box10541_9_gram43_left_eq : splitChild? row10541Orientation.signs box10541_9_gram43_run0 0 0 4 6 (-184461637789601) false = box10541_9_gram43_left := by decide +kernel

private def box10541_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram43_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box10541_9_gram43_right : Option (Grid 12) := box10541_9_gram43_rightRows.map Grid.ofRows
private theorem box10541_9_gram43_right_eq : splitChild? row10541Orientation.signs box10541_9_gram43_run0 0 0 4 6 (-184461637789601) true = box10541_9_gram43_right := by decide +kernel

private def box10541_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram43_left.bind (run row10541Orientation.signs 12 0x9084906292719761983197a693a461a4a194a964a6436143))).map Grid.toRows)
private def box10541_9_gram44_run0 : Option (Grid 12) := box10541_9_gram44_run0Rows.map Grid.ofRows
private theorem box10541_9_gram44_run0_eq : (box10541_9_gram43_left.bind (run row10541Orientation.signs 12 0x9084906292719761983197a693a461a4a194a964a6436143)) = box10541_9_gram44_run0 := by decide +kernel

private theorem box10541_9_gram44_run : box10541_9_gram43_left.bind (run row10541Orientation.signs 12 0x9084906292719761983197a693a461a4a194a964a6436143) = box10541_9_gram44_run0 :=
  box10541_9_gram44_run0_eq

def box10541_9_gram44 : Tree 12 := .close 12 0x9084906292719761983197a693a461a4a194a964a6436143
private theorem box10541_9_gram44_checked : box10541_9_gram44.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram43_left = true :=
  Tree.checkToFrom_close_eq box10541_9_gram44_run (by decide +kernel)

private def box10541_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram43_right.bind (run row10541Orientation.signs 8 0x90849062987192719761614097646043))).map Grid.toRows)
private def box10541_9_gram45_run0 : Option (Grid 12) := box10541_9_gram45_run0Rows.map Grid.ofRows
private theorem box10541_9_gram45_run0_eq : (box10541_9_gram43_right.bind (run row10541Orientation.signs 8 0x90849062987192719761614097646043)) = box10541_9_gram45_run0 := by decide +kernel

private theorem box10541_9_gram45_run : box10541_9_gram43_right.bind (run row10541Orientation.signs 8 0x90849062987192719761614097646043) = box10541_9_gram45_run0 :=
  box10541_9_gram45_run0_eq

def box10541_9_gram45 : Tree 12 := .close 8 0x90849062987192719761614097646043
private theorem box10541_9_gram45_checked : box10541_9_gram45.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram43_right = true :=
  Tree.checkToFrom_close_eq box10541_9_gram45_run (by decide +kernel)

def box10541_9_gram43 : Tree 12 := .split 6 0x6073708387a3a140a3947263 4 6 (-184461637789601) box10541_9_gram44 box10541_9_gram45
private theorem box10541_9_gram43_checked : box10541_9_gram43.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram39_right = true :=
  Tree.checkToFrom_split_eq box10541_9_gram43_run box10541_9_gram43_left_eq box10541_9_gram43_right_eq box10541_9_gram44_checked box10541_9_gram45_checked

def box10541_9_gram39 : Tree 12 := .split 5 0x9384749698a4a964a643 3 6 (92379220116636) box10541_9_gram40 box10541_9_gram43
private theorem box10541_9_gram39_checked : box10541_9_gram39.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram38_left = true :=
  Tree.checkToFrom_split_eq box10541_9_gram39_run box10541_9_gram39_left_eq box10541_9_gram39_right_eq box10541_9_gram40_checked box10541_9_gram43_checked

private def box10541_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram38_right.bind (run row10541Orientation.signs 3 0x938498719764))).map Grid.toRows)
private def box10541_9_gram46_run0 : Option (Grid 12) := box10541_9_gram46_run0Rows.map Grid.ofRows
private theorem box10541_9_gram46_run0_eq : (box10541_9_gram38_right.bind (run row10541Orientation.signs 3 0x938498719764)) = box10541_9_gram46_run0 := by decide +kernel

private theorem box10541_9_gram46_run : box10541_9_gram38_right.bind (run row10541Orientation.signs 3 0x938498719764) = box10541_9_gram46_run0 :=
  box10541_9_gram46_run0_eq

private def box10541_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram46_run0 0 0 3 6 (92379220116636) false).map Grid.toRows)
private def box10541_9_gram46_left : Option (Grid 12) := box10541_9_gram46_leftRows.map Grid.ofRows
private theorem box10541_9_gram46_left_eq : splitChild? row10541Orientation.signs box10541_9_gram46_run0 0 0 3 6 (92379220116636) false = box10541_9_gram46_left := by decide +kernel

private def box10541_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram46_run0 0 0 3 6 (92379220116636) true).map Grid.toRows)
private def box10541_9_gram46_right : Option (Grid 12) := box10541_9_gram46_rightRows.map Grid.ofRows
private theorem box10541_9_gram46_right_eq : splitChild? row10541Orientation.signs box10541_9_gram46_run0 0 0 3 6 (92379220116636) true = box10541_9_gram46_right := by decide +kernel

private def box10541_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram46_left.bind (run row10541Orientation.signs 14 0x90439362906260329271976172603260634061406430613070636043))).map Grid.toRows)
private def box10541_9_gram47_run0 : Option (Grid 12) := box10541_9_gram47_run0Rows.map Grid.ofRows
private theorem box10541_9_gram47_run0_eq : (box10541_9_gram46_left.bind (run row10541Orientation.signs 14 0x90439362906260329271976172603260634061406430613070636043)) = box10541_9_gram47_run0 := by decide +kernel

private theorem box10541_9_gram47_run : box10541_9_gram46_left.bind (run row10541Orientation.signs 14 0x90439362906260329271976172603260634061406430613070636043) = box10541_9_gram47_run0 :=
  box10541_9_gram47_run0_eq

def box10541_9_gram47 : Tree 12 := .close 14 0x90439362906260329271976172603260634061406430613070636043
private theorem box10541_9_gram47_checked : box10541_9_gram47.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram46_left = true :=
  Tree.checkToFrom_close_eq box10541_9_gram47_run (by decide +kernel)

private def box10541_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram46_right.bind (run row10541Orientation.signs 18 0x904393629062927197617260324061304296938470636043987192719764607374637263))).map Grid.toRows)
private def box10541_9_gram48_run0 : Option (Grid 12) := box10541_9_gram48_run0Rows.map Grid.ofRows
private theorem box10541_9_gram48_run0_eq : (box10541_9_gram46_right.bind (run row10541Orientation.signs 18 0x904393629062927197617260324061304296938470636043987192719764607374637263)) = box10541_9_gram48_run0 := by decide +kernel

private theorem box10541_9_gram48_run : box10541_9_gram46_right.bind (run row10541Orientation.signs 18 0x904393629062927197617260324061304296938470636043987192719764607374637263) = box10541_9_gram48_run0 :=
  box10541_9_gram48_run0_eq

def box10541_9_gram48 : Tree 12 := .close 18 0x904393629062927197617260324061304296938470636043987192719764607374637263
private theorem box10541_9_gram48_checked : box10541_9_gram48.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box10541_9_gram48_run (by decide +kernel)

def box10541_9_gram46 : Tree 12 := .split 3 0x938498719764 3 6 (92379220116636) box10541_9_gram47 box10541_9_gram48
private theorem box10541_9_gram46_checked : box10541_9_gram46.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram38_right = true :=
  Tree.checkToFrom_split_eq box10541_9_gram46_run box10541_9_gram46_left_eq box10541_9_gram46_right_eq box10541_9_gram47_checked box10541_9_gram48_checked

def box10541_9_gram38 : Tree 12 := .split 13 0x743070838143a043804390414031431040314310403143104210 4 6 (-161441033371360) box10541_9_gram39 box10541_9_gram46
private theorem box10541_9_gram38_checked : box10541_9_gram38.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram34_right = true :=
  Tree.checkToFrom_split_eq box10541_9_gram38_run box10541_9_gram38_left_eq box10541_9_gram38_right_eq box10541_9_gram39_checked box10541_9_gram46_checked

def box10541_9_gram34 : Tree 12 := .split 5 0x40314310403143104031 3 6 (69358615698395) box10541_9_gram35 box10541_9_gram38
private theorem box10541_9_gram34_checked : box10541_9_gram34.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box10541_9_gram34_run box10541_9_gram34_left_eq box10541_9_gram34_right_eq box10541_9_gram35_checked box10541_9_gram38_checked

def box10541_9_gram2 : Tree 12 := .split 0 0x0 3 4 (95465928584210) box10541_9_gram3 box10541_9_gram34
private theorem box10541_9_gram2_checked : box10541_9_gram2.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box10541_9_gram2_run box10541_9_gram2_left_eq box10541_9_gram2_right_eq box10541_9_gram3_checked box10541_9_gram34_checked

private def box10541_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram1_right.bind (run row10541Orientation.signs 5 0x43108694619440314310))).map Grid.toRows)
private def box10541_9_gram49_run0 : Option (Grid 12) := box10541_9_gram49_run0Rows.map Grid.ofRows
private theorem box10541_9_gram49_run0_eq : (box10541_9_gram1_right.bind (run row10541Orientation.signs 5 0x43108694619440314310)) = box10541_9_gram49_run0 := by decide +kernel

private theorem box10541_9_gram49_run : box10541_9_gram1_right.bind (run row10541Orientation.signs 5 0x43108694619440314310) = box10541_9_gram49_run0 :=
  box10541_9_gram49_run0_eq

private def box10541_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram49_run0 0 0 3 4 (95465928584210) false).map Grid.toRows)
private def box10541_9_gram49_left : Option (Grid 12) := box10541_9_gram49_leftRows.map Grid.ofRows
private theorem box10541_9_gram49_left_eq : splitChild? row10541Orientation.signs box10541_9_gram49_run0 0 0 3 4 (95465928584210) false = box10541_9_gram49_left := by decide +kernel

private def box10541_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram49_run0 0 0 3 4 (95465928584210) true).map Grid.toRows)
private def box10541_9_gram49_right : Option (Grid 12) := box10541_9_gram49_rightRows.map Grid.ofRows
private theorem box10541_9_gram49_right_eq : splitChild? row10541Orientation.signs box10541_9_gram49_run0 0 0 3 4 (95465928584210) true = box10541_9_gram49_right := by decide +kernel

private def box10541_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram49_left.bind (run row10541Orientation.signs 7 0x8143604340314380403143804031))).map Grid.toRows)
private def box10541_9_gram50_run0 : Option (Grid 12) := box10541_9_gram50_run0Rows.map Grid.ofRows
private theorem box10541_9_gram50_run0_eq : (box10541_9_gram49_left.bind (run row10541Orientation.signs 7 0x8143604340314380403143804031)) = box10541_9_gram50_run0 := by decide +kernel

private theorem box10541_9_gram50_run : box10541_9_gram49_left.bind (run row10541Orientation.signs 7 0x8143604340314380403143804031) = box10541_9_gram50_run0 :=
  box10541_9_gram50_run0_eq

private def box10541_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram50_run0 0 0 4 6 (-69358615698396) false).map Grid.toRows)
private def box10541_9_gram50_left : Option (Grid 12) := box10541_9_gram50_leftRows.map Grid.ofRows
private theorem box10541_9_gram50_left_eq : splitChild? row10541Orientation.signs box10541_9_gram50_run0 0 0 4 6 (-69358615698396) false = box10541_9_gram50_left := by decide +kernel

private def box10541_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram50_run0 0 0 4 6 (-69358615698396) true).map Grid.toRows)
private def box10541_9_gram50_right : Option (Grid 12) := box10541_9_gram50_rightRows.map Grid.ofRows
private theorem box10541_9_gram50_right_eq : splitChild? row10541Orientation.signs box10541_9_gram50_run0 0 0 4 6 (-69358615698396) true = box10541_9_gram50_right := by decide +kernel

private def box10541_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram50_left.bind (run row10541Orientation.signs 2 0x42768694))).map Grid.toRows)
private def box10541_9_gram51_run0 : Option (Grid 12) := box10541_9_gram51_run0Rows.map Grid.ofRows
private theorem box10541_9_gram51_run0_eq : (box10541_9_gram50_left.bind (run row10541Orientation.signs 2 0x42768694)) = box10541_9_gram51_run0 := by decide +kernel

private theorem box10541_9_gram51_run : box10541_9_gram50_left.bind (run row10541Orientation.signs 2 0x42768694) = box10541_9_gram51_run0 :=
  box10541_9_gram51_run0_eq

private def box10541_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram51_run0 0 0 3 6 (69358615698395) false).map Grid.toRows)
private def box10541_9_gram51_left : Option (Grid 12) := box10541_9_gram51_leftRows.map Grid.ofRows
private theorem box10541_9_gram51_left_eq : splitChild? row10541Orientation.signs box10541_9_gram51_run0 0 0 3 6 (69358615698395) false = box10541_9_gram51_left := by decide +kernel

private def box10541_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram51_run0 0 0 3 6 (69358615698395) true).map Grid.toRows)
private def box10541_9_gram51_right : Option (Grid 12) := box10541_9_gram51_rightRows.map Grid.ofRows
private theorem box10541_9_gram51_right_eq : splitChild? row10541Orientation.signs box10541_9_gram51_run0 0 0 3 6 (69358615698395) true = box10541_9_gram51_right := by decide +kernel

private def box10541_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram51_left.bind (run row10541Orientation.signs 5 0x86418631618486736173))).map Grid.toRows)
private def box10541_9_gram52_run0 : Option (Grid 12) := box10541_9_gram52_run0Rows.map Grid.ofRows
private theorem box10541_9_gram52_run0_eq : (box10541_9_gram51_left.bind (run row10541Orientation.signs 5 0x86418631618486736173)) = box10541_9_gram52_run0 := by decide +kernel

private theorem box10541_9_gram52_run : box10541_9_gram51_left.bind (run row10541Orientation.signs 5 0x86418631618486736173) = box10541_9_gram52_run0 :=
  box10541_9_gram52_run0_eq

def box10541_9_gram52 : Tree 12 := .close 5 0x86418631618486736173
private theorem box10541_9_gram52_checked : box10541_9_gram52.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram51_left = true :=
  Tree.checkToFrom_close_eq box10541_9_gram52_run (by decide +kernel)

private def box10541_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram51_right.bind (run row10541Orientation.signs 15 0x936292719761936193416130213043206184867342633260634064306043))).map Grid.toRows)
private def box10541_9_gram53_run0 : Option (Grid 12) := box10541_9_gram53_run0Rows.map Grid.ofRows
private theorem box10541_9_gram53_run0_eq : (box10541_9_gram51_right.bind (run row10541Orientation.signs 15 0x936292719761936193416130213043206184867342633260634064306043)) = box10541_9_gram53_run0 := by decide +kernel

private theorem box10541_9_gram53_run : box10541_9_gram51_right.bind (run row10541Orientation.signs 15 0x936292719761936193416130213043206184867342633260634064306043) = box10541_9_gram53_run0 :=
  box10541_9_gram53_run0_eq

def box10541_9_gram53 : Tree 12 := .close 15 0x936292719761936193416130213043206184867342633260634064306043
private theorem box10541_9_gram53_checked : box10541_9_gram53.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram51_right = true :=
  Tree.checkToFrom_close_eq box10541_9_gram53_run (by decide +kernel)

def box10541_9_gram51 : Tree 12 := .split 2 0x42768694 3 6 (69358615698395) box10541_9_gram52 box10541_9_gram53
private theorem box10541_9_gram51_checked : box10541_9_gram51.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram50_left = true :=
  Tree.checkToFrom_split_eq box10541_9_gram51_run box10541_9_gram51_left_eq box10541_9_gram51_right_eq box10541_9_gram52_checked box10541_9_gram53_checked

private def box10541_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram50_right.bind (run row10541Orientation.signs 6 0x643161848673617363406140))).map Grid.toRows)
private def box10541_9_gram54_run0 : Option (Grid 12) := box10541_9_gram54_run0Rows.map Grid.ofRows
private theorem box10541_9_gram54_run0_eq : (box10541_9_gram50_right.bind (run row10541Orientation.signs 6 0x643161848673617363406140)) = box10541_9_gram54_run0 := by decide +kernel

private theorem box10541_9_gram54_run : box10541_9_gram50_right.bind (run row10541Orientation.signs 6 0x643161848673617363406140) = box10541_9_gram54_run0 :=
  box10541_9_gram54_run0_eq

def box10541_9_gram54 : Tree 12 := .close 6 0x643161848673617363406140
private theorem box10541_9_gram54_checked : box10541_9_gram54.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram50_right = true :=
  Tree.checkToFrom_close_eq box10541_9_gram54_run (by decide +kernel)

def box10541_9_gram50 : Tree 12 := .split 7 0x8143604340314380403143804031 4 6 (-69358615698396) box10541_9_gram51 box10541_9_gram54
private theorem box10541_9_gram50_checked : box10541_9_gram50.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram49_left = true :=
  Tree.checkToFrom_split_eq box10541_9_gram50_run box10541_9_gram50_left_eq box10541_9_gram50_right_eq box10541_9_gram51_checked box10541_9_gram54_checked

private def box10541_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram49_right.bind (run row10541Orientation.signs 9 0x617361436340614043106043403143104031))).map Grid.toRows)
private def box10541_9_gram55_run0 : Option (Grid 12) := box10541_9_gram55_run0Rows.map Grid.ofRows
private theorem box10541_9_gram55_run0_eq : (box10541_9_gram49_right.bind (run row10541Orientation.signs 9 0x617361436340614043106043403143104031)) = box10541_9_gram55_run0 := by decide +kernel

private theorem box10541_9_gram55_run : box10541_9_gram49_right.bind (run row10541Orientation.signs 9 0x617361436340614043106043403143104031) = box10541_9_gram55_run0 :=
  box10541_9_gram55_run0_eq

def box10541_9_gram55 : Tree 12 := .close 9 0x617361436340614043106043403143104031
private theorem box10541_9_gram55_checked : box10541_9_gram55.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram49_right = true :=
  Tree.checkToFrom_close_eq box10541_9_gram55_run (by decide +kernel)

def box10541_9_gram49 : Tree 12 := .split 5 0x43108694619440314310 3 4 (95465928584210) box10541_9_gram50 box10541_9_gram55
private theorem box10541_9_gram49_checked : box10541_9_gram49.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box10541_9_gram49_run box10541_9_gram49_left_eq box10541_9_gram49_right_eq box10541_9_gram50_checked box10541_9_gram55_checked

def box10541_9_gram1 : Tree 12 := .split 10 0x4031438043104031438043104031438040314380 4 6 (-115399824534878) box10541_9_gram2 box10541_9_gram49
theorem box10541_9_gram1_checked : box10541_9_gram1.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box10541_9_gram1_run box10541_9_gram1_left_eq box10541_9_gram1_right_eq box10541_9_gram2_checked box10541_9_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
