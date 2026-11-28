module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box14.Bounds

/-! # Gram checks for row 10541 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10541_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram0_left.bind (run row10541Orientation.signs 2 0x40314380))).map Grid.toRows)
private def box10541_14_gram1_run0 : Option (Grid 12) := box10541_14_gram1_run0Rows.map Grid.ofRows
private theorem box10541_14_gram1_run0_eq : (box10541_14_gram0_left.bind (run row10541Orientation.signs 2 0x40314380)) = box10541_14_gram1_run0 := by decide +kernel

private theorem box10541_14_gram1_run : box10541_14_gram0_left.bind (run row10541Orientation.signs 2 0x40314380) = box10541_14_gram1_run0 :=
  box10541_14_gram1_run0_eq

private def box10541_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram1_run0 0 0 4 6 (-119053892000608) false).map Grid.toRows)
private def box10541_14_gram1_left : Option (Grid 12) := box10541_14_gram1_leftRows.map Grid.ofRows
private theorem box10541_14_gram1_left_eq : splitChild? row10541Orientation.signs box10541_14_gram1_run0 0 0 4 6 (-119053892000608) false = box10541_14_gram1_left := by decide +kernel

private def box10541_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram1_run0 0 0 4 6 (-119053892000608) true).map Grid.toRows)
private def box10541_14_gram1_right : Option (Grid 12) := box10541_14_gram1_rightRows.map Grid.ofRows
private theorem box10541_14_gram1_right_eq : splitChild? row10541Orientation.signs box10541_14_gram1_run0 0 0 4 6 (-119053892000608) true = box10541_14_gram1_right := by decide +kernel

private theorem box10541_14_gram2_run : box10541_14_gram1_left.bind (run row10541Orientation.signs 0 0x0) = box10541_14_gram1_left :=
  run_from_zero row10541Orientation.signs 0 box10541_14_gram1_left

private def box10541_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram1_left 0 0 3 4 (100065277872206) false).map Grid.toRows)
private def box10541_14_gram2_left : Option (Grid 12) := box10541_14_gram2_leftRows.map Grid.ofRows
private theorem box10541_14_gram2_left_eq : splitChild? row10541Orientation.signs box10541_14_gram1_left 0 0 3 4 (100065277872206) false = box10541_14_gram2_left := by decide +kernel

private def box10541_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram1_left 0 0 3 4 (100065277872206) true).map Grid.toRows)
private def box10541_14_gram2_right : Option (Grid 12) := box10541_14_gram2_rightRows.map Grid.ofRows
private theorem box10541_14_gram2_right_eq : splitChild? row10541Orientation.signs box10541_14_gram1_left 0 0 3 4 (100065277872206) true = box10541_14_gram2_right := by decide +kernel

private def box10541_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram2_left.bind (run row10541Orientation.signs 9 0x403143804031438040314380934190414031))).map Grid.toRows)
private def box10541_14_gram3_run0 : Option (Grid 12) := box10541_14_gram3_run0Rows.map Grid.ofRows
private theorem box10541_14_gram3_run0_eq : (box10541_14_gram2_left.bind (run row10541Orientation.signs 9 0x403143804031438040314380934190414031)) = box10541_14_gram3_run0 := by decide +kernel

private theorem box10541_14_gram3_run : box10541_14_gram2_left.bind (run row10541Orientation.signs 9 0x403143804031438040314380934190414031) = box10541_14_gram3_run0 :=
  box10541_14_gram3_run0_eq

private def box10541_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram3_run0 0 0 3 6 (73916127129659) false).map Grid.toRows)
private def box10541_14_gram3_left : Option (Grid 12) := box10541_14_gram3_leftRows.map Grid.ofRows
private theorem box10541_14_gram3_left_eq : splitChild? row10541Orientation.signs box10541_14_gram3_run0 0 0 3 6 (73916127129659) false = box10541_14_gram3_left := by decide +kernel

private def box10541_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram3_run0 0 0 3 6 (73916127129659) true).map Grid.toRows)
private def box10541_14_gram3_right : Option (Grid 12) := box10541_14_gram3_rightRows.map Grid.ofRows
private theorem box10541_14_gram3_right_eq : splitChild? row10541Orientation.signs box10541_14_gram3_run0 0 0 3 6 (73916127129659) true = box10541_14_gram3_right := by decide +kernel

private def box10541_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram3_left.bind (run row10541Orientation.signs 2 0x86736173))).map Grid.toRows)
private def box10541_14_gram4_run0 : Option (Grid 12) := box10541_14_gram4_run0Rows.map Grid.ofRows
private theorem box10541_14_gram4_run0_eq : (box10541_14_gram3_left.bind (run row10541Orientation.signs 2 0x86736173)) = box10541_14_gram4_run0 := by decide +kernel

private theorem box10541_14_gram4_run : box10541_14_gram3_left.bind (run row10541Orientation.signs 2 0x86736173) = box10541_14_gram4_run0 :=
  box10541_14_gram4_run0_eq

private def box10541_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram4_run0 0 0 4 6 (-164191656871557) false).map Grid.toRows)
private def box10541_14_gram4_left : Option (Grid 12) := box10541_14_gram4_leftRows.map Grid.ofRows
private theorem box10541_14_gram4_left_eq : splitChild? row10541Orientation.signs box10541_14_gram4_run0 0 0 4 6 (-164191656871557) false = box10541_14_gram4_left := by decide +kernel

private def box10541_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram4_run0 0 0 4 6 (-164191656871557) true).map Grid.toRows)
private def box10541_14_gram4_right : Option (Grid 12) := box10541_14_gram4_rightRows.map Grid.ofRows
private theorem box10541_14_gram4_right_eq : splitChild? row10541Orientation.signs box10541_14_gram4_run0 0 0 4 6 (-164191656871557) true = box10541_14_gram4_right := by decide +kernel

private def box10541_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram4_left.bind (run row10541Orientation.signs 2 0xa964a694))).map Grid.toRows)
private def box10541_14_gram5_run0 : Option (Grid 12) := box10541_14_gram5_run0Rows.map Grid.ofRows
private theorem box10541_14_gram5_run0_eq : (box10541_14_gram4_left.bind (run row10541Orientation.signs 2 0xa964a694)) = box10541_14_gram5_run0 := by decide +kernel

private theorem box10541_14_gram5_run : box10541_14_gram4_left.bind (run row10541Orientation.signs 2 0xa964a694) = box10541_14_gram5_run0 :=
  box10541_14_gram5_run0_eq

private def box10541_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram5_run0 0 0 3 4 (76313230692939) false).map Grid.toRows)
private def box10541_14_gram5_left : Option (Grid 12) := box10541_14_gram5_leftRows.map Grid.ofRows
private theorem box10541_14_gram5_left_eq : splitChild? row10541Orientation.signs box10541_14_gram5_run0 0 0 3 4 (76313230692939) false = box10541_14_gram5_left := by decide +kernel

private def box10541_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram5_run0 0 0 3 4 (76313230692939) true).map Grid.toRows)
private def box10541_14_gram5_right : Option (Grid 12) := box10541_14_gram5_rightRows.map Grid.ofRows
private theorem box10541_14_gram5_right_eq : splitChild? row10541Orientation.signs box10541_14_gram5_run0 0 0 3 4 (76313230692939) true = box10541_14_gram5_right := by decide +kernel

private def box10541_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram5_left.bind (run row10541Orientation.signs 16 0x93a797a693a6a3969376a6949764a94343807430936440837063804360439341))).map Grid.toRows)
private def box10541_14_gram6_run0 : Option (Grid 12) := box10541_14_gram6_run0Rows.map Grid.ofRows
private theorem box10541_14_gram6_run0_eq : (box10541_14_gram5_left.bind (run row10541Orientation.signs 16 0x93a797a693a6a3969376a6949764a94343807430936440837063804360439341)) = box10541_14_gram6_run0 := by decide +kernel

private theorem box10541_14_gram6_run : box10541_14_gram5_left.bind (run row10541Orientation.signs 16 0x93a797a693a6a3969376a6949764a94343807430936440837063804360439341) = box10541_14_gram6_run0 :=
  box10541_14_gram6_run0_eq

def box10541_14_gram6 : Tree 12 := .close 16 0x93a797a693a6a3969376a6949764a94343807430936440837063804360439341
private theorem box10541_14_gram6_checked : box10541_14_gram6.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box10541_14_gram6_run (by decide +kernel)

private def box10541_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram5_right.bind (run row10541Orientation.signs 3 0x743081434031))).map Grid.toRows)
private def box10541_14_gram7_run0 : Option (Grid 12) := box10541_14_gram7_run0Rows.map Grid.ofRows
private theorem box10541_14_gram7_run0_eq : (box10541_14_gram5_right.bind (run row10541Orientation.signs 3 0x743081434031)) = box10541_14_gram7_run0 := by decide +kernel

private theorem box10541_14_gram7_run : box10541_14_gram5_right.bind (run row10541Orientation.signs 3 0x743081434031) = box10541_14_gram7_run0 :=
  box10541_14_gram7_run0_eq

private def box10541_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram7_run0 0 0 3 6 (51347244694184) false).map Grid.toRows)
private def box10541_14_gram7_left : Option (Grid 12) := box10541_14_gram7_leftRows.map Grid.ofRows
private theorem box10541_14_gram7_left_eq : splitChild? row10541Orientation.signs box10541_14_gram7_run0 0 0 3 6 (51347244694184) false = box10541_14_gram7_left := by decide +kernel

private def box10541_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram7_run0 0 0 3 6 (51347244694184) true).map Grid.toRows)
private def box10541_14_gram7_right : Option (Grid 12) := box10541_14_gram7_rightRows.map Grid.ofRows
private theorem box10541_14_gram7_right_eq : splitChild? row10541Orientation.signs box10541_14_gram7_run0 0 0 3 6 (51347244694184) true = box10541_14_gram7_right := by decide +kernel

private def box10541_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram7_left.bind (run row10541Orientation.signs 17 0x61838631613093768694976460323260743098a4a964a67386736173706360436032))).map Grid.toRows)
private def box10541_14_gram8_run0 : Option (Grid 12) := box10541_14_gram8_run0Rows.map Grid.ofRows
private theorem box10541_14_gram8_run0_eq : (box10541_14_gram7_left.bind (run row10541Orientation.signs 17 0x61838631613093768694976460323260743098a4a964a67386736173706360436032)) = box10541_14_gram8_run0 := by decide +kernel

private theorem box10541_14_gram8_run : box10541_14_gram7_left.bind (run row10541Orientation.signs 17 0x61838631613093768694976460323260743098a4a964a67386736173706360436032) = box10541_14_gram8_run0 :=
  box10541_14_gram8_run0_eq

private def box10541_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram8_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box10541_14_gram8_left : Option (Grid 12) := box10541_14_gram8_leftRows.map Grid.ofRows
private theorem box10541_14_gram8_left_eq : splitChild? row10541Orientation.signs box10541_14_gram8_run0 0 0 4 6 (-186760539307032) false = box10541_14_gram8_left := by decide +kernel

private def box10541_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram8_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box10541_14_gram8_right : Option (Grid 12) := box10541_14_gram8_rightRows.map Grid.ofRows
private theorem box10541_14_gram8_right_eq : splitChild? row10541Orientation.signs box10541_14_gram8_run0 0 0 4 6 (-186760539307032) true = box10541_14_gram8_right := by decide +kernel

private def box10541_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram8_left.bind (run row10541Orientation.signs 2 0x63949364))).map Grid.toRows)
private def box10541_14_gram9_run0 : Option (Grid 12) := box10541_14_gram9_run0Rows.map Grid.ofRows
private theorem box10541_14_gram9_run0_eq : (box10541_14_gram8_left.bind (run row10541Orientation.signs 2 0x63949364)) = box10541_14_gram9_run0 := by decide +kernel

private theorem box10541_14_gram9_run : box10541_14_gram8_left.bind (run row10541Orientation.signs 2 0x63949364) = box10541_14_gram9_run0 :=
  box10541_14_gram9_run0_eq

def box10541_14_gram9 : Tree 12 := .close 2 0x63949364
private theorem box10541_14_gram9_checked : box10541_14_gram9.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box10541_14_gram9_run (by decide +kernel)

private def box10541_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram8_right.bind (run row10541Orientation.signs 4 0x1063614363416140))).map Grid.toRows)
private def box10541_14_gram10_run0 : Option (Grid 12) := box10541_14_gram10_run0Rows.map Grid.ofRows
private theorem box10541_14_gram10_run0_eq : (box10541_14_gram8_right.bind (run row10541Orientation.signs 4 0x1063614363416140)) = box10541_14_gram10_run0 := by decide +kernel

private theorem box10541_14_gram10_run : box10541_14_gram8_right.bind (run row10541Orientation.signs 4 0x1063614363416140) = box10541_14_gram10_run0 :=
  box10541_14_gram10_run0_eq

def box10541_14_gram10 : Tree 12 := .close 4 0x1063614363416140
private theorem box10541_14_gram10_checked : box10541_14_gram10.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box10541_14_gram10_run (by decide +kernel)

def box10541_14_gram8 : Tree 12 := .split 17 0x61838631613093768694976460323260743098a4a964a67386736173706360436032 4 6 (-186760539307032) box10541_14_gram9 box10541_14_gram10
private theorem box10541_14_gram8_checked : box10541_14_gram8.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box10541_14_gram8_run box10541_14_gram8_left_eq box10541_14_gram8_right_eq box10541_14_gram9_checked box10541_14_gram10_checked

private theorem box10541_14_gram11_run : box10541_14_gram7_right.bind (run row10541Orientation.signs 0 0x0) = box10541_14_gram7_right :=
  run_from_zero row10541Orientation.signs 0 box10541_14_gram7_right

private def box10541_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram7_right 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box10541_14_gram11_left : Option (Grid 12) := box10541_14_gram11_leftRows.map Grid.ofRows
private theorem box10541_14_gram11_left_eq : splitChild? row10541Orientation.signs box10541_14_gram7_right 0 0 4 6 (-186760539307032) false = box10541_14_gram11_left := by decide +kernel

private def box10541_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram7_right 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box10541_14_gram11_right : Option (Grid 12) := box10541_14_gram11_rightRows.map Grid.ofRows
private theorem box10541_14_gram11_right_eq : splitChild? row10541Orientation.signs box10541_14_gram7_right 0 0 4 6 (-186760539307032) true = box10541_14_gram11_right := by decide +kernel

private def box10541_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram11_left.bind (run row10541Orientation.signs 8 0x63949364439693849831937697647496))).map Grid.toRows)
private def box10541_14_gram12_run0 : Option (Grid 12) := box10541_14_gram12_run0Rows.map Grid.ofRows
private theorem box10541_14_gram12_run0_eq : (box10541_14_gram11_left.bind (run row10541Orientation.signs 8 0x63949364439693849831937697647496)) = box10541_14_gram12_run0 := by decide +kernel

private theorem box10541_14_gram12_run : box10541_14_gram11_left.bind (run row10541Orientation.signs 8 0x63949364439693849831937697647496) = box10541_14_gram12_run0 :=
  box10541_14_gram12_run0_eq

def box10541_14_gram12 : Tree 12 := .close 8 0x63949364439693849831937697647496
private theorem box10541_14_gram12_checked : box10541_14_gram12.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box10541_14_gram12_run (by decide +kernel)

private def box10541_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram11_right.bind (run row10541Orientation.signs 13 0x81638643613043969376869493849764743098a4a96470636043))).map Grid.toRows)
private def box10541_14_gram13_run0 : Option (Grid 12) := box10541_14_gram13_run0Rows.map Grid.ofRows
private theorem box10541_14_gram13_run0_eq : (box10541_14_gram11_right.bind (run row10541Orientation.signs 13 0x81638643613043969376869493849764743098a4a96470636043)) = box10541_14_gram13_run0 := by decide +kernel

private theorem box10541_14_gram13_run : box10541_14_gram11_right.bind (run row10541Orientation.signs 13 0x81638643613043969376869493849764743098a4a96470636043) = box10541_14_gram13_run0 :=
  box10541_14_gram13_run0_eq

def box10541_14_gram13 : Tree 12 := .close 13 0x81638643613043969376869493849764743098a4a96470636043
private theorem box10541_14_gram13_checked : box10541_14_gram13.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box10541_14_gram13_run (by decide +kernel)

def box10541_14_gram11 : Tree 12 := .split 0 0x0 4 6 (-186760539307032) box10541_14_gram12 box10541_14_gram13
private theorem box10541_14_gram11_checked : box10541_14_gram11.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box10541_14_gram11_run box10541_14_gram11_left_eq box10541_14_gram11_right_eq box10541_14_gram12_checked box10541_14_gram13_checked

def box10541_14_gram7 : Tree 12 := .split 3 0x743081434031 3 6 (51347244694184) box10541_14_gram8 box10541_14_gram11
private theorem box10541_14_gram7_checked : box10541_14_gram7.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box10541_14_gram7_run box10541_14_gram7_left_eq box10541_14_gram7_right_eq box10541_14_gram8_checked box10541_14_gram11_checked

def box10541_14_gram5 : Tree 12 := .split 2 0xa964a694 3 4 (76313230692939) box10541_14_gram6 box10541_14_gram7
private theorem box10541_14_gram5_checked : box10541_14_gram5.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box10541_14_gram5_run box10541_14_gram5_left_eq box10541_14_gram5_right_eq box10541_14_gram6_checked box10541_14_gram7_checked

private def box10541_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram4_right.bind (run row10541Orientation.signs 4 0x7263869470636043))).map Grid.toRows)
private def box10541_14_gram14_run0 : Option (Grid 12) := box10541_14_gram14_run0Rows.map Grid.ofRows
private theorem box10541_14_gram14_run0_eq : (box10541_14_gram4_right.bind (run row10541Orientation.signs 4 0x7263869470636043)) = box10541_14_gram14_run0 := by decide +kernel

private theorem box10541_14_gram14_run : box10541_14_gram4_right.bind (run row10541Orientation.signs 4 0x7263869470636043) = box10541_14_gram14_run0 :=
  box10541_14_gram14_run0_eq

private def box10541_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram14_run0 0 0 3 4 (76313230692939) false).map Grid.toRows)
private def box10541_14_gram14_left : Option (Grid 12) := box10541_14_gram14_leftRows.map Grid.ofRows
private theorem box10541_14_gram14_left_eq : splitChild? row10541Orientation.signs box10541_14_gram14_run0 0 0 3 4 (76313230692939) false = box10541_14_gram14_left := by decide +kernel

private def box10541_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram14_run0 0 0 3 4 (76313230692939) true).map Grid.toRows)
private def box10541_14_gram14_right : Option (Grid 12) := box10541_14_gram14_rightRows.map Grid.ofRows
private theorem box10541_14_gram14_right_eq : splitChild? row10541Orientation.signs box10541_14_gram14_run0 0 0 3 4 (76313230692939) true = box10541_14_gram14_right := by decide +kernel

private def box10541_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram14_left.bind (run row10541Orientation.signs 19 0x8064649360328631438032406140937642769764936440834263814380436043934140317430))).map Grid.toRows)
private def box10541_14_gram15_run0 : Option (Grid 12) := box10541_14_gram15_run0Rows.map Grid.ofRows
private theorem box10541_14_gram15_run0_eq : (box10541_14_gram14_left.bind (run row10541Orientation.signs 19 0x8064649360328631438032406140937642769764936440834263814380436043934140317430)) = box10541_14_gram15_run0 := by decide +kernel

private theorem box10541_14_gram15_run : box10541_14_gram14_left.bind (run row10541Orientation.signs 19 0x8064649360328631438032406140937642769764936440834263814380436043934140317430) = box10541_14_gram15_run0 :=
  box10541_14_gram15_run0_eq

def box10541_14_gram15 : Tree 12 := .close 19 0x8064649360328631438032406140937642769764936440834263814380436043934140317430
private theorem box10541_14_gram15_checked : box10541_14_gram15.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box10541_14_gram15_run (by decide +kernel)

private def box10541_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram14_right.bind (run row10541Orientation.signs 13 0x4396937693849871976161849764863161407430814360434031))).map Grid.toRows)
private def box10541_14_gram16_run0 : Option (Grid 12) := box10541_14_gram16_run0Rows.map Grid.ofRows
private theorem box10541_14_gram16_run0_eq : (box10541_14_gram14_right.bind (run row10541Orientation.signs 13 0x4396937693849871976161849764863161407430814360434031)) = box10541_14_gram16_run0 := by decide +kernel

private theorem box10541_14_gram16_run : box10541_14_gram14_right.bind (run row10541Orientation.signs 13 0x4396937693849871976161849764863161407430814360434031) = box10541_14_gram16_run0 :=
  box10541_14_gram16_run0_eq

def box10541_14_gram16 : Tree 12 := .close 13 0x4396937693849871976161849764863161407430814360434031
private theorem box10541_14_gram16_checked : box10541_14_gram16.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box10541_14_gram16_run (by decide +kernel)

def box10541_14_gram14 : Tree 12 := .split 4 0x7263869470636043 3 4 (76313230692939) box10541_14_gram15 box10541_14_gram16
private theorem box10541_14_gram14_checked : box10541_14_gram14.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box10541_14_gram14_run box10541_14_gram14_left_eq box10541_14_gram14_right_eq box10541_14_gram15_checked box10541_14_gram16_checked

def box10541_14_gram4 : Tree 12 := .split 2 0x86736173 4 6 (-164191656871557) box10541_14_gram5 box10541_14_gram14
private theorem box10541_14_gram4_checked : box10541_14_gram4.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box10541_14_gram4_run box10541_14_gram4_left_eq box10541_14_gram4_right_eq box10541_14_gram5_checked box10541_14_gram14_checked

private theorem box10541_14_gram17_run : box10541_14_gram3_right.bind (run row10541Orientation.signs 0 0x0) = box10541_14_gram3_right :=
  run_from_zero row10541Orientation.signs 0 box10541_14_gram3_right

private def box10541_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram3_right 0 0 4 6 (-164191656871557) false).map Grid.toRows)
private def box10541_14_gram17_left : Option (Grid 12) := box10541_14_gram17_leftRows.map Grid.ofRows
private theorem box10541_14_gram17_left_eq : splitChild? row10541Orientation.signs box10541_14_gram3_right 0 0 4 6 (-164191656871557) false = box10541_14_gram17_left := by decide +kernel

private def box10541_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram3_right 0 0 4 6 (-164191656871557) true).map Grid.toRows)
private def box10541_14_gram17_right : Option (Grid 12) := box10541_14_gram17_rightRows.map Grid.ofRows
private theorem box10541_14_gram17_right_eq : splitChild? row10541Orientation.signs box10541_14_gram3_right 0 0 4 6 (-164191656871557) true = box10541_14_gram17_right := by decide +kernel

private def box10541_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram17_left.bind (run row10541Orientation.signs 2 0x7496a694))).map Grid.toRows)
private def box10541_14_gram18_run0 : Option (Grid 12) := box10541_14_gram18_run0Rows.map Grid.ofRows
private theorem box10541_14_gram18_run0_eq : (box10541_14_gram17_left.bind (run row10541Orientation.signs 2 0x7496a694)) = box10541_14_gram18_run0 := by decide +kernel

private theorem box10541_14_gram18_run : box10541_14_gram17_left.bind (run row10541Orientation.signs 2 0x7496a694) = box10541_14_gram18_run0 :=
  box10541_14_gram18_run0_eq

private def box10541_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram18_run0 0 0 3 4 (76313230692939) false).map Grid.toRows)
private def box10541_14_gram18_left : Option (Grid 12) := box10541_14_gram18_leftRows.map Grid.ofRows
private theorem box10541_14_gram18_left_eq : splitChild? row10541Orientation.signs box10541_14_gram18_run0 0 0 3 4 (76313230692939) false = box10541_14_gram18_left := by decide +kernel

private def box10541_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram18_run0 0 0 3 4 (76313230692939) true).map Grid.toRows)
private def box10541_14_gram18_right : Option (Grid 12) := box10541_14_gram18_rightRows.map Grid.ofRows
private theorem box10541_14_gram18_right_eq : splitChild? row10541Orientation.signs box10541_14_gram18_run0 0 0 3 4 (76313230692939) true = box10541_14_gram18_right := by decide +kernel

private def box10541_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram18_left.bind (run row10541Orientation.signs 2 0x40839341))).map Grid.toRows)
private def box10541_14_gram19_run0 : Option (Grid 12) := box10541_14_gram19_run0Rows.map Grid.ofRows
private theorem box10541_14_gram19_run0_eq : (box10541_14_gram18_left.bind (run row10541Orientation.signs 2 0x40839341)) = box10541_14_gram19_run0 := by decide +kernel

private theorem box10541_14_gram19_run : box10541_14_gram18_left.bind (run row10541Orientation.signs 2 0x40839341) = box10541_14_gram19_run0 :=
  box10541_14_gram19_run0_eq

private def box10541_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram19_run0 0 0 3 6 (96485009565133) false).map Grid.toRows)
private def box10541_14_gram19_left : Option (Grid 12) := box10541_14_gram19_leftRows.map Grid.ofRows
private theorem box10541_14_gram19_left_eq : splitChild? row10541Orientation.signs box10541_14_gram19_run0 0 0 3 6 (96485009565133) false = box10541_14_gram19_left := by decide +kernel

private def box10541_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram19_run0 0 0 3 6 (96485009565133) true).map Grid.toRows)
private def box10541_14_gram19_right : Option (Grid 12) := box10541_14_gram19_rightRows.map Grid.ofRows
private theorem box10541_14_gram19_right_eq : splitChild? row10541Orientation.signs box10541_14_gram19_run0 0 0 3 6 (96485009565133) true = box10541_14_gram19_right := by decide +kernel

private def box10541_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram19_left.bind (run row10541Orientation.signs 4 0x7430438080318143))).map Grid.toRows)
private def box10541_14_gram20_run0 : Option (Grid 12) := box10541_14_gram20_run0Rows.map Grid.ofRows
private theorem box10541_14_gram20_run0_eq : (box10541_14_gram19_left.bind (run row10541Orientation.signs 4 0x7430438080318143)) = box10541_14_gram20_run0 := by decide +kernel

private theorem box10541_14_gram20_run : box10541_14_gram19_left.bind (run row10541Orientation.signs 4 0x7430438080318143) = box10541_14_gram20_run0 :=
  box10541_14_gram20_run0_eq

private def box10541_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram20_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box10541_14_gram20_left : Option (Grid 12) := box10541_14_gram20_leftRows.map Grid.ofRows
private theorem box10541_14_gram20_left_eq : splitChild? row10541Orientation.signs box10541_14_gram20_run0 0 0 4 6 (-186760539307032) false = box10541_14_gram20_left := by decide +kernel

private def box10541_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram20_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box10541_14_gram20_right : Option (Grid 12) := box10541_14_gram20_rightRows.map Grid.ofRows
private theorem box10541_14_gram20_right_eq : splitChild? row10541Orientation.signs box10541_14_gram20_run0 0 0 4 6 (-186760539307032) true = box10541_14_gram20_right := by decide +kernel

private def box10541_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram20_left.bind (run row10541Orientation.signs 7 0xa963a943a64393a4a394a9649364))).map Grid.toRows)
private def box10541_14_gram21_run0 : Option (Grid 12) := box10541_14_gram21_run0Rows.map Grid.ofRows
private theorem box10541_14_gram21_run0_eq : (box10541_14_gram20_left.bind (run row10541Orientation.signs 7 0xa963a943a64393a4a394a9649364)) = box10541_14_gram21_run0 := by decide +kernel

private theorem box10541_14_gram21_run : box10541_14_gram20_left.bind (run row10541Orientation.signs 7 0xa963a943a64393a4a394a9649364) = box10541_14_gram21_run0 :=
  box10541_14_gram21_run0_eq

def box10541_14_gram21 : Tree 12 := .close 7 0xa963a943a64393a4a394a9649364
private theorem box10541_14_gram21_checked : box10541_14_gram21.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box10541_14_gram21_run (by decide +kernel)

private def box10541_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram20_right.bind (run row10541Orientation.signs 4 0x4396937697649364))).map Grid.toRows)
private def box10541_14_gram22_run0 : Option (Grid 12) := box10541_14_gram22_run0Rows.map Grid.ofRows
private theorem box10541_14_gram22_run0_eq : (box10541_14_gram20_right.bind (run row10541Orientation.signs 4 0x4396937697649364)) = box10541_14_gram22_run0 := by decide +kernel

private theorem box10541_14_gram22_run : box10541_14_gram20_right.bind (run row10541Orientation.signs 4 0x4396937697649364) = box10541_14_gram22_run0 :=
  box10541_14_gram22_run0_eq

def box10541_14_gram22 : Tree 12 := .close 4 0x4396937697649364
private theorem box10541_14_gram22_checked : box10541_14_gram22.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box10541_14_gram22_run (by decide +kernel)

def box10541_14_gram20 : Tree 12 := .split 4 0x7430438080318143 4 6 (-186760539307032) box10541_14_gram21 box10541_14_gram22
private theorem box10541_14_gram20_checked : box10541_14_gram20.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box10541_14_gram20_run box10541_14_gram20_left_eq box10541_14_gram20_right_eq box10541_14_gram21_checked box10541_14_gram22_checked

private def box10541_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram19_right.bind (run row10541Orientation.signs 6 0x743043808031726370638143))).map Grid.toRows)
private def box10541_14_gram23_run0 : Option (Grid 12) := box10541_14_gram23_run0Rows.map Grid.ofRows
private theorem box10541_14_gram23_run0_eq : (box10541_14_gram19_right.bind (run row10541Orientation.signs 6 0x743043808031726370638143)) = box10541_14_gram23_run0 := by decide +kernel

private theorem box10541_14_gram23_run : box10541_14_gram19_right.bind (run row10541Orientation.signs 6 0x743043808031726370638143) = box10541_14_gram23_run0 :=
  box10541_14_gram23_run0_eq

private def box10541_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram23_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box10541_14_gram23_left : Option (Grid 12) := box10541_14_gram23_leftRows.map Grid.ofRows
private theorem box10541_14_gram23_left_eq : splitChild? row10541Orientation.signs box10541_14_gram23_run0 0 0 4 6 (-186760539307032) false = box10541_14_gram23_left := by decide +kernel

private def box10541_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram23_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box10541_14_gram23_right : Option (Grid 12) := box10541_14_gram23_rightRows.map Grid.ofRows
private theorem box10541_14_gram23_right_eq : splitChild? row10541Orientation.signs box10541_14_gram23_run0 0 0 4 6 (-186760539307032) true = box10541_14_gram23_right := by decide +kernel

private def box10541_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram23_left.bind (run row10541Orientation.signs 19 0x9043936290626032927197612130329672639243936261323240429692719764749642766143))).map Grid.toRows)
private def box10541_14_gram24_run0 : Option (Grid 12) := box10541_14_gram24_run0Rows.map Grid.ofRows
private theorem box10541_14_gram24_run0_eq : (box10541_14_gram23_left.bind (run row10541Orientation.signs 19 0x9043936290626032927197612130329672639243936261323240429692719764749642766143)) = box10541_14_gram24_run0 := by decide +kernel

private theorem box10541_14_gram24_run : box10541_14_gram23_left.bind (run row10541Orientation.signs 19 0x9043936290626032927197612130329672639243936261323240429692719764749642766143) = box10541_14_gram24_run0 :=
  box10541_14_gram24_run0_eq

def box10541_14_gram24 : Tree 12 := .close 19 0x9043936290626032927197612130329672639243936261323240429692719764749642766143
private theorem box10541_14_gram24_checked : box10541_14_gram24.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box10541_14_gram24_run (by decide +kernel)

private def box10541_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram23_right.bind (run row10541Orientation.signs 5 0x63949364937697647463))).map Grid.toRows)
private def box10541_14_gram25_run0 : Option (Grid 12) := box10541_14_gram25_run0Rows.map Grid.ofRows
private theorem box10541_14_gram25_run0_eq : (box10541_14_gram23_right.bind (run row10541Orientation.signs 5 0x63949364937697647463)) = box10541_14_gram25_run0 := by decide +kernel

private theorem box10541_14_gram25_run : box10541_14_gram23_right.bind (run row10541Orientation.signs 5 0x63949364937697647463) = box10541_14_gram25_run0 :=
  box10541_14_gram25_run0_eq

def box10541_14_gram25 : Tree 12 := .close 5 0x63949364937697647463
private theorem box10541_14_gram25_checked : box10541_14_gram25.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box10541_14_gram25_run (by decide +kernel)

def box10541_14_gram23 : Tree 12 := .split 6 0x743043808031726370638143 4 6 (-186760539307032) box10541_14_gram24 box10541_14_gram25
private theorem box10541_14_gram23_checked : box10541_14_gram23.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box10541_14_gram23_run box10541_14_gram23_left_eq box10541_14_gram23_right_eq box10541_14_gram24_checked box10541_14_gram25_checked

def box10541_14_gram19 : Tree 12 := .split 2 0x40839341 3 6 (96485009565133) box10541_14_gram20 box10541_14_gram23
private theorem box10541_14_gram19_checked : box10541_14_gram19.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box10541_14_gram19_run box10541_14_gram19_left_eq box10541_14_gram19_right_eq box10541_14_gram20_checked box10541_14_gram23_checked

private def box10541_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram18_right.bind (run row10541Orientation.signs 3 0x7430a0434031))).map Grid.toRows)
private def box10541_14_gram26_run0 : Option (Grid 12) := box10541_14_gram26_run0Rows.map Grid.ofRows
private theorem box10541_14_gram26_run0_eq : (box10541_14_gram18_right.bind (run row10541Orientation.signs 3 0x7430a0434031)) = box10541_14_gram26_run0 := by decide +kernel

private theorem box10541_14_gram26_run : box10541_14_gram18_right.bind (run row10541Orientation.signs 3 0x7430a0434031) = box10541_14_gram26_run0 :=
  box10541_14_gram26_run0_eq

private def box10541_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram26_run0 0 0 3 6 (96485009565133) false).map Grid.toRows)
private def box10541_14_gram26_left : Option (Grid 12) := box10541_14_gram26_leftRows.map Grid.ofRows
private theorem box10541_14_gram26_left_eq : splitChild? row10541Orientation.signs box10541_14_gram26_run0 0 0 3 6 (96485009565133) false = box10541_14_gram26_left := by decide +kernel

private def box10541_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram26_run0 0 0 3 6 (96485009565133) true).map Grid.toRows)
private def box10541_14_gram26_right : Option (Grid 12) := box10541_14_gram26_rightRows.map Grid.ofRows
private theorem box10541_14_gram26_right_eq : splitChild? row10541Orientation.signs box10541_14_gram26_run0 0 0 3 6 (96485009565133) true = box10541_14_gram26_right := by decide +kernel

private def box10541_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram26_left.bind (run row10541Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box10541_14_gram27_run0 : Option (Grid 12) := box10541_14_gram27_run0Rows.map Grid.ofRows
private theorem box10541_14_gram27_run0_eq : (box10541_14_gram26_left.bind (run row10541Orientation.signs 2 0x86737263)) = box10541_14_gram27_run0 := by decide +kernel

private theorem box10541_14_gram27_run : box10541_14_gram26_left.bind (run row10541Orientation.signs 2 0x86737263) = box10541_14_gram27_run0 :=
  box10541_14_gram27_run0_eq

private def box10541_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram27_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box10541_14_gram27_left : Option (Grid 12) := box10541_14_gram27_leftRows.map Grid.ofRows
private theorem box10541_14_gram27_left_eq : splitChild? row10541Orientation.signs box10541_14_gram27_run0 0 0 4 6 (-186760539307032) false = box10541_14_gram27_left := by decide +kernel

private def box10541_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram27_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box10541_14_gram27_right : Option (Grid 12) := box10541_14_gram27_rightRows.map Grid.ofRows
private theorem box10541_14_gram27_right_eq : splitChild? row10541Orientation.signs box10541_14_gram27_run0 0 0 4 6 (-186760539307032) true = box10541_14_gram27_right := by decide +kernel

private def box10541_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram27_left.bind (run row10541Orientation.signs 15 0x329692713240213072634263324042969384927198a4a96497647496a694))).map Grid.toRows)
private def box10541_14_gram28_run0 : Option (Grid 12) := box10541_14_gram28_run0Rows.map Grid.ofRows
private theorem box10541_14_gram28_run0_eq : (box10541_14_gram27_left.bind (run row10541Orientation.signs 15 0x329692713240213072634263324042969384927198a4a96497647496a694)) = box10541_14_gram28_run0 := by decide +kernel

private theorem box10541_14_gram28_run : box10541_14_gram27_left.bind (run row10541Orientation.signs 15 0x329692713240213072634263324042969384927198a4a96497647496a694) = box10541_14_gram28_run0 :=
  box10541_14_gram28_run0_eq

def box10541_14_gram28 : Tree 12 := .close 15 0x329692713240213072634263324042969384927198a4a96497647496a694
private theorem box10541_14_gram28_checked : box10541_14_gram28.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box10541_14_gram28_run (by decide +kernel)

private def box10541_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram27_right.bind (run row10541Orientation.signs 24 0x43966394936493629271324021304296726342639271976132606130604360a886949384a04198a4a194a96497646143))).map Grid.toRows)
private def box10541_14_gram29_run0 : Option (Grid 12) := box10541_14_gram29_run0Rows.map Grid.ofRows
private theorem box10541_14_gram29_run0_eq : (box10541_14_gram27_right.bind (run row10541Orientation.signs 24 0x43966394936493629271324021304296726342639271976132606130604360a886949384a04198a4a194a96497646143)) = box10541_14_gram29_run0 := by decide +kernel

private theorem box10541_14_gram29_run : box10541_14_gram27_right.bind (run row10541Orientation.signs 24 0x43966394936493629271324021304296726342639271976132606130604360a886949384a04198a4a194a96497646143) = box10541_14_gram29_run0 :=
  box10541_14_gram29_run0_eq

def box10541_14_gram29 : Tree 12 := .close 24 0x43966394936493629271324021304296726342639271976132606130604360a886949384a04198a4a194a96497646143
private theorem box10541_14_gram29_checked : box10541_14_gram29.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box10541_14_gram29_run (by decide +kernel)

def box10541_14_gram27 : Tree 12 := .split 2 0x86737263 4 6 (-186760539307032) box10541_14_gram28 box10541_14_gram29
private theorem box10541_14_gram27_checked : box10541_14_gram27.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box10541_14_gram27_run box10541_14_gram27_left_eq box10541_14_gram27_right_eq box10541_14_gram28_checked box10541_14_gram29_checked

private def box10541_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram26_right.bind (run row10541Orientation.signs 3 0x743072637063))).map Grid.toRows)
private def box10541_14_gram30_run0 : Option (Grid 12) := box10541_14_gram30_run0Rows.map Grid.ofRows
private theorem box10541_14_gram30_run0_eq : (box10541_14_gram26_right.bind (run row10541Orientation.signs 3 0x743072637063)) = box10541_14_gram30_run0 := by decide +kernel

private theorem box10541_14_gram30_run : box10541_14_gram26_right.bind (run row10541Orientation.signs 3 0x743072637063) = box10541_14_gram30_run0 :=
  box10541_14_gram30_run0_eq

private def box10541_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram30_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box10541_14_gram30_left : Option (Grid 12) := box10541_14_gram30_leftRows.map Grid.ofRows
private theorem box10541_14_gram30_left_eq : splitChild? row10541Orientation.signs box10541_14_gram30_run0 0 0 4 6 (-186760539307032) false = box10541_14_gram30_left := by decide +kernel

private def box10541_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram30_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box10541_14_gram30_right : Option (Grid 12) := box10541_14_gram30_rightRows.map Grid.ofRows
private theorem box10541_14_gram30_right_eq : splitChild? row10541Orientation.signs box10541_14_gram30_run0 0 0 4 6 (-186760539307032) true = box10541_14_gram30_right := by decide +kernel

private def box10541_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram30_left.bind (run row10541Orientation.signs 22 0x908490626032927198a0324021307263426390626032324042969271214042769764a0417496a194a964a643))).map Grid.toRows)
private def box10541_14_gram31_run0 : Option (Grid 12) := box10541_14_gram31_run0Rows.map Grid.ofRows
private theorem box10541_14_gram31_run0_eq : (box10541_14_gram30_left.bind (run row10541Orientation.signs 22 0x908490626032927198a0324021307263426390626032324042969271214042769764a0417496a194a964a643)) = box10541_14_gram31_run0 := by decide +kernel

private theorem box10541_14_gram31_run : box10541_14_gram30_left.bind (run row10541Orientation.signs 22 0x908490626032927198a0324021307263426390626032324042969271214042769764a0417496a194a964a643) = box10541_14_gram31_run0 :=
  box10541_14_gram31_run0_eq

def box10541_14_gram31 : Tree 12 := .close 22 0x908490626032927198a0324021307263426390626032324042969271214042769764a0417496a194a964a643
private theorem box10541_14_gram31_checked : box10541_14_gram31.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box10541_14_gram31_run (by decide +kernel)

private def box10541_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram30_right.bind (run row10541Orientation.signs 20 0x90849062923198a0604393629062603292713240213072634263324042969271a041a194a9649764))).map Grid.toRows)
private def box10541_14_gram32_run0 : Option (Grid 12) := box10541_14_gram32_run0Rows.map Grid.ofRows
private theorem box10541_14_gram32_run0_eq : (box10541_14_gram30_right.bind (run row10541Orientation.signs 20 0x90849062923198a0604393629062603292713240213072634263324042969271a041a194a9649764)) = box10541_14_gram32_run0 := by decide +kernel

private theorem box10541_14_gram32_run : box10541_14_gram30_right.bind (run row10541Orientation.signs 20 0x90849062923198a0604393629062603292713240213072634263324042969271a041a194a9649764) = box10541_14_gram32_run0 :=
  box10541_14_gram32_run0_eq

def box10541_14_gram32 : Tree 12 := .close 20 0x90849062923198a0604393629062603292713240213072634263324042969271a041a194a9649764
private theorem box10541_14_gram32_checked : box10541_14_gram32.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box10541_14_gram32_run (by decide +kernel)

def box10541_14_gram30 : Tree 12 := .split 3 0x743072637063 4 6 (-186760539307032) box10541_14_gram31 box10541_14_gram32
private theorem box10541_14_gram30_checked : box10541_14_gram30.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box10541_14_gram30_run box10541_14_gram30_left_eq box10541_14_gram30_right_eq box10541_14_gram31_checked box10541_14_gram32_checked

def box10541_14_gram26 : Tree 12 := .split 3 0x7430a0434031 3 6 (96485009565133) box10541_14_gram27 box10541_14_gram30
private theorem box10541_14_gram26_checked : box10541_14_gram26.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box10541_14_gram26_run box10541_14_gram26_left_eq box10541_14_gram26_right_eq box10541_14_gram27_checked box10541_14_gram30_checked

def box10541_14_gram18 : Tree 12 := .split 2 0x7496a694 3 4 (76313230692939) box10541_14_gram19 box10541_14_gram26
private theorem box10541_14_gram18_checked : box10541_14_gram18.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box10541_14_gram18_run box10541_14_gram18_left_eq box10541_14_gram18_right_eq box10541_14_gram19_checked box10541_14_gram26_checked

private theorem box10541_14_gram33_run : box10541_14_gram17_right.bind (run row10541Orientation.signs 0 0x0) = box10541_14_gram17_right :=
  run_from_zero row10541Orientation.signs 0 box10541_14_gram17_right

private def box10541_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram17_right 0 0 3 4 (76313230692939) false).map Grid.toRows)
private def box10541_14_gram33_left : Option (Grid 12) := box10541_14_gram33_leftRows.map Grid.ofRows
private theorem box10541_14_gram33_left_eq : splitChild? row10541Orientation.signs box10541_14_gram17_right 0 0 3 4 (76313230692939) false = box10541_14_gram33_left := by decide +kernel

private def box10541_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram17_right 0 0 3 4 (76313230692939) true).map Grid.toRows)
private def box10541_14_gram33_right : Option (Grid 12) := box10541_14_gram33_rightRows.map Grid.ofRows
private theorem box10541_14_gram33_right_eq : splitChild? row10541Orientation.signs box10541_14_gram17_right 0 0 3 4 (76313230692939) true = box10541_14_gram33_right := by decide +kernel

private def box10541_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram33_left.bind (run row10541Orientation.signs 20 0x93646493936292719761326061406130213097647263604343803260743070638043604340839341))).map Grid.toRows)
private def box10541_14_gram34_run0 : Option (Grid 12) := box10541_14_gram34_run0Rows.map Grid.ofRows
private theorem box10541_14_gram34_run0_eq : (box10541_14_gram33_left.bind (run row10541Orientation.signs 20 0x93646493936292719761326061406130213097647263604343803260743070638043604340839341)) = box10541_14_gram34_run0 := by decide +kernel

private theorem box10541_14_gram34_run : box10541_14_gram33_left.bind (run row10541Orientation.signs 20 0x93646493936292719761326061406130213097647263604343803260743070638043604340839341) = box10541_14_gram34_run0 :=
  box10541_14_gram34_run0_eq

def box10541_14_gram34 : Tree 12 := .close 20 0x93646493936292719761326061406130213097647263604343803260743070638043604340839341
private theorem box10541_14_gram34_checked : box10541_14_gram34.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram33_left = true :=
  Tree.checkToFrom_close_eq box10541_14_gram34_run (by decide +kernel)

private def box10541_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram33_right.bind (run row10541Orientation.signs 3 0x814340317430))).map Grid.toRows)
private def box10541_14_gram35_run0 : Option (Grid 12) := box10541_14_gram35_run0Rows.map Grid.ofRows
private theorem box10541_14_gram35_run0_eq : (box10541_14_gram33_right.bind (run row10541Orientation.signs 3 0x814340317430)) = box10541_14_gram35_run0 := by decide +kernel

private theorem box10541_14_gram35_run : box10541_14_gram33_right.bind (run row10541Orientation.signs 3 0x814340317430) = box10541_14_gram35_run0 :=
  box10541_14_gram35_run0_eq

private def box10541_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram35_run0 0 0 3 6 (96485009565133) false).map Grid.toRows)
private def box10541_14_gram35_left : Option (Grid 12) := box10541_14_gram35_leftRows.map Grid.ofRows
private theorem box10541_14_gram35_left_eq : splitChild? row10541Orientation.signs box10541_14_gram35_run0 0 0 3 6 (96485009565133) false = box10541_14_gram35_left := by decide +kernel

private def box10541_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram35_run0 0 0 3 6 (96485009565133) true).map Grid.toRows)
private def box10541_14_gram35_right : Option (Grid 12) := box10541_14_gram35_rightRows.map Grid.ofRows
private theorem box10541_14_gram35_right_eq : splitChild? row10541Orientation.signs box10541_14_gram35_run0 0 0 3 6 (96485009565133) true = box10541_14_gram35_right := by decide +kernel

private def box10541_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram35_left.bind (run row10541Orientation.signs 14 0x93646493936292712130938472639871976132606130976474636043))).map Grid.toRows)
private def box10541_14_gram36_run0 : Option (Grid 12) := box10541_14_gram36_run0Rows.map Grid.ofRows
private theorem box10541_14_gram36_run0_eq : (box10541_14_gram35_left.bind (run row10541Orientation.signs 14 0x93646493936292712130938472639871976132606130976474636043)) = box10541_14_gram36_run0 := by decide +kernel

private theorem box10541_14_gram36_run : box10541_14_gram35_left.bind (run row10541Orientation.signs 14 0x93646493936292712130938472639871976132606130976474636043) = box10541_14_gram36_run0 :=
  box10541_14_gram36_run0_eq

def box10541_14_gram36 : Tree 12 := .close 14 0x93646493936292712130938472639871976132606130976474636043
private theorem box10541_14_gram36_checked : box10541_14_gram36.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box10541_14_gram36_run (by decide +kernel)

private def box10541_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram35_right.bind (run row10541Orientation.signs 21 0x319093849084936290629271983132402130429693767263927197613260613097646043607374637263))).map Grid.toRows)
private def box10541_14_gram37_run0 : Option (Grid 12) := box10541_14_gram37_run0Rows.map Grid.ofRows
private theorem box10541_14_gram37_run0_eq : (box10541_14_gram35_right.bind (run row10541Orientation.signs 21 0x319093849084936290629271983132402130429693767263927197613260613097646043607374637263)) = box10541_14_gram37_run0 := by decide +kernel

private theorem box10541_14_gram37_run : box10541_14_gram35_right.bind (run row10541Orientation.signs 21 0x319093849084936290629271983132402130429693767263927197613260613097646043607374637263) = box10541_14_gram37_run0 :=
  box10541_14_gram37_run0_eq

def box10541_14_gram37 : Tree 12 := .close 21 0x319093849084936290629271983132402130429693767263927197613260613097646043607374637263
private theorem box10541_14_gram37_checked : box10541_14_gram37.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box10541_14_gram37_run (by decide +kernel)

def box10541_14_gram35 : Tree 12 := .split 3 0x814340317430 3 6 (96485009565133) box10541_14_gram36 box10541_14_gram37
private theorem box10541_14_gram35_checked : box10541_14_gram35.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram33_right = true :=
  Tree.checkToFrom_split_eq box10541_14_gram35_run box10541_14_gram35_left_eq box10541_14_gram35_right_eq box10541_14_gram36_checked box10541_14_gram37_checked

def box10541_14_gram33 : Tree 12 := .split 0 0x0 3 4 (76313230692939) box10541_14_gram34 box10541_14_gram35
private theorem box10541_14_gram33_checked : box10541_14_gram33.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box10541_14_gram33_run box10541_14_gram33_left_eq box10541_14_gram33_right_eq box10541_14_gram34_checked box10541_14_gram35_checked

def box10541_14_gram17 : Tree 12 := .split 0 0x0 4 6 (-164191656871557) box10541_14_gram18 box10541_14_gram33
private theorem box10541_14_gram17_checked : box10541_14_gram17.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box10541_14_gram17_run box10541_14_gram17_left_eq box10541_14_gram17_right_eq box10541_14_gram18_checked box10541_14_gram33_checked

def box10541_14_gram3 : Tree 12 := .split 9 0x403143804031438040314380934190414031 3 6 (73916127129659) box10541_14_gram4 box10541_14_gram17
private theorem box10541_14_gram3_checked : box10541_14_gram3.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box10541_14_gram3_run box10541_14_gram3_left_eq box10541_14_gram3_right_eq box10541_14_gram4_checked box10541_14_gram17_checked

private def box10541_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram2_right.bind (run row10541Orientation.signs 32 0xa0424231403142a0324021304310a042423142a032402130a04282314231403142a032402130431042a38143a043a342a0424231403142a032402130a043a04242313240213043104231403132408230213042313240431042104031431040314310403143104031431042a34031))).map Grid.toRows)
private def box10541_14_gram38_run0 : Option (Grid 12) := box10541_14_gram38_run0Rows.map Grid.ofRows
private theorem box10541_14_gram38_run0_eq : (box10541_14_gram2_right.bind (run row10541Orientation.signs 32 0xa0424231403142a0324021304310a042423142a032402130a04282314231403142a032402130431042a38143a043a342a0424231403142a032402130a043a04242313240213043104231403132408230213042313240431042104031431040314310403143104031431042a34031)) = box10541_14_gram38_run0 := by decide +kernel

private def box10541_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram38_run0.bind (run row10541Orientation.signs 23 0xa0424231403142a0324021304310a042423142a032402130a04282314231403142a032402130431042a38143a043))).map Grid.toRows)
private def box10541_14_gram38_run32 : Option (Grid 12) := box10541_14_gram38_run32Rows.map Grid.ofRows
private theorem box10541_14_gram38_run32_eq : (box10541_14_gram38_run0.bind (run row10541Orientation.signs 23 0xa0424231403142a0324021304310a042423142a032402130a04282314231403142a032402130431042a38143a043)) = box10541_14_gram38_run32 := by decide +kernel

private theorem box10541_14_gram38_run : box10541_14_gram2_right.bind (run row10541Orientation.signs 55 0xa0424231403142a0324021304310a042423142a032402130a04282314231403142a032402130431042a38143a043a342a0424231403142a032402130a043a04242313240213043104231403132408230213042313240431042104031431040314310403143104031431042a34031) = box10541_14_gram38_run32 :=
  run_from_eq row10541Orientation.signs 32 23 0xa0424231403142a0324021304310a042423142a032402130a04282314231403142a032402130431042a38143a043a342a0424231403142a032402130a043a04242313240213043104231403132408230213042313240431042104031431040314310403143104031431042a34031 box10541_14_gram38_run0_eq (box10541_14_gram38_run32_eq)

private def box10541_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram38_run32 0 0 3 6 (73916127129659) false).map Grid.toRows)
private def box10541_14_gram38_left : Option (Grid 12) := box10541_14_gram38_leftRows.map Grid.ofRows
private theorem box10541_14_gram38_left_eq : splitChild? row10541Orientation.signs box10541_14_gram38_run32 0 0 3 6 (73916127129659) false = box10541_14_gram38_left := by decide +kernel

private def box10541_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram38_run32 0 0 3 6 (73916127129659) true).map Grid.toRows)
private def box10541_14_gram38_right : Option (Grid 12) := box10541_14_gram38_rightRows.map Grid.ofRows
private theorem box10541_14_gram38_right_eq : splitChild? row10541Orientation.signs box10541_14_gram38_run32 0 0 3 6 (73916127129659) true = box10541_14_gram38_right := by decide +kernel

private def box10541_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram38_left.bind (run row10541Orientation.signs 32 0x32969243936292712140213072a893847263423142a0a8408240324021308043a042423142a032402130a0424231403142a0324021304310a043a0424231403142a0324021304310))).map Grid.toRows)
private def box10541_14_gram39_run0 : Option (Grid 12) := box10541_14_gram39_run0Rows.map Grid.ofRows
private theorem box10541_14_gram39_run0_eq : (box10541_14_gram38_left.bind (run row10541Orientation.signs 32 0x32969243936292712140213072a893847263423142a0a8408240324021308043a042423142a032402130a0424231403142a0324021304310a043a0424231403142a0324021304310)) = box10541_14_gram39_run0 := by decide +kernel

private def box10541_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram39_run0.bind (run row10541Orientation.signs 4 0x3296924393629271))).map Grid.toRows)
private def box10541_14_gram39_run32 : Option (Grid 12) := box10541_14_gram39_run32Rows.map Grid.ofRows
private theorem box10541_14_gram39_run32_eq : (box10541_14_gram39_run0.bind (run row10541Orientation.signs 4 0x3296924393629271)) = box10541_14_gram39_run32 := by decide +kernel

private theorem box10541_14_gram39_run : box10541_14_gram38_left.bind (run row10541Orientation.signs 36 0x32969243936292712140213072a893847263423142a0a8408240324021308043a042423142a032402130a0424231403142a0324021304310a043a0424231403142a0324021304310) = box10541_14_gram39_run32 :=
  run_from_eq row10541Orientation.signs 32 4 0x32969243936292712140213072a893847263423142a0a8408240324021308043a042423142a032402130a0424231403142a0324021304310a043a0424231403142a0324021304310 box10541_14_gram39_run0_eq (box10541_14_gram39_run32_eq)

def box10541_14_gram39 : Tree 12 := .close 36 0x32969243936292712140213072a893847263423142a0a8408240324021308043a042423142a032402130a0424231403142a0324021304310a043a0424231403142a0324021304310
private theorem box10541_14_gram39_checked : box10541_14_gram39.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box10541_14_gram39_run (by decide +kernel)

private def box10541_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram38_right.bind (run row10541Orientation.signs 32 0x423142a032402130a042423142a032402130a042423142a03240213070837263a0438043a04290414231403142a032402130431087a3a342a0424231403142a0324021304310a042423142a032402130))).map Grid.toRows)
private def box10541_14_gram40_run0 : Option (Grid 12) := box10541_14_gram40_run0Rows.map Grid.ofRows
private theorem box10541_14_gram40_run0_eq : (box10541_14_gram38_right.bind (run row10541Orientation.signs 32 0x423142a032402130a042423142a032402130a042423142a03240213070837263a0438043a04290414231403142a032402130431087a3a342a0424231403142a0324021304310a042423142a032402130)) = box10541_14_gram40_run0 := by decide +kernel

private def box10541_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram40_run0.bind (run row10541Orientation.signs 8 0x423142a032402130a042423142a03240))).map Grid.toRows)
private def box10541_14_gram40_run32 : Option (Grid 12) := box10541_14_gram40_run32Rows.map Grid.ofRows
private theorem box10541_14_gram40_run32_eq : (box10541_14_gram40_run0.bind (run row10541Orientation.signs 8 0x423142a032402130a042423142a03240)) = box10541_14_gram40_run32 := by decide +kernel

private theorem box10541_14_gram40_run : box10541_14_gram38_right.bind (run row10541Orientation.signs 40 0x423142a032402130a042423142a032402130a042423142a03240213070837263a0438043a04290414231403142a032402130431087a3a342a0424231403142a0324021304310a042423142a032402130) = box10541_14_gram40_run32 :=
  run_from_eq row10541Orientation.signs 32 8 0x423142a032402130a042423142a032402130a042423142a03240213070837263a0438043a04290414231403142a032402130431087a3a342a0424231403142a0324021304310a042423142a032402130 box10541_14_gram40_run0_eq (box10541_14_gram40_run32_eq)

private def box10541_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram40_run32 0 0 4 6 (-164191656871557) false).map Grid.toRows)
private def box10541_14_gram40_left : Option (Grid 12) := box10541_14_gram40_leftRows.map Grid.ofRows
private theorem box10541_14_gram40_left_eq : splitChild? row10541Orientation.signs box10541_14_gram40_run32 0 0 4 6 (-164191656871557) false = box10541_14_gram40_left := by decide +kernel

private def box10541_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram40_run32 0 0 4 6 (-164191656871557) true).map Grid.toRows)
private def box10541_14_gram40_right : Option (Grid 12) := box10541_14_gram40_rightRows.map Grid.ofRows
private theorem box10541_14_gram40_right_eq : splitChild? row10541Orientation.signs box10541_14_gram40_run32 0 0 4 6 (-164191656871557) true = box10541_14_gram40_right := by decide +kernel

private def box10541_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram40_left.bind (run row10541Orientation.signs 23 0x84909840908490626032927198a0a84032402130a96497647263a64374a29062a042603292714231324074302130))).map Grid.toRows)
private def box10541_14_gram41_run0 : Option (Grid 12) := box10541_14_gram41_run0Rows.map Grid.ofRows
private theorem box10541_14_gram41_run0_eq : (box10541_14_gram40_left.bind (run row10541Orientation.signs 23 0x84909840908490626032927198a0a84032402130a96497647263a64374a29062a042603292714231324074302130)) = box10541_14_gram41_run0 := by decide +kernel

private theorem box10541_14_gram41_run : box10541_14_gram40_left.bind (run row10541Orientation.signs 23 0x84909840908490626032927198a0a84032402130a96497647263a64374a29062a042603292714231324074302130) = box10541_14_gram41_run0 :=
  box10541_14_gram41_run0_eq

def box10541_14_gram41 : Tree 12 := .close 23 0x84909840908490626032927198a0a84032402130a96497647263a64374a29062a042603292714231324074302130
private theorem box10541_14_gram41_checked : box10541_14_gram41.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box10541_14_gram41_run (by decide +kernel)

private def box10541_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram40_right.bind (run row10541Orientation.signs 10 0x9084906298719271976161309764604360327430))).map Grid.toRows)
private def box10541_14_gram42_run0 : Option (Grid 12) := box10541_14_gram42_run0Rows.map Grid.ofRows
private theorem box10541_14_gram42_run0_eq : (box10541_14_gram40_right.bind (run row10541Orientation.signs 10 0x9084906298719271976161309764604360327430)) = box10541_14_gram42_run0 := by decide +kernel

private theorem box10541_14_gram42_run : box10541_14_gram40_right.bind (run row10541Orientation.signs 10 0x9084906298719271976161309764604360327430) = box10541_14_gram42_run0 :=
  box10541_14_gram42_run0_eq

def box10541_14_gram42 : Tree 12 := .close 10 0x9084906298719271976161309764604360327430
private theorem box10541_14_gram42_checked : box10541_14_gram42.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box10541_14_gram42_run (by decide +kernel)

def box10541_14_gram40 : Tree 12 := .split 40 0x423142a032402130a042423142a032402130a042423142a03240213070837263a0438043a04290414231403142a032402130431087a3a342a0424231403142a0324021304310a042423142a032402130 4 6 (-164191656871557) box10541_14_gram41 box10541_14_gram42
private theorem box10541_14_gram40_checked : box10541_14_gram40.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram38_right = true :=
  Tree.checkToFrom_split_eq box10541_14_gram40_run box10541_14_gram40_left_eq box10541_14_gram40_right_eq box10541_14_gram41_checked box10541_14_gram42_checked

def box10541_14_gram38 : Tree 12 := .split 55 0xa0424231403142a0324021304310a042423142a032402130a04282314231403142a032402130431042a38143a043a342a0424231403142a032402130a043a04242313240213043104231403132408230213042313240431042104031431040314310403143104031431042a34031 3 6 (73916127129659) box10541_14_gram39 box10541_14_gram40
private theorem box10541_14_gram38_checked : box10541_14_gram38.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box10541_14_gram38_run box10541_14_gram38_left_eq box10541_14_gram38_right_eq box10541_14_gram39_checked box10541_14_gram40_checked

def box10541_14_gram2 : Tree 12 := .split 0 0x0 3 4 (100065277872206) box10541_14_gram3 box10541_14_gram38
private theorem box10541_14_gram2_checked : box10541_14_gram2.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box10541_14_gram2_run box10541_14_gram2_left_eq box10541_14_gram2_right_eq box10541_14_gram3_checked box10541_14_gram38_checked

private def box10541_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram1_right.bind (run row10541Orientation.signs 6 0x431040314380431040314380))).map Grid.toRows)
private def box10541_14_gram43_run0 : Option (Grid 12) := box10541_14_gram43_run0Rows.map Grid.ofRows
private theorem box10541_14_gram43_run0_eq : (box10541_14_gram1_right.bind (run row10541Orientation.signs 6 0x431040314380431040314380)) = box10541_14_gram43_run0 := by decide +kernel

private theorem box10541_14_gram43_run : box10541_14_gram1_right.bind (run row10541Orientation.signs 6 0x431040314380431040314380) = box10541_14_gram43_run0 :=
  box10541_14_gram43_run0_eq

private def box10541_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram43_run0 0 0 3 4 (100065277872206) false).map Grid.toRows)
private def box10541_14_gram43_left : Option (Grid 12) := box10541_14_gram43_leftRows.map Grid.ofRows
private theorem box10541_14_gram43_left_eq : splitChild? row10541Orientation.signs box10541_14_gram43_run0 0 0 3 4 (100065277872206) false = box10541_14_gram43_left := by decide +kernel

private def box10541_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram43_run0 0 0 3 4 (100065277872206) true).map Grid.toRows)
private def box10541_14_gram43_right : Option (Grid 12) := box10541_14_gram43_rightRows.map Grid.ofRows
private theorem box10541_14_gram43_right_eq : splitChild? row10541Orientation.signs box10541_14_gram43_run0 0 0 3 4 (100065277872206) true = box10541_14_gram43_right := by decide +kernel

private def box10541_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram43_left.bind (run row10541Orientation.signs 9 0x403143808143604340314380403143804031))).map Grid.toRows)
private def box10541_14_gram44_run0 : Option (Grid 12) := box10541_14_gram44_run0Rows.map Grid.ofRows
private theorem box10541_14_gram44_run0_eq : (box10541_14_gram43_left.bind (run row10541Orientation.signs 9 0x403143808143604340314380403143804031)) = box10541_14_gram44_run0 := by decide +kernel

private theorem box10541_14_gram44_run : box10541_14_gram43_left.bind (run row10541Orientation.signs 9 0x403143808143604340314380403143804031) = box10541_14_gram44_run0 :=
  box10541_14_gram44_run0_eq

private def box10541_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram44_run0 0 0 3 6 (73916127129659) false).map Grid.toRows)
private def box10541_14_gram44_left : Option (Grid 12) := box10541_14_gram44_leftRows.map Grid.ofRows
private theorem box10541_14_gram44_left_eq : splitChild? row10541Orientation.signs box10541_14_gram44_run0 0 0 3 6 (73916127129659) false = box10541_14_gram44_left := by decide +kernel

private def box10541_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_14_gram44_run0 0 0 3 6 (73916127129659) true).map Grid.toRows)
private def box10541_14_gram44_right : Option (Grid 12) := box10541_14_gram44_rightRows.map Grid.ofRows
private theorem box10541_14_gram44_right_eq : splitChild? row10541Orientation.signs box10541_14_gram44_run0 0 0 3 6 (73916127129659) true = box10541_14_gram44_right := by decide +kernel

private def box10541_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram44_left.bind (run row10541Orientation.signs 32 0x84314320408342633240432042633240643042104276726360323240643021304210427672636032324021304210427672633240213042767263324042104276726374302130706360433260))).map Grid.toRows)
private def box10541_14_gram45_run0 : Option (Grid 12) := box10541_14_gram45_run0Rows.map Grid.ofRows
private theorem box10541_14_gram45_run0_eq : (box10541_14_gram44_left.bind (run row10541Orientation.signs 32 0x84314320408342633240432042633240643042104276726360323240643021304210427672636032324021304210427672633240213042767263324042104276726374302130706360433260)) = box10541_14_gram45_run0 := by decide +kernel

private def box10541_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram45_run0.bind (run row10541Orientation.signs 6 0x843143204083426332404320))).map Grid.toRows)
private def box10541_14_gram45_run32 : Option (Grid 12) := box10541_14_gram45_run32Rows.map Grid.ofRows
private theorem box10541_14_gram45_run32_eq : (box10541_14_gram45_run0.bind (run row10541Orientation.signs 6 0x843143204083426332404320)) = box10541_14_gram45_run32 := by decide +kernel

private theorem box10541_14_gram45_run : box10541_14_gram44_left.bind (run row10541Orientation.signs 38 0x84314320408342633240432042633240643042104276726360323240643021304210427672636032324021304210427672633240213042767263324042104276726374302130706360433260) = box10541_14_gram45_run32 :=
  run_from_eq row10541Orientation.signs 32 6 0x84314320408342633240432042633240643042104276726360323240643021304210427672636032324021304210427672633240213042767263324042104276726374302130706360433260 box10541_14_gram45_run0_eq (box10541_14_gram45_run32_eq)

def box10541_14_gram45 : Tree 12 := .close 38 0x84314320408342633240432042633240643042104276726360323240643021304210427672636032324021304210427672633240213042767263324042104276726374302130706360433260
private theorem box10541_14_gram45_checked : box10541_14_gram45.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box10541_14_gram45_run (by decide +kernel)

private def box10541_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram44_right.bind (run row10541Orientation.signs 32 0x916393629162926193419231432163402130612032102163936260429271726193414231213042103210618442632163863121303210429661842163927172618631618486316184863121308694618472633260643061308694867360436430))).map Grid.toRows)
private def box10541_14_gram46_run0 : Option (Grid 12) := box10541_14_gram46_run0Rows.map Grid.ofRows
private theorem box10541_14_gram46_run0_eq : (box10541_14_gram44_right.bind (run row10541Orientation.signs 32 0x916393629162926193419231432163402130612032102163936260429271726193414231213042103210618442632163863121303210429661842163927172618631618486316184863121308694618472633260643061308694867360436430)) = box10541_14_gram46_run0 := by decide +kernel

private def box10541_14_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram46_run0.bind (run row10541Orientation.signs 16 0x9163936291629261934192314321634021306120321021639362604292717261))).map Grid.toRows)
private def box10541_14_gram46_run32 : Option (Grid 12) := box10541_14_gram46_run32Rows.map Grid.ofRows
private theorem box10541_14_gram46_run32_eq : (box10541_14_gram46_run0.bind (run row10541Orientation.signs 16 0x9163936291629261934192314321634021306120321021639362604292717261)) = box10541_14_gram46_run32 := by decide +kernel

private theorem box10541_14_gram46_run : box10541_14_gram44_right.bind (run row10541Orientation.signs 48 0x916393629162926193419231432163402130612032102163936260429271726193414231213042103210618442632163863121303210429661842163927172618631618486316184863121308694618472633260643061308694867360436430) = box10541_14_gram46_run32 :=
  run_from_eq row10541Orientation.signs 32 16 0x916393629162926193419231432163402130612032102163936260429271726193414231213042103210618442632163863121303210429661842163927172618631618486316184863121308694618472633260643061308694867360436430 box10541_14_gram46_run0_eq (box10541_14_gram46_run32_eq)

def box10541_14_gram46 : Tree 12 := .close 48 0x916393629162926193419231432163402130612032102163936260429271726193414231213042103210618442632163863121303210429661842163927172618631618486316184863121308694618472633260643061308694867360436430
private theorem box10541_14_gram46_checked : box10541_14_gram46.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box10541_14_gram46_run (by decide +kernel)

def box10541_14_gram44 : Tree 12 := .split 9 0x403143808143604340314380403143804031 3 6 (73916127129659) box10541_14_gram45 box10541_14_gram46
private theorem box10541_14_gram44_checked : box10541_14_gram44.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram43_left = true :=
  Tree.checkToFrom_split_eq box10541_14_gram44_run box10541_14_gram44_left_eq box10541_14_gram44_right_eq box10541_14_gram45_checked box10541_14_gram46_checked

private def box10541_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_14_gram43_right.bind (run row10541Orientation.signs 25 0x6321634021306420421032104276217661737263614360436032403132606340614043106043403174304310403143104031))).map Grid.toRows)
private def box10541_14_gram47_run0 : Option (Grid 12) := box10541_14_gram47_run0Rows.map Grid.ofRows
private theorem box10541_14_gram47_run0_eq : (box10541_14_gram43_right.bind (run row10541Orientation.signs 25 0x6321634021306420421032104276217661737263614360436032403132606340614043106043403174304310403143104031)) = box10541_14_gram47_run0 := by decide +kernel

private theorem box10541_14_gram47_run : box10541_14_gram43_right.bind (run row10541Orientation.signs 25 0x6321634021306420421032104276217661737263614360436032403132606340614043106043403174304310403143104031) = box10541_14_gram47_run0 :=
  box10541_14_gram47_run0_eq

def box10541_14_gram47 : Tree 12 := .close 25 0x6321634021306420421032104276217661737263614360436032403132606340614043106043403174304310403143104031
private theorem box10541_14_gram47_checked : box10541_14_gram47.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box10541_14_gram47_run (by decide +kernel)

def box10541_14_gram43 : Tree 12 := .split 6 0x431040314380431040314380 3 4 (100065277872206) box10541_14_gram44 box10541_14_gram47
private theorem box10541_14_gram43_checked : box10541_14_gram43.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box10541_14_gram43_run box10541_14_gram43_left_eq box10541_14_gram43_right_eq box10541_14_gram44_checked box10541_14_gram47_checked

def box10541_14_gram1 : Tree 12 := .split 2 0x40314380 4 6 (-119053892000608) box10541_14_gram2 box10541_14_gram43
theorem box10541_14_gram1_checked : box10541_14_gram1.checkToFrom row10541Orientation.signs (fun _ => false) box10541_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box10541_14_gram1_run box10541_14_gram1_left_eq box10541_14_gram1_right_eq box10541_14_gram2_checked box10541_14_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
