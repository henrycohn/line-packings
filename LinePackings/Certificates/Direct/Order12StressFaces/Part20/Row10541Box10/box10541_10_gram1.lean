module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box10.Bounds

/-! # Gram checks for row 10541 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10541_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram0_left.bind (run row10541Orientation.signs 7 0x4031438043104031438040314380))).map Grid.toRows)
private def box10541_10_gram1_run0 : Option (Grid 12) := box10541_10_gram1_run0Rows.map Grid.ofRows
private theorem box10541_10_gram1_run0_eq : (box10541_10_gram0_left.bind (run row10541Orientation.signs 7 0x4031438043104031438040314380)) = box10541_10_gram1_run0 := by decide +kernel

private theorem box10541_10_gram1_run : box10541_10_gram0_left.bind (run row10541Orientation.signs 7 0x4031438043104031438040314380) = box10541_10_gram1_run0 :=
  box10541_10_gram1_run0_eq

private def box10541_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram1_run0 0 0 4 6 (-116128698489512) false).map Grid.toRows)
private def box10541_10_gram1_left : Option (Grid 12) := box10541_10_gram1_leftRows.map Grid.ofRows
private theorem box10541_10_gram1_left_eq : splitChild? row10541Orientation.signs box10541_10_gram1_run0 0 0 4 6 (-116128698489512) false = box10541_10_gram1_left := by decide +kernel

private def box10541_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram1_run0 0 0 4 6 (-116128698489512) true).map Grid.toRows)
private def box10541_10_gram1_right : Option (Grid 12) := box10541_10_gram1_rightRows.map Grid.ofRows
private theorem box10541_10_gram1_right_eq : splitChild? row10541Orientation.signs box10541_10_gram1_run0 0 0 4 6 (-116128698489512) true = box10541_10_gram1_right := by decide +kernel

private theorem box10541_10_gram2_run : box10541_10_gram1_left.bind (run row10541Orientation.signs 0 0x0) = box10541_10_gram1_left :=
  run_from_zero row10541Orientation.signs 0 box10541_10_gram1_left

private def box10541_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram1_left 0 0 3 4 (96372394937487) false).map Grid.toRows)
private def box10541_10_gram2_left : Option (Grid 12) := box10541_10_gram2_leftRows.map Grid.ofRows
private theorem box10541_10_gram2_left_eq : splitChild? row10541Orientation.signs box10541_10_gram1_left 0 0 3 4 (96372394937487) false = box10541_10_gram2_left := by decide +kernel

private def box10541_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram1_left 0 0 3 4 (96372394937487) true).map Grid.toRows)
private def box10541_10_gram2_right : Option (Grid 12) := box10541_10_gram2_rightRows.map Grid.ofRows
private theorem box10541_10_gram2_right_eq : splitChild? row10541Orientation.signs box10541_10_gram1_left 0 0 3 4 (96372394937487) true = box10541_10_gram2_right := by decide +kernel

private def box10541_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram2_left.bind (run row10541Orientation.signs 5 0x40314380934190414031))).map Grid.toRows)
private def box10541_10_gram3_run0 : Option (Grid 12) := box10541_10_gram3_run0Rows.map Grid.ofRows
private theorem box10541_10_gram3_run0_eq : (box10541_10_gram2_left.bind (run row10541Orientation.signs 5 0x40314380934190414031)) = box10541_10_gram3_run0 := by decide +kernel

private theorem box10541_10_gram3_run : box10541_10_gram2_left.bind (run row10541Orientation.signs 5 0x40314380934190414031) = box10541_10_gram3_run0 :=
  box10541_10_gram3_run0_eq

private def box10541_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram3_run0 0 0 3 6 (70267208676881) false).map Grid.toRows)
private def box10541_10_gram3_left : Option (Grid 12) := box10541_10_gram3_leftRows.map Grid.ofRows
private theorem box10541_10_gram3_left_eq : splitChild? row10541Orientation.signs box10541_10_gram3_run0 0 0 3 6 (70267208676881) false = box10541_10_gram3_left := by decide +kernel

private def box10541_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram3_run0 0 0 3 6 (70267208676881) true).map Grid.toRows)
private def box10541_10_gram3_right : Option (Grid 12) := box10541_10_gram3_rightRows.map Grid.ofRows
private theorem box10541_10_gram3_right_eq : splitChild? row10541Orientation.signs box10541_10_gram3_run0 0 0 3 6 (70267208676881) true = box10541_10_gram3_right := by decide +kernel

private def box10541_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram3_left.bind (run row10541Orientation.signs 1 0x6173))).map Grid.toRows)
private def box10541_10_gram4_run0 : Option (Grid 12) := box10541_10_gram4_run0Rows.map Grid.ofRows
private theorem box10541_10_gram4_run0_eq : (box10541_10_gram3_left.bind (run row10541Orientation.signs 1 0x6173)) = box10541_10_gram4_run0 := by decide +kernel

private theorem box10541_10_gram4_run : box10541_10_gram3_left.bind (run row10541Orientation.signs 1 0x6173) = box10541_10_gram4_run0 :=
  box10541_10_gram4_run0_eq

private def box10541_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram4_run0 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box10541_10_gram4_left : Option (Grid 12) := box10541_10_gram4_leftRows.map Grid.ofRows
private theorem box10541_10_gram4_left_eq : splitChild? row10541Orientation.signs box10541_10_gram4_run0 0 0 4 6 (-161990188302143) false = box10541_10_gram4_left := by decide +kernel

private def box10541_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram4_run0 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box10541_10_gram4_right : Option (Grid 12) := box10541_10_gram4_rightRows.map Grid.ofRows
private theorem box10541_10_gram4_right_eq : splitChild? row10541Orientation.signs box10541_10_gram4_run0 0 0 4 6 (-161990188302143) true = box10541_10_gram4_right := by decide +kernel

private def box10541_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram4_left.bind (run row10541Orientation.signs 4 0x869498a4a964a694))).map Grid.toRows)
private def box10541_10_gram5_run0 : Option (Grid 12) := box10541_10_gram5_run0Rows.map Grid.ofRows
private theorem box10541_10_gram5_run0_eq : (box10541_10_gram4_left.bind (run row10541Orientation.signs 4 0x869498a4a964a694)) = box10541_10_gram5_run0 := by decide +kernel

private theorem box10541_10_gram5_run : box10541_10_gram4_left.bind (run row10541Orientation.signs 4 0x869498a4a964a694) = box10541_10_gram5_run0 :=
  box10541_10_gram5_run0_eq

private def box10541_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram5_run0 0 0 3 4 (72986263602207) false).map Grid.toRows)
private def box10541_10_gram5_left : Option (Grid 12) := box10541_10_gram5_leftRows.map Grid.ofRows
private theorem box10541_10_gram5_left_eq : splitChild? row10541Orientation.signs box10541_10_gram5_run0 0 0 3 4 (72986263602207) false = box10541_10_gram5_left := by decide +kernel

private def box10541_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram5_run0 0 0 3 4 (72986263602207) true).map Grid.toRows)
private def box10541_10_gram5_right : Option (Grid 12) := box10541_10_gram5_rightRows.map Grid.ofRows
private theorem box10541_10_gram5_right_eq : splitChild? row10541Orientation.signs box10541_10_gram5_run0 0 0 3 4 (72986263602207) true = box10541_10_gram5_right := by decide +kernel

private def box10541_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram5_left.bind (run row10541Orientation.signs 10 0x4396937697647430936440837063604393414031))).map Grid.toRows)
private def box10541_10_gram6_run0 : Option (Grid 12) := box10541_10_gram6_run0Rows.map Grid.ofRows
private theorem box10541_10_gram6_run0_eq : (box10541_10_gram5_left.bind (run row10541Orientation.signs 10 0x4396937697647430936440837063604393414031)) = box10541_10_gram6_run0 := by decide +kernel

private theorem box10541_10_gram6_run : box10541_10_gram5_left.bind (run row10541Orientation.signs 10 0x4396937697647430936440837063604393414031) = box10541_10_gram6_run0 :=
  box10541_10_gram6_run0_eq

def box10541_10_gram6 : Tree 12 := .close 10 0x4396937697647430936440837063604393414031
private theorem box10541_10_gram6_checked : box10541_10_gram6.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box10541_10_gram6_run (by decide +kernel)

private def box10541_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram5_right.bind (run row10541Orientation.signs 2 0x81434031))).map Grid.toRows)
private def box10541_10_gram7_run0 : Option (Grid 12) := box10541_10_gram7_run0Rows.map Grid.ofRows
private theorem box10541_10_gram7_run0_eq : (box10541_10_gram5_right.bind (run row10541Orientation.signs 2 0x81434031)) = box10541_10_gram7_run0 := by decide +kernel

private theorem box10541_10_gram7_run : box10541_10_gram5_right.bind (run row10541Orientation.signs 2 0x81434031) = box10541_10_gram7_run0 :=
  box10541_10_gram7_run0_eq

private def box10541_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram7_run0 0 0 3 6 (47336463770565) false).map Grid.toRows)
private def box10541_10_gram7_left : Option (Grid 12) := box10541_10_gram7_leftRows.map Grid.ofRows
private theorem box10541_10_gram7_left_eq : splitChild? row10541Orientation.signs box10541_10_gram7_run0 0 0 3 6 (47336463770565) false = box10541_10_gram7_left := by decide +kernel

private def box10541_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram7_run0 0 0 3 6 (47336463770565) true).map Grid.toRows)
private def box10541_10_gram7_right : Option (Grid 12) := box10541_10_gram7_rightRows.map Grid.ofRows
private theorem box10541_10_gram7_right_eq : splitChild? row10541Orientation.signs box10541_10_gram7_run0 0 0 3 6 (47336463770565) true = box10541_10_gram7_right := by decide +kernel

private def box10541_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram7_left.bind (run row10541Orientation.signs 14 0x63416431439693766184976486317430613061838673706360436032))).map Grid.toRows)
private def box10541_10_gram8_run0 : Option (Grid 12) := box10541_10_gram8_run0Rows.map Grid.ofRows
private theorem box10541_10_gram8_run0_eq : (box10541_10_gram7_left.bind (run row10541Orientation.signs 14 0x63416431439693766184976486317430613061838673706360436032)) = box10541_10_gram8_run0 := by decide +kernel

private theorem box10541_10_gram8_run : box10541_10_gram7_left.bind (run row10541Orientation.signs 14 0x63416431439693766184976486317430613061838673706360436032) = box10541_10_gram8_run0 :=
  box10541_10_gram8_run0_eq

def box10541_10_gram8 : Tree 12 := .close 14 0x63416431439693766184976486317430613061838673706360436032
private theorem box10541_10_gram8_checked : box10541_10_gram8.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box10541_10_gram8_run (by decide +kernel)

private def box10541_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram7_right.bind (run row10541Orientation.signs 8 0x72633260213060323260743070636043))).map Grid.toRows)
private def box10541_10_gram9_run0 : Option (Grid 12) := box10541_10_gram9_run0Rows.map Grid.ofRows
private theorem box10541_10_gram9_run0_eq : (box10541_10_gram7_right.bind (run row10541Orientation.signs 8 0x72633260213060323260743070636043)) = box10541_10_gram9_run0 := by decide +kernel

private theorem box10541_10_gram9_run : box10541_10_gram7_right.bind (run row10541Orientation.signs 8 0x72633260213060323260743070636043) = box10541_10_gram9_run0 :=
  box10541_10_gram9_run0_eq

private def box10541_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram9_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box10541_10_gram9_left : Option (Grid 12) := box10541_10_gram9_leftRows.map Grid.ofRows
private theorem box10541_10_gram9_left_eq : splitChild? row10541Orientation.signs box10541_10_gram9_run0 0 0 4 6 (-184920933208459) false = box10541_10_gram9_left := by decide +kernel

private def box10541_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram9_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box10541_10_gram9_right : Option (Grid 12) := box10541_10_gram9_rightRows.map Grid.ofRows
private theorem box10541_10_gram9_right_eq : splitChild? row10541Orientation.signs box10541_10_gram9_run0 0 0 4 6 (-184920933208459) true = box10541_10_gram9_right := by decide +kernel

private def box10541_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram9_left.bind (run row10541Orientation.signs 8 0x31203296639493849271983193769764))).map Grid.toRows)
private def box10541_10_gram10_run0 : Option (Grid 12) := box10541_10_gram10_run0Rows.map Grid.ofRows
private theorem box10541_10_gram10_run0_eq : (box10541_10_gram9_left.bind (run row10541Orientation.signs 8 0x31203296639493849271983193769764)) = box10541_10_gram10_run0 := by decide +kernel

private theorem box10541_10_gram10_run : box10541_10_gram9_left.bind (run row10541Orientation.signs 8 0x31203296639493849271983193769764) = box10541_10_gram10_run0 :=
  box10541_10_gram10_run0_eq

def box10541_10_gram10 : Tree 12 := .close 8 0x31203296639493849271983193769764
private theorem box10541_10_gram10_checked : box10541_10_gram10.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box10541_10_gram10_run (by decide +kernel)

private def box10541_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram9_right.bind (run row10541Orientation.signs 3 0x937697649364))).map Grid.toRows)
private def box10541_10_gram11_run0 : Option (Grid 12) := box10541_10_gram11_run0Rows.map Grid.ofRows
private theorem box10541_10_gram11_run0_eq : (box10541_10_gram9_right.bind (run row10541Orientation.signs 3 0x937697649364)) = box10541_10_gram11_run0 := by decide +kernel

private theorem box10541_10_gram11_run : box10541_10_gram9_right.bind (run row10541Orientation.signs 3 0x937697649364) = box10541_10_gram11_run0 :=
  box10541_10_gram11_run0_eq

def box10541_10_gram11 : Tree 12 := .close 3 0x937697649364
private theorem box10541_10_gram11_checked : box10541_10_gram11.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box10541_10_gram11_run (by decide +kernel)

def box10541_10_gram9 : Tree 12 := .split 8 0x72633260213060323260743070636043 4 6 (-184920933208459) box10541_10_gram10 box10541_10_gram11
private theorem box10541_10_gram9_checked : box10541_10_gram9.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box10541_10_gram9_run box10541_10_gram9_left_eq box10541_10_gram9_right_eq box10541_10_gram10_checked box10541_10_gram11_checked

def box10541_10_gram7 : Tree 12 := .split 2 0x81434031 3 6 (47336463770565) box10541_10_gram8 box10541_10_gram9
private theorem box10541_10_gram7_checked : box10541_10_gram7.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box10541_10_gram7_run box10541_10_gram7_left_eq box10541_10_gram7_right_eq box10541_10_gram8_checked box10541_10_gram9_checked

def box10541_10_gram5 : Tree 12 := .split 4 0x869498a4a964a694 3 4 (72986263602207) box10541_10_gram6 box10541_10_gram7
private theorem box10541_10_gram5_checked : box10541_10_gram5.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box10541_10_gram5_run box10541_10_gram5_left_eq box10541_10_gram5_right_eq box10541_10_gram6_checked box10541_10_gram7_checked

private def box10541_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram4_right.bind (run row10541Orientation.signs 3 0x726370636043))).map Grid.toRows)
private def box10541_10_gram12_run0 : Option (Grid 12) := box10541_10_gram12_run0Rows.map Grid.ofRows
private theorem box10541_10_gram12_run0_eq : (box10541_10_gram4_right.bind (run row10541Orientation.signs 3 0x726370636043)) = box10541_10_gram12_run0 := by decide +kernel

private theorem box10541_10_gram12_run : box10541_10_gram4_right.bind (run row10541Orientation.signs 3 0x726370636043) = box10541_10_gram12_run0 :=
  box10541_10_gram12_run0_eq

private def box10541_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram12_run0 0 0 3 4 (72986263602207) false).map Grid.toRows)
private def box10541_10_gram12_left : Option (Grid 12) := box10541_10_gram12_leftRows.map Grid.ofRows
private theorem box10541_10_gram12_left_eq : splitChild? row10541Orientation.signs box10541_10_gram12_run0 0 0 3 4 (72986263602207) false = box10541_10_gram12_left := by decide +kernel

private def box10541_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram12_run0 0 0 3 4 (72986263602207) true).map Grid.toRows)
private def box10541_10_gram12_right : Option (Grid 12) := box10541_10_gram12_rightRows.map Grid.ofRows
private theorem box10541_10_gram12_right_eq : splitChild? row10541Orientation.signs box10541_10_gram12_run0 0 0 3 4 (72986263602207) true = box10541_10_gram12_right := by decide +kernel

private def box10541_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram12_left.bind (run row10541Orientation.signs 14 0x93629271976132406140421042769764936440836043934140317430))).map Grid.toRows)
private def box10541_10_gram13_run0 : Option (Grid 12) := box10541_10_gram13_run0Rows.map Grid.ofRows
private theorem box10541_10_gram13_run0_eq : (box10541_10_gram12_left.bind (run row10541Orientation.signs 14 0x93629271976132406140421042769764936440836043934140317430)) = box10541_10_gram13_run0 := by decide +kernel

private theorem box10541_10_gram13_run : box10541_10_gram12_left.bind (run row10541Orientation.signs 14 0x93629271976132406140421042769764936440836043934140317430) = box10541_10_gram13_run0 :=
  box10541_10_gram13_run0_eq

def box10541_10_gram13 : Tree 12 := .close 14 0x93629271976132406140421042769764936440836043934140317430
private theorem box10541_10_gram13_checked : box10541_10_gram13.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box10541_10_gram13_run (by decide +kernel)

private def box10541_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram12_right.bind (run row10541Orientation.signs 8 0x43969376976161409764604340317430))).map Grid.toRows)
private def box10541_10_gram14_run0 : Option (Grid 12) := box10541_10_gram14_run0Rows.map Grid.ofRows
private theorem box10541_10_gram14_run0_eq : (box10541_10_gram12_right.bind (run row10541Orientation.signs 8 0x43969376976161409764604340317430)) = box10541_10_gram14_run0 := by decide +kernel

private theorem box10541_10_gram14_run : box10541_10_gram12_right.bind (run row10541Orientation.signs 8 0x43969376976161409764604340317430) = box10541_10_gram14_run0 :=
  box10541_10_gram14_run0_eq

def box10541_10_gram14 : Tree 12 := .close 8 0x43969376976161409764604340317430
private theorem box10541_10_gram14_checked : box10541_10_gram14.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box10541_10_gram14_run (by decide +kernel)

def box10541_10_gram12 : Tree 12 := .split 3 0x726370636043 3 4 (72986263602207) box10541_10_gram13 box10541_10_gram14
private theorem box10541_10_gram12_checked : box10541_10_gram12.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box10541_10_gram12_run box10541_10_gram12_left_eq box10541_10_gram12_right_eq box10541_10_gram13_checked box10541_10_gram14_checked

def box10541_10_gram4 : Tree 12 := .split 1 0x6173 4 6 (-161990188302143) box10541_10_gram5 box10541_10_gram12
private theorem box10541_10_gram4_checked : box10541_10_gram4.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box10541_10_gram4_run box10541_10_gram4_left_eq box10541_10_gram4_right_eq box10541_10_gram5_checked box10541_10_gram12_checked

private theorem box10541_10_gram15_run : box10541_10_gram3_right.bind (run row10541Orientation.signs 0 0x0) = box10541_10_gram3_right :=
  run_from_zero row10541Orientation.signs 0 box10541_10_gram3_right

private def box10541_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram3_right 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box10541_10_gram15_left : Option (Grid 12) := box10541_10_gram15_leftRows.map Grid.ofRows
private theorem box10541_10_gram15_left_eq : splitChild? row10541Orientation.signs box10541_10_gram3_right 0 0 4 6 (-161990188302143) false = box10541_10_gram15_left := by decide +kernel

private def box10541_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram3_right 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box10541_10_gram15_right : Option (Grid 12) := box10541_10_gram15_rightRows.map Grid.ofRows
private theorem box10541_10_gram15_right_eq : splitChild? row10541Orientation.signs box10541_10_gram3_right 0 0 4 6 (-161990188302143) true = box10541_10_gram15_right := by decide +kernel

private def box10541_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram15_left.bind (run row10541Orientation.signs 2 0x7496a694))).map Grid.toRows)
private def box10541_10_gram16_run0 : Option (Grid 12) := box10541_10_gram16_run0Rows.map Grid.ofRows
private theorem box10541_10_gram16_run0_eq : (box10541_10_gram15_left.bind (run row10541Orientation.signs 2 0x7496a694)) = box10541_10_gram16_run0 := by decide +kernel

private theorem box10541_10_gram16_run : box10541_10_gram15_left.bind (run row10541Orientation.signs 2 0x7496a694) = box10541_10_gram16_run0 :=
  box10541_10_gram16_run0_eq

private def box10541_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram16_run0 0 0 3 4 (72986263602207) false).map Grid.toRows)
private def box10541_10_gram16_left : Option (Grid 12) := box10541_10_gram16_leftRows.map Grid.ofRows
private theorem box10541_10_gram16_left_eq : splitChild? row10541Orientation.signs box10541_10_gram16_run0 0 0 3 4 (72986263602207) false = box10541_10_gram16_left := by decide +kernel

private def box10541_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram16_run0 0 0 3 4 (72986263602207) true).map Grid.toRows)
private def box10541_10_gram16_right : Option (Grid 12) := box10541_10_gram16_rightRows.map Grid.ofRows
private theorem box10541_10_gram16_right_eq : splitChild? row10541Orientation.signs box10541_10_gram16_run0 0 0 3 4 (72986263602207) true = box10541_10_gram16_right := by decide +kernel

private def box10541_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram16_left.bind (run row10541Orientation.signs 3 0x408380439341))).map Grid.toRows)
private def box10541_10_gram17_run0 : Option (Grid 12) := box10541_10_gram17_run0Rows.map Grid.ofRows
private theorem box10541_10_gram17_run0_eq : (box10541_10_gram16_left.bind (run row10541Orientation.signs 3 0x408380439341)) = box10541_10_gram17_run0 := by decide +kernel

private theorem box10541_10_gram17_run : box10541_10_gram16_left.bind (run row10541Orientation.signs 3 0x408380439341) = box10541_10_gram17_run0 :=
  box10541_10_gram17_run0_eq

private def box10541_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram17_run0 0 0 3 6 (93197953583196) false).map Grid.toRows)
private def box10541_10_gram17_left : Option (Grid 12) := box10541_10_gram17_leftRows.map Grid.ofRows
private theorem box10541_10_gram17_left_eq : splitChild? row10541Orientation.signs box10541_10_gram17_run0 0 0 3 6 (93197953583196) false = box10541_10_gram17_left := by decide +kernel

private def box10541_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram17_run0 0 0 3 6 (93197953583196) true).map Grid.toRows)
private def box10541_10_gram17_right : Option (Grid 12) := box10541_10_gram17_rightRows.map Grid.ofRows
private theorem box10541_10_gram17_right_eq : splitChild? row10541Orientation.signs box10541_10_gram17_run0 0 0 3 6 (93197953583196) true = box10541_10_gram17_right := by decide +kernel

private def box10541_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram17_left.bind (run row10541Orientation.signs 12 0x936464939362927121309764726332607430706360434380))).map Grid.toRows)
private def box10541_10_gram18_run0 : Option (Grid 12) := box10541_10_gram18_run0Rows.map Grid.ofRows
private theorem box10541_10_gram18_run0_eq : (box10541_10_gram17_left.bind (run row10541Orientation.signs 12 0x936464939362927121309764726332607430706360434380)) = box10541_10_gram18_run0 := by decide +kernel

private theorem box10541_10_gram18_run : box10541_10_gram17_left.bind (run row10541Orientation.signs 12 0x936464939362927121309764726332607430706360434380) = box10541_10_gram18_run0 :=
  box10541_10_gram18_run0_eq

def box10541_10_gram18 : Tree 12 := .close 12 0x936464939362927121309764726332607430706360434380
private theorem box10541_10_gram18_checked : box10541_10_gram18.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box10541_10_gram18_run (by decide +kernel)

private def box10541_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram17_right.bind (run row10541Orientation.signs 7 0x7430438080317263706381434380))).map Grid.toRows)
private def box10541_10_gram19_run0 : Option (Grid 12) := box10541_10_gram19_run0Rows.map Grid.ofRows
private theorem box10541_10_gram19_run0_eq : (box10541_10_gram17_right.bind (run row10541Orientation.signs 7 0x7430438080317263706381434380)) = box10541_10_gram19_run0 := by decide +kernel

private theorem box10541_10_gram19_run : box10541_10_gram17_right.bind (run row10541Orientation.signs 7 0x7430438080317263706381434380) = box10541_10_gram19_run0 :=
  box10541_10_gram19_run0_eq

private def box10541_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram19_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box10541_10_gram19_left : Option (Grid 12) := box10541_10_gram19_leftRows.map Grid.ofRows
private theorem box10541_10_gram19_left_eq : splitChild? row10541Orientation.signs box10541_10_gram19_run0 0 0 4 6 (-184920933208459) false = box10541_10_gram19_left := by decide +kernel

private def box10541_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram19_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box10541_10_gram19_right : Option (Grid 12) := box10541_10_gram19_rightRows.map Grid.ofRows
private theorem box10541_10_gram19_right_eq : splitChild? row10541Orientation.signs box10541_10_gram19_run0 0 0 4 6 (-184920933208459) true = box10541_10_gram19_right := by decide +kernel

private def box10541_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram19_left.bind (run row10541Orientation.signs 20 0x9632923193402130329692439362906260329271324042969084976492717496427698a4a9649764))).map Grid.toRows)
private def box10541_10_gram20_run0 : Option (Grid 12) := box10541_10_gram20_run0Rows.map Grid.ofRows
private theorem box10541_10_gram20_run0_eq : (box10541_10_gram19_left.bind (run row10541Orientation.signs 20 0x9632923193402130329692439362906260329271324042969084976492717496427698a4a9649764)) = box10541_10_gram20_run0 := by decide +kernel

private theorem box10541_10_gram20_run : box10541_10_gram19_left.bind (run row10541Orientation.signs 20 0x9632923193402130329692439362906260329271324042969084976492717496427698a4a9649764) = box10541_10_gram20_run0 :=
  box10541_10_gram20_run0_eq

def box10541_10_gram20 : Tree 12 := .close 20 0x9632923193402130329692439362906260329271324042969084976492717496427698a4a9649764
private theorem box10541_10_gram20_checked : box10541_10_gram20.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box10541_10_gram20_run (by decide +kernel)

private def box10541_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram19_right.bind (run row10541Orientation.signs 4 0x9376976493647463))).map Grid.toRows)
private def box10541_10_gram21_run0 : Option (Grid 12) := box10541_10_gram21_run0Rows.map Grid.ofRows
private theorem box10541_10_gram21_run0_eq : (box10541_10_gram19_right.bind (run row10541Orientation.signs 4 0x9376976493647463)) = box10541_10_gram21_run0 := by decide +kernel

private theorem box10541_10_gram21_run : box10541_10_gram19_right.bind (run row10541Orientation.signs 4 0x9376976493647463) = box10541_10_gram21_run0 :=
  box10541_10_gram21_run0_eq

def box10541_10_gram21 : Tree 12 := .close 4 0x9376976493647463
private theorem box10541_10_gram21_checked : box10541_10_gram21.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box10541_10_gram21_run (by decide +kernel)

def box10541_10_gram19 : Tree 12 := .split 7 0x7430438080317263706381434380 4 6 (-184920933208459) box10541_10_gram20 box10541_10_gram21
private theorem box10541_10_gram19_checked : box10541_10_gram19.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box10541_10_gram19_run box10541_10_gram19_left_eq box10541_10_gram19_right_eq box10541_10_gram20_checked box10541_10_gram21_checked

def box10541_10_gram17 : Tree 12 := .split 3 0x408380439341 3 6 (93197953583196) box10541_10_gram18 box10541_10_gram19
private theorem box10541_10_gram17_checked : box10541_10_gram17.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box10541_10_gram17_run box10541_10_gram17_left_eq box10541_10_gram17_right_eq box10541_10_gram18_checked box10541_10_gram19_checked

private def box10541_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram16_right.bind (run row10541Orientation.signs 3 0x743081434031))).map Grid.toRows)
private def box10541_10_gram22_run0 : Option (Grid 12) := box10541_10_gram22_run0Rows.map Grid.ofRows
private theorem box10541_10_gram22_run0_eq : (box10541_10_gram16_right.bind (run row10541Orientation.signs 3 0x743081434031)) = box10541_10_gram22_run0 := by decide +kernel

private theorem box10541_10_gram22_run : box10541_10_gram16_right.bind (run row10541Orientation.signs 3 0x743081434031) = box10541_10_gram22_run0 :=
  box10541_10_gram22_run0_eq

private def box10541_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram22_run0 0 0 3 6 (93197953583196) false).map Grid.toRows)
private def box10541_10_gram22_left : Option (Grid 12) := box10541_10_gram22_leftRows.map Grid.ofRows
private theorem box10541_10_gram22_left_eq : splitChild? row10541Orientation.signs box10541_10_gram22_run0 0 0 3 6 (93197953583196) false = box10541_10_gram22_left := by decide +kernel

private def box10541_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram22_run0 0 0 3 6 (93197953583196) true).map Grid.toRows)
private def box10541_10_gram22_right : Option (Grid 12) := box10541_10_gram22_rightRows.map Grid.ofRows
private theorem box10541_10_gram22_right_eq : splitChild? row10541Orientation.signs box10541_10_gram22_run0 0 0 3 6 (93197953583196) true = box10541_10_gram22_right := by decide +kernel

private def box10541_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram22_left.bind (run row10541Orientation.signs 1 0x7263))).map Grid.toRows)
private def box10541_10_gram23_run0 : Option (Grid 12) := box10541_10_gram23_run0Rows.map Grid.ofRows
private theorem box10541_10_gram23_run0_eq : (box10541_10_gram22_left.bind (run row10541Orientation.signs 1 0x7263)) = box10541_10_gram23_run0 := by decide +kernel

private theorem box10541_10_gram23_run : box10541_10_gram22_left.bind (run row10541Orientation.signs 1 0x7263) = box10541_10_gram23_run0 :=
  box10541_10_gram23_run0_eq

private def box10541_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram23_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box10541_10_gram23_left : Option (Grid 12) := box10541_10_gram23_leftRows.map Grid.ofRows
private theorem box10541_10_gram23_left_eq : splitChild? row10541Orientation.signs box10541_10_gram23_run0 0 0 4 6 (-184920933208459) false = box10541_10_gram23_left := by decide +kernel

private def box10541_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram23_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box10541_10_gram23_right : Option (Grid 12) := box10541_10_gram23_rightRows.map Grid.ofRows
private theorem box10541_10_gram23_right_eq : splitChild? row10541Orientation.signs box10541_10_gram23_run0 0 0 4 6 (-184920933208459) true = box10541_10_gram23_right := by decide +kernel

private def box10541_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram23_left.bind (run row10541Orientation.signs 32 0x963292717261972193212130329661837263924393629271976172613240429661a486949384a693618392719831937642768694a394a1949384a9649764749698a4a694a964a6436143))).map Grid.toRows)
private def box10541_10_gram24_run0 : Option (Grid 12) := box10541_10_gram24_run0Rows.map Grid.ofRows
private theorem box10541_10_gram24_run0_eq : (box10541_10_gram23_left.bind (run row10541Orientation.signs 32 0x963292717261972193212130329661837263924393629271976172613240429661a486949384a693618392719831937642768694a394a1949384a9649764749698a4a694a964a6436143)) = box10541_10_gram24_run0 := by decide +kernel

private def box10541_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram24_run0.bind (run row10541Orientation.signs 5 0x96329271726197219321))).map Grid.toRows)
private def box10541_10_gram24_run32 : Option (Grid 12) := box10541_10_gram24_run32Rows.map Grid.ofRows
private theorem box10541_10_gram24_run32_eq : (box10541_10_gram24_run0.bind (run row10541Orientation.signs 5 0x96329271726197219321)) = box10541_10_gram24_run32 := by decide +kernel

private theorem box10541_10_gram24_run : box10541_10_gram23_left.bind (run row10541Orientation.signs 37 0x963292717261972193212130329661837263924393629271976172613240429661a486949384a693618392719831937642768694a394a1949384a9649764749698a4a694a964a6436143) = box10541_10_gram24_run32 :=
  run_from_eq row10541Orientation.signs 32 5 0x963292717261972193212130329661837263924393629271976172613240429661a486949384a693618392719831937642768694a394a1949384a9649764749698a4a694a964a6436143 box10541_10_gram24_run0_eq (box10541_10_gram24_run32_eq)

def box10541_10_gram24 : Tree 12 := .close 37 0x963292717261972193212130329661837263924393629271976172613240429661a486949384a693618392719831937642768694a394a1949384a9649764749698a4a694a964a6436143
private theorem box10541_10_gram24_checked : box10541_10_gram24.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box10541_10_gram24_run (by decide +kernel)

private def box10541_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram23_right.bind (run row10541Orientation.signs 14 0x9263936292713240213072634263324042969384927198a4a9649764))).map Grid.toRows)
private def box10541_10_gram25_run0 : Option (Grid 12) := box10541_10_gram25_run0Rows.map Grid.ofRows
private theorem box10541_10_gram25_run0_eq : (box10541_10_gram23_right.bind (run row10541Orientation.signs 14 0x9263936292713240213072634263324042969384927198a4a9649764)) = box10541_10_gram25_run0 := by decide +kernel

private theorem box10541_10_gram25_run : box10541_10_gram23_right.bind (run row10541Orientation.signs 14 0x9263936292713240213072634263324042969384927198a4a9649764) = box10541_10_gram25_run0 :=
  box10541_10_gram25_run0_eq

def box10541_10_gram25 : Tree 12 := .close 14 0x9263936292713240213072634263324042969384927198a4a9649764
private theorem box10541_10_gram25_checked : box10541_10_gram25.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box10541_10_gram25_run (by decide +kernel)

def box10541_10_gram23 : Tree 12 := .split 1 0x7263 4 6 (-184920933208459) box10541_10_gram24 box10541_10_gram25
private theorem box10541_10_gram23_checked : box10541_10_gram23.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box10541_10_gram23_run box10541_10_gram23_left_eq box10541_10_gram23_right_eq box10541_10_gram24_checked box10541_10_gram25_checked

private def box10541_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram22_right.bind (run row10541Orientation.signs 1 0x7263))).map Grid.toRows)
private def box10541_10_gram26_run0 : Option (Grid 12) := box10541_10_gram26_run0Rows.map Grid.ofRows
private theorem box10541_10_gram26_run0_eq : (box10541_10_gram22_right.bind (run row10541Orientation.signs 1 0x7263)) = box10541_10_gram26_run0 := by decide +kernel

private theorem box10541_10_gram26_run : box10541_10_gram22_right.bind (run row10541Orientation.signs 1 0x7263) = box10541_10_gram26_run0 :=
  box10541_10_gram26_run0_eq

private def box10541_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram26_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box10541_10_gram26_left : Option (Grid 12) := box10541_10_gram26_leftRows.map Grid.ofRows
private theorem box10541_10_gram26_left_eq : splitChild? row10541Orientation.signs box10541_10_gram26_run0 0 0 4 6 (-184920933208459) false = box10541_10_gram26_left := by decide +kernel

private def box10541_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram26_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box10541_10_gram26_right : Option (Grid 12) := box10541_10_gram26_rightRows.map Grid.ofRows
private theorem box10541_10_gram26_right_eq : splitChild? row10541Orientation.signs box10541_10_gram26_run0 0 0 4 6 (-184920933208459) true = box10541_10_gram26_right := by decide +kernel

private def box10541_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram26_left.bind (run row10541Orientation.signs 16 0x906292319340213093629062603232404296927190849764749698a4a964a643))).map Grid.toRows)
private def box10541_10_gram27_run0 : Option (Grid 12) := box10541_10_gram27_run0Rows.map Grid.ofRows
private theorem box10541_10_gram27_run0_eq : (box10541_10_gram26_left.bind (run row10541Orientation.signs 16 0x906292319340213093629062603232404296927190849764749698a4a964a643)) = box10541_10_gram27_run0 := by decide +kernel

private theorem box10541_10_gram27_run : box10541_10_gram26_left.bind (run row10541Orientation.signs 16 0x906292319340213093629062603232404296927190849764749698a4a964a643) = box10541_10_gram27_run0 :=
  box10541_10_gram27_run0_eq

def box10541_10_gram27 : Tree 12 := .close 16 0x906292319340213093629062603232404296927190849764749698a4a964a643
private theorem box10541_10_gram27_checked : box10541_10_gram27.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box10541_10_gram27_run (by decide +kernel)

private def box10541_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram26_right.bind (run row10541Orientation.signs 19 0x629392639362927197613240613021307263426360436032324042969384927198a4a9649764))).map Grid.toRows)
private def box10541_10_gram28_run0 : Option (Grid 12) := box10541_10_gram28_run0Rows.map Grid.ofRows
private theorem box10541_10_gram28_run0_eq : (box10541_10_gram26_right.bind (run row10541Orientation.signs 19 0x629392639362927197613240613021307263426360436032324042969384927198a4a9649764)) = box10541_10_gram28_run0 := by decide +kernel

private theorem box10541_10_gram28_run : box10541_10_gram26_right.bind (run row10541Orientation.signs 19 0x629392639362927197613240613021307263426360436032324042969384927198a4a9649764) = box10541_10_gram28_run0 :=
  box10541_10_gram28_run0_eq

def box10541_10_gram28 : Tree 12 := .close 19 0x629392639362927197613240613021307263426360436032324042969384927198a4a9649764
private theorem box10541_10_gram28_checked : box10541_10_gram28.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box10541_10_gram28_run (by decide +kernel)

def box10541_10_gram26 : Tree 12 := .split 1 0x7263 4 6 (-184920933208459) box10541_10_gram27 box10541_10_gram28
private theorem box10541_10_gram26_checked : box10541_10_gram26.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box10541_10_gram26_run box10541_10_gram26_left_eq box10541_10_gram26_right_eq box10541_10_gram27_checked box10541_10_gram28_checked

def box10541_10_gram22 : Tree 12 := .split 3 0x743081434031 3 6 (93197953583196) box10541_10_gram23 box10541_10_gram26
private theorem box10541_10_gram22_checked : box10541_10_gram22.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box10541_10_gram22_run box10541_10_gram22_left_eq box10541_10_gram22_right_eq box10541_10_gram23_checked box10541_10_gram26_checked

def box10541_10_gram16 : Tree 12 := .split 2 0x7496a694 3 4 (72986263602207) box10541_10_gram17 box10541_10_gram22
private theorem box10541_10_gram16_checked : box10541_10_gram16.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box10541_10_gram16_run box10541_10_gram16_left_eq box10541_10_gram16_right_eq box10541_10_gram17_checked box10541_10_gram22_checked

private theorem box10541_10_gram29_run : box10541_10_gram15_right.bind (run row10541Orientation.signs 0 0x0) = box10541_10_gram15_right :=
  run_from_zero row10541Orientation.signs 0 box10541_10_gram15_right

private def box10541_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram15_right 0 0 3 4 (72986263602207) false).map Grid.toRows)
private def box10541_10_gram29_left : Option (Grid 12) := box10541_10_gram29_leftRows.map Grid.ofRows
private theorem box10541_10_gram29_left_eq : splitChild? row10541Orientation.signs box10541_10_gram15_right 0 0 3 4 (72986263602207) false = box10541_10_gram29_left := by decide +kernel

private def box10541_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram15_right 0 0 3 4 (72986263602207) true).map Grid.toRows)
private def box10541_10_gram29_right : Option (Grid 12) := box10541_10_gram29_rightRows.map Grid.ofRows
private theorem box10541_10_gram29_right_eq : splitChild? row10541Orientation.signs box10541_10_gram15_right 0 0 3 4 (72986263602207) true = box10541_10_gram29_right := by decide +kernel

private def box10541_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram29_left.bind (run row10541Orientation.signs 18 0x649393629271976132606140613021309764726360434380326074304083804360439341))).map Grid.toRows)
private def box10541_10_gram30_run0 : Option (Grid 12) := box10541_10_gram30_run0Rows.map Grid.ofRows
private theorem box10541_10_gram30_run0_eq : (box10541_10_gram29_left.bind (run row10541Orientation.signs 18 0x649393629271976132606140613021309764726360434380326074304083804360439341)) = box10541_10_gram30_run0 := by decide +kernel

private theorem box10541_10_gram30_run : box10541_10_gram29_left.bind (run row10541Orientation.signs 18 0x649393629271976132606140613021309764726360434380326074304083804360439341) = box10541_10_gram30_run0 :=
  box10541_10_gram30_run0_eq

def box10541_10_gram30 : Tree 12 := .close 18 0x649393629271976132606140613021309764726360434380326074304083804360439341
private theorem box10541_10_gram30_checked : box10541_10_gram30.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box10541_10_gram30_run (by decide +kernel)

private def box10541_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram29_right.bind (run row10541Orientation.signs 4 0x7430421081434031))).map Grid.toRows)
private def box10541_10_gram31_run0 : Option (Grid 12) := box10541_10_gram31_run0Rows.map Grid.ofRows
private theorem box10541_10_gram31_run0_eq : (box10541_10_gram29_right.bind (run row10541Orientation.signs 4 0x7430421081434031)) = box10541_10_gram31_run0 := by decide +kernel

private theorem box10541_10_gram31_run : box10541_10_gram29_right.bind (run row10541Orientation.signs 4 0x7430421081434031) = box10541_10_gram31_run0 :=
  box10541_10_gram31_run0_eq

private def box10541_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram31_run0 0 0 3 6 (93197953583196) false).map Grid.toRows)
private def box10541_10_gram31_left : Option (Grid 12) := box10541_10_gram31_leftRows.map Grid.ofRows
private theorem box10541_10_gram31_left_eq : splitChild? row10541Orientation.signs box10541_10_gram31_run0 0 0 3 6 (93197953583196) false = box10541_10_gram31_left := by decide +kernel

private def box10541_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram31_run0 0 0 3 6 (93197953583196) true).map Grid.toRows)
private def box10541_10_gram31_right : Option (Grid 12) := box10541_10_gram31_rightRows.map Grid.ofRows
private theorem box10541_10_gram31_right_eq : splitChild? row10541Orientation.signs box10541_10_gram31_run0 0 0 3 6 (93197953583196) true = box10541_10_gram31_right := by decide +kernel

private def box10541_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram31_left.bind (run row10541Orientation.signs 11 0x93646493936292719761726032606130976470636043))).map Grid.toRows)
private def box10541_10_gram32_run0 : Option (Grid 12) := box10541_10_gram32_run0Rows.map Grid.ofRows
private theorem box10541_10_gram32_run0_eq : (box10541_10_gram31_left.bind (run row10541Orientation.signs 11 0x93646493936292719761726032606130976470636043)) = box10541_10_gram32_run0 := by decide +kernel

private theorem box10541_10_gram32_run : box10541_10_gram31_left.bind (run row10541Orientation.signs 11 0x93646493936292719761726032606130976470636043) = box10541_10_gram32_run0 :=
  box10541_10_gram32_run0_eq

def box10541_10_gram32 : Tree 12 := .close 11 0x93646493936292719761726032606130976470636043
private theorem box10541_10_gram32_checked : box10541_10_gram32.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box10541_10_gram32_run (by decide +kernel)

private def box10541_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram31_right.bind (run row10541Orientation.signs 18 0x439663949384936493629871927197613240643061304296604392719764607374637263))).map Grid.toRows)
private def box10541_10_gram33_run0 : Option (Grid 12) := box10541_10_gram33_run0Rows.map Grid.ofRows
private theorem box10541_10_gram33_run0_eq : (box10541_10_gram31_right.bind (run row10541Orientation.signs 18 0x439663949384936493629871927197613240643061304296604392719764607374637263)) = box10541_10_gram33_run0 := by decide +kernel

private theorem box10541_10_gram33_run : box10541_10_gram31_right.bind (run row10541Orientation.signs 18 0x439663949384936493629871927197613240643061304296604392719764607374637263) = box10541_10_gram33_run0 :=
  box10541_10_gram33_run0_eq

def box10541_10_gram33 : Tree 12 := .close 18 0x439663949384936493629871927197613240643061304296604392719764607374637263
private theorem box10541_10_gram33_checked : box10541_10_gram33.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box10541_10_gram33_run (by decide +kernel)

def box10541_10_gram31 : Tree 12 := .split 4 0x7430421081434031 3 6 (93197953583196) box10541_10_gram32 box10541_10_gram33
private theorem box10541_10_gram31_checked : box10541_10_gram31.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box10541_10_gram31_run box10541_10_gram31_left_eq box10541_10_gram31_right_eq box10541_10_gram32_checked box10541_10_gram33_checked

def box10541_10_gram29 : Tree 12 := .split 0 0x0 3 4 (72986263602207) box10541_10_gram30 box10541_10_gram31
private theorem box10541_10_gram29_checked : box10541_10_gram29.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box10541_10_gram29_run box10541_10_gram29_left_eq box10541_10_gram29_right_eq box10541_10_gram30_checked box10541_10_gram31_checked

def box10541_10_gram15 : Tree 12 := .split 0 0x0 4 6 (-161990188302143) box10541_10_gram16 box10541_10_gram29
private theorem box10541_10_gram15_checked : box10541_10_gram15.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box10541_10_gram15_run box10541_10_gram15_left_eq box10541_10_gram15_right_eq box10541_10_gram16_checked box10541_10_gram29_checked

def box10541_10_gram3 : Tree 12 := .split 5 0x40314380934190414031 3 6 (70267208676881) box10541_10_gram4 box10541_10_gram15
private theorem box10541_10_gram3_checked : box10541_10_gram3.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box10541_10_gram3_run box10541_10_gram3_left_eq box10541_10_gram3_right_eq box10541_10_gram4_checked box10541_10_gram15_checked

private def box10541_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram2_right.bind (run row10541Orientation.signs 6 0x403143104031431040314310))).map Grid.toRows)
private def box10541_10_gram34_run0 : Option (Grid 12) := box10541_10_gram34_run0Rows.map Grid.ofRows
private theorem box10541_10_gram34_run0_eq : (box10541_10_gram2_right.bind (run row10541Orientation.signs 6 0x403143104031431040314310)) = box10541_10_gram34_run0 := by decide +kernel

private theorem box10541_10_gram34_run : box10541_10_gram2_right.bind (run row10541Orientation.signs 6 0x403143104031431040314310) = box10541_10_gram34_run0 :=
  box10541_10_gram34_run0_eq

private def box10541_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram34_run0 0 0 3 6 (70267208676881) false).map Grid.toRows)
private def box10541_10_gram34_left : Option (Grid 12) := box10541_10_gram34_leftRows.map Grid.ofRows
private theorem box10541_10_gram34_left_eq : splitChild? row10541Orientation.signs box10541_10_gram34_run0 0 0 3 6 (70267208676881) false = box10541_10_gram34_left := by decide +kernel

private def box10541_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram34_run0 0 0 3 6 (70267208676881) true).map Grid.toRows)
private def box10541_10_gram34_right : Option (Grid 12) := box10541_10_gram34_rightRows.map Grid.ofRows
private theorem box10541_10_gram34_right_eq : splitChild? row10541Orientation.signs box10541_10_gram34_run0 0 0 3 6 (70267208676881) true = box10541_10_gram34_right := by decide +kernel

private def box10541_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram34_left.bind (run row10541Orientation.signs 13 0x8143431042109384a04340314310403143108673617340314310))).map Grid.toRows)
private def box10541_10_gram35_run0 : Option (Grid 12) := box10541_10_gram35_run0Rows.map Grid.ofRows
private theorem box10541_10_gram35_run0_eq : (box10541_10_gram34_left.bind (run row10541Orientation.signs 13 0x8143431042109384a04340314310403143108673617340314310)) = box10541_10_gram35_run0 := by decide +kernel

private theorem box10541_10_gram35_run : box10541_10_gram34_left.bind (run row10541Orientation.signs 13 0x8143431042109384a04340314310403143108673617340314310) = box10541_10_gram35_run0 :=
  box10541_10_gram35_run0_eq

private def box10541_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram35_run0 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box10541_10_gram35_left : Option (Grid 12) := box10541_10_gram35_leftRows.map Grid.ofRows
private theorem box10541_10_gram35_left_eq : splitChild? row10541Orientation.signs box10541_10_gram35_run0 0 0 4 6 (-161990188302143) false = box10541_10_gram35_left := by decide +kernel

private def box10541_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram35_run0 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box10541_10_gram35_right : Option (Grid 12) := box10541_10_gram35_rightRows.map Grid.ofRows
private theorem box10541_10_gram35_right_eq : splitChild? row10541Orientation.signs box10541_10_gram35_run0 0 0 4 6 (-161990188302143) true = box10541_10_gram35_right := by decide +kernel

private def box10541_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram35_left.bind (run row10541Orientation.signs 32 0x629392639243936292719761423132406140213093849184976442a3618372636032986186314231324061407430a394a96442a36183a67386737063604360a88694a394938487a3a04198a4a394a194a964a694))).map Grid.toRows)
private def box10541_10_gram36_run0 : Option (Grid 12) := box10541_10_gram36_run0Rows.map Grid.ofRows
private theorem box10541_10_gram36_run0_eq : (box10541_10_gram35_left.bind (run row10541Orientation.signs 32 0x629392639243936292719761423132406140213093849184976442a3618372636032986186314231324061407430a394a96442a36183a67386737063604360a88694a394938487a3a04198a4a394a194a964a694)) = box10541_10_gram36_run0 := by decide +kernel

private def box10541_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram36_run0.bind (run row10541Orientation.signs 10 0x6293926392439362927197614231324061402130))).map Grid.toRows)
private def box10541_10_gram36_run32 : Option (Grid 12) := box10541_10_gram36_run32Rows.map Grid.ofRows
private theorem box10541_10_gram36_run32_eq : (box10541_10_gram36_run0.bind (run row10541Orientation.signs 10 0x6293926392439362927197614231324061402130)) = box10541_10_gram36_run32 := by decide +kernel

private theorem box10541_10_gram36_run : box10541_10_gram35_left.bind (run row10541Orientation.signs 42 0x629392639243936292719761423132406140213093849184976442a3618372636032986186314231324061407430a394a96442a36183a67386737063604360a88694a394938487a3a04198a4a394a194a964a694) = box10541_10_gram36_run32 :=
  run_from_eq row10541Orientation.signs 32 10 0x629392639243936292719761423132406140213093849184976442a3618372636032986186314231324061407430a394a96442a36183a67386737063604360a88694a394938487a3a04198a4a394a194a964a694 box10541_10_gram36_run0_eq (box10541_10_gram36_run32_eq)

def box10541_10_gram36 : Tree 12 := .close 42 0x629392639243936292719761423132406140213093849184976442a3618372636032986186314231324061407430a394a96442a36183a67386737063604360a88694a394938487a3a04198a4a394a194a964a694
private theorem box10541_10_gram36_checked : box10541_10_gram36.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box10541_10_gram36_run (by decide +kernel)

private def box10541_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram35_right.bind (run row10541Orientation.signs 5 0x81636143614086946043))).map Grid.toRows)
private def box10541_10_gram37_run0 : Option (Grid 12) := box10541_10_gram37_run0Rows.map Grid.ofRows
private theorem box10541_10_gram37_run0_eq : (box10541_10_gram35_right.bind (run row10541Orientation.signs 5 0x81636143614086946043)) = box10541_10_gram37_run0 := by decide +kernel

private theorem box10541_10_gram37_run : box10541_10_gram35_right.bind (run row10541Orientation.signs 5 0x81636143614086946043) = box10541_10_gram37_run0 :=
  box10541_10_gram37_run0_eq

def box10541_10_gram37 : Tree 12 := .close 5 0x81636143614086946043
private theorem box10541_10_gram37_checked : box10541_10_gram37.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box10541_10_gram37_run (by decide +kernel)

def box10541_10_gram35 : Tree 12 := .split 13 0x8143431042109384a04340314310403143108673617340314310 4 6 (-161990188302143) box10541_10_gram36 box10541_10_gram37
private theorem box10541_10_gram35_checked : box10541_10_gram35.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box10541_10_gram35_run box10541_10_gram35_left_eq box10541_10_gram35_right_eq box10541_10_gram36_checked box10541_10_gram37_checked

private def box10541_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram34_right.bind (run row10541Orientation.signs 13 0x431042108143a043804390414031431040314310403174304310))).map Grid.toRows)
private def box10541_10_gram38_run0 : Option (Grid 12) := box10541_10_gram38_run0Rows.map Grid.ofRows
private theorem box10541_10_gram38_run0_eq : (box10541_10_gram34_right.bind (run row10541Orientation.signs 13 0x431042108143a043804390414031431040314310403174304310)) = box10541_10_gram38_run0 := by decide +kernel

private theorem box10541_10_gram38_run : box10541_10_gram34_right.bind (run row10541Orientation.signs 13 0x431042108143a043804390414031431040314310403174304310) = box10541_10_gram38_run0 :=
  box10541_10_gram38_run0_eq

private def box10541_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram38_run0 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box10541_10_gram38_left : Option (Grid 12) := box10541_10_gram38_leftRows.map Grid.ofRows
private theorem box10541_10_gram38_left_eq : splitChild? row10541Orientation.signs box10541_10_gram38_run0 0 0 4 6 (-161990188302143) false = box10541_10_gram38_left := by decide +kernel

private def box10541_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram38_run0 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box10541_10_gram38_right : Option (Grid 12) := box10541_10_gram38_rightRows.map Grid.ofRows
private theorem box10541_10_gram38_right_eq : splitChild? row10541Orientation.signs box10541_10_gram38_run0 0 0 4 6 (-161990188302143) true = box10541_10_gram38_right := by decide +kernel

private def box10541_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram38_left.bind (run row10541Orientation.signs 32 0x80949062603298a032404296924393629062a0426032927142313240213042969764726374a2927192314231324021309764726374a2423132402130423132407430213070834231324087a342a3a394938498a493a4a964a643))).map Grid.toRows)
private def box10541_10_gram39_run0 : Option (Grid 12) := box10541_10_gram39_run0Rows.map Grid.ofRows
private theorem box10541_10_gram39_run0_eq : (box10541_10_gram38_left.bind (run row10541Orientation.signs 32 0x80949062603298a032404296924393629062a0426032927142313240213042969764726374a2927192314231324021309764726374a2423132402130423132407430213070834231324087a342a3a394938498a493a4a964a643)) = box10541_10_gram39_run0 := by decide +kernel

private def box10541_10_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram39_run0.bind (run row10541Orientation.signs 13 0x80949062603298a032404296924393629062a042603292714231))).map Grid.toRows)
private def box10541_10_gram39_run32 : Option (Grid 12) := box10541_10_gram39_run32Rows.map Grid.ofRows
private theorem box10541_10_gram39_run32_eq : (box10541_10_gram39_run0.bind (run row10541Orientation.signs 13 0x80949062603298a032404296924393629062a042603292714231)) = box10541_10_gram39_run32 := by decide +kernel

private theorem box10541_10_gram39_run : box10541_10_gram38_left.bind (run row10541Orientation.signs 45 0x80949062603298a032404296924393629062a0426032927142313240213042969764726374a2927192314231324021309764726374a2423132402130423132407430213070834231324087a342a3a394938498a493a4a964a643) = box10541_10_gram39_run32 :=
  run_from_eq row10541Orientation.signs 32 13 0x80949062603298a032404296924393629062a0426032927142313240213042969764726374a2927192314231324021309764726374a2423132402130423132407430213070834231324087a342a3a394938498a493a4a964a643 box10541_10_gram39_run0_eq (box10541_10_gram39_run32_eq)

def box10541_10_gram39 : Tree 12 := .close 45 0x80949062603298a032404296924393629062a0426032927142313240213042969764726374a2927192314231324021309764726374a2423132402130423132407430213070834231324087a342a3a394938498a493a4a964a643
private theorem box10541_10_gram39_checked : box10541_10_gram39.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box10541_10_gram39_run (by decide +kernel)

private def box10541_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram38_right.bind (run row10541Orientation.signs 3 0x869498719764))).map Grid.toRows)
private def box10541_10_gram40_run0 : Option (Grid 12) := box10541_10_gram40_run0Rows.map Grid.ofRows
private theorem box10541_10_gram40_run0_eq : (box10541_10_gram38_right.bind (run row10541Orientation.signs 3 0x869498719764)) = box10541_10_gram40_run0 := by decide +kernel

private theorem box10541_10_gram40_run : box10541_10_gram38_right.bind (run row10541Orientation.signs 3 0x869498719764) = box10541_10_gram40_run0 :=
  box10541_10_gram40_run0_eq

private def box10541_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram40_run0 0 0 3 6 (93197953583196) false).map Grid.toRows)
private def box10541_10_gram40_left : Option (Grid 12) := box10541_10_gram40_leftRows.map Grid.ofRows
private theorem box10541_10_gram40_left_eq : splitChild? row10541Orientation.signs box10541_10_gram40_run0 0 0 3 6 (93197953583196) false = box10541_10_gram40_left := by decide +kernel

private def box10541_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram40_run0 0 0 3 6 (93197953583196) true).map Grid.toRows)
private def box10541_10_gram40_right : Option (Grid 12) := box10541_10_gram40_rightRows.map Grid.ofRows
private theorem box10541_10_gram40_right_eq : splitChild? row10541Orientation.signs box10541_10_gram40_run0 0 0 3 6 (93197953583196) true = box10541_10_gram40_right := by decide +kernel

private def box10541_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram40_left.bind (run row10541Orientation.signs 8 0x81636143863163406140643061306043))).map Grid.toRows)
private def box10541_10_gram41_run0 : Option (Grid 12) := box10541_10_gram41_run0Rows.map Grid.ofRows
private theorem box10541_10_gram41_run0_eq : (box10541_10_gram40_left.bind (run row10541Orientation.signs 8 0x81636143863163406140643061306043)) = box10541_10_gram41_run0 := by decide +kernel

private theorem box10541_10_gram41_run : box10541_10_gram40_left.bind (run row10541Orientation.signs 8 0x81636143863163406140643061306043) = box10541_10_gram41_run0 :=
  box10541_10_gram41_run0_eq

def box10541_10_gram41 : Tree 12 := .close 8 0x81636143863163406140643061306043
private theorem box10541_10_gram41_checked : box10541_10_gram41.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram40_left = true :=
  Tree.checkToFrom_close_eq box10541_10_gram41_run (by decide +kernel)

private def box10541_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram40_right.bind (run row10541Orientation.signs 9 0x908490629871927197616130604360737263))).map Grid.toRows)
private def box10541_10_gram42_run0 : Option (Grid 12) := box10541_10_gram42_run0Rows.map Grid.ofRows
private theorem box10541_10_gram42_run0_eq : (box10541_10_gram40_right.bind (run row10541Orientation.signs 9 0x908490629871927197616130604360737263)) = box10541_10_gram42_run0 := by decide +kernel

private theorem box10541_10_gram42_run : box10541_10_gram40_right.bind (run row10541Orientation.signs 9 0x908490629871927197616130604360737263) = box10541_10_gram42_run0 :=
  box10541_10_gram42_run0_eq

def box10541_10_gram42 : Tree 12 := .close 9 0x908490629871927197616130604360737263
private theorem box10541_10_gram42_checked : box10541_10_gram42.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box10541_10_gram42_run (by decide +kernel)

def box10541_10_gram40 : Tree 12 := .split 3 0x869498719764 3 6 (93197953583196) box10541_10_gram41 box10541_10_gram42
private theorem box10541_10_gram40_checked : box10541_10_gram40.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram38_right = true :=
  Tree.checkToFrom_split_eq box10541_10_gram40_run box10541_10_gram40_left_eq box10541_10_gram40_right_eq box10541_10_gram41_checked box10541_10_gram42_checked

def box10541_10_gram38 : Tree 12 := .split 13 0x431042108143a043804390414031431040314310403174304310 4 6 (-161990188302143) box10541_10_gram39 box10541_10_gram40
private theorem box10541_10_gram38_checked : box10541_10_gram38.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram34_right = true :=
  Tree.checkToFrom_split_eq box10541_10_gram38_run box10541_10_gram38_left_eq box10541_10_gram38_right_eq box10541_10_gram39_checked box10541_10_gram40_checked

def box10541_10_gram34 : Tree 12 := .split 6 0x403143104031431040314310 3 6 (70267208676881) box10541_10_gram35 box10541_10_gram38
private theorem box10541_10_gram34_checked : box10541_10_gram34.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box10541_10_gram34_run box10541_10_gram34_left_eq box10541_10_gram34_right_eq box10541_10_gram35_checked box10541_10_gram38_checked

def box10541_10_gram2 : Tree 12 := .split 0 0x0 3 4 (96372394937487) box10541_10_gram3 box10541_10_gram34
private theorem box10541_10_gram2_checked : box10541_10_gram2.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box10541_10_gram2_run box10541_10_gram2_left_eq box10541_10_gram2_right_eq box10541_10_gram3_checked box10541_10_gram34_checked

private def box10541_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram1_right.bind (run row10541Orientation.signs 6 0x431040314380431040314310))).map Grid.toRows)
private def box10541_10_gram43_run0 : Option (Grid 12) := box10541_10_gram43_run0Rows.map Grid.ofRows
private theorem box10541_10_gram43_run0_eq : (box10541_10_gram1_right.bind (run row10541Orientation.signs 6 0x431040314380431040314310)) = box10541_10_gram43_run0 := by decide +kernel

private theorem box10541_10_gram43_run : box10541_10_gram1_right.bind (run row10541Orientation.signs 6 0x431040314380431040314310) = box10541_10_gram43_run0 :=
  box10541_10_gram43_run0_eq

private def box10541_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram43_run0 0 0 3 4 (96372394937487) false).map Grid.toRows)
private def box10541_10_gram43_left : Option (Grid 12) := box10541_10_gram43_leftRows.map Grid.ofRows
private theorem box10541_10_gram43_left_eq : splitChild? row10541Orientation.signs box10541_10_gram43_run0 0 0 3 4 (96372394937487) false = box10541_10_gram43_left := by decide +kernel

private def box10541_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram43_run0 0 0 3 4 (96372394937487) true).map Grid.toRows)
private def box10541_10_gram43_right : Option (Grid 12) := box10541_10_gram43_rightRows.map Grid.ofRows
private theorem box10541_10_gram43_right_eq : splitChild? row10541Orientation.signs box10541_10_gram43_run0 0 0 3 4 (96372394937487) true = box10541_10_gram43_right := by decide +kernel

private def box10541_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram43_left.bind (run row10541Orientation.signs 8 0x42104031438081436043403143804031))).map Grid.toRows)
private def box10541_10_gram44_run0 : Option (Grid 12) := box10541_10_gram44_run0Rows.map Grid.ofRows
private theorem box10541_10_gram44_run0_eq : (box10541_10_gram43_left.bind (run row10541Orientation.signs 8 0x42104031438081436043403143804031)) = box10541_10_gram44_run0 := by decide +kernel

private theorem box10541_10_gram44_run : box10541_10_gram43_left.bind (run row10541Orientation.signs 8 0x42104031438081436043403143804031) = box10541_10_gram44_run0 :=
  box10541_10_gram44_run0_eq

private def box10541_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram44_run0 0 0 3 6 (70267208676881) false).map Grid.toRows)
private def box10541_10_gram44_left : Option (Grid 12) := box10541_10_gram44_leftRows.map Grid.ofRows
private theorem box10541_10_gram44_left_eq : splitChild? row10541Orientation.signs box10541_10_gram44_run0 0 0 3 6 (70267208676881) false = box10541_10_gram44_left := by decide +kernel

private def box10541_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram44_run0 0 0 3 6 (70267208676881) true).map Grid.toRows)
private def box10541_10_gram44_right : Option (Grid 12) := box10541_10_gram44_rightRows.map Grid.ofRows
private theorem box10541_10_gram44_right_eq : splitChild? row10541Orientation.signs box10541_10_gram44_run0 0 0 3 6 (70267208676881) true = box10541_10_gram44_right := by decide +kernel

private def box10541_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram44_left.bind (run row10541Orientation.signs 16 0x4320408343204263324064304276726360323240743042767463726370636043))).map Grid.toRows)
private def box10541_10_gram45_run0 : Option (Grid 12) := box10541_10_gram45_run0Rows.map Grid.ofRows
private theorem box10541_10_gram45_run0_eq : (box10541_10_gram44_left.bind (run row10541Orientation.signs 16 0x4320408343204263324064304276726360323240743042767463726370636043)) = box10541_10_gram45_run0 := by decide +kernel

private theorem box10541_10_gram45_run : box10541_10_gram44_left.bind (run row10541Orientation.signs 16 0x4320408343204263324064304276726360323240743042767463726370636043) = box10541_10_gram45_run0 :=
  box10541_10_gram45_run0_eq

def box10541_10_gram45 : Tree 12 := .close 16 0x4320408343204263324064304276726360323240743042767463726370636043
private theorem box10541_10_gram45_checked : box10541_10_gram45.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box10541_10_gram45_run (by decide +kernel)

private def box10541_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram44_right.bind (run row10541Orientation.signs 29 0x90639043604393629062927197617261934132414031634021406130213043206184867342633260634064304276869472636043326064306130))).map Grid.toRows)
private def box10541_10_gram46_run0 : Option (Grid 12) := box10541_10_gram46_run0Rows.map Grid.ofRows
private theorem box10541_10_gram46_run0_eq : (box10541_10_gram44_right.bind (run row10541Orientation.signs 29 0x90639043604393629062927197617261934132414031634021406130213043206184867342633260634064304276869472636043326064306130)) = box10541_10_gram46_run0 := by decide +kernel

private theorem box10541_10_gram46_run : box10541_10_gram44_right.bind (run row10541Orientation.signs 29 0x90639043604393629062927197617261934132414031634021406130213043206184867342633260634064304276869472636043326064306130) = box10541_10_gram46_run0 :=
  box10541_10_gram46_run0_eq

def box10541_10_gram46 : Tree 12 := .close 29 0x90639043604393629062927197617261934132414031634021406130213043206184867342633260634064304276869472636043326064306130
private theorem box10541_10_gram46_checked : box10541_10_gram46.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box10541_10_gram46_run (by decide +kernel)

def box10541_10_gram44 : Tree 12 := .split 8 0x42104031438081436043403143804031 3 6 (70267208676881) box10541_10_gram45 box10541_10_gram46
private theorem box10541_10_gram44_checked : box10541_10_gram44.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram43_left = true :=
  Tree.checkToFrom_split_eq box10541_10_gram44_run box10541_10_gram44_left_eq box10541_10_gram44_right_eq box10541_10_gram45_checked box10541_10_gram46_checked

private def box10541_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram43_right.bind (run row10541Orientation.signs 18 0x632163402130321021766173726361436032403132606340614043106043403143104031))).map Grid.toRows)
private def box10541_10_gram47_run0 : Option (Grid 12) := box10541_10_gram47_run0Rows.map Grid.ofRows
private theorem box10541_10_gram47_run0_eq : (box10541_10_gram43_right.bind (run row10541Orientation.signs 18 0x632163402130321021766173726361436032403132606340614043106043403143104031)) = box10541_10_gram47_run0 := by decide +kernel

private theorem box10541_10_gram47_run : box10541_10_gram43_right.bind (run row10541Orientation.signs 18 0x632163402130321021766173726361436032403132606340614043106043403143104031) = box10541_10_gram47_run0 :=
  box10541_10_gram47_run0_eq

def box10541_10_gram47 : Tree 12 := .close 18 0x632163402130321021766173726361436032403132606340614043106043403143104031
private theorem box10541_10_gram47_checked : box10541_10_gram47.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram43_right = true :=
  Tree.checkToFrom_close_eq box10541_10_gram47_run (by decide +kernel)

def box10541_10_gram43 : Tree 12 := .split 6 0x431040314380431040314310 3 4 (96372394937487) box10541_10_gram44 box10541_10_gram47
private theorem box10541_10_gram43_checked : box10541_10_gram43.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box10541_10_gram43_run box10541_10_gram43_left_eq box10541_10_gram43_right_eq box10541_10_gram44_checked box10541_10_gram47_checked

def box10541_10_gram1 : Tree 12 := .split 7 0x4031438043104031438040314380 4 6 (-116128698489512) box10541_10_gram2 box10541_10_gram43
theorem box10541_10_gram1_checked : box10541_10_gram1.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box10541_10_gram1_run box10541_10_gram1_left_eq box10541_10_gram1_right_eq box10541_10_gram2_checked box10541_10_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
