module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8145 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8145_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8145Pattern row8145Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box8145_14_start : Option (Grid 12) := box8145_14_startRows.map Grid.ofRows
private theorem box8145_14_start_eq : (some (angleStart row8145Pattern row8145Cuts (208959985835573, 209329421742506))) = box8145_14_start := by decide +kernel

private def box8145_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_start.bind (run row8145Orientation.signs 32 0x97ba85ba75ba65baa4b8a798b598726497ba85baa9b8a7b897b8b4a8a798b59897ba86ba85bab8a986a9b5a985a954a9a9b8ba98a798b598a498214098ba97ba85bab8a9a9b8ba98b5984021214098ba85bab8a9a9b8ba98b598534291425142))).map Grid.toRows)
private def box8145_14_gram0_run0 : Option (Grid 12) := box8145_14_gram0_run0Rows.map Grid.ofRows
private theorem box8145_14_gram0_run0_eq : (box8145_14_start.bind (run row8145Orientation.signs 32 0x97ba85ba75ba65baa4b8a798b598726497ba85baa9b8a7b897b8b4a8a798b59897ba86ba85bab8a986a9b5a985a954a9a9b8ba98a798b598a498214098ba97ba85bab8a9a9b8ba98b5984021214098ba85bab8a9a9b8ba98b598534291425142)) = box8145_14_gram0_run0 := by decide +kernel

private def box8145_14_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram0_run0.bind (run row8145Orientation.signs 16 0x97ba85ba75ba65baa4b8a798b598726497ba85baa9b8a7b897b8b4a8a798b598))).map Grid.toRows)
private def box8145_14_gram0_run32 : Option (Grid 12) := box8145_14_gram0_run32Rows.map Grid.ofRows
private theorem box8145_14_gram0_run32_eq : (box8145_14_gram0_run0.bind (run row8145Orientation.signs 16 0x97ba85ba75ba65baa4b8a798b598726497ba85baa9b8a7b897b8b4a8a798b598)) = box8145_14_gram0_run32 := by decide +kernel

private theorem box8145_14_gram0_run : box8145_14_start.bind (run row8145Orientation.signs 48 0x97ba85ba75ba65baa4b8a798b598726497ba85baa9b8a7b897b8b4a8a798b59897ba86ba85bab8a986a9b5a985a954a9a9b8ba98a798b598a498214098ba97ba85bab8a9a9b8ba98b5984021214098ba85bab8a9a9b8ba98b598534291425142) = box8145_14_gram0_run32 :=
  run_from_eq row8145Orientation.signs 32 16 0x97ba85ba75ba65baa4b8a798b598726497ba85baa9b8a7b897b8b4a8a798b59897ba86ba85bab8a986a9b5a985a954a9a9b8ba98a798b598a498214098ba97ba85bab8a9a9b8ba98b5984021214098ba85bab8a9a9b8ba98b598534291425142 box8145_14_gram0_run0_eq (box8145_14_gram0_run32_eq)

private def box8145_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram0_run32 0 0 1 5 (73124469683986) false).map Grid.toRows)
private def box8145_14_gram0_left : Option (Grid 12) := box8145_14_gram0_leftRows.map Grid.ofRows
private theorem box8145_14_gram0_left_eq : splitChild? row8145Orientation.signs box8145_14_gram0_run32 0 0 1 5 (73124469683986) false = box8145_14_gram0_left := by decide +kernel

private def box8145_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram0_run32 0 0 1 5 (73124469683986) true).map Grid.toRows)
private def box8145_14_gram0_right : Option (Grid 12) := box8145_14_gram0_rightRows.map Grid.ofRows
private theorem box8145_14_gram0_right_eq : splitChild? row8145Orientation.signs box8145_14_gram0_run32 0 0 1 5 (73124469683986) true = box8145_14_gram0_right := by decide +kernel

private def box8145_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram0_left.bind (run row8145Orientation.signs 1 0xb465))).map Grid.toRows)
private def box8145_14_gram1_run0 : Option (Grid 12) := box8145_14_gram1_run0Rows.map Grid.ofRows
private theorem box8145_14_gram1_run0_eq : (box8145_14_gram0_left.bind (run row8145Orientation.signs 1 0xb465)) = box8145_14_gram1_run0 := by decide +kernel

private theorem box8145_14_gram1_run : box8145_14_gram0_left.bind (run row8145Orientation.signs 1 0xb465) = box8145_14_gram1_run0 :=
  box8145_14_gram1_run0_eq

private def box8145_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram1_run0 0 0 5 6 (97078934270239) false).map Grid.toRows)
private def box8145_14_gram1_left : Option (Grid 12) := box8145_14_gram1_leftRows.map Grid.ofRows
private theorem box8145_14_gram1_left_eq : splitChild? row8145Orientation.signs box8145_14_gram1_run0 0 0 5 6 (97078934270239) false = box8145_14_gram1_left := by decide +kernel

private def box8145_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram1_run0 0 0 5 6 (97078934270239) true).map Grid.toRows)
private def box8145_14_gram1_right : Option (Grid 12) := box8145_14_gram1_rightRows.map Grid.ofRows
private theorem box8145_14_gram1_right_eq : splitChild? row8145Orientation.signs box8145_14_gram1_run0 0 0 5 6 (97078934270239) true = box8145_14_gram1_right := by decide +kernel

private def box8145_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram1_left.bind (run row8145Orientation.signs 6 0x548282a992a582a5a2658165))).map Grid.toRows)
private def box8145_14_gram2_run0 : Option (Grid 12) := box8145_14_gram2_run0Rows.map Grid.ofRows
private theorem box8145_14_gram2_run0_eq : (box8145_14_gram1_left.bind (run row8145Orientation.signs 6 0x548282a992a582a5a2658165)) = box8145_14_gram2_run0 := by decide +kernel

private theorem box8145_14_gram2_run : box8145_14_gram1_left.bind (run row8145Orientation.signs 6 0x548282a992a582a5a2658165) = box8145_14_gram2_run0 :=
  box8145_14_gram2_run0_eq

private def box8145_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram2_run0 0 0 1 5 (5021993654726) false).map Grid.toRows)
private def box8145_14_gram2_left : Option (Grid 12) := box8145_14_gram2_leftRows.map Grid.ofRows
private theorem box8145_14_gram2_left_eq : splitChild? row8145Orientation.signs box8145_14_gram2_run0 0 0 1 5 (5021993654726) false = box8145_14_gram2_left := by decide +kernel

private def box8145_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram2_run0 0 0 1 5 (5021993654726) true).map Grid.toRows)
private def box8145_14_gram2_right : Option (Grid 12) := box8145_14_gram2_rightRows.map Grid.ofRows
private theorem box8145_14_gram2_right_eq : splitChild? row8145Orientation.signs box8145_14_gram2_run0 0 0 1 5 (5021993654726) true = box8145_14_gram2_right := by decide +kernel

private def box8145_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram2_left.bind (run row8145Orientation.signs 32 0x107371434382834274324351425153418241542143215120321072a9729882a672862184215450428651925140518241542182a681656184915421545042546186516521))).map Grid.toRows)
private def box8145_14_gram3_run0 : Option (Grid 12) := box8145_14_gram3_run0Rows.map Grid.ofRows
private theorem box8145_14_gram3_run0_eq : (box8145_14_gram2_left.bind (run row8145Orientation.signs 32 0x107371434382834274324351425153418241542143215120321072a9729882a672862184215450428651925140518241542182a681656184915421545042546186516521)) = box8145_14_gram3_run0 := by decide +kernel

private def box8145_14_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram3_run0.bind (run row8145Orientation.signs 2 0x10737143))).map Grid.toRows)
private def box8145_14_gram3_run32 : Option (Grid 12) := box8145_14_gram3_run32Rows.map Grid.ofRows
private theorem box8145_14_gram3_run32_eq : (box8145_14_gram3_run0.bind (run row8145Orientation.signs 2 0x10737143)) = box8145_14_gram3_run32 := by decide +kernel

private theorem box8145_14_gram3_run : box8145_14_gram2_left.bind (run row8145Orientation.signs 34 0x107371434382834274324351425153418241542143215120321072a9729882a672862184215450428651925140518241542182a681656184915421545042546186516521) = box8145_14_gram3_run32 :=
  run_from_eq row8145Orientation.signs 32 2 0x107371434382834274324351425153418241542143215120321072a9729882a672862184215450428651925140518241542182a681656184915421545042546186516521 box8145_14_gram3_run0_eq (box8145_14_gram3_run32_eq)

def box8145_14_gram3 : Tree 12 := .close 34 0x107371434382834274324351425153418241542143215120321072a9729882a672862184215450428651925140518241542182a681656184915421545042546186516521
private theorem box8145_14_gram3_checked : box8145_14_gram3.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box8145_14_gram3_run (by decide +kernel)

private def box8145_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram2_right.bind (run row8145Orientation.signs 1 0xa152))).map Grid.toRows)
private def box8145_14_gram4_run0 : Option (Grid 12) := box8145_14_gram4_run0Rows.map Grid.ofRows
private theorem box8145_14_gram4_run0_eq : (box8145_14_gram2_right.bind (run row8145Orientation.signs 1 0xa152)) = box8145_14_gram4_run0 := by decide +kernel

private theorem box8145_14_gram4_run : box8145_14_gram2_right.bind (run row8145Orientation.signs 1 0xa152) = box8145_14_gram4_run0 :=
  box8145_14_gram4_run0_eq

private def box8145_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram4_run0 0 0 4 5 (83219720413073) false).map Grid.toRows)
private def box8145_14_gram4_left : Option (Grid 12) := box8145_14_gram4_leftRows.map Grid.ofRows
private theorem box8145_14_gram4_left_eq : splitChild? row8145Orientation.signs box8145_14_gram4_run0 0 0 4 5 (83219720413073) false = box8145_14_gram4_left := by decide +kernel

private def box8145_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram4_run0 0 0 4 5 (83219720413073) true).map Grid.toRows)
private def box8145_14_gram4_right : Option (Grid 12) := box8145_14_gram4_rightRows.map Grid.ofRows
private theorem box8145_14_gram4_right_eq : splitChild? row8145Orientation.signs box8145_14_gram4_run0 0 0 4 5 (83219720413073) true = box8145_14_gram4_right := by decide +kernel

private def box8145_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram4_left.bind (run row8145Orientation.signs 2 0x82549154))).map Grid.toRows)
private def box8145_14_gram5_run0 : Option (Grid 12) := box8145_14_gram5_run0Rows.map Grid.ofRows
private theorem box8145_14_gram5_run0_eq : (box8145_14_gram4_left.bind (run row8145Orientation.signs 2 0x82549154)) = box8145_14_gram5_run0 := by decide +kernel

private theorem box8145_14_gram5_run : box8145_14_gram4_left.bind (run row8145Orientation.signs 2 0x82549154) = box8145_14_gram5_run0 :=
  box8145_14_gram5_run0_eq

private def box8145_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram5_run0 0 0 5 6 (62928648264474) false).map Grid.toRows)
private def box8145_14_gram5_left : Option (Grid 12) := box8145_14_gram5_leftRows.map Grid.ofRows
private theorem box8145_14_gram5_left_eq : splitChild? row8145Orientation.signs box8145_14_gram5_run0 0 0 5 6 (62928648264474) false = box8145_14_gram5_left := by decide +kernel

private def box8145_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram5_run0 0 0 5 6 (62928648264474) true).map Grid.toRows)
private def box8145_14_gram5_right : Option (Grid 12) := box8145_14_gram5_rightRows.map Grid.ofRows
private theorem box8145_14_gram5_right_eq : splitChild? row8145Orientation.signs box8145_14_gram5_run0 0 0 5 6 (62928648264474) true = box8145_14_gram5_right := by decide +kernel

private def box8145_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram5_left.bind (run row8145Orientation.signs 1 0xa652))).map Grid.toRows)
private def box8145_14_gram6_run0 : Option (Grid 12) := box8145_14_gram6_run0Rows.map Grid.ofRows
private theorem box8145_14_gram6_run0_eq : (box8145_14_gram5_left.bind (run row8145Orientation.signs 1 0xa652)) = box8145_14_gram6_run0 := by decide +kernel

private theorem box8145_14_gram6_run : box8145_14_gram5_left.bind (run row8145Orientation.signs 1 0xa652) = box8145_14_gram6_run0 :=
  box8145_14_gram6_run0_eq

def box8145_14_gram6 : Tree 12 := .close 1 0xa652
private theorem box8145_14_gram6_checked : box8145_14_gram6.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box8145_14_gram6_run (by decide +kernel)

private def box8145_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram5_right.bind (run row8145Orientation.signs 14 0x9142b194a1842184726482a9a4b874b892a5b465a265b16581658654))).map Grid.toRows)
private def box8145_14_gram7_run0 : Option (Grid 12) := box8145_14_gram7_run0Rows.map Grid.ofRows
private theorem box8145_14_gram7_run0_eq : (box8145_14_gram5_right.bind (run row8145Orientation.signs 14 0x9142b194a1842184726482a9a4b874b892a5b465a265b16581658654)) = box8145_14_gram7_run0 := by decide +kernel

private theorem box8145_14_gram7_run : box8145_14_gram5_right.bind (run row8145Orientation.signs 14 0x9142b194a1842184726482a9a4b874b892a5b465a265b16581658654) = box8145_14_gram7_run0 :=
  box8145_14_gram7_run0_eq

private def box8145_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram7_run0 0 0 1 5 (39073231669356) false).map Grid.toRows)
private def box8145_14_gram7_left : Option (Grid 12) := box8145_14_gram7_leftRows.map Grid.ofRows
private theorem box8145_14_gram7_left_eq : splitChild? row8145Orientation.signs box8145_14_gram7_run0 0 0 1 5 (39073231669356) false = box8145_14_gram7_left := by decide +kernel

private def box8145_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram7_run0 0 0 1 5 (39073231669356) true).map Grid.toRows)
private def box8145_14_gram7_right : Option (Grid 12) := box8145_14_gram7_rightRows.map Grid.ofRows
private theorem box8145_14_gram7_right_eq : splitChild? row8145Orientation.signs box8145_14_gram7_run0 0 0 1 5 (39073231669356) true = box8145_14_gram7_right := by decide +kernel

private def box8145_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram7_left.bind (run row8145Orientation.signs 22 0x65818561865185a686a585b18651b1a881a6a165618485b18651b1a9a1b891a881a6a1656184b154a1528651))).map Grid.toRows)
private def box8145_14_gram8_run0 : Option (Grid 12) := box8145_14_gram8_run0Rows.map Grid.ofRows
private theorem box8145_14_gram8_run0_eq : (box8145_14_gram7_left.bind (run row8145Orientation.signs 22 0x65818561865185a686a585b18651b1a881a6a165618485b18651b1a9a1b891a881a6a1656184b154a1528651)) = box8145_14_gram8_run0 := by decide +kernel

private theorem box8145_14_gram8_run : box8145_14_gram7_left.bind (run row8145Orientation.signs 22 0x65818561865185a686a585b18651b1a881a6a165618485b18651b1a9a1b891a881a6a1656184b154a1528651) = box8145_14_gram8_run0 :=
  box8145_14_gram8_run0_eq

def box8145_14_gram8 : Tree 12 := .close 22 0x65818561865185a686a585b18651b1a881a6a165618485b18651b1a9a1b891a881a6a1656184b154a1528651
private theorem box8145_14_gram8_checked : box8145_14_gram8.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box8145_14_gram8_run (by decide +kernel)

private def box8145_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram7_right.bind (run row8145Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box8145_14_gram9_run0 : Option (Grid 12) := box8145_14_gram9_run0Rows.map Grid.ofRows
private theorem box8145_14_gram9_run0_eq : (box8145_14_gram7_right.bind (run row8145Orientation.signs 2 0x21303210)) = box8145_14_gram9_run0 := by decide +kernel

private theorem box8145_14_gram9_run : box8145_14_gram7_right.bind (run row8145Orientation.signs 2 0x21303210) = box8145_14_gram9_run0 :=
  box8145_14_gram9_run0_eq

private def box8145_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram9_run0 0 0 4 5 (55999041335891) false).map Grid.toRows)
private def box8145_14_gram9_left : Option (Grid 12) := box8145_14_gram9_leftRows.map Grid.ofRows
private theorem box8145_14_gram9_left_eq : splitChild? row8145Orientation.signs box8145_14_gram9_run0 0 0 4 5 (55999041335891) false = box8145_14_gram9_left := by decide +kernel

private def box8145_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram9_run0 0 0 4 5 (55999041335891) true).map Grid.toRows)
private def box8145_14_gram9_right : Option (Grid 12) := box8145_14_gram9_rightRows.map Grid.ofRows
private theorem box8145_14_gram9_right_eq : splitChild? row8145Orientation.signs box8145_14_gram9_run0 0 0 4 5 (55999041335891) true = box8145_14_gram9_right := by decide +kernel

private def box8145_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram9_left.bind (run row8145Orientation.signs 20 0x207372437043438283424051824143215021213043103210218482542130321072a982a592548541))).map Grid.toRows)
private def box8145_14_gram10_run0 : Option (Grid 12) := box8145_14_gram10_run0Rows.map Grid.ofRows
private theorem box8145_14_gram10_run0_eq : (box8145_14_gram9_left.bind (run row8145Orientation.signs 20 0x207372437043438283424051824143215021213043103210218482542130321072a982a592548541)) = box8145_14_gram10_run0 := by decide +kernel

private theorem box8145_14_gram10_run : box8145_14_gram9_left.bind (run row8145Orientation.signs 20 0x207372437043438283424051824143215021213043103210218482542130321072a982a592548541) = box8145_14_gram10_run0 :=
  box8145_14_gram10_run0_eq

def box8145_14_gram10 : Tree 12 := .close 20 0x207372437043438283424051824143215021213043103210218482542130321072a982a592548541
private theorem box8145_14_gram10_checked : box8145_14_gram10.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box8145_14_gram10_run (by decide +kernel)

private def box8145_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram9_right.bind (run row8145Orientation.signs 16 0x1073703272312130321072a971a9a1b881a6a1652184865492548254b1549154))).map Grid.toRows)
private def box8145_14_gram11_run0 : Option (Grid 12) := box8145_14_gram11_run0Rows.map Grid.ofRows
private theorem box8145_14_gram11_run0_eq : (box8145_14_gram9_right.bind (run row8145Orientation.signs 16 0x1073703272312130321072a971a9a1b881a6a1652184865492548254b1549154)) = box8145_14_gram11_run0 := by decide +kernel

private theorem box8145_14_gram11_run : box8145_14_gram9_right.bind (run row8145Orientation.signs 16 0x1073703272312130321072a971a9a1b881a6a1652184865492548254b1549154) = box8145_14_gram11_run0 :=
  box8145_14_gram11_run0_eq

def box8145_14_gram11 : Tree 12 := .close 16 0x1073703272312130321072a971a9a1b881a6a1652184865492548254b1549154
private theorem box8145_14_gram11_checked : box8145_14_gram11.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box8145_14_gram11_run (by decide +kernel)

def box8145_14_gram9 : Tree 12 := .split 2 0x21303210 4 5 (55999041335891) box8145_14_gram10 box8145_14_gram11
private theorem box8145_14_gram9_checked : box8145_14_gram9.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box8145_14_gram9_run box8145_14_gram9_left_eq box8145_14_gram9_right_eq box8145_14_gram10_checked box8145_14_gram11_checked

def box8145_14_gram7 : Tree 12 := .split 14 0x9142b194a1842184726482a9a4b874b892a5b465a265b16581658654 1 5 (39073231669356) box8145_14_gram8 box8145_14_gram9
private theorem box8145_14_gram7_checked : box8145_14_gram7.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box8145_14_gram7_run box8145_14_gram7_left_eq box8145_14_gram7_right_eq box8145_14_gram8_checked box8145_14_gram9_checked

def box8145_14_gram5 : Tree 12 := .split 2 0x82549154 5 6 (62928648264474) box8145_14_gram6 box8145_14_gram7
private theorem box8145_14_gram5_checked : box8145_14_gram5.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box8145_14_gram5_run box8145_14_gram5_left_eq box8145_14_gram5_right_eq box8145_14_gram6_checked box8145_14_gram7_checked

private def box8145_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram4_right.bind (run row8145Orientation.signs 13 0x2173321072a971a9729872a5a18421847564825491542154a452))).map Grid.toRows)
private def box8145_14_gram12_run0 : Option (Grid 12) := box8145_14_gram12_run0Rows.map Grid.ofRows
private theorem box8145_14_gram12_run0_eq : (box8145_14_gram4_right.bind (run row8145Orientation.signs 13 0x2173321072a971a9729872a5a18421847564825491542154a452)) = box8145_14_gram12_run0 := by decide +kernel

private theorem box8145_14_gram12_run : box8145_14_gram4_right.bind (run row8145Orientation.signs 13 0x2173321072a971a9729872a5a18421847564825491542154a452) = box8145_14_gram12_run0 :=
  box8145_14_gram12_run0_eq

def box8145_14_gram12 : Tree 12 := .close 13 0x2173321072a971a9729872a5a18421847564825491542154a452
private theorem box8145_14_gram12_checked : box8145_14_gram12.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box8145_14_gram12_run (by decide +kernel)

def box8145_14_gram4 : Tree 12 := .split 1 0xa152 4 5 (83219720413073) box8145_14_gram5 box8145_14_gram12
private theorem box8145_14_gram4_checked : box8145_14_gram4.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box8145_14_gram4_run box8145_14_gram4_left_eq box8145_14_gram4_right_eq box8145_14_gram5_checked box8145_14_gram12_checked

def box8145_14_gram2 : Tree 12 := .split 6 0x548282a992a582a5a2658165 1 5 (5021993654726) box8145_14_gram3 box8145_14_gram4
private theorem box8145_14_gram2_checked : box8145_14_gram2.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box8145_14_gram2_run box8145_14_gram2_left_eq box8145_14_gram2_right_eq box8145_14_gram3_checked box8145_14_gram4_checked

private def box8145_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram1_right.bind (run row8145Orientation.signs 26 0x312021a661a5a265a165a15265a151a6a184218481b582a5a195b1849164a2548254b15454b9a4b896a5b465b194516491545461))).map Grid.toRows)
private def box8145_14_gram13_run0 : Option (Grid 12) := box8145_14_gram13_run0Rows.map Grid.ofRows
private theorem box8145_14_gram13_run0_eq : (box8145_14_gram1_right.bind (run row8145Orientation.signs 26 0x312021a661a5a265a165a15265a151a6a184218481b582a5a195b1849164a2548254b15454b9a4b896a5b465b194516491545461)) = box8145_14_gram13_run0 := by decide +kernel

private theorem box8145_14_gram13_run : box8145_14_gram1_right.bind (run row8145Orientation.signs 26 0x312021a661a5a265a165a15265a151a6a184218481b582a5a195b1849164a2548254b15454b9a4b896a5b465b194516491545461) = box8145_14_gram13_run0 :=
  box8145_14_gram13_run0_eq

def box8145_14_gram13 : Tree 12 := .close 26 0x312021a661a5a265a165a15265a151a6a184218481b582a5a195b1849164a2548254b15454b9a4b896a5b465b194516491545461
private theorem box8145_14_gram13_checked : box8145_14_gram13.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box8145_14_gram13_run (by decide +kernel)

def box8145_14_gram1 : Tree 12 := .split 1 0xb465 5 6 (97078934270239) box8145_14_gram2 box8145_14_gram13
private theorem box8145_14_gram1_checked : box8145_14_gram1.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box8145_14_gram1_run box8145_14_gram1_left_eq box8145_14_gram1_right_eq box8145_14_gram2_checked box8145_14_gram13_checked

private theorem box8145_14_gram14_run : box8145_14_gram0_right.bind (run row8145Orientation.signs 0 0x0) = box8145_14_gram0_right :=
  run_from_zero row8145Orientation.signs 0 box8145_14_gram0_right

private def box8145_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram0_right 0 0 4 5 (97799855126142) false).map Grid.toRows)
private def box8145_14_gram14_left : Option (Grid 12) := box8145_14_gram14_leftRows.map Grid.ofRows
private theorem box8145_14_gram14_left_eq : splitChild? row8145Orientation.signs box8145_14_gram0_right 0 0 4 5 (97799855126142) false = box8145_14_gram14_left := by decide +kernel

private def box8145_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram0_right 0 0 4 5 (97799855126142) true).map Grid.toRows)
private def box8145_14_gram14_right : Option (Grid 12) := box8145_14_gram14_rightRows.map Grid.ofRows
private theorem box8145_14_gram14_right_eq : splitChild? row8145Orientation.signs box8145_14_gram0_right 0 0 4 5 (97799855126142) true = box8145_14_gram14_right := by decide +kernel

private theorem box8145_14_gram15_run : box8145_14_gram14_left.bind (run row8145Orientation.signs 0 0x0) = box8145_14_gram14_left :=
  run_from_zero row8145Orientation.signs 0 box8145_14_gram14_left

private def box8145_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram14_left 0 0 5 6 (97078934270239) false).map Grid.toRows)
private def box8145_14_gram15_left : Option (Grid 12) := box8145_14_gram15_leftRows.map Grid.ofRows
private theorem box8145_14_gram15_left_eq : splitChild? row8145Orientation.signs box8145_14_gram14_left 0 0 5 6 (97078934270239) false = box8145_14_gram15_left := by decide +kernel

private def box8145_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram14_left 0 0 5 6 (97078934270239) true).map Grid.toRows)
private def box8145_14_gram15_right : Option (Grid 12) := box8145_14_gram15_rightRows.map Grid.ofRows
private theorem box8145_14_gram15_right_eq : splitChild? row8145Orientation.signs box8145_14_gram14_left 0 0 5 6 (97078934270239) true = box8145_14_gram15_right := by decide +kernel

private def box8145_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram15_left.bind (run row8145Orientation.signs 2 0x82a5a265))).map Grid.toRows)
private def box8145_14_gram16_run0 : Option (Grid 12) := box8145_14_gram16_run0Rows.map Grid.ofRows
private theorem box8145_14_gram16_run0_eq : (box8145_14_gram15_left.bind (run row8145Orientation.signs 2 0x82a5a265)) = box8145_14_gram16_run0 := by decide +kernel

private theorem box8145_14_gram16_run : box8145_14_gram15_left.bind (run row8145Orientation.signs 2 0x82a5a265) = box8145_14_gram16_run0 :=
  box8145_14_gram16_run0_eq

private def box8145_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram16_run0 0 0 1 5 (141226945713246) false).map Grid.toRows)
private def box8145_14_gram16_left : Option (Grid 12) := box8145_14_gram16_leftRows.map Grid.ofRows
private theorem box8145_14_gram16_left_eq : splitChild? row8145Orientation.signs box8145_14_gram16_run0 0 0 1 5 (141226945713246) false = box8145_14_gram16_left := by decide +kernel

private def box8145_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram16_run0 0 0 1 5 (141226945713246) true).map Grid.toRows)
private def box8145_14_gram16_right : Option (Grid 12) := box8145_14_gram16_rightRows.map Grid.ofRows
private theorem box8145_14_gram16_right_eq : splitChild? row8145Orientation.signs box8145_14_gram16_run0 0 0 1 5 (141226945713246) true = box8145_14_gram16_right := by decide +kernel

private theorem box8145_14_gram17_run : box8145_14_gram16_left.bind (run row8145Orientation.signs 0 0x0) = box8145_14_gram16_left :=
  run_from_zero row8145Orientation.signs 0 box8145_14_gram16_left

private def box8145_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram16_left 0 0 4 5 (63289108692426) false).map Grid.toRows)
private def box8145_14_gram17_left : Option (Grid 12) := box8145_14_gram17_leftRows.map Grid.ofRows
private theorem box8145_14_gram17_left_eq : splitChild? row8145Orientation.signs box8145_14_gram16_left 0 0 4 5 (63289108692426) false = box8145_14_gram17_left := by decide +kernel

private def box8145_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram16_left 0 0 4 5 (63289108692426) true).map Grid.toRows)
private def box8145_14_gram17_right : Option (Grid 12) := box8145_14_gram17_rightRows.map Grid.ofRows
private theorem box8145_14_gram17_right_eq : splitChild? row8145Orientation.signs box8145_14_gram16_left 0 0 4 5 (63289108692426) true = box8145_14_gram17_right := by decide +kernel

private def box8145_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram17_left.bind (run row8145Orientation.signs 7 0x7264402174b8b495925421545041))).map Grid.toRows)
private def box8145_14_gram18_run0 : Option (Grid 12) := box8145_14_gram18_run0Rows.map Grid.ofRows
private theorem box8145_14_gram18_run0_eq : (box8145_14_gram17_left.bind (run row8145Orientation.signs 7 0x7264402174b8b495925421545041)) = box8145_14_gram18_run0 := by decide +kernel

private theorem box8145_14_gram18_run : box8145_14_gram17_left.bind (run row8145Orientation.signs 7 0x7264402174b8b495925421545041) = box8145_14_gram18_run0 :=
  box8145_14_gram18_run0_eq

private def box8145_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram18_run0 0 0 5 6 (62928648264474) false).map Grid.toRows)
private def box8145_14_gram18_left : Option (Grid 12) := box8145_14_gram18_leftRows.map Grid.ofRows
private theorem box8145_14_gram18_left_eq : splitChild? row8145Orientation.signs box8145_14_gram18_run0 0 0 5 6 (62928648264474) false = box8145_14_gram18_left := by decide +kernel

private def box8145_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram18_run0 0 0 5 6 (62928648264474) true).map Grid.toRows)
private def box8145_14_gram18_right : Option (Grid 12) := box8145_14_gram18_rightRows.map Grid.ofRows
private theorem box8145_14_gram18_right_eq : splitChild? row8145Orientation.signs box8145_14_gram18_run0 0 0 5 6 (62928648264474) true = box8145_14_gram18_right := by decide +kernel

private def box8145_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram18_left.bind (run row8145Orientation.signs 1 0xa652))).map Grid.toRows)
private def box8145_14_gram19_run0 : Option (Grid 12) := box8145_14_gram19_run0Rows.map Grid.ofRows
private theorem box8145_14_gram19_run0_eq : (box8145_14_gram18_left.bind (run row8145Orientation.signs 1 0xa652)) = box8145_14_gram19_run0 := by decide +kernel

private theorem box8145_14_gram19_run : box8145_14_gram18_left.bind (run row8145Orientation.signs 1 0xa652) = box8145_14_gram19_run0 :=
  box8145_14_gram19_run0_eq

def box8145_14_gram19 : Tree 12 := .close 1 0xa652
private theorem box8145_14_gram19_checked : box8145_14_gram19.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box8145_14_gram19_run (by decide +kernel)

private def box8145_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram18_right.bind (run row8145Orientation.signs 4 0x72a974b8b465a265))).map Grid.toRows)
private def box8145_14_gram20_run0 : Option (Grid 12) := box8145_14_gram20_run0Rows.map Grid.ofRows
private theorem box8145_14_gram20_run0_eq : (box8145_14_gram18_right.bind (run row8145Orientation.signs 4 0x72a974b8b465a265)) = box8145_14_gram20_run0 := by decide +kernel

private theorem box8145_14_gram20_run : box8145_14_gram18_right.bind (run row8145Orientation.signs 4 0x72a974b8b465a265) = box8145_14_gram20_run0 :=
  box8145_14_gram20_run0_eq

private def box8145_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram20_run0 0 0 1 5 (107175707698616) false).map Grid.toRows)
private def box8145_14_gram20_left : Option (Grid 12) := box8145_14_gram20_leftRows.map Grid.ofRows
private theorem box8145_14_gram20_left_eq : splitChild? row8145Orientation.signs box8145_14_gram20_run0 0 0 1 5 (107175707698616) false = box8145_14_gram20_left := by decide +kernel

private def box8145_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram20_run0 0 0 1 5 (107175707698616) true).map Grid.toRows)
private def box8145_14_gram20_right : Option (Grid 12) := box8145_14_gram20_rightRows.map Grid.ofRows
private theorem box8145_14_gram20_right_eq : splitChild? row8145Orientation.signs box8145_14_gram20_run0 0 0 1 5 (107175707698616) true = box8145_14_gram20_right := by decide +kernel

private def box8145_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram20_left.bind (run row8145Orientation.signs 18 0x405150424051a38783b5b385504240515341531043105042405150424051a15250424051))).map Grid.toRows)
private def box8145_14_gram21_run0 : Option (Grid 12) := box8145_14_gram21_run0Rows.map Grid.ofRows
private theorem box8145_14_gram21_run0_eq : (box8145_14_gram20_left.bind (run row8145Orientation.signs 18 0x405150424051a38783b5b385504240515341531043105042405150424051a15250424051)) = box8145_14_gram21_run0 := by decide +kernel

private theorem box8145_14_gram21_run : box8145_14_gram20_left.bind (run row8145Orientation.signs 18 0x405150424051a38783b5b385504240515341531043105042405150424051a15250424051) = box8145_14_gram21_run0 :=
  box8145_14_gram21_run0_eq

private def box8145_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram21_run0 0 0 4 5 (46033735475568) false).map Grid.toRows)
private def box8145_14_gram21_left : Option (Grid 12) := box8145_14_gram21_leftRows.map Grid.ofRows
private theorem box8145_14_gram21_left_eq : splitChild? row8145Orientation.signs box8145_14_gram21_run0 0 0 4 5 (46033735475568) false = box8145_14_gram21_left := by decide +kernel

private def box8145_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram21_run0 0 0 4 5 (46033735475568) true).map Grid.toRows)
private def box8145_14_gram21_right : Option (Grid 12) := box8145_14_gram21_rightRows.map Grid.ofRows
private theorem box8145_14_gram21_right_eq : splitChild? row8145Orientation.signs box8145_14_gram21_run0 0 0 4 5 (46033735475568) true = box8145_14_gram21_right := by decide +kernel

private def box8145_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram21_left.bind (run row8145Orientation.signs 22 0x20737243704343828342824121304310321082a972a974b842a6b495a4958165869496549254615421542140))).map Grid.toRows)
private def box8145_14_gram22_run0 : Option (Grid 12) := box8145_14_gram22_run0Rows.map Grid.ofRows
private theorem box8145_14_gram22_run0_eq : (box8145_14_gram21_left.bind (run row8145Orientation.signs 22 0x20737243704343828342824121304310321082a972a974b842a6b495a4958165869496549254615421542140)) = box8145_14_gram22_run0 := by decide +kernel

private theorem box8145_14_gram22_run : box8145_14_gram21_left.bind (run row8145Orientation.signs 22 0x20737243704343828342824121304310321082a972a974b842a6b495a4958165869496549254615421542140) = box8145_14_gram22_run0 :=
  box8145_14_gram22_run0_eq

def box8145_14_gram22 : Tree 12 := .close 22 0x20737243704343828342824121304310321082a972a974b842a6b495a4958165869496549254615421542140
private theorem box8145_14_gram22_checked : box8145_14_gram22.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box8145_14_gram22_run (by decide +kernel)

private def box8145_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram21_right.bind (run row8145Orientation.signs 17 0xa973a3929382a3519321321082a993b7b38592549154215493415341214053104310))).map Grid.toRows)
private def box8145_14_gram23_run0 : Option (Grid 12) := box8145_14_gram23_run0Rows.map Grid.ofRows
private theorem box8145_14_gram23_run0_eq : (box8145_14_gram21_right.bind (run row8145Orientation.signs 17 0xa973a3929382a3519321321082a993b7b38592549154215493415341214053104310)) = box8145_14_gram23_run0 := by decide +kernel

private theorem box8145_14_gram23_run : box8145_14_gram21_right.bind (run row8145Orientation.signs 17 0xa973a3929382a3519321321082a993b7b38592549154215493415341214053104310) = box8145_14_gram23_run0 :=
  box8145_14_gram23_run0_eq

def box8145_14_gram23 : Tree 12 := .close 17 0xa973a3929382a3519321321082a993b7b38592549154215493415341214053104310
private theorem box8145_14_gram23_checked : box8145_14_gram23.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box8145_14_gram23_run (by decide +kernel)

def box8145_14_gram21 : Tree 12 := .split 18 0x405150424051a38783b5b385504240515341531043105042405150424051a15250424051 4 5 (46033735475568) box8145_14_gram22 box8145_14_gram23
private theorem box8145_14_gram21_checked : box8145_14_gram21.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box8145_14_gram21_run box8145_14_gram21_left_eq box8145_14_gram21_right_eq box8145_14_gram22_checked box8145_14_gram23_checked

private def box8145_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram20_right.bind (run row8145Orientation.signs 32 0x7143437274327241713021304310321070a9a0525042905140515041703171302130321070a9a05250429051405150412130321050424051904150412130321091542154504240515041))).map Grid.toRows)
private def box8145_14_gram24_run0 : Option (Grid 12) := box8145_14_gram24_run0Rows.map Grid.ofRows
private theorem box8145_14_gram24_run0_eq : (box8145_14_gram20_right.bind (run row8145Orientation.signs 32 0x7143437274327241713021304310321070a9a0525042905140515041703171302130321070a9a05250429051405150412130321050424051904150412130321091542154504240515041)) = box8145_14_gram24_run0 := by decide +kernel

private def box8145_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram24_run0.bind (run row8145Orientation.signs 5 0x71434372743272417130))).map Grid.toRows)
private def box8145_14_gram24_run32 : Option (Grid 12) := box8145_14_gram24_run32Rows.map Grid.ofRows
private theorem box8145_14_gram24_run32_eq : (box8145_14_gram24_run0.bind (run row8145Orientation.signs 5 0x71434372743272417130)) = box8145_14_gram24_run32 := by decide +kernel

private theorem box8145_14_gram24_run : box8145_14_gram20_right.bind (run row8145Orientation.signs 37 0x7143437274327241713021304310321070a9a0525042905140515041703171302130321070a9a05250429051405150412130321050424051904150412130321091542154504240515041) = box8145_14_gram24_run32 :=
  run_from_eq row8145Orientation.signs 32 5 0x7143437274327241713021304310321070a9a0525042905140515041703171302130321070a9a05250429051405150412130321050424051904150412130321091542154504240515041 box8145_14_gram24_run0_eq (box8145_14_gram24_run32_eq)

def box8145_14_gram24 : Tree 12 := .close 37 0x7143437274327241713021304310321070a9a0525042905140515041703171302130321070a9a05250429051405150412130321050424051904150412130321091542154504240515041
private theorem box8145_14_gram24_checked : box8145_14_gram24.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box8145_14_gram24_run (by decide +kernel)

def box8145_14_gram20 : Tree 12 := .split 4 0x72a974b8b465a265 1 5 (107175707698616) box8145_14_gram21 box8145_14_gram24
private theorem box8145_14_gram20_checked : box8145_14_gram20.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box8145_14_gram20_run box8145_14_gram20_left_eq box8145_14_gram20_right_eq box8145_14_gram21_checked box8145_14_gram24_checked

def box8145_14_gram18 : Tree 12 := .split 7 0x7264402174b8b495925421545041 5 6 (62928648264474) box8145_14_gram19 box8145_14_gram20
private theorem box8145_14_gram18_checked : box8145_14_gram18.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box8145_14_gram18_run box8145_14_gram18_left_eq box8145_14_gram18_right_eq box8145_14_gram19_checked box8145_14_gram20_checked

private def box8145_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram17_right.bind (run row8145Orientation.signs 23 0x207372437043438283424321402121304310321021848192213032102184819282a972a974b8b465925482549154))).map Grid.toRows)
private def box8145_14_gram25_run0 : Option (Grid 12) := box8145_14_gram25_run0Rows.map Grid.ofRows
private theorem box8145_14_gram25_run0_eq : (box8145_14_gram17_right.bind (run row8145Orientation.signs 23 0x207372437043438283424321402121304310321021848192213032102184819282a972a974b8b465925482549154)) = box8145_14_gram25_run0 := by decide +kernel

private theorem box8145_14_gram25_run : box8145_14_gram17_right.bind (run row8145Orientation.signs 23 0x207372437043438283424321402121304310321021848192213032102184819282a972a974b8b465925482549154) = box8145_14_gram25_run0 :=
  box8145_14_gram25_run0_eq

def box8145_14_gram25 : Tree 12 := .close 23 0x207372437043438283424321402121304310321021848192213032102184819282a972a974b8b465925482549154
private theorem box8145_14_gram25_checked : box8145_14_gram25.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box8145_14_gram25_run (by decide +kernel)

def box8145_14_gram17 : Tree 12 := .split 0 0x0 4 5 (63289108692426) box8145_14_gram18 box8145_14_gram25
private theorem box8145_14_gram17_checked : box8145_14_gram17.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box8145_14_gram17_run box8145_14_gram17_left_eq box8145_14_gram17_right_eq box8145_14_gram18_checked box8145_14_gram25_checked

private theorem box8145_14_gram26_run : box8145_14_gram16_right.bind (run row8145Orientation.signs 0 0x0) = box8145_14_gram16_right :=
  run_from_zero row8145Orientation.signs 0 box8145_14_gram16_right

private def box8145_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram16_right 0 0 4 5 (63289108692426) false).map Grid.toRows)
private def box8145_14_gram26_left : Option (Grid 12) := box8145_14_gram26_leftRows.map Grid.ofRows
private theorem box8145_14_gram26_left_eq : splitChild? row8145Orientation.signs box8145_14_gram16_right 0 0 4 5 (63289108692426) false = box8145_14_gram26_left := by decide +kernel

private def box8145_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram16_right 0 0 4 5 (63289108692426) true).map Grid.toRows)
private def box8145_14_gram26_right : Option (Grid 12) := box8145_14_gram26_rightRows.map Grid.ofRows
private theorem box8145_14_gram26_right_eq : splitChild? row8145Orientation.signs box8145_14_gram16_right 0 0 4 5 (63289108692426) true = box8145_14_gram26_right := by decide +kernel

private def box8145_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram26_left.bind (run row8145Orientation.signs 1 0x5041))).map Grid.toRows)
private def box8145_14_gram27_run0 : Option (Grid 12) := box8145_14_gram27_run0Rows.map Grid.ofRows
private theorem box8145_14_gram27_run0_eq : (box8145_14_gram26_left.bind (run row8145Orientation.signs 1 0x5041)) = box8145_14_gram27_run0 := by decide +kernel

private theorem box8145_14_gram27_run : box8145_14_gram26_left.bind (run row8145Orientation.signs 1 0x5041) = box8145_14_gram27_run0 :=
  box8145_14_gram27_run0_eq

private def box8145_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram27_run0 0 0 5 6 (62928648264474) false).map Grid.toRows)
private def box8145_14_gram27_left : Option (Grid 12) := box8145_14_gram27_leftRows.map Grid.ofRows
private theorem box8145_14_gram27_left_eq : splitChild? row8145Orientation.signs box8145_14_gram27_run0 0 0 5 6 (62928648264474) false = box8145_14_gram27_left := by decide +kernel

private def box8145_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram27_run0 0 0 5 6 (62928648264474) true).map Grid.toRows)
private def box8145_14_gram27_right : Option (Grid 12) := box8145_14_gram27_rightRows.map Grid.ofRows
private theorem box8145_14_gram27_right_eq : splitChild? row8145Orientation.signs box8145_14_gram27_run0 0 0 5 6 (62928648264474) true = box8145_14_gram27_right := by decide +kernel

private def box8145_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram27_left.bind (run row8145Orientation.signs 1 0xa652))).map Grid.toRows)
private def box8145_14_gram28_run0 : Option (Grid 12) := box8145_14_gram28_run0Rows.map Grid.ofRows
private theorem box8145_14_gram28_run0_eq : (box8145_14_gram27_left.bind (run row8145Orientation.signs 1 0xa652)) = box8145_14_gram28_run0 := by decide +kernel

private theorem box8145_14_gram28_run : box8145_14_gram27_left.bind (run row8145Orientation.signs 1 0xa652) = box8145_14_gram28_run0 :=
  box8145_14_gram28_run0_eq

def box8145_14_gram28 : Tree 12 := .close 1 0xa652
private theorem box8145_14_gram28_checked : box8145_14_gram28.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box8145_14_gram28_run (by decide +kernel)

private theorem box8145_14_gram29_run : box8145_14_gram27_right.bind (run row8145Orientation.signs 0 0x0) = box8145_14_gram27_right :=
  run_from_zero row8145Orientation.signs 0 box8145_14_gram27_right

private def box8145_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram27_right 0 0 1 5 (175278183727876) false).map Grid.toRows)
private def box8145_14_gram29_left : Option (Grid 12) := box8145_14_gram29_leftRows.map Grid.ofRows
private theorem box8145_14_gram29_left_eq : splitChild? row8145Orientation.signs box8145_14_gram27_right 0 0 1 5 (175278183727876) false = box8145_14_gram29_left := by decide +kernel

private def box8145_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram27_right 0 0 1 5 (175278183727876) true).map Grid.toRows)
private def box8145_14_gram29_right : Option (Grid 12) := box8145_14_gram29_rightRows.map Grid.ofRows
private theorem box8145_14_gram29_right_eq : splitChild? row8145Orientation.signs box8145_14_gram27_right 0 0 1 5 (175278183727876) true = box8145_14_gram29_right := by decide +kernel

private def box8145_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram29_left.bind (run row8145Orientation.signs 7 0x5410405250424051504150424051))).map Grid.toRows)
private def box8145_14_gram30_run0 : Option (Grid 12) := box8145_14_gram30_run0Rows.map Grid.ofRows
private theorem box8145_14_gram30_run0_eq : (box8145_14_gram29_left.bind (run row8145Orientation.signs 7 0x5410405250424051504150424051)) = box8145_14_gram30_run0 := by decide +kernel

private theorem box8145_14_gram30_run : box8145_14_gram29_left.bind (run row8145Orientation.signs 7 0x5410405250424051504150424051) = box8145_14_gram30_run0 :=
  box8145_14_gram30_run0_eq

def box8145_14_gram30 : Tree 12 := .close 7 0x5410405250424051504150424051
private theorem box8145_14_gram30_checked : box8145_14_gram30.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box8145_14_gram30_run (by decide +kernel)

private def box8145_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram29_right.bind (run row8145Orientation.signs 3 0x541040525041))).map Grid.toRows)
private def box8145_14_gram31_run0 : Option (Grid 12) := box8145_14_gram31_run0Rows.map Grid.ofRows
private theorem box8145_14_gram31_run0_eq : (box8145_14_gram29_right.bind (run row8145Orientation.signs 3 0x541040525041)) = box8145_14_gram31_run0 := by decide +kernel

private theorem box8145_14_gram31_run : box8145_14_gram29_right.bind (run row8145Orientation.signs 3 0x541040525041) = box8145_14_gram31_run0 :=
  box8145_14_gram31_run0_eq

def box8145_14_gram31 : Tree 12 := .close 3 0x541040525041
private theorem box8145_14_gram31_checked : box8145_14_gram31.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box8145_14_gram31_run (by decide +kernel)

def box8145_14_gram29 : Tree 12 := .split 0 0x0 1 5 (175278183727876) box8145_14_gram30 box8145_14_gram31
private theorem box8145_14_gram29_checked : box8145_14_gram29.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram27_right = true :=
  Tree.checkToFrom_split_eq box8145_14_gram29_run box8145_14_gram29_left_eq box8145_14_gram29_right_eq box8145_14_gram30_checked box8145_14_gram31_checked

def box8145_14_gram27 : Tree 12 := .split 1 0x5041 5 6 (62928648264474) box8145_14_gram28 box8145_14_gram29
private theorem box8145_14_gram27_checked : box8145_14_gram27.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box8145_14_gram27_run box8145_14_gram27_left_eq box8145_14_gram27_right_eq box8145_14_gram28_checked box8145_14_gram29_checked

private def box8145_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram26_right.bind (run row8145Orientation.signs 17 0x21404021218481922140402121848192214040212184819282a9b298925482549154))).map Grid.toRows)
private def box8145_14_gram32_run0 : Option (Grid 12) := box8145_14_gram32_run0Rows.map Grid.ofRows
private theorem box8145_14_gram32_run0_eq : (box8145_14_gram26_right.bind (run row8145Orientation.signs 17 0x21404021218481922140402121848192214040212184819282a9b298925482549154)) = box8145_14_gram32_run0 := by decide +kernel

private theorem box8145_14_gram32_run : box8145_14_gram26_right.bind (run row8145Orientation.signs 17 0x21404021218481922140402121848192214040212184819282a9b298925482549154) = box8145_14_gram32_run0 :=
  box8145_14_gram32_run0_eq

private def box8145_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram32_run0 0 0 5 6 (62928648264474) false).map Grid.toRows)
private def box8145_14_gram32_left : Option (Grid 12) := box8145_14_gram32_leftRows.map Grid.ofRows
private theorem box8145_14_gram32_left_eq : splitChild? row8145Orientation.signs box8145_14_gram32_run0 0 0 5 6 (62928648264474) false = box8145_14_gram32_left := by decide +kernel

private def box8145_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram32_run0 0 0 5 6 (62928648264474) true).map Grid.toRows)
private def box8145_14_gram32_right : Option (Grid 12) := box8145_14_gram32_rightRows.map Grid.ofRows
private theorem box8145_14_gram32_right_eq : splitChild? row8145Orientation.signs box8145_14_gram32_run0 0 0 5 6 (62928648264474) true = box8145_14_gram32_right := by decide +kernel

private def box8145_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram32_left.bind (run row8145Orientation.signs 1 0xa652))).map Grid.toRows)
private def box8145_14_gram33_run0 : Option (Grid 12) := box8145_14_gram33_run0Rows.map Grid.ofRows
private theorem box8145_14_gram33_run0_eq : (box8145_14_gram32_left.bind (run row8145Orientation.signs 1 0xa652)) = box8145_14_gram33_run0 := by decide +kernel

private theorem box8145_14_gram33_run : box8145_14_gram32_left.bind (run row8145Orientation.signs 1 0xa652) = box8145_14_gram33_run0 :=
  box8145_14_gram33_run0_eq

def box8145_14_gram33 : Tree 12 := .close 1 0xa652
private theorem box8145_14_gram33_checked : box8145_14_gram33.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box8145_14_gram33_run (by decide +kernel)

private def box8145_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram32_right.bind (run row8145Orientation.signs 32 0xa7434382a352835253425341532143212130a32053203210a38721848192a05283425142504121304310321082a942a62184925483b28192a4522130321082a942a621849254a45242a6819282a9a4b874b8b465a465a265))).map Grid.toRows)
private def box8145_14_gram34_run0 : Option (Grid 12) := box8145_14_gram34_run0Rows.map Grid.ofRows
private theorem box8145_14_gram34_run0_eq : (box8145_14_gram32_right.bind (run row8145Orientation.signs 32 0xa7434382a352835253425341532143212130a32053203210a38721848192a05283425142504121304310321082a942a62184925483b28192a4522130321082a942a621849254a45242a6819282a9a4b874b8b465a465a265)) = box8145_14_gram34_run0 := by decide +kernel

private def box8145_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram34_run0.bind (run row8145Orientation.signs 12 0xa7434382a352835253425341532143212130a32053203210))).map Grid.toRows)
private def box8145_14_gram34_run32 : Option (Grid 12) := box8145_14_gram34_run32Rows.map Grid.ofRows
private theorem box8145_14_gram34_run32_eq : (box8145_14_gram34_run0.bind (run row8145Orientation.signs 12 0xa7434382a352835253425341532143212130a32053203210)) = box8145_14_gram34_run32 := by decide +kernel

private theorem box8145_14_gram34_run : box8145_14_gram32_right.bind (run row8145Orientation.signs 44 0xa7434382a352835253425341532143212130a32053203210a38721848192a05283425142504121304310321082a942a62184925483b28192a4522130321082a942a621849254a45242a6819282a9a4b874b8b465a465a265) = box8145_14_gram34_run32 :=
  run_from_eq row8145Orientation.signs 32 12 0xa7434382a352835253425341532143212130a32053203210a38721848192a05283425142504121304310321082a942a62184925483b28192a4522130321082a942a621849254a45242a6819282a9a4b874b8b465a465a265 box8145_14_gram34_run0_eq (box8145_14_gram34_run32_eq)

def box8145_14_gram34 : Tree 12 := .close 44 0xa7434382a352835253425341532143212130a32053203210a38721848192a05283425142504121304310321082a942a62184925483b28192a4522130321082a942a621849254a45242a6819282a9a4b874b8b465a465a265
private theorem box8145_14_gram34_checked : box8145_14_gram34.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box8145_14_gram34_run (by decide +kernel)

def box8145_14_gram32 : Tree 12 := .split 17 0x21404021218481922140402121848192214040212184819282a9b298925482549154 5 6 (62928648264474) box8145_14_gram33 box8145_14_gram34
private theorem box8145_14_gram32_checked : box8145_14_gram32.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box8145_14_gram32_run box8145_14_gram32_left_eq box8145_14_gram32_right_eq box8145_14_gram33_checked box8145_14_gram34_checked

def box8145_14_gram26 : Tree 12 := .split 0 0x0 4 5 (63289108692426) box8145_14_gram27 box8145_14_gram32
private theorem box8145_14_gram26_checked : box8145_14_gram26.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box8145_14_gram26_run box8145_14_gram26_left_eq box8145_14_gram26_right_eq box8145_14_gram27_checked box8145_14_gram32_checked

def box8145_14_gram16 : Tree 12 := .split 2 0x82a5a265 1 5 (141226945713246) box8145_14_gram17 box8145_14_gram26
private theorem box8145_14_gram16_checked : box8145_14_gram16.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box8145_14_gram16_run box8145_14_gram16_left_eq box8145_14_gram16_right_eq box8145_14_gram17_checked box8145_14_gram26_checked

private def box8145_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram15_right.bind (run row8145Orientation.signs 9 0x96b842a68654a25454b9a4b874b8b4657564))).map Grid.toRows)
private def box8145_14_gram35_run0 : Option (Grid 12) := box8145_14_gram35_run0Rows.map Grid.ofRows
private theorem box8145_14_gram35_run0_eq : (box8145_14_gram15_right.bind (run row8145Orientation.signs 9 0x96b842a68654a25454b9a4b874b8b4657564)) = box8145_14_gram35_run0 := by decide +kernel

private theorem box8145_14_gram35_run : box8145_14_gram15_right.bind (run row8145Orientation.signs 9 0x96b842a68654a25454b9a4b874b8b4657564) = box8145_14_gram35_run0 :=
  box8145_14_gram35_run0_eq

private def box8145_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram35_run0 0 0 1 5 (141226945713246) false).map Grid.toRows)
private def box8145_14_gram35_left : Option (Grid 12) := box8145_14_gram35_leftRows.map Grid.ofRows
private theorem box8145_14_gram35_left_eq : splitChild? row8145Orientation.signs box8145_14_gram35_run0 0 0 1 5 (141226945713246) false = box8145_14_gram35_left := by decide +kernel

private def box8145_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram35_run0 0 0 1 5 (141226945713246) true).map Grid.toRows)
private def box8145_14_gram35_right : Option (Grid 12) := box8145_14_gram35_rightRows.map Grid.ofRows
private theorem box8145_14_gram35_right_eq : splitChild? row8145Orientation.signs box8145_14_gram35_run0 0 0 1 5 (141226945713246) true = box8145_14_gram35_right := by decide +kernel

private theorem box8145_14_gram36_run : box8145_14_gram35_left.bind (run row8145Orientation.signs 0 0x0) = box8145_14_gram35_left :=
  run_from_zero row8145Orientation.signs 0 box8145_14_gram35_left

private def box8145_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram35_left 0 0 5 6 (131229220276003) false).map Grid.toRows)
private def box8145_14_gram36_left : Option (Grid 12) := box8145_14_gram36_leftRows.map Grid.ofRows
private theorem box8145_14_gram36_left_eq : splitChild? row8145Orientation.signs box8145_14_gram35_left 0 0 5 6 (131229220276003) false = box8145_14_gram36_left := by decide +kernel

private def box8145_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram35_left 0 0 5 6 (131229220276003) true).map Grid.toRows)
private def box8145_14_gram36_right : Option (Grid 12) := box8145_14_gram36_rightRows.map Grid.ofRows
private theorem box8145_14_gram36_right_eq : splitChild? row8145Orientation.signs box8145_14_gram35_left 0 0 5 6 (131229220276003) true = box8145_14_gram36_right := by decide +kernel

private def box8145_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram36_left.bind (run row8145Orientation.signs 6 0x82a982a642a672a5a2659265))).map Grid.toRows)
private def box8145_14_gram37_run0 : Option (Grid 12) := box8145_14_gram37_run0Rows.map Grid.ofRows
private theorem box8145_14_gram37_run0_eq : (box8145_14_gram36_left.bind (run row8145Orientation.signs 6 0x82a982a642a672a5a2659265)) = box8145_14_gram37_run0 := by decide +kernel

private theorem box8145_14_gram37_run : box8145_14_gram36_left.bind (run row8145Orientation.signs 6 0x82a982a642a672a5a2659265) = box8145_14_gram37_run0 :=
  box8145_14_gram37_run0_eq

private def box8145_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram37_run0 0 0 1 5 (107175707698616) false).map Grid.toRows)
private def box8145_14_gram37_left : Option (Grid 12) := box8145_14_gram37_leftRows.map Grid.ofRows
private theorem box8145_14_gram37_left_eq : splitChild? row8145Orientation.signs box8145_14_gram37_run0 0 0 1 5 (107175707698616) false = box8145_14_gram37_left := by decide +kernel

private def box8145_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram37_run0 0 0 1 5 (107175707698616) true).map Grid.toRows)
private def box8145_14_gram37_right : Option (Grid 12) := box8145_14_gram37_rightRows.map Grid.ofRows
private theorem box8145_14_gram37_right_eq : splitChild? row8145Orientation.signs box8145_14_gram37_run0 0 0 1 5 (107175707698616) true = box8145_14_gram37_right := by decide +kernel

private def box8145_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram37_left.bind (run row8145Orientation.signs 13 0x2073724370434382834282414321402121304310321081652165))).map Grid.toRows)
private def box8145_14_gram38_run0 : Option (Grid 12) := box8145_14_gram38_run0Rows.map Grid.ofRows
private theorem box8145_14_gram38_run0_eq : (box8145_14_gram37_left.bind (run row8145Orientation.signs 13 0x2073724370434382834282414321402121304310321081652165)) = box8145_14_gram38_run0 := by decide +kernel

private theorem box8145_14_gram38_run : box8145_14_gram37_left.bind (run row8145Orientation.signs 13 0x2073724370434382834282414321402121304310321081652165) = box8145_14_gram38_run0 :=
  box8145_14_gram38_run0_eq

def box8145_14_gram38 : Tree 12 := .close 13 0x2073724370434382834282414321402121304310321081652165
private theorem box8145_14_gram38_checked : box8145_14_gram38.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box8145_14_gram38_run (by decide +kernel)

private def box8145_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram37_right.bind (run row8145Orientation.signs 14 0x2073724370434382834282414321213043103210216581b4b1949154))).map Grid.toRows)
private def box8145_14_gram39_run0 : Option (Grid 12) := box8145_14_gram39_run0Rows.map Grid.ofRows
private theorem box8145_14_gram39_run0_eq : (box8145_14_gram37_right.bind (run row8145Orientation.signs 14 0x2073724370434382834282414321213043103210216581b4b1949154)) = box8145_14_gram39_run0 := by decide +kernel

private theorem box8145_14_gram39_run : box8145_14_gram37_right.bind (run row8145Orientation.signs 14 0x2073724370434382834282414321213043103210216581b4b1949154) = box8145_14_gram39_run0 :=
  box8145_14_gram39_run0_eq

def box8145_14_gram39 : Tree 12 := .close 14 0x2073724370434382834282414321213043103210216581b4b1949154
private theorem box8145_14_gram39_checked : box8145_14_gram39.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram37_right = true :=
  Tree.checkToFrom_close_eq box8145_14_gram39_run (by decide +kernel)

def box8145_14_gram37 : Tree 12 := .split 6 0x82a982a642a672a5a2659265 1 5 (107175707698616) box8145_14_gram38 box8145_14_gram39
private theorem box8145_14_gram37_checked : box8145_14_gram37.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box8145_14_gram37_run box8145_14_gram37_left_eq box8145_14_gram37_right_eq box8145_14_gram38_checked box8145_14_gram39_checked

private def box8145_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram36_right.bind (run row8145Orientation.signs 1 0x9065))).map Grid.toRows)
private def box8145_14_gram40_run0 : Option (Grid 12) := box8145_14_gram40_run0Rows.map Grid.ofRows
private theorem box8145_14_gram40_run0_eq : (box8145_14_gram36_right.bind (run row8145Orientation.signs 1 0x9065)) = box8145_14_gram40_run0 := by decide +kernel

private theorem box8145_14_gram40_run : box8145_14_gram36_right.bind (run row8145Orientation.signs 1 0x9065) = box8145_14_gram40_run0 :=
  box8145_14_gram40_run0_eq

def box8145_14_gram40 : Tree 12 := .close 1 0x9065
private theorem box8145_14_gram40_checked : box8145_14_gram40.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box8145_14_gram40_run (by decide +kernel)

def box8145_14_gram36 : Tree 12 := .split 0 0x0 5 6 (131229220276003) box8145_14_gram37 box8145_14_gram40
private theorem box8145_14_gram36_checked : box8145_14_gram36.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box8145_14_gram36_run box8145_14_gram36_left_eq box8145_14_gram36_right_eq box8145_14_gram37_checked box8145_14_gram40_checked

private def box8145_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram35_right.bind (run row8145Orientation.signs 2 0xb1949154))).map Grid.toRows)
private def box8145_14_gram41_run0 : Option (Grid 12) := box8145_14_gram41_run0Rows.map Grid.ofRows
private theorem box8145_14_gram41_run0_eq : (box8145_14_gram35_right.bind (run row8145Orientation.signs 2 0xb1949154)) = box8145_14_gram41_run0 := by decide +kernel

private theorem box8145_14_gram41_run : box8145_14_gram35_right.bind (run row8145Orientation.signs 2 0xb1949154) = box8145_14_gram41_run0 :=
  box8145_14_gram41_run0_eq

private def box8145_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram41_run0 0 0 1 5 (175278183727876) false).map Grid.toRows)
private def box8145_14_gram41_left : Option (Grid 12) := box8145_14_gram41_leftRows.map Grid.ofRows
private theorem box8145_14_gram41_left_eq : splitChild? row8145Orientation.signs box8145_14_gram41_run0 0 0 1 5 (175278183727876) false = box8145_14_gram41_left := by decide +kernel

private def box8145_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram41_run0 0 0 1 5 (175278183727876) true).map Grid.toRows)
private def box8145_14_gram41_right : Option (Grid 12) := box8145_14_gram41_rightRows.map Grid.ofRows
private theorem box8145_14_gram41_right_eq : splitChild? row8145Orientation.signs box8145_14_gram41_run0 0 0 1 5 (175278183727876) true = box8145_14_gram41_right := by decide +kernel

private def box8145_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram41_left.bind (run row8145Orientation.signs 5 0x4051504186b996a565b1))).map Grid.toRows)
private def box8145_14_gram42_run0 : Option (Grid 12) := box8145_14_gram42_run0Rows.map Grid.ofRows
private theorem box8145_14_gram42_run0_eq : (box8145_14_gram41_left.bind (run row8145Orientation.signs 5 0x4051504186b996a565b1)) = box8145_14_gram42_run0 := by decide +kernel

private theorem box8145_14_gram42_run : box8145_14_gram41_left.bind (run row8145Orientation.signs 5 0x4051504186b996a565b1) = box8145_14_gram42_run0 :=
  box8145_14_gram42_run0_eq

private def box8145_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram42_run0 0 0 4 5 (61202105001789) false).map Grid.toRows)
private def box8145_14_gram42_left : Option (Grid 12) := box8145_14_gram42_leftRows.map Grid.ofRows
private theorem box8145_14_gram42_left_eq : splitChild? row8145Orientation.signs box8145_14_gram42_run0 0 0 4 5 (61202105001789) false = box8145_14_gram42_left := by decide +kernel

private def box8145_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_14_gram42_run0 0 0 4 5 (61202105001789) true).map Grid.toRows)
private def box8145_14_gram42_right : Option (Grid 12) := box8145_14_gram42_rightRows.map Grid.ofRows
private theorem box8145_14_gram42_right_eq : splitChild? row8145Orientation.signs box8145_14_gram42_run0 0 0 4 5 (61202105001789) true = box8145_14_gram42_right := by decide +kernel

private def box8145_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram42_left.bind (run row8145Orientation.signs 4 0x4210215440525041))).map Grid.toRows)
private def box8145_14_gram43_run0 : Option (Grid 12) := box8145_14_gram43_run0Rows.map Grid.ofRows
private theorem box8145_14_gram43_run0_eq : (box8145_14_gram42_left.bind (run row8145Orientation.signs 4 0x4210215440525041)) = box8145_14_gram43_run0 := by decide +kernel

private theorem box8145_14_gram43_run : box8145_14_gram42_left.bind (run row8145Orientation.signs 4 0x4210215440525041) = box8145_14_gram43_run0 :=
  box8145_14_gram43_run0_eq

def box8145_14_gram43 : Tree 12 := .close 4 0x4210215440525041
private theorem box8145_14_gram43_checked : box8145_14_gram43.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box8145_14_gram43_run (by decide +kernel)

private def box8145_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram42_right.bind (run row8145Orientation.signs 6 0xb48686a5b465658485648654))).map Grid.toRows)
private def box8145_14_gram44_run0 : Option (Grid 12) := box8145_14_gram44_run0Rows.map Grid.ofRows
private theorem box8145_14_gram44_run0_eq : (box8145_14_gram42_right.bind (run row8145Orientation.signs 6 0xb48686a5b465658485648654)) = box8145_14_gram44_run0 := by decide +kernel

private theorem box8145_14_gram44_run : box8145_14_gram42_right.bind (run row8145Orientation.signs 6 0xb48686a5b465658485648654) = box8145_14_gram44_run0 :=
  box8145_14_gram44_run0_eq

def box8145_14_gram44 : Tree 12 := .close 6 0xb48686a5b465658485648654
private theorem box8145_14_gram44_checked : box8145_14_gram44.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box8145_14_gram44_run (by decide +kernel)

def box8145_14_gram42 : Tree 12 := .split 5 0x4051504186b996a565b1 4 5 (61202105001789) box8145_14_gram43 box8145_14_gram44
private theorem box8145_14_gram42_checked : box8145_14_gram42.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram41_left = true :=
  Tree.checkToFrom_split_eq box8145_14_gram42_run box8145_14_gram42_left_eq box8145_14_gram42_right_eq box8145_14_gram43_checked box8145_14_gram44_checked

private def box8145_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram41_right.bind (run row8145Orientation.signs 13 0x5042405150414021541042a640a62195a265a052605265b15041))).map Grid.toRows)
private def box8145_14_gram45_run0 : Option (Grid 12) := box8145_14_gram45_run0Rows.map Grid.ofRows
private theorem box8145_14_gram45_run0_eq : (box8145_14_gram41_right.bind (run row8145Orientation.signs 13 0x5042405150414021541042a640a62195a265a052605265b15041)) = box8145_14_gram45_run0 := by decide +kernel

private theorem box8145_14_gram45_run : box8145_14_gram41_right.bind (run row8145Orientation.signs 13 0x5042405150414021541042a640a62195a265a052605265b15041) = box8145_14_gram45_run0 :=
  box8145_14_gram45_run0_eq

def box8145_14_gram45 : Tree 12 := .close 13 0x5042405150414021541042a640a62195a265a052605265b15041
private theorem box8145_14_gram45_checked : box8145_14_gram45.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box8145_14_gram45_run (by decide +kernel)

def box8145_14_gram41 : Tree 12 := .split 2 0xb1949154 1 5 (175278183727876) box8145_14_gram42 box8145_14_gram45
private theorem box8145_14_gram41_checked : box8145_14_gram41.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram35_right = true :=
  Tree.checkToFrom_split_eq box8145_14_gram41_run box8145_14_gram41_left_eq box8145_14_gram41_right_eq box8145_14_gram42_checked box8145_14_gram45_checked

def box8145_14_gram35 : Tree 12 := .split 9 0x96b842a68654a25454b9a4b874b8b4657564 1 5 (141226945713246) box8145_14_gram36 box8145_14_gram41
private theorem box8145_14_gram35_checked : box8145_14_gram35.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box8145_14_gram35_run box8145_14_gram35_left_eq box8145_14_gram35_right_eq box8145_14_gram36_checked box8145_14_gram41_checked

def box8145_14_gram15 : Tree 12 := .split 0 0x0 5 6 (97078934270239) box8145_14_gram16 box8145_14_gram35
private theorem box8145_14_gram15_checked : box8145_14_gram15.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box8145_14_gram15_run box8145_14_gram15_left_eq box8145_14_gram15_right_eq box8145_14_gram16_checked box8145_14_gram35_checked

private def box8145_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_14_gram14_right.bind (run row8145Orientation.signs 11 0xa68282a9a2b892b8b2a8b29882a6a265658486548254))).map Grid.toRows)
private def box8145_14_gram46_run0 : Option (Grid 12) := box8145_14_gram46_run0Rows.map Grid.ofRows
private theorem box8145_14_gram46_run0_eq : (box8145_14_gram14_right.bind (run row8145Orientation.signs 11 0xa68282a9a2b892b8b2a8b29882a6a265658486548254)) = box8145_14_gram46_run0 := by decide +kernel

private theorem box8145_14_gram46_run : box8145_14_gram14_right.bind (run row8145Orientation.signs 11 0xa68282a9a2b892b8b2a8b29882a6a265658486548254) = box8145_14_gram46_run0 :=
  box8145_14_gram46_run0_eq

def box8145_14_gram46 : Tree 12 := .close 11 0xa68282a9a2b892b8b2a8b29882a6a265658486548254
private theorem box8145_14_gram46_checked : box8145_14_gram46.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box8145_14_gram46_run (by decide +kernel)

def box8145_14_gram14 : Tree 12 := .split 0 0x0 4 5 (97799855126142) box8145_14_gram15 box8145_14_gram46
private theorem box8145_14_gram14_checked : box8145_14_gram14.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box8145_14_gram14_run box8145_14_gram14_left_eq box8145_14_gram14_right_eq box8145_14_gram15_checked box8145_14_gram46_checked

def box8145_14_gram0 : Tree 12 := .split 48 0x97ba85ba75ba65baa4b8a798b598726497ba85baa9b8a7b897b8b4a8a798b59897ba86ba85bab8a986a9b5a985a954a9a9b8ba98a798b598a498214098ba97ba85bab8a9a9b8ba98b5984021214098ba85bab8a9a9b8ba98b598534291425142 1 5 (73124469683986) box8145_14_gram1 box8145_14_gram14
private theorem box8145_14_gram0_checked : box8145_14_gram0.checkToFrom row8145Orientation.signs (fun _ => false) box8145_14_start = true :=
  Tree.checkToFrom_split_eq box8145_14_gram0_run box8145_14_gram0_left_eq box8145_14_gram0_right_eq box8145_14_gram1_checked box8145_14_gram14_checked

def box8145_14 : CoherenceTree 12 := .box box8145_14_gram0

theorem box8145_14_checked : box8145_14.withAngles row8145Pattern row8145Orientation.signs row8145Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8145Pattern) (s := row8145Orientation.signs) (cuts := row8145Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box8145_14_gram0)
    box8145_14_start_eq box8145_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
