module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part27.Row35120Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part27.Row35120Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35120 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35120_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35120Pattern row35120Cuts (194217733930352, 194647598996347)))).map Grid.toRows)
private def box35120_0_start : Option (Grid 11) := box35120_0_startRows.map Grid.ofRows
private theorem box35120_0_start_eq : (some (angleStart row35120Pattern row35120Cuts (194217733930352, 194647598996347))) = box35120_0_start := by decide +kernel

private def box35120_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_start.bind (run row35120Orientation.signs 8 0x6320321063859583918354818031503121303210))).map Grid.toRows)
private def box35120_0_gram0_run0 : Option (Grid 11) := box35120_0_gram0_run0Rows.map Grid.ofRows
private theorem box35120_0_gram0_run0_eq : (box35120_0_start.bind (run row35120Orientation.signs 8 0x6320321063859583918354818031503121303210)) = box35120_0_gram0_run0 := by decide +kernel

private def box35120_0_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram0_run0.bind (run row35120Orientation.signs 2 0x63203210))).map Grid.toRows)
private def box35120_0_gram0_run8 : Option (Grid 11) := box35120_0_gram0_run8Rows.map Grid.ofRows
private theorem box35120_0_gram0_run8_eq : (box35120_0_gram0_run0.bind (run row35120Orientation.signs 2 0x63203210)) = box35120_0_gram0_run8 := by decide +kernel

private theorem box35120_0_gram0_run : box35120_0_start.bind (run row35120Orientation.signs 10 0x6320321063859583918354818031503121303210) = box35120_0_gram0_run8 :=
  run_from_eq row35120Orientation.signs 8 2 0x6320321063859583918354818031503121303210 box35120_0_gram0_run0_eq (box35120_0_gram0_run8_eq)

private def box35120_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram0_run8 0 0 0 7 (90596547554787) false).map Grid.toRows)
private def box35120_0_gram0_left : Option (Grid 11) := box35120_0_gram0_leftRows.map Grid.ofRows
private theorem box35120_0_gram0_left_eq : splitChild? row35120Orientation.signs box35120_0_gram0_run8 0 0 0 7 (90596547554787) false = box35120_0_gram0_left := by decide +kernel

private def box35120_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram0_run8 0 0 0 7 (90596547554787) true).map Grid.toRows)
private def box35120_0_gram0_right : Option (Grid 11) := box35120_0_gram0_rightRows.map Grid.ofRows
private theorem box35120_0_gram0_right_eq : splitChild? row35120Orientation.signs box35120_0_gram0_run8 0 0 0 7 (90596547554787) true = box35120_0_gram0_right := by decide +kernel

private def box35120_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram0_left.bind (run row35120Orientation.signs 3 0x718484909470))).map Grid.toRows)
private def box35120_0_gram1_run0 : Option (Grid 11) := box35120_0_gram1_run0Rows.map Grid.ofRows
private theorem box35120_0_gram1_run0_eq : (box35120_0_gram0_left.bind (run row35120Orientation.signs 3 0x718484909470)) = box35120_0_gram1_run0 := by decide +kernel

private theorem box35120_0_gram1_run : box35120_0_gram0_left.bind (run row35120Orientation.signs 3 0x718484909470) = box35120_0_gram1_run0 :=
  box35120_0_gram1_run0_eq

private def box35120_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram1_run0 0 0 3 7 (94090350652408) false).map Grid.toRows)
private def box35120_0_gram1_left : Option (Grid 11) := box35120_0_gram1_leftRows.map Grid.ofRows
private theorem box35120_0_gram1_left_eq : splitChild? row35120Orientation.signs box35120_0_gram1_run0 0 0 3 7 (94090350652408) false = box35120_0_gram1_left := by decide +kernel

private def box35120_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram1_run0 0 0 3 7 (94090350652408) true).map Grid.toRows)
private def box35120_0_gram1_right : Option (Grid 11) := box35120_0_gram1_rightRows.map Grid.ofRows
private theorem box35120_0_gram1_right_eq : splitChild? row35120Orientation.signs box35120_0_gram1_run0 0 0 3 7 (94090350652408) true = box35120_0_gram1_right := by decide +kernel

private theorem box35120_0_gram2_run : box35120_0_gram1_left.bind (run row35120Orientation.signs 0 0x0) = box35120_0_gram1_left :=
  run_from_zero row35120Orientation.signs 0 box35120_0_gram1_left

private def box35120_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram1_left 0 0 0 7 (38571021834007) false).map Grid.toRows)
private def box35120_0_gram2_left : Option (Grid 11) := box35120_0_gram2_leftRows.map Grid.ofRows
private theorem box35120_0_gram2_left_eq : splitChild? row35120Orientation.signs box35120_0_gram1_left 0 0 0 7 (38571021834007) false = box35120_0_gram2_left := by decide +kernel

private def box35120_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram1_left 0 0 0 7 (38571021834007) true).map Grid.toRows)
private def box35120_0_gram2_right : Option (Grid 11) := box35120_0_gram2_rightRows.map Grid.ofRows
private theorem box35120_0_gram2_right_eq : splitChild? row35120Orientation.signs box35120_0_gram1_left 0 0 0 7 (38571021834007) true = box35120_0_gram2_right := by decide +kernel

private def box35120_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram2_left.bind (run row35120Orientation.signs 8 0xa062a2818271a870a760a740213032106097a09490737653758170517541a03171302130632073986097a394a1947184507476537581847154719470437032709170974071307310))).map Grid.toRows)
private def box35120_0_gram3_run0 : Option (Grid 11) := box35120_0_gram3_run0Rows.map Grid.ofRows
private theorem box35120_0_gram3_run0_eq : (box35120_0_gram2_left.bind (run row35120Orientation.signs 8 0xa062a2818271a870a760a740213032106097a09490737653758170517541a03171302130632073986097a394a1947184507476537581847154719470437032709170974071307310)) = box35120_0_gram3_run0 := by decide +kernel

private def box35120_0_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram3_run0.bind (run row35120Orientation.signs 8 0xa062a2818271a870a760a740213032106097a09490737653758170517541a03171302130632073986097a394a19471845074765375818471))).map Grid.toRows)
private def box35120_0_gram3_run8 : Option (Grid 11) := box35120_0_gram3_run8Rows.map Grid.ofRows
private theorem box35120_0_gram3_run8_eq : (box35120_0_gram3_run0.bind (run row35120Orientation.signs 8 0xa062a2818271a870a760a740213032106097a09490737653758170517541a03171302130632073986097a394a19471845074765375818471)) = box35120_0_gram3_run8 := by decide +kernel

private def box35120_0_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram3_run8.bind (run row35120Orientation.signs 8 0xa062a2818271a870a760a740213032106097a09490737653758170517541a0317130213063207398))).map Grid.toRows)
private def box35120_0_gram3_run16 : Option (Grid 11) := box35120_0_gram3_run16Rows.map Grid.ofRows
private theorem box35120_0_gram3_run16_eq : (box35120_0_gram3_run8.bind (run row35120Orientation.signs 8 0xa062a2818271a870a760a740213032106097a09490737653758170517541a0317130213063207398)) = box35120_0_gram3_run16 := by decide +kernel

private def box35120_0_gram3_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram3_run16.bind (run row35120Orientation.signs 8 0xa062a2818271a870a760a740213032106097a09490737653))).map Grid.toRows)
private def box35120_0_gram3_run24 : Option (Grid 11) := box35120_0_gram3_run24Rows.map Grid.ofRows
private theorem box35120_0_gram3_run24_eq : (box35120_0_gram3_run16.bind (run row35120Orientation.signs 8 0xa062a2818271a870a760a740213032106097a09490737653)) = box35120_0_gram3_run24 := by decide +kernel

private def box35120_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram3_run24.bind (run row35120Orientation.signs 4 0xa062a2818271a870))).map Grid.toRows)
private def box35120_0_gram3_run32 : Option (Grid 11) := box35120_0_gram3_run32Rows.map Grid.ofRows
private theorem box35120_0_gram3_run32_eq : (box35120_0_gram3_run24.bind (run row35120Orientation.signs 4 0xa062a2818271a870)) = box35120_0_gram3_run32 := by decide +kernel

private theorem box35120_0_gram3_run : box35120_0_gram2_left.bind (run row35120Orientation.signs 36 0xa062a2818271a870a760a740213032106097a09490737653758170517541a03171302130632073986097a394a1947184507476537581847154719470437032709170974071307310) = box35120_0_gram3_run32 :=
  run_from_eq row35120Orientation.signs 8 28 0xa062a2818271a870a760a740213032106097a09490737653758170517541a03171302130632073986097a394a1947184507476537581847154719470437032709170974071307310 box35120_0_gram3_run0_eq (run_from_eq row35120Orientation.signs 8 20 0xa062a2818271a870a760a740213032106097a09490737653758170517541a03171302130632073986097a394a19471845074765375818471 box35120_0_gram3_run8_eq (run_from_eq row35120Orientation.signs 8 12 0xa062a2818271a870a760a740213032106097a09490737653758170517541a0317130213063207398 box35120_0_gram3_run16_eq (run_from_eq row35120Orientation.signs 8 4 0xa062a2818271a870a760a740213032106097a09490737653 box35120_0_gram3_run24_eq (box35120_0_gram3_run32_eq))))

def box35120_0_gram3 : Tree 11 := .close 36 0xa062a2818271a870a760a740213032106097a09490737653758170517541a03171302130632073986097a394a1947184507476537581847154719470437032709170974071307310
private theorem box35120_0_gram3_checked : box35120_0_gram3.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box35120_0_gram3_run (by decide +kernel)

private def box35120_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram2_right.bind (run row35120Orientation.signs 5 0x64a99670765375817130))).map Grid.toRows)
private def box35120_0_gram4_run0 : Option (Grid 11) := box35120_0_gram4_run0Rows.map Grid.ofRows
private theorem box35120_0_gram4_run0_eq : (box35120_0_gram2_right.bind (run row35120Orientation.signs 5 0x64a99670765375817130)) = box35120_0_gram4_run0 := by decide +kernel

private theorem box35120_0_gram4_run : box35120_0_gram2_right.bind (run row35120Orientation.signs 5 0x64a99670765375817130) = box35120_0_gram4_run0 :=
  box35120_0_gram4_run0_eq

private def box35120_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram4_run0 0 0 3 7 (43811726480438) false).map Grid.toRows)
private def box35120_0_gram4_left : Option (Grid 11) := box35120_0_gram4_leftRows.map Grid.ofRows
private theorem box35120_0_gram4_left_eq : splitChild? row35120Orientation.signs box35120_0_gram4_run0 0 0 3 7 (43811726480438) false = box35120_0_gram4_left := by decide +kernel

private def box35120_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram4_run0 0 0 3 7 (43811726480438) true).map Grid.toRows)
private def box35120_0_gram4_right : Option (Grid 11) := box35120_0_gram4_rightRows.map Grid.ofRows
private theorem box35120_0_gram4_right_eq : splitChild? row35120Orientation.signs box35120_0_gram4_run0 0 0 3 7 (43811726480438) true = box35120_0_gram4_right := by decide +kernel

private def box35120_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram4_left.bind (run row35120Orientation.signs 8 0x94a696a4967094706470762060979073765375817130))).map Grid.toRows)
private def box35120_0_gram5_run0 : Option (Grid 11) := box35120_0_gram5_run0Rows.map Grid.ofRows
private theorem box35120_0_gram5_run0_eq : (box35120_0_gram4_left.bind (run row35120Orientation.signs 8 0x94a696a4967094706470762060979073765375817130)) = box35120_0_gram5_run0 := by decide +kernel

private def box35120_0_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram5_run0.bind (run row35120Orientation.signs 3 0x94a696a49670))).map Grid.toRows)
private def box35120_0_gram5_run8 : Option (Grid 11) := box35120_0_gram5_run8Rows.map Grid.ofRows
private theorem box35120_0_gram5_run8_eq : (box35120_0_gram5_run0.bind (run row35120Orientation.signs 3 0x94a696a49670)) = box35120_0_gram5_run8 := by decide +kernel

private theorem box35120_0_gram5_run : box35120_0_gram4_left.bind (run row35120Orientation.signs 11 0x94a696a4967094706470762060979073765375817130) = box35120_0_gram5_run8 :=
  run_from_eq row35120Orientation.signs 8 3 0x94a696a4967094706470762060979073765375817130 box35120_0_gram5_run0_eq (box35120_0_gram5_run8_eq)

def box35120_0_gram5 : Tree 11 := .close 11 0x94a696a4967094706470762060979073765375817130
private theorem box35120_0_gram5_checked : box35120_0_gram5.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box35120_0_gram5_run (by decide +kernel)

private def box35120_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram4_right.bind (run row35120Orientation.signs 8 0x96a496706470762064a96097408196708470762060979783907380737653))).map Grid.toRows)
private def box35120_0_gram6_run0 : Option (Grid 11) := box35120_0_gram6_run0Rows.map Grid.ofRows
private theorem box35120_0_gram6_run0_eq : (box35120_0_gram4_right.bind (run row35120Orientation.signs 8 0x96a496706470762064a96097408196708470762060979783907380737653)) = box35120_0_gram6_run0 := by decide +kernel

private def box35120_0_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram6_run0.bind (run row35120Orientation.signs 7 0x96a496706470762064a960974081))).map Grid.toRows)
private def box35120_0_gram6_run8 : Option (Grid 11) := box35120_0_gram6_run8Rows.map Grid.ofRows
private theorem box35120_0_gram6_run8_eq : (box35120_0_gram6_run0.bind (run row35120Orientation.signs 7 0x96a496706470762064a960974081)) = box35120_0_gram6_run8 := by decide +kernel

private theorem box35120_0_gram6_run : box35120_0_gram4_right.bind (run row35120Orientation.signs 15 0x96a496706470762064a96097408196708470762060979783907380737653) = box35120_0_gram6_run8 :=
  run_from_eq row35120Orientation.signs 8 7 0x96a496706470762064a96097408196708470762060979783907380737653 box35120_0_gram6_run0_eq (box35120_0_gram6_run8_eq)

def box35120_0_gram6 : Tree 11 := .close 15 0x96a496706470762064a96097408196708470762060979783907380737653
private theorem box35120_0_gram6_checked : box35120_0_gram6.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box35120_0_gram6_run (by decide +kernel)

def box35120_0_gram4 : Tree 11 := .split 5 0x64a99670765375817130 3 7 (43811726480438) box35120_0_gram5 box35120_0_gram6
private theorem box35120_0_gram4_checked : box35120_0_gram4.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box35120_0_gram4_run box35120_0_gram4_left_eq box35120_0_gram4_right_eq box35120_0_gram5_checked box35120_0_gram6_checked

def box35120_0_gram2 : Tree 11 := .split 0 0x0 0 7 (38571021834007) box35120_0_gram3 box35120_0_gram4
private theorem box35120_0_gram2_checked : box35120_0_gram2.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box35120_0_gram2_run box35120_0_gram2_left_eq box35120_0_gram2_right_eq box35120_0_gram3_checked box35120_0_gram4_checked

private def box35120_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram1_right.bind (run row35120Orientation.signs 8 0x40a990a4a062a2814081a04160219470847021303210a194827380734081918084702130732032108073703221307320321021303270))).map Grid.toRows)
private def box35120_0_gram7_run0 : Option (Grid 11) := box35120_0_gram7_run0Rows.map Grid.ofRows
private theorem box35120_0_gram7_run0_eq : (box35120_0_gram1_right.bind (run row35120Orientation.signs 8 0x40a990a4a062a2814081a04160219470847021303210a194827380734081918084702130732032108073703221307320321021303270)) = box35120_0_gram7_run0 := by decide +kernel

private def box35120_0_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram7_run0.bind (run row35120Orientation.signs 8 0x40a990a4a062a2814081a04160219470847021303210a1948273807340819180847021307320))).map Grid.toRows)
private def box35120_0_gram7_run8 : Option (Grid 11) := box35120_0_gram7_run8Rows.map Grid.ofRows
private theorem box35120_0_gram7_run8_eq : (box35120_0_gram7_run0.bind (run row35120Orientation.signs 8 0x40a990a4a062a2814081a04160219470847021303210a1948273807340819180847021307320)) = box35120_0_gram7_run8 := by decide +kernel

private def box35120_0_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram7_run8.bind (run row35120Orientation.signs 8 0x40a990a4a062a2814081a04160219470847021303210))).map Grid.toRows)
private def box35120_0_gram7_run16 : Option (Grid 11) := box35120_0_gram7_run16Rows.map Grid.ofRows
private theorem box35120_0_gram7_run16_eq : (box35120_0_gram7_run8.bind (run row35120Orientation.signs 8 0x40a990a4a062a2814081a04160219470847021303210)) = box35120_0_gram7_run16 := by decide +kernel

private def box35120_0_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram7_run16.bind (run row35120Orientation.signs 3 0x40a990a4a062))).map Grid.toRows)
private def box35120_0_gram7_run24 : Option (Grid 11) := box35120_0_gram7_run24Rows.map Grid.ofRows
private theorem box35120_0_gram7_run24_eq : (box35120_0_gram7_run16.bind (run row35120Orientation.signs 3 0x40a990a4a062)) = box35120_0_gram7_run24 := by decide +kernel

private theorem box35120_0_gram7_run : box35120_0_gram1_right.bind (run row35120Orientation.signs 27 0x40a990a4a062a2814081a04160219470847021303210a194827380734081918084702130732032108073703221307320321021303270) = box35120_0_gram7_run24 :=
  run_from_eq row35120Orientation.signs 8 19 0x40a990a4a062a2814081a04160219470847021303210a194827380734081918084702130732032108073703221307320321021303270 box35120_0_gram7_run0_eq (run_from_eq row35120Orientation.signs 8 11 0x40a990a4a062a2814081a04160219470847021303210a1948273807340819180847021307320 box35120_0_gram7_run8_eq (run_from_eq row35120Orientation.signs 8 3 0x40a990a4a062a2814081a04160219470847021303210 box35120_0_gram7_run16_eq (box35120_0_gram7_run24_eq)))

def box35120_0_gram7 : Tree 11 := .close 27 0x40a990a4a062a2814081a04160219470847021303210a194827380734081918084702130732032108073703221307320321021303270
private theorem box35120_0_gram7_checked : box35120_0_gram7.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box35120_0_gram7_run (by decide +kernel)

def box35120_0_gram1 : Tree 11 := .split 3 0x718484909470 3 7 (94090350652408) box35120_0_gram2 box35120_0_gram7
private theorem box35120_0_gram1_checked : box35120_0_gram1.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box35120_0_gram1_run box35120_0_gram1_left_eq box35120_0_gram1_right_eq box35120_0_gram2_checked box35120_0_gram7_checked

private def box35120_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram0_right.bind (run row35120Orientation.signs 1 0x6072))).map Grid.toRows)
private def box35120_0_gram8_run0 : Option (Grid 11) := box35120_0_gram8_run0Rows.map Grid.ofRows
private theorem box35120_0_gram8_run0_eq : (box35120_0_gram0_right.bind (run row35120Orientation.signs 1 0x6072)) = box35120_0_gram8_run0 := by decide +kernel

private theorem box35120_0_gram8_run : box35120_0_gram0_right.bind (run row35120Orientation.signs 1 0x6072) = box35120_0_gram8_run0 :=
  box35120_0_gram8_run0_eq

private def box35120_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram8_run0 0 0 3 7 (94090350652408) false).map Grid.toRows)
private def box35120_0_gram8_left : Option (Grid 11) := box35120_0_gram8_leftRows.map Grid.ofRows
private theorem box35120_0_gram8_left_eq : splitChild? row35120Orientation.signs box35120_0_gram8_run0 0 0 3 7 (94090350652408) false = box35120_0_gram8_left := by decide +kernel

private def box35120_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram8_run0 0 0 3 7 (94090350652408) true).map Grid.toRows)
private def box35120_0_gram8_right : Option (Grid 11) := box35120_0_gram8_rightRows.map Grid.ofRows
private theorem box35120_0_gram8_right_eq : splitChild? row35120Orientation.signs box35120_0_gram8_run0 0 0 3 7 (94090350652408) true = box35120_0_gram8_right := by decide +kernel

private def box35120_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram8_left.bind (run row35120Orientation.signs 1 0x7583))).map Grid.toRows)
private def box35120_0_gram9_run0 : Option (Grid 11) := box35120_0_gram9_run0Rows.map Grid.ofRows
private theorem box35120_0_gram9_run0_eq : (box35120_0_gram8_left.bind (run row35120Orientation.signs 1 0x7583)) = box35120_0_gram9_run0 := by decide +kernel

private theorem box35120_0_gram9_run : box35120_0_gram8_left.bind (run row35120Orientation.signs 1 0x7583) = box35120_0_gram9_run0 :=
  box35120_0_gram9_run0_eq

private def box35120_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram9_run0 0 0 0 7 (142622073275567) false).map Grid.toRows)
private def box35120_0_gram9_left : Option (Grid 11) := box35120_0_gram9_leftRows.map Grid.ofRows
private theorem box35120_0_gram9_left_eq : splitChild? row35120Orientation.signs box35120_0_gram9_run0 0 0 0 7 (142622073275567) false = box35120_0_gram9_left := by decide +kernel

private def box35120_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram9_run0 0 0 0 7 (142622073275567) true).map Grid.toRows)
private def box35120_0_gram9_right : Option (Grid 11) := box35120_0_gram9_rightRows.map Grid.ofRows
private theorem box35120_0_gram9_right_eq : splitChild? row35120Orientation.signs box35120_0_gram9_run0 0 0 0 7 (142622073275567) true = box35120_0_gram9_right := by decide +kernel

private def box35120_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram9_left.bind (run row35120Orientation.signs 3 0x928382533270))).map Grid.toRows)
private def box35120_0_gram10_run0 : Option (Grid 11) := box35120_0_gram10_run0Rows.map Grid.ofRows
private theorem box35120_0_gram10_run0_eq : (box35120_0_gram9_left.bind (run row35120Orientation.signs 3 0x928382533270)) = box35120_0_gram10_run0 := by decide +kernel

private theorem box35120_0_gram10_run : box35120_0_gram9_left.bind (run row35120Orientation.signs 3 0x928382533270) = box35120_0_gram10_run0 :=
  box35120_0_gram10_run0_eq

private def box35120_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram10_run0 0 0 3 7 (43811726480438) false).map Grid.toRows)
private def box35120_0_gram10_left : Option (Grid 11) := box35120_0_gram10_leftRows.map Grid.ofRows
private theorem box35120_0_gram10_left_eq : splitChild? row35120Orientation.signs box35120_0_gram10_run0 0 0 3 7 (43811726480438) false = box35120_0_gram10_left := by decide +kernel

private def box35120_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram10_run0 0 0 3 7 (43811726480438) true).map Grid.toRows)
private def box35120_0_gram10_right : Option (Grid 11) := box35120_0_gram10_rightRows.map Grid.ofRows
private theorem box35120_0_gram10_right_eq : splitChild? row35120Orientation.signs box35120_0_gram10_run0 0 0 3 7 (43811726480438) true = box35120_0_gram10_right := by decide +kernel

private def box35120_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram10_left.bind (run row35120Orientation.signs 8 0x92a6a276a7939673a35276326397a5966385967063707620631060978695527376537583957392733270))).map Grid.toRows)
private def box35120_0_gram11_run0 : Option (Grid 11) := box35120_0_gram11_run0Rows.map Grid.ofRows
private theorem box35120_0_gram11_run0_eq : (box35120_0_gram10_left.bind (run row35120Orientation.signs 8 0x92a6a276a7939673a35276326397a5966385967063707620631060978695527376537583957392733270)) = box35120_0_gram11_run0 := by decide +kernel

private def box35120_0_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram11_run0.bind (run row35120Orientation.signs 8 0x92a6a276a7939673a35276326397a59663859670637076206310))).map Grid.toRows)
private def box35120_0_gram11_run8 : Option (Grid 11) := box35120_0_gram11_run8Rows.map Grid.ofRows
private theorem box35120_0_gram11_run8_eq : (box35120_0_gram11_run0.bind (run row35120Orientation.signs 8 0x92a6a276a7939673a35276326397a59663859670637076206310)) = box35120_0_gram11_run8 := by decide +kernel

private def box35120_0_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram11_run8.bind (run row35120Orientation.signs 5 0x92a6a276a7939673a352))).map Grid.toRows)
private def box35120_0_gram11_run16 : Option (Grid 11) := box35120_0_gram11_run16Rows.map Grid.ofRows
private theorem box35120_0_gram11_run16_eq : (box35120_0_gram11_run8.bind (run row35120Orientation.signs 5 0x92a6a276a7939673a352)) = box35120_0_gram11_run16 := by decide +kernel

private theorem box35120_0_gram11_run : box35120_0_gram10_left.bind (run row35120Orientation.signs 21 0x92a6a276a7939673a35276326397a5966385967063707620631060978695527376537583957392733270) = box35120_0_gram11_run16 :=
  run_from_eq row35120Orientation.signs 8 13 0x92a6a276a7939673a35276326397a5966385967063707620631060978695527376537583957392733270 box35120_0_gram11_run0_eq (run_from_eq row35120Orientation.signs 8 5 0x92a6a276a7939673a35276326397a59663859670637076206310 box35120_0_gram11_run8_eq (box35120_0_gram11_run16_eq))

def box35120_0_gram11 : Tree 11 := .close 21 0x92a6a276a7939673a35276326397a5966385967063707620631060978695527376537583957392733270
private theorem box35120_0_gram11_checked : box35120_0_gram11.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box35120_0_gram11_run (by decide +kernel)

private def box35120_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram10_right.bind (run row35120Orientation.signs 8 0x765363727653637276536372978376536372758132707130))).map Grid.toRows)
private def box35120_0_gram12_run0 : Option (Grid 11) := box35120_0_gram12_run0Rows.map Grid.ofRows
private theorem box35120_0_gram12_run0_eq : (box35120_0_gram10_right.bind (run row35120Orientation.signs 8 0x765363727653637276536372978376536372758132707130)) = box35120_0_gram12_run0 := by decide +kernel

private def box35120_0_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram12_run0.bind (run row35120Orientation.signs 4 0x7653637276536372))).map Grid.toRows)
private def box35120_0_gram12_run8 : Option (Grid 11) := box35120_0_gram12_run8Rows.map Grid.ofRows
private theorem box35120_0_gram12_run8_eq : (box35120_0_gram12_run0.bind (run row35120Orientation.signs 4 0x7653637276536372)) = box35120_0_gram12_run8 := by decide +kernel

private theorem box35120_0_gram12_run : box35120_0_gram10_right.bind (run row35120Orientation.signs 12 0x765363727653637276536372978376536372758132707130) = box35120_0_gram12_run8 :=
  run_from_eq row35120Orientation.signs 8 4 0x765363727653637276536372978376536372758132707130 box35120_0_gram12_run0_eq (box35120_0_gram12_run8_eq)

private def box35120_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram12_run8 0 0 0 7 (116609310415177) false).map Grid.toRows)
private def box35120_0_gram12_left : Option (Grid 11) := box35120_0_gram12_leftRows.map Grid.ofRows
private theorem box35120_0_gram12_left_eq : splitChild? row35120Orientation.signs box35120_0_gram12_run8 0 0 0 7 (116609310415177) false = box35120_0_gram12_left := by decide +kernel

private def box35120_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram12_run8 0 0 0 7 (116609310415177) true).map Grid.toRows)
private def box35120_0_gram12_right : Option (Grid 11) := box35120_0_gram12_rightRows.map Grid.ofRows
private theorem box35120_0_gram12_right_eq : splitChild? row35120Orientation.signs box35120_0_gram12_run8 0 0 0 7 (116609310415177) true = box35120_0_gram12_right := by decide +kernel

private def box35120_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram12_left.bind (run row35120Orientation.signs 8 0x92a6a296a27696a4967064709270762064a9609790737653637275819670947032707130))).map Grid.toRows)
private def box35120_0_gram13_run0 : Option (Grid 11) := box35120_0_gram13_run0Rows.map Grid.ofRows
private theorem box35120_0_gram13_run0_eq : (box35120_0_gram12_left.bind (run row35120Orientation.signs 8 0x92a6a296a27696a4967064709270762064a9609790737653637275819670947032707130)) = box35120_0_gram13_run0 := by decide +kernel

private def box35120_0_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram13_run0.bind (run row35120Orientation.signs 8 0x92a6a296a27696a4967064709270762064a96097))).map Grid.toRows)
private def box35120_0_gram13_run8 : Option (Grid 11) := box35120_0_gram13_run8Rows.map Grid.ofRows
private theorem box35120_0_gram13_run8_eq : (box35120_0_gram13_run0.bind (run row35120Orientation.signs 8 0x92a6a296a27696a4967064709270762064a96097)) = box35120_0_gram13_run8 := by decide +kernel

private def box35120_0_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram13_run8.bind (run row35120Orientation.signs 2 0x92a6a296))).map Grid.toRows)
private def box35120_0_gram13_run16 : Option (Grid 11) := box35120_0_gram13_run16Rows.map Grid.ofRows
private theorem box35120_0_gram13_run16_eq : (box35120_0_gram13_run8.bind (run row35120Orientation.signs 2 0x92a6a296)) = box35120_0_gram13_run16 := by decide +kernel

private theorem box35120_0_gram13_run : box35120_0_gram12_left.bind (run row35120Orientation.signs 18 0x92a6a296a27696a4967064709270762064a9609790737653637275819670947032707130) = box35120_0_gram13_run16 :=
  run_from_eq row35120Orientation.signs 8 10 0x92a6a296a27696a4967064709270762064a9609790737653637275819670947032707130 box35120_0_gram13_run0_eq (run_from_eq row35120Orientation.signs 8 2 0x92a6a296a27696a4967064709270762064a96097 box35120_0_gram13_run8_eq (box35120_0_gram13_run16_eq))

def box35120_0_gram13 : Tree 11 := .close 18 0x92a6a296a27696a4967064709270762064a9609790737653637275819670947032707130
private theorem box35120_0_gram13_checked : box35120_0_gram13.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box35120_0_gram13_run (by decide +kernel)

private def box35120_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram12_right.bind (run row35120Orientation.signs 8 0x92a6a276769096707620609776536370765363709270765363726072758132707130))).map Grid.toRows)
private def box35120_0_gram14_run0 : Option (Grid 11) := box35120_0_gram14_run0Rows.map Grid.ofRows
private theorem box35120_0_gram14_run0_eq : (box35120_0_gram12_right.bind (run row35120Orientation.signs 8 0x92a6a276769096707620609776536370765363709270765363726072758132707130)) = box35120_0_gram14_run0 := by decide +kernel

private def box35120_0_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram14_run0.bind (run row35120Orientation.signs 8 0x92a6a2767690967076206097765363707653))).map Grid.toRows)
private def box35120_0_gram14_run8 : Option (Grid 11) := box35120_0_gram14_run8Rows.map Grid.ofRows
private theorem box35120_0_gram14_run8_eq : (box35120_0_gram14_run0.bind (run row35120Orientation.signs 8 0x92a6a2767690967076206097765363707653)) = box35120_0_gram14_run8 := by decide +kernel

private def box35120_0_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram14_run8.bind (run row35120Orientation.signs 1 0x92a6))).map Grid.toRows)
private def box35120_0_gram14_run16 : Option (Grid 11) := box35120_0_gram14_run16Rows.map Grid.ofRows
private theorem box35120_0_gram14_run16_eq : (box35120_0_gram14_run8.bind (run row35120Orientation.signs 1 0x92a6)) = box35120_0_gram14_run16 := by decide +kernel

private theorem box35120_0_gram14_run : box35120_0_gram12_right.bind (run row35120Orientation.signs 17 0x92a6a276769096707620609776536370765363709270765363726072758132707130) = box35120_0_gram14_run16 :=
  run_from_eq row35120Orientation.signs 8 9 0x92a6a276769096707620609776536370765363709270765363726072758132707130 box35120_0_gram14_run0_eq (run_from_eq row35120Orientation.signs 8 1 0x92a6a2767690967076206097765363707653 box35120_0_gram14_run8_eq (box35120_0_gram14_run16_eq))

def box35120_0_gram14 : Tree 11 := .close 17 0x92a6a276769096707620609776536370765363709270765363726072758132707130
private theorem box35120_0_gram14_checked : box35120_0_gram14.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box35120_0_gram14_run (by decide +kernel)

def box35120_0_gram12 : Tree 11 := .split 12 0x765363727653637276536372978376536372758132707130 0 7 (116609310415177) box35120_0_gram13 box35120_0_gram14
private theorem box35120_0_gram12_checked : box35120_0_gram12.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box35120_0_gram12_run box35120_0_gram12_left_eq box35120_0_gram12_right_eq box35120_0_gram13_checked box35120_0_gram14_checked

def box35120_0_gram10 : Tree 11 := .split 3 0x928382533270 3 7 (43811726480438) box35120_0_gram11 box35120_0_gram12
private theorem box35120_0_gram10_checked : box35120_0_gram10.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box35120_0_gram10_run box35120_0_gram10_left_eq box35120_0_gram10_right_eq box35120_0_gram11_checked box35120_0_gram12_checked

private def box35120_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram9_right.bind (run row35120Orientation.signs 2 0x71907320))).map Grid.toRows)
private def box35120_0_gram15_run0 : Option (Grid 11) := box35120_0_gram15_run0Rows.map Grid.ofRows
private theorem box35120_0_gram15_run0_eq : (box35120_0_gram9_right.bind (run row35120Orientation.signs 2 0x71907320)) = box35120_0_gram15_run0 := by decide +kernel

private theorem box35120_0_gram15_run : box35120_0_gram9_right.bind (run row35120Orientation.signs 2 0x71907320) = box35120_0_gram15_run0 :=
  box35120_0_gram15_run0_eq

private def box35120_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram15_run0 0 0 3 7 (47741467913124) false).map Grid.toRows)
private def box35120_0_gram15_left : Option (Grid 11) := box35120_0_gram15_leftRows.map Grid.ofRows
private theorem box35120_0_gram15_left_eq : splitChild? row35120Orientation.signs box35120_0_gram15_run0 0 0 3 7 (47741467913124) false = box35120_0_gram15_left := by decide +kernel

private def box35120_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram15_run0 0 0 3 7 (47741467913124) true).map Grid.toRows)
private def box35120_0_gram15_right : Option (Grid 11) := box35120_0_gram15_rightRows.map Grid.ofRows
private theorem box35120_0_gram15_right_eq : splitChild? row35120Orientation.signs box35120_0_gram15_run0 0 0 3 7 (47741467913124) true = box35120_0_gram15_right := by decide +kernel

private def box35120_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram15_left.bind (run row35120Orientation.signs 8 0xa174a764a793a182a372a762a891a79197817381a28164718271769071902130321061976097a1949173217376536072703297819481847171903270213076857583718390839173807370323270))).map Grid.toRows)
private def box35120_0_gram16_run0 : Option (Grid 11) := box35120_0_gram16_run0Rows.map Grid.ofRows
private theorem box35120_0_gram16_run0_eq : (box35120_0_gram15_left.bind (run row35120Orientation.signs 8 0xa174a764a793a182a372a762a891a79197817381a28164718271769071902130321061976097a1949173217376536072703297819481847171903270213076857583718390839173807370323270)) = box35120_0_gram16_run0 := by decide +kernel

private def box35120_0_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram16_run0.bind (run row35120Orientation.signs 8 0xa174a764a793a182a372a762a891a79197817381a28164718271769071902130321061976097a19491732173765360727032978194818471719032702130))).map Grid.toRows)
private def box35120_0_gram16_run8 : Option (Grid 11) := box35120_0_gram16_run8Rows.map Grid.ofRows
private theorem box35120_0_gram16_run8_eq : (box35120_0_gram16_run0.bind (run row35120Orientation.signs 8 0xa174a764a793a182a372a762a891a79197817381a28164718271769071902130321061976097a19491732173765360727032978194818471719032702130)) = box35120_0_gram16_run8 := by decide +kernel

private def box35120_0_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram16_run8.bind (run row35120Orientation.signs 8 0xa174a764a793a182a372a762a891a79197817381a28164718271769071902130321061976097a194917321737653))).map Grid.toRows)
private def box35120_0_gram16_run16 : Option (Grid 11) := box35120_0_gram16_run16Rows.map Grid.ofRows
private theorem box35120_0_gram16_run16_eq : (box35120_0_gram16_run8.bind (run row35120Orientation.signs 8 0xa174a764a793a182a372a762a891a79197817381a28164718271769071902130321061976097a194917321737653)) = box35120_0_gram16_run16 := by decide +kernel

private def box35120_0_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram16_run16.bind (run row35120Orientation.signs 8 0xa174a764a793a182a372a762a891a79197817381a2816471827176907190))).map Grid.toRows)
private def box35120_0_gram16_run24 : Option (Grid 11) := box35120_0_gram16_run24Rows.map Grid.ofRows
private theorem box35120_0_gram16_run24_eq : (box35120_0_gram16_run16.bind (run row35120Orientation.signs 8 0xa174a764a793a182a372a762a891a79197817381a2816471827176907190)) = box35120_0_gram16_run24 := by decide +kernel

private def box35120_0_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram16_run24.bind (run row35120Orientation.signs 7 0xa174a764a793a182a372a762a891))).map Grid.toRows)
private def box35120_0_gram16_run32 : Option (Grid 11) := box35120_0_gram16_run32Rows.map Grid.ofRows
private theorem box35120_0_gram16_run32_eq : (box35120_0_gram16_run24.bind (run row35120Orientation.signs 7 0xa174a764a793a182a372a762a891)) = box35120_0_gram16_run32 := by decide +kernel

private theorem box35120_0_gram16_run : box35120_0_gram15_left.bind (run row35120Orientation.signs 39 0xa174a764a793a182a372a762a891a79197817381a28164718271769071902130321061976097a1949173217376536072703297819481847171903270213076857583718390839173807370323270) = box35120_0_gram16_run32 :=
  run_from_eq row35120Orientation.signs 8 31 0xa174a764a793a182a372a762a891a79197817381a28164718271769071902130321061976097a1949173217376536072703297819481847171903270213076857583718390839173807370323270 box35120_0_gram16_run0_eq (run_from_eq row35120Orientation.signs 8 23 0xa174a764a793a182a372a762a891a79197817381a28164718271769071902130321061976097a19491732173765360727032978194818471719032702130 box35120_0_gram16_run8_eq (run_from_eq row35120Orientation.signs 8 15 0xa174a764a793a182a372a762a891a79197817381a28164718271769071902130321061976097a194917321737653 box35120_0_gram16_run16_eq (run_from_eq row35120Orientation.signs 8 7 0xa174a764a793a182a372a762a891a79197817381a2816471827176907190 box35120_0_gram16_run24_eq (box35120_0_gram16_run32_eq))))

def box35120_0_gram16 : Tree 11 := .close 39 0xa174a764a793a182a372a762a891a79197817381a28164718271769071902130321061976097a1949173217376536072703297819481847171903270213076857583718390839173807370323270
private theorem box35120_0_gram16_checked : box35120_0_gram16.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box35120_0_gram16_run (by decide +kernel)

private theorem box35120_0_gram17_run : box35120_0_gram15_right.bind (run row35120Orientation.signs 0 0x0) = box35120_0_gram15_right :=
  run_from_zero row35120Orientation.signs 0 box35120_0_gram15_right

private def box35120_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram15_right 0 0 0 7 (168634836135957) false).map Grid.toRows)
private def box35120_0_gram17_left : Option (Grid 11) := box35120_0_gram17_leftRows.map Grid.ofRows
private theorem box35120_0_gram17_left_eq : splitChild? row35120Orientation.signs box35120_0_gram15_right 0 0 0 7 (168634836135957) false = box35120_0_gram17_left := by decide +kernel

private def box35120_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram15_right 0 0 0 7 (168634836135957) true).map Grid.toRows)
private def box35120_0_gram17_right : Option (Grid 11) := box35120_0_gram17_rightRows.map Grid.ofRows
private theorem box35120_0_gram17_right_eq : splitChild? row35120Orientation.signs box35120_0_gram15_right 0 0 0 7 (168634836135957) true = box35120_0_gram17_right := by decide +kernel

private def box35120_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram17_left.bind (run row35120Orientation.signs 8 0x7653607263207653607263207653607263203270))).map Grid.toRows)
private def box35120_0_gram18_run0 : Option (Grid 11) := box35120_0_gram18_run0Rows.map Grid.ofRows
private theorem box35120_0_gram18_run0_eq : (box35120_0_gram17_left.bind (run row35120Orientation.signs 8 0x7653607263207653607263207653607263203270)) = box35120_0_gram18_run0 := by decide +kernel

private def box35120_0_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram18_run0.bind (run row35120Orientation.signs 2 0x76536072))).map Grid.toRows)
private def box35120_0_gram18_run8 : Option (Grid 11) := box35120_0_gram18_run8Rows.map Grid.ofRows
private theorem box35120_0_gram18_run8_eq : (box35120_0_gram18_run0.bind (run row35120Orientation.signs 2 0x76536072)) = box35120_0_gram18_run8 := by decide +kernel

private theorem box35120_0_gram18_run : box35120_0_gram17_left.bind (run row35120Orientation.signs 10 0x7653607263207653607263207653607263203270) = box35120_0_gram18_run8 :=
  run_from_eq row35120Orientation.signs 8 2 0x7653607263207653607263207653607263203270 box35120_0_gram18_run0_eq (box35120_0_gram18_run8_eq)

private def box35120_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram18_run8 0 0 3 7 (70915909282766) false).map Grid.toRows)
private def box35120_0_gram18_left : Option (Grid 11) := box35120_0_gram18_leftRows.map Grid.ofRows
private theorem box35120_0_gram18_left_eq : splitChild? row35120Orientation.signs box35120_0_gram18_run8 0 0 3 7 (70915909282766) false = box35120_0_gram18_left := by decide +kernel

private def box35120_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram18_run8 0 0 3 7 (70915909282766) true).map Grid.toRows)
private def box35120_0_gram18_right : Option (Grid 11) := box35120_0_gram18_rightRows.map Grid.ofRows
private theorem box35120_0_gram18_right_eq : splitChild? row35120Orientation.signs box35120_0_gram18_run8 0 0 3 7 (70915909282766) true = box35120_0_gram18_right := by decide +kernel

private def box35120_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram18_left.bind (run row35120Orientation.signs 8 0xa793a372a762a791769097606097a194765360729471719097837583908391738073765375817130))).map Grid.toRows)
private def box35120_0_gram19_run0 : Option (Grid 11) := box35120_0_gram19_run0Rows.map Grid.ofRows
private theorem box35120_0_gram19_run0_eq : (box35120_0_gram18_left.bind (run row35120Orientation.signs 8 0xa793a372a762a791769097606097a194765360729471719097837583908391738073765375817130)) = box35120_0_gram19_run0 := by decide +kernel

private def box35120_0_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram19_run0.bind (run row35120Orientation.signs 8 0xa793a372a762a791769097606097a1947653607294717190))).map Grid.toRows)
private def box35120_0_gram19_run8 : Option (Grid 11) := box35120_0_gram19_run8Rows.map Grid.ofRows
private theorem box35120_0_gram19_run8_eq : (box35120_0_gram19_run0.bind (run row35120Orientation.signs 8 0xa793a372a762a791769097606097a1947653607294717190)) = box35120_0_gram19_run8 := by decide +kernel

private def box35120_0_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram19_run8.bind (run row35120Orientation.signs 4 0xa793a372a762a791))).map Grid.toRows)
private def box35120_0_gram19_run16 : Option (Grid 11) := box35120_0_gram19_run16Rows.map Grid.ofRows
private theorem box35120_0_gram19_run16_eq : (box35120_0_gram19_run8.bind (run row35120Orientation.signs 4 0xa793a372a762a791)) = box35120_0_gram19_run16 := by decide +kernel

private theorem box35120_0_gram19_run : box35120_0_gram18_left.bind (run row35120Orientation.signs 20 0xa793a372a762a791769097606097a194765360729471719097837583908391738073765375817130) = box35120_0_gram19_run16 :=
  run_from_eq row35120Orientation.signs 8 12 0xa793a372a762a791769097606097a194765360729471719097837583908391738073765375817130 box35120_0_gram19_run0_eq (run_from_eq row35120Orientation.signs 8 4 0xa793a372a762a791769097606097a1947653607294717190 box35120_0_gram19_run8_eq (box35120_0_gram19_run16_eq))

def box35120_0_gram19 : Tree 11 := .close 20 0xa793a372a762a791769097606097a194765360729471719097837583908391738073765375817130
private theorem box35120_0_gram19_checked : box35120_0_gram19.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box35120_0_gram19_run (by decide +kernel)

private def box35120_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram18_right.bind (run row35120Orientation.signs 8 0x92a6a274a793a352a5964281967097839283908395738273527380737653607275818471327071306320))).map Grid.toRows)
private def box35120_0_gram20_run0 : Option (Grid 11) := box35120_0_gram20_run0Rows.map Grid.ofRows
private theorem box35120_0_gram20_run0_eq : (box35120_0_gram18_right.bind (run row35120Orientation.signs 8 0x92a6a274a793a352a5964281967097839283908395738273527380737653607275818471327071306320)) = box35120_0_gram20_run0 := by decide +kernel

private def box35120_0_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram20_run0.bind (run row35120Orientation.signs 8 0x92a6a274a793a352a59642819670978392839083957382735273))).map Grid.toRows)
private def box35120_0_gram20_run8 : Option (Grid 11) := box35120_0_gram20_run8Rows.map Grid.ofRows
private theorem box35120_0_gram20_run8_eq : (box35120_0_gram20_run0.bind (run row35120Orientation.signs 8 0x92a6a274a793a352a59642819670978392839083957382735273)) = box35120_0_gram20_run8 := by decide +kernel

private def box35120_0_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram20_run8.bind (run row35120Orientation.signs 5 0x92a6a274a793a352a596))).map Grid.toRows)
private def box35120_0_gram20_run16 : Option (Grid 11) := box35120_0_gram20_run16Rows.map Grid.ofRows
private theorem box35120_0_gram20_run16_eq : (box35120_0_gram20_run8.bind (run row35120Orientation.signs 5 0x92a6a274a793a352a596)) = box35120_0_gram20_run16 := by decide +kernel

private theorem box35120_0_gram20_run : box35120_0_gram18_right.bind (run row35120Orientation.signs 21 0x92a6a274a793a352a5964281967097839283908395738273527380737653607275818471327071306320) = box35120_0_gram20_run16 :=
  run_from_eq row35120Orientation.signs 8 13 0x92a6a274a793a352a5964281967097839283908395738273527380737653607275818471327071306320 box35120_0_gram20_run0_eq (run_from_eq row35120Orientation.signs 8 5 0x92a6a274a793a352a59642819670978392839083957382735273 box35120_0_gram20_run8_eq (box35120_0_gram20_run16_eq))

def box35120_0_gram20 : Tree 11 := .close 21 0x92a6a274a793a352a5964281967097839283908395738273527380737653607275818471327071306320
private theorem box35120_0_gram20_checked : box35120_0_gram20.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box35120_0_gram20_run (by decide +kernel)

def box35120_0_gram18 : Tree 11 := .split 10 0x7653607263207653607263207653607263203270 3 7 (70915909282766) box35120_0_gram19 box35120_0_gram20
private theorem box35120_0_gram18_checked : box35120_0_gram18.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box35120_0_gram18_run box35120_0_gram18_left_eq box35120_0_gram18_right_eq box35120_0_gram19_checked box35120_0_gram20_checked

private def box35120_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram17_right.bind (run row35120Orientation.signs 5 0x71909173719090838073))).map Grid.toRows)
private def box35120_0_gram21_run0 : Option (Grid 11) := box35120_0_gram21_run0Rows.map Grid.ofRows
private theorem box35120_0_gram21_run0_eq : (box35120_0_gram17_right.bind (run row35120Orientation.signs 5 0x71909173719090838073)) = box35120_0_gram21_run0 := by decide +kernel

private theorem box35120_0_gram21_run : box35120_0_gram17_right.bind (run row35120Orientation.signs 5 0x71909173719090838073) = box35120_0_gram21_run0 :=
  box35120_0_gram21_run0_eq

private def box35120_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram21_run0 0 0 3 7 (70915909282766) false).map Grid.toRows)
private def box35120_0_gram21_left : Option (Grid 11) := box35120_0_gram21_leftRows.map Grid.ofRows
private theorem box35120_0_gram21_left_eq : splitChild? row35120Orientation.signs box35120_0_gram21_run0 0 0 3 7 (70915909282766) false = box35120_0_gram21_left := by decide +kernel

private def box35120_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram21_run0 0 0 3 7 (70915909282766) true).map Grid.toRows)
private def box35120_0_gram21_right : Option (Grid 11) := box35120_0_gram21_rightRows.map Grid.ofRows
private theorem box35120_0_gram21_right_eq : splitChild? row35120Orientation.signs box35120_0_gram21_run0 0 0 3 7 (70915909282766) true = box35120_0_gram21_right := by decide +kernel

private def box35120_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram21_left.bind (run row35120Orientation.signs 8 0xa174a793a382a182a891827121303210a194a89391732173a3919481847171902130321097839083917321738073))).map Grid.toRows)
private def box35120_0_gram22_run0 : Option (Grid 11) := box35120_0_gram22_run0Rows.map Grid.ofRows
private theorem box35120_0_gram22_run0_eq : (box35120_0_gram21_left.bind (run row35120Orientation.signs 8 0xa174a793a382a182a891827121303210a194a89391732173a3919481847171902130321097839083917321738073)) = box35120_0_gram22_run0 := by decide +kernel

private def box35120_0_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram22_run0.bind (run row35120Orientation.signs 8 0xa174a793a382a182a891827121303210a194a89391732173a39194818471))).map Grid.toRows)
private def box35120_0_gram22_run8 : Option (Grid 11) := box35120_0_gram22_run8Rows.map Grid.ofRows
private theorem box35120_0_gram22_run8_eq : (box35120_0_gram22_run0.bind (run row35120Orientation.signs 8 0xa174a793a382a182a891827121303210a194a89391732173a39194818471)) = box35120_0_gram22_run8 := by decide +kernel

private def box35120_0_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram22_run8.bind (run row35120Orientation.signs 7 0xa174a793a382a182a89182712130))).map Grid.toRows)
private def box35120_0_gram22_run16 : Option (Grid 11) := box35120_0_gram22_run16Rows.map Grid.ofRows
private theorem box35120_0_gram22_run16_eq : (box35120_0_gram22_run8.bind (run row35120Orientation.signs 7 0xa174a793a382a182a89182712130)) = box35120_0_gram22_run16 := by decide +kernel

private theorem box35120_0_gram22_run : box35120_0_gram21_left.bind (run row35120Orientation.signs 23 0xa174a793a382a182a891827121303210a194a89391732173a3919481847171902130321097839083917321738073) = box35120_0_gram22_run16 :=
  run_from_eq row35120Orientation.signs 8 15 0xa174a793a382a182a891827121303210a194a89391732173a3919481847171902130321097839083917321738073 box35120_0_gram22_run0_eq (run_from_eq row35120Orientation.signs 8 7 0xa174a793a382a182a891827121303210a194a89391732173a39194818471 box35120_0_gram22_run8_eq (box35120_0_gram22_run16_eq))

def box35120_0_gram22 : Tree 11 := .close 23 0xa174a793a382a182a891827121303210a194a89391732173a3919481847171902130321097839083917321738073
private theorem box35120_0_gram22_checked : box35120_0_gram22.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box35120_0_gram22_run (by decide +kernel)

private def box35120_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram21_right.bind (run row35120Orientation.signs 8 0x96709173607271909083917380737653637297813270))).map Grid.toRows)
private def box35120_0_gram23_run0 : Option (Grid 11) := box35120_0_gram23_run0Rows.map Grid.ofRows
private theorem box35120_0_gram23_run0_eq : (box35120_0_gram21_right.bind (run row35120Orientation.signs 8 0x96709173607271909083917380737653637297813270)) = box35120_0_gram23_run0 := by decide +kernel

private def box35120_0_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram23_run0.bind (run row35120Orientation.signs 3 0x967091736072))).map Grid.toRows)
private def box35120_0_gram23_run8 : Option (Grid 11) := box35120_0_gram23_run8Rows.map Grid.ofRows
private theorem box35120_0_gram23_run8_eq : (box35120_0_gram23_run0.bind (run row35120Orientation.signs 3 0x967091736072)) = box35120_0_gram23_run8 := by decide +kernel

private theorem box35120_0_gram23_run : box35120_0_gram21_right.bind (run row35120Orientation.signs 11 0x96709173607271909083917380737653637297813270) = box35120_0_gram23_run8 :=
  run_from_eq row35120Orientation.signs 8 3 0x96709173607271909083917380737653637297813270 box35120_0_gram23_run0_eq (box35120_0_gram23_run8_eq)

private def box35120_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram23_run8 0 0 0 7 (181641217566152) false).map Grid.toRows)
private def box35120_0_gram23_left : Option (Grid 11) := box35120_0_gram23_leftRows.map Grid.ofRows
private theorem box35120_0_gram23_left_eq : splitChild? row35120Orientation.signs box35120_0_gram23_run8 0 0 0 7 (181641217566152) false = box35120_0_gram23_left := by decide +kernel

private def box35120_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram23_run8 0 0 0 7 (181641217566152) true).map Grid.toRows)
private def box35120_0_gram23_right : Option (Grid 11) := box35120_0_gram23_rightRows.map Grid.ofRows
private theorem box35120_0_gram23_right_eq : splitChild? row35120Orientation.signs box35120_0_gram23_run8 0 0 0 7 (181641217566152) true = box35120_0_gram23_right := by decide +kernel

private def box35120_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram23_left.bind (run row35120Orientation.signs 8 0x92a6a274a7914281a1949283827321739471847132707130))).map Grid.toRows)
private def box35120_0_gram24_run0 : Option (Grid 11) := box35120_0_gram24_run0Rows.map Grid.ofRows
private theorem box35120_0_gram24_run0_eq : (box35120_0_gram23_left.bind (run row35120Orientation.signs 8 0x92a6a274a7914281a1949283827321739471847132707130)) = box35120_0_gram24_run0 := by decide +kernel

private def box35120_0_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram24_run0.bind (run row35120Orientation.signs 4 0x92a6a274a7914281))).map Grid.toRows)
private def box35120_0_gram24_run8 : Option (Grid 11) := box35120_0_gram24_run8Rows.map Grid.ofRows
private theorem box35120_0_gram24_run8_eq : (box35120_0_gram24_run0.bind (run row35120Orientation.signs 4 0x92a6a274a7914281)) = box35120_0_gram24_run8 := by decide +kernel

private theorem box35120_0_gram24_run : box35120_0_gram23_left.bind (run row35120Orientation.signs 12 0x92a6a274a7914281a1949283827321739471847132707130) = box35120_0_gram24_run8 :=
  run_from_eq row35120Orientation.signs 8 4 0x92a6a274a7914281a1949283827321739471847132707130 box35120_0_gram24_run0_eq (box35120_0_gram24_run8_eq)

def box35120_0_gram24 : Tree 11 := .close 12 0x92a6a274a7914281a1949283827321739471847132707130
private theorem box35120_0_gram24_checked : box35120_0_gram24.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box35120_0_gram24_run (by decide +kernel)

private def box35120_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram23_right.bind (run row35120Orientation.signs 8 0x92a6a2749283a791428182712130a1949173948194718471719032707130))).map Grid.toRows)
private def box35120_0_gram25_run0 : Option (Grid 11) := box35120_0_gram25_run0Rows.map Grid.ofRows
private theorem box35120_0_gram25_run0_eq : (box35120_0_gram23_right.bind (run row35120Orientation.signs 8 0x92a6a2749283a791428182712130a1949173948194718471719032707130)) = box35120_0_gram25_run0 := by decide +kernel

private def box35120_0_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram25_run0.bind (run row35120Orientation.signs 7 0x92a6a2749283a791428182712130))).map Grid.toRows)
private def box35120_0_gram25_run8 : Option (Grid 11) := box35120_0_gram25_run8Rows.map Grid.ofRows
private theorem box35120_0_gram25_run8_eq : (box35120_0_gram25_run0.bind (run row35120Orientation.signs 7 0x92a6a2749283a791428182712130)) = box35120_0_gram25_run8 := by decide +kernel

private theorem box35120_0_gram25_run : box35120_0_gram23_right.bind (run row35120Orientation.signs 15 0x92a6a2749283a791428182712130a1949173948194718471719032707130) = box35120_0_gram25_run8 :=
  run_from_eq row35120Orientation.signs 8 7 0x92a6a2749283a791428182712130a1949173948194718471719032707130 box35120_0_gram25_run0_eq (box35120_0_gram25_run8_eq)

def box35120_0_gram25 : Tree 11 := .close 15 0x92a6a2749283a791428182712130a1949173948194718471719032707130
private theorem box35120_0_gram25_checked : box35120_0_gram25.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box35120_0_gram25_run (by decide +kernel)

def box35120_0_gram23 : Tree 11 := .split 11 0x96709173607271909083917380737653637297813270 0 7 (181641217566152) box35120_0_gram24 box35120_0_gram25
private theorem box35120_0_gram23_checked : box35120_0_gram23.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram21_right = true :=
  Tree.checkToFrom_split_eq box35120_0_gram23_run box35120_0_gram23_left_eq box35120_0_gram23_right_eq box35120_0_gram24_checked box35120_0_gram25_checked

def box35120_0_gram21 : Tree 11 := .split 5 0x71909173719090838073 3 7 (70915909282766) box35120_0_gram22 box35120_0_gram23
private theorem box35120_0_gram21_checked : box35120_0_gram21.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box35120_0_gram21_run box35120_0_gram21_left_eq box35120_0_gram21_right_eq box35120_0_gram22_checked box35120_0_gram23_checked

def box35120_0_gram17 : Tree 11 := .split 0 0x0 0 7 (168634836135957) box35120_0_gram18 box35120_0_gram21
private theorem box35120_0_gram17_checked : box35120_0_gram17.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram15_right = true :=
  Tree.checkToFrom_split_eq box35120_0_gram17_run box35120_0_gram17_left_eq box35120_0_gram17_right_eq box35120_0_gram18_checked box35120_0_gram21_checked

def box35120_0_gram15 : Tree 11 := .split 2 0x71907320 3 7 (47741467913124) box35120_0_gram16 box35120_0_gram17
private theorem box35120_0_gram15_checked : box35120_0_gram15.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box35120_0_gram15_run box35120_0_gram15_left_eq box35120_0_gram15_right_eq box35120_0_gram16_checked box35120_0_gram17_checked

def box35120_0_gram9 : Tree 11 := .split 1 0x7583 0 7 (142622073275567) box35120_0_gram10 box35120_0_gram15
private theorem box35120_0_gram9_checked : box35120_0_gram9.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box35120_0_gram9_run box35120_0_gram9_left_eq box35120_0_gram9_right_eq box35120_0_gram10_checked box35120_0_gram15_checked

private theorem box35120_0_gram26_run : box35120_0_gram8_right.bind (run row35120Orientation.signs 0 0x0) = box35120_0_gram8_right :=
  run_from_zero row35120Orientation.signs 0 box35120_0_gram8_right

private def box35120_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram8_right 0 0 0 7 (142622073275567) false).map Grid.toRows)
private def box35120_0_gram26_left : Option (Grid 11) := box35120_0_gram26_leftRows.map Grid.ofRows
private theorem box35120_0_gram26_left_eq : splitChild? row35120Orientation.signs box35120_0_gram8_right 0 0 0 7 (142622073275567) false = box35120_0_gram26_left := by decide +kernel

private def box35120_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram8_right 0 0 0 7 (142622073275567) true).map Grid.toRows)
private def box35120_0_gram26_right : Option (Grid 11) := box35120_0_gram26_rightRows.map Grid.ofRows
private theorem box35120_0_gram26_right_eq : splitChild? row35120Orientation.signs box35120_0_gram8_right 0 0 0 7 (142622073275567) true = box35120_0_gram26_right := by decide +kernel

private theorem box35120_0_gram27_run : box35120_0_gram26_left.bind (run row35120Orientation.signs 0 0x0) = box35120_0_gram26_left :=
  run_from_zero row35120Orientation.signs 0 box35120_0_gram26_left

private def box35120_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram26_left 0 0 3 7 (144368974824377) false).map Grid.toRows)
private def box35120_0_gram27_left : Option (Grid 11) := box35120_0_gram27_leftRows.map Grid.ofRows
private theorem box35120_0_gram27_left_eq : splitChild? row35120Orientation.signs box35120_0_gram26_left 0 0 3 7 (144368974824377) false = box35120_0_gram27_left := by decide +kernel

private def box35120_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram26_left 0 0 3 7 (144368974824377) true).map Grid.toRows)
private def box35120_0_gram27_right : Option (Grid 11) := box35120_0_gram27_rightRows.map Grid.ofRows
private theorem box35120_0_gram27_right_eq : splitChild? row35120Orientation.signs box35120_0_gram26_left 0 0 3 7 (144368974824377) true = box35120_0_gram27_right := by decide +kernel

private def box35120_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram27_left.bind (run row35120Orientation.signs 5 0x84909180947097838073))).map Grid.toRows)
private def box35120_0_gram28_run0 : Option (Grid 11) := box35120_0_gram28_run0Rows.map Grid.ofRows
private theorem box35120_0_gram28_run0_eq : (box35120_0_gram27_left.bind (run row35120Orientation.signs 5 0x84909180947097838073)) = box35120_0_gram28_run0 := by decide +kernel

private theorem box35120_0_gram28_run : box35120_0_gram27_left.bind (run row35120Orientation.signs 5 0x84909180947097838073) = box35120_0_gram28_run0 :=
  box35120_0_gram28_run0_eq

private def box35120_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram28_run0 0 0 0 7 (116609310415177) false).map Grid.toRows)
private def box35120_0_gram28_left : Option (Grid 11) := box35120_0_gram28_leftRows.map Grid.ofRows
private theorem box35120_0_gram28_left_eq : splitChild? row35120Orientation.signs box35120_0_gram28_run0 0 0 0 7 (116609310415177) false = box35120_0_gram28_left := by decide +kernel

private def box35120_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram28_run0 0 0 0 7 (116609310415177) true).map Grid.toRows)
private def box35120_0_gram28_right : Option (Grid 11) := box35120_0_gram28_rightRows.map Grid.ofRows
private theorem box35120_0_gram28_right_eq : splitChild? row35120Orientation.signs box35120_0_gram28_run0 0 0 0 7 (116609310415177) true = box35120_0_gram28_right := by decide +kernel

private def box35120_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram28_left.bind (run row35120Orientation.signs 8 0x90a4a072a742a791a28140818271a04142702130a194807340724081428094708470827032707130))).map Grid.toRows)
private def box35120_0_gram29_run0 : Option (Grid 11) := box35120_0_gram29_run0Rows.map Grid.ofRows
private theorem box35120_0_gram29_run0_eq : (box35120_0_gram28_left.bind (run row35120Orientation.signs 8 0x90a4a072a742a791a28140818271a04142702130a194807340724081428094708470827032707130)) = box35120_0_gram29_run0 := by decide +kernel

private def box35120_0_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram29_run0.bind (run row35120Orientation.signs 8 0x90a4a072a742a791a28140818271a04142702130a1948073))).map Grid.toRows)
private def box35120_0_gram29_run8 : Option (Grid 11) := box35120_0_gram29_run8Rows.map Grid.ofRows
private theorem box35120_0_gram29_run8_eq : (box35120_0_gram29_run0.bind (run row35120Orientation.signs 8 0x90a4a072a742a791a28140818271a04142702130a1948073)) = box35120_0_gram29_run8 := by decide +kernel

private def box35120_0_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram29_run8.bind (run row35120Orientation.signs 4 0x90a4a072a742a791))).map Grid.toRows)
private def box35120_0_gram29_run16 : Option (Grid 11) := box35120_0_gram29_run16Rows.map Grid.ofRows
private theorem box35120_0_gram29_run16_eq : (box35120_0_gram29_run8.bind (run row35120Orientation.signs 4 0x90a4a072a742a791)) = box35120_0_gram29_run16 := by decide +kernel

private theorem box35120_0_gram29_run : box35120_0_gram28_left.bind (run row35120Orientation.signs 20 0x90a4a072a742a791a28140818271a04142702130a194807340724081428094708470827032707130) = box35120_0_gram29_run16 :=
  run_from_eq row35120Orientation.signs 8 12 0x90a4a072a742a791a28140818271a04142702130a194807340724081428094708470827032707130 box35120_0_gram29_run0_eq (run_from_eq row35120Orientation.signs 8 4 0x90a4a072a742a791a28140818271a04142702130a1948073 box35120_0_gram29_run8_eq (box35120_0_gram29_run16_eq))

def box35120_0_gram29 : Tree 11 := .close 20 0x90a4a072a742a791a28140818271a04142702130a194807340724081428094708470827032707130
private theorem box35120_0_gram29_checked : box35120_0_gram29.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box35120_0_gram29_run (by decide +kernel)

private def box35120_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram28_right.bind (run row35120Orientation.signs 8 0x64a9964064a9964064a99670765321806320607275819470827032707130))).map Grid.toRows)
private def box35120_0_gram30_run0 : Option (Grid 11) := box35120_0_gram30_run0Rows.map Grid.ofRows
private theorem box35120_0_gram30_run0_eq : (box35120_0_gram28_right.bind (run row35120Orientation.signs 8 0x64a9964064a9964064a99670765321806320607275819470827032707130)) = box35120_0_gram30_run0 := by decide +kernel

private def box35120_0_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram30_run0.bind (run row35120Orientation.signs 7 0x64a9964064a9964064a996707653))).map Grid.toRows)
private def box35120_0_gram30_run8 : Option (Grid 11) := box35120_0_gram30_run8Rows.map Grid.ofRows
private theorem box35120_0_gram30_run8_eq : (box35120_0_gram30_run0.bind (run row35120Orientation.signs 7 0x64a9964064a9964064a996707653)) = box35120_0_gram30_run8 := by decide +kernel

private theorem box35120_0_gram30_run : box35120_0_gram28_right.bind (run row35120Orientation.signs 15 0x64a9964064a9964064a99670765321806320607275819470827032707130) = box35120_0_gram30_run8 :=
  run_from_eq row35120Orientation.signs 8 7 0x64a9964064a9964064a99670765321806320607275819470827032707130 box35120_0_gram30_run0_eq (box35120_0_gram30_run8_eq)

private def box35120_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram30_run8 0 0 3 7 (119229662738392) false).map Grid.toRows)
private def box35120_0_gram30_left : Option (Grid 11) := box35120_0_gram30_leftRows.map Grid.ofRows
private theorem box35120_0_gram30_left_eq : splitChild? row35120Orientation.signs box35120_0_gram30_run8 0 0 3 7 (119229662738392) false = box35120_0_gram30_left := by decide +kernel

private def box35120_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram30_run8 0 0 3 7 (119229662738392) true).map Grid.toRows)
private def box35120_0_gram30_right : Option (Grid 11) := box35120_0_gram30_rightRows.map Grid.ofRows
private theorem box35120_0_gram30_right_eq : splitChild? row35120Orientation.signs box35120_0_gram30_run8 0 0 3 7 (119229662738392) true = box35120_0_gram30_right := by decide +kernel

private def box35120_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram30_left.bind (run row35120Orientation.signs 8 0x907696a490736472428182717690218094709760762064a96097978390738073765375814081847196407130))).map Grid.toRows)
private def box35120_0_gram31_run0 : Option (Grid 11) := box35120_0_gram31_run0Rows.map Grid.ofRows
private theorem box35120_0_gram31_run0_eq : (box35120_0_gram30_left.bind (run row35120Orientation.signs 8 0x907696a490736472428182717690218094709760762064a96097978390738073765375814081847196407130)) = box35120_0_gram31_run0 := by decide +kernel

private def box35120_0_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram31_run0.bind (run row35120Orientation.signs 8 0x907696a490736472428182717690218094709760762064a960979783))).map Grid.toRows)
private def box35120_0_gram31_run8 : Option (Grid 11) := box35120_0_gram31_run8Rows.map Grid.ofRows
private theorem box35120_0_gram31_run8_eq : (box35120_0_gram31_run0.bind (run row35120Orientation.signs 8 0x907696a490736472428182717690218094709760762064a960979783)) = box35120_0_gram31_run8 := by decide +kernel

private def box35120_0_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram31_run8.bind (run row35120Orientation.signs 6 0x907696a49073647242818271))).map Grid.toRows)
private def box35120_0_gram31_run16 : Option (Grid 11) := box35120_0_gram31_run16Rows.map Grid.ofRows
private theorem box35120_0_gram31_run16_eq : (box35120_0_gram31_run8.bind (run row35120Orientation.signs 6 0x907696a49073647242818271)) = box35120_0_gram31_run16 := by decide +kernel

private theorem box35120_0_gram31_run : box35120_0_gram30_left.bind (run row35120Orientation.signs 22 0x907696a490736472428182717690218094709760762064a96097978390738073765375814081847196407130) = box35120_0_gram31_run16 :=
  run_from_eq row35120Orientation.signs 8 14 0x907696a490736472428182717690218094709760762064a96097978390738073765375814081847196407130 box35120_0_gram31_run0_eq (run_from_eq row35120Orientation.signs 8 6 0x907696a490736472428182717690218094709760762064a960979783 box35120_0_gram31_run8_eq (box35120_0_gram31_run16_eq))

def box35120_0_gram31 : Tree 11 := .close 22 0x907696a490736472428182717690218094709760762064a96097978390738073765375814081847196407130
private theorem box35120_0_gram31_checked : box35120_0_gram31.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram30_left = true :=
  Tree.checkToFrom_close_eq box35120_0_gram31_run (by decide +kernel)

private def box35120_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram30_right.bind (run row35120Orientation.signs 8 0x92a696a4a2749283647242818271948021808073847182717130))).map Grid.toRows)
private def box35120_0_gram32_run0 : Option (Grid 11) := box35120_0_gram32_run0Rows.map Grid.ofRows
private theorem box35120_0_gram32_run0_eq : (box35120_0_gram30_right.bind (run row35120Orientation.signs 8 0x92a696a4a2749283647242818271948021808073847182717130)) = box35120_0_gram32_run0 := by decide +kernel

private def box35120_0_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram32_run0.bind (run row35120Orientation.signs 5 0x92a696a4a27492836472))).map Grid.toRows)
private def box35120_0_gram32_run8 : Option (Grid 11) := box35120_0_gram32_run8Rows.map Grid.ofRows
private theorem box35120_0_gram32_run8_eq : (box35120_0_gram32_run0.bind (run row35120Orientation.signs 5 0x92a696a4a27492836472)) = box35120_0_gram32_run8 := by decide +kernel

private theorem box35120_0_gram32_run : box35120_0_gram30_right.bind (run row35120Orientation.signs 13 0x92a696a4a2749283647242818271948021808073847182717130) = box35120_0_gram32_run8 :=
  run_from_eq row35120Orientation.signs 8 5 0x92a696a4a2749283647242818271948021808073847182717130 box35120_0_gram32_run0_eq (box35120_0_gram32_run8_eq)

def box35120_0_gram32 : Tree 11 := .close 13 0x92a696a4a2749283647242818271948021808073847182717130
private theorem box35120_0_gram32_checked : box35120_0_gram32.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram30_right = true :=
  Tree.checkToFrom_close_eq box35120_0_gram32_run (by decide +kernel)

def box35120_0_gram30 : Tree 11 := .split 15 0x64a9964064a9964064a99670765321806320607275819470827032707130 3 7 (119229662738392) box35120_0_gram31 box35120_0_gram32
private theorem box35120_0_gram30_checked : box35120_0_gram30.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram28_right = true :=
  Tree.checkToFrom_split_eq box35120_0_gram30_run box35120_0_gram30_left_eq box35120_0_gram30_right_eq box35120_0_gram31_checked box35120_0_gram32_checked

def box35120_0_gram28 : Tree 11 := .split 5 0x84909180947097838073 0 7 (116609310415177) box35120_0_gram29 box35120_0_gram30
private theorem box35120_0_gram28_checked : box35120_0_gram28.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram27_left = true :=
  Tree.checkToFrom_split_eq box35120_0_gram28_run box35120_0_gram28_left_eq box35120_0_gram28_right_eq box35120_0_gram29_checked box35120_0_gram30_checked

private def box35120_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram27_right.bind (run row35120Orientation.signs 8 0x60212180321082712180827080737130))).map Grid.toRows)
private def box35120_0_gram33_run0 : Option (Grid 11) := box35120_0_gram33_run0Rows.map Grid.ofRows
private theorem box35120_0_gram33_run0_eq : (box35120_0_gram27_right.bind (run row35120Orientation.signs 8 0x60212180321082712180827080737130)) = box35120_0_gram33_run0 := by decide +kernel

private theorem box35120_0_gram33_run : box35120_0_gram27_right.bind (run row35120Orientation.signs 8 0x60212180321082712180827080737130) = box35120_0_gram33_run0 :=
  box35120_0_gram33_run0_eq

private def box35120_0_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram33_run0 0 0 0 7 (116609310415177) false).map Grid.toRows)
private def box35120_0_gram33_left : Option (Grid 11) := box35120_0_gram33_leftRows.map Grid.ofRows
private theorem box35120_0_gram33_left_eq : splitChild? row35120Orientation.signs box35120_0_gram33_run0 0 0 0 7 (116609310415177) false = box35120_0_gram33_left := by decide +kernel

private def box35120_0_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram33_run0 0 0 0 7 (116609310415177) true).map Grid.toRows)
private def box35120_0_gram33_right : Option (Grid 11) := box35120_0_gram33_rightRows.map Grid.ofRows
private theorem box35120_0_gram33_right_eq : splitChild? row35120Orientation.signs box35120_0_gram33_run0 0 0 0 7 (116609310415177) true = box35120_0_gram33_right := by decide +kernel

private def box35120_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram33_left.bind (run row35120Orientation.signs 8 0x943243814281328192718271943194808470714021304310329892a6a27492834072428140818271807196708470437071307620))).map Grid.toRows)
private def box35120_0_gram34_run0 : Option (Grid 11) := box35120_0_gram34_run0Rows.map Grid.ofRows
private theorem box35120_0_gram34_run0_eq : (box35120_0_gram33_left.bind (run row35120Orientation.signs 8 0x943243814281328192718271943194808470714021304310329892a6a27492834072428140818271807196708470437071307620)) = box35120_0_gram34_run0 := by decide +kernel

private def box35120_0_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram34_run0.bind (run row35120Orientation.signs 8 0x943243814281328192718271943194808470714021304310329892a6a274928340724281))).map Grid.toRows)
private def box35120_0_gram34_run8 : Option (Grid 11) := box35120_0_gram34_run8Rows.map Grid.ofRows
private theorem box35120_0_gram34_run8_eq : (box35120_0_gram34_run0.bind (run row35120Orientation.signs 8 0x943243814281328192718271943194808470714021304310329892a6a274928340724281)) = box35120_0_gram34_run8 := by decide +kernel

private def box35120_0_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram34_run8.bind (run row35120Orientation.signs 8 0x9432438142813281927182719431948084707140))).map Grid.toRows)
private def box35120_0_gram34_run16 : Option (Grid 11) := box35120_0_gram34_run16Rows.map Grid.ofRows
private theorem box35120_0_gram34_run16_eq : (box35120_0_gram34_run8.bind (run row35120Orientation.signs 8 0x9432438142813281927182719431948084707140)) = box35120_0_gram34_run16 := by decide +kernel

private def box35120_0_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram34_run16.bind (run row35120Orientation.signs 2 0x94324381))).map Grid.toRows)
private def box35120_0_gram34_run24 : Option (Grid 11) := box35120_0_gram34_run24Rows.map Grid.ofRows
private theorem box35120_0_gram34_run24_eq : (box35120_0_gram34_run16.bind (run row35120Orientation.signs 2 0x94324381)) = box35120_0_gram34_run24 := by decide +kernel

private theorem box35120_0_gram34_run : box35120_0_gram33_left.bind (run row35120Orientation.signs 26 0x943243814281328192718271943194808470714021304310329892a6a27492834072428140818271807196708470437071307620) = box35120_0_gram34_run24 :=
  run_from_eq row35120Orientation.signs 8 18 0x943243814281328192718271943194808470714021304310329892a6a27492834072428140818271807196708470437071307620 box35120_0_gram34_run0_eq (run_from_eq row35120Orientation.signs 8 10 0x943243814281328192718271943194808470714021304310329892a6a274928340724281 box35120_0_gram34_run8_eq (run_from_eq row35120Orientation.signs 8 2 0x9432438142813281927182719431948084707140 box35120_0_gram34_run16_eq (box35120_0_gram34_run24_eq)))

def box35120_0_gram34 : Tree 11 := .close 26 0x943243814281328192718271943194808470714021304310329892a6a27492834072428140818271807196708470437071307620
private theorem box35120_0_gram34_checked : box35120_0_gram34.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram33_left = true :=
  Tree.checkToFrom_close_eq box35120_0_gram34_run (by decide +kernel)

private def box35120_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram33_right.bind (run row35120Orientation.signs 8 0x90a4a062a2816097a896827186219670762061206097607294707620))).map Grid.toRows)
private def box35120_0_gram35_run0 : Option (Grid 11) := box35120_0_gram35_run0Rows.map Grid.ofRows
private theorem box35120_0_gram35_run0_eq : (box35120_0_gram33_right.bind (run row35120Orientation.signs 8 0x90a4a062a2816097a896827186219670762061206097607294707620)) = box35120_0_gram35_run0 := by decide +kernel

private def box35120_0_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram35_run0.bind (run row35120Orientation.signs 6 0x90a4a062a2816097a8968271))).map Grid.toRows)
private def box35120_0_gram35_run8 : Option (Grid 11) := box35120_0_gram35_run8Rows.map Grid.ofRows
private theorem box35120_0_gram35_run8_eq : (box35120_0_gram35_run0.bind (run row35120Orientation.signs 6 0x90a4a062a2816097a8968271)) = box35120_0_gram35_run8 := by decide +kernel

private theorem box35120_0_gram35_run : box35120_0_gram33_right.bind (run row35120Orientation.signs 14 0x90a4a062a2816097a896827186219670762061206097607294707620) = box35120_0_gram35_run8 :=
  run_from_eq row35120Orientation.signs 8 6 0x90a4a062a2816097a896827186219670762061206097607294707620 box35120_0_gram35_run0_eq (box35120_0_gram35_run8_eq)

def box35120_0_gram35 : Tree 11 := .close 14 0x90a4a062a2816097a896827186219670762061206097607294707620
private theorem box35120_0_gram35_checked : box35120_0_gram35.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram33_right = true :=
  Tree.checkToFrom_close_eq box35120_0_gram35_run (by decide +kernel)

def box35120_0_gram33 : Tree 11 := .split 8 0x60212180321082712180827080737130 0 7 (116609310415177) box35120_0_gram34 box35120_0_gram35
private theorem box35120_0_gram33_checked : box35120_0_gram33.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram27_right = true :=
  Tree.checkToFrom_split_eq box35120_0_gram33_run box35120_0_gram33_left_eq box35120_0_gram33_right_eq box35120_0_gram34_checked box35120_0_gram35_checked

def box35120_0_gram27 : Tree 11 := .split 0 0x0 3 7 (144368974824377) box35120_0_gram28 box35120_0_gram33
private theorem box35120_0_gram27_checked : box35120_0_gram27.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram26_left = true :=
  Tree.checkToFrom_split_eq box35120_0_gram27_run box35120_0_gram27_left_eq box35120_0_gram27_right_eq box35120_0_gram28_checked box35120_0_gram33_checked

private def box35120_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram26_right.bind (run row35120Orientation.signs 1 0x6072))).map Grid.toRows)
private def box35120_0_gram36_run0 : Option (Grid 11) := box35120_0_gram36_run0Rows.map Grid.ofRows
private theorem box35120_0_gram36_run0_eq : (box35120_0_gram26_right.bind (run row35120Orientation.signs 1 0x6072)) = box35120_0_gram36_run0 := by decide +kernel

private theorem box35120_0_gram36_run : box35120_0_gram26_right.bind (run row35120Orientation.signs 1 0x6072) = box35120_0_gram36_run0 :=
  box35120_0_gram36_run0_eq

private def box35120_0_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram36_run0 0 0 3 7 (144368974824377) false).map Grid.toRows)
private def box35120_0_gram36_left : Option (Grid 11) := box35120_0_gram36_leftRows.map Grid.ofRows
private theorem box35120_0_gram36_left_eq : splitChild? row35120Orientation.signs box35120_0_gram36_run0 0 0 3 7 (144368974824377) false = box35120_0_gram36_left := by decide +kernel

private def box35120_0_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram36_run0 0 0 3 7 (144368974824377) true).map Grid.toRows)
private def box35120_0_gram36_right : Option (Grid 11) := box35120_0_gram36_rightRows.map Grid.ofRows
private theorem box35120_0_gram36_right_eq : splitChild? row35120Orientation.signs box35120_0_gram36_run0 0 0 3 7 (144368974824377) true = box35120_0_gram36_right := by decide +kernel

private theorem box35120_0_gram37_run : box35120_0_gram36_left.bind (run row35120Orientation.signs 0 0x0) = box35120_0_gram36_left :=
  run_from_zero row35120Orientation.signs 0 box35120_0_gram36_left

private def box35120_0_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram36_left 0 0 0 7 (168634836135957) false).map Grid.toRows)
private def box35120_0_gram37_left : Option (Grid 11) := box35120_0_gram37_leftRows.map Grid.ofRows
private theorem box35120_0_gram37_left_eq : splitChild? row35120Orientation.signs box35120_0_gram36_left 0 0 0 7 (168634836135957) false = box35120_0_gram37_left := by decide +kernel

private def box35120_0_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram36_left 0 0 0 7 (168634836135957) true).map Grid.toRows)
private def box35120_0_gram37_right : Option (Grid 11) := box35120_0_gram37_rightRows.map Grid.ofRows
private theorem box35120_0_gram37_right_eq : splitChild? row35120Orientation.signs box35120_0_gram36_left 0 0 0 7 (168634836135957) true = box35120_0_gram37_right := by decide +kernel

private def box35120_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram37_left.bind (run row35120Orientation.signs 8 0x60727653632060727653213063206072758132707130))).map Grid.toRows)
private def box35120_0_gram38_run0 : Option (Grid 11) := box35120_0_gram38_run0Rows.map Grid.ofRows
private theorem box35120_0_gram38_run0_eq : (box35120_0_gram37_left.bind (run row35120Orientation.signs 8 0x60727653632060727653213063206072758132707130)) = box35120_0_gram38_run0 := by decide +kernel

private def box35120_0_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram38_run0.bind (run row35120Orientation.signs 3 0x607276536320))).map Grid.toRows)
private def box35120_0_gram38_run8 : Option (Grid 11) := box35120_0_gram38_run8Rows.map Grid.ofRows
private theorem box35120_0_gram38_run8_eq : (box35120_0_gram38_run0.bind (run row35120Orientation.signs 3 0x607276536320)) = box35120_0_gram38_run8 := by decide +kernel

private theorem box35120_0_gram38_run : box35120_0_gram37_left.bind (run row35120Orientation.signs 11 0x60727653632060727653213063206072758132707130) = box35120_0_gram38_run8 :=
  run_from_eq row35120Orientation.signs 8 3 0x60727653632060727653213063206072758132707130 box35120_0_gram38_run0_eq (box35120_0_gram38_run8_eq)

private def box35120_0_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram38_run8 0 0 3 7 (119229662738392) false).map Grid.toRows)
private def box35120_0_gram38_left : Option (Grid 11) := box35120_0_gram38_leftRows.map Grid.ofRows
private theorem box35120_0_gram38_left_eq : splitChild? row35120Orientation.signs box35120_0_gram38_run8 0 0 3 7 (119229662738392) false = box35120_0_gram38_left := by decide +kernel

private def box35120_0_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram38_run8 0 0 3 7 (119229662738392) true).map Grid.toRows)
private def box35120_0_gram38_right : Option (Grid 11) := box35120_0_gram38_rightRows.map Grid.ofRows
private theorem box35120_0_gram38_right_eq : splitChild? row35120Orientation.signs box35120_0_gram38_run8 0 0 3 7 (119229662738392) true = box35120_0_gram38_right := by decide +kernel

private def box35120_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram38_left.bind (run row35120Orientation.signs 8 0x92a6a253a59652639670639886537653607296706370639876536072528196706370978392839083957382738073865376537581327071306320))).map Grid.toRows)
private def box35120_0_gram39_run0 : Option (Grid 11) := box35120_0_gram39_run0Rows.map Grid.ofRows
private theorem box35120_0_gram39_run0_eq : (box35120_0_gram38_left.bind (run row35120Orientation.signs 8 0x92a6a253a59652639670639886537653607296706370639876536072528196706370978392839083957382738073865376537581327071306320)) = box35120_0_gram39_run0 := by decide +kernel

private def box35120_0_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram39_run0.bind (run row35120Orientation.signs 8 0x92a6a253a596526396706398865376536072967063706398765360725281967063709783928390839573))).map Grid.toRows)
private def box35120_0_gram39_run8 : Option (Grid 11) := box35120_0_gram39_run8Rows.map Grid.ofRows
private theorem box35120_0_gram39_run8_eq : (box35120_0_gram39_run0.bind (run row35120Orientation.signs 8 0x92a6a253a596526396706398865376536072967063706398765360725281967063709783928390839573)) = box35120_0_gram39_run8 := by decide +kernel

private def box35120_0_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram39_run8.bind (run row35120Orientation.signs 8 0x92a6a253a5965263967063988653765360729670637063987653))).map Grid.toRows)
private def box35120_0_gram39_run16 : Option (Grid 11) := box35120_0_gram39_run16Rows.map Grid.ofRows
private theorem box35120_0_gram39_run16_eq : (box35120_0_gram39_run8.bind (run row35120Orientation.signs 8 0x92a6a253a5965263967063988653765360729670637063987653)) = box35120_0_gram39_run16 := by decide +kernel

private def box35120_0_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram39_run16.bind (run row35120Orientation.signs 5 0x92a6a253a59652639670))).map Grid.toRows)
private def box35120_0_gram39_run24 : Option (Grid 11) := box35120_0_gram39_run24Rows.map Grid.ofRows
private theorem box35120_0_gram39_run24_eq : (box35120_0_gram39_run16.bind (run row35120Orientation.signs 5 0x92a6a253a59652639670)) = box35120_0_gram39_run24 := by decide +kernel

private theorem box35120_0_gram39_run : box35120_0_gram38_left.bind (run row35120Orientation.signs 29 0x92a6a253a59652639670639886537653607296706370639876536072528196706370978392839083957382738073865376537581327071306320) = box35120_0_gram39_run24 :=
  run_from_eq row35120Orientation.signs 8 21 0x92a6a253a59652639670639886537653607296706370639876536072528196706370978392839083957382738073865376537581327071306320 box35120_0_gram39_run0_eq (run_from_eq row35120Orientation.signs 8 13 0x92a6a253a596526396706398865376536072967063706398765360725281967063709783928390839573 box35120_0_gram39_run8_eq (run_from_eq row35120Orientation.signs 8 5 0x92a6a253a5965263967063988653765360729670637063987653 box35120_0_gram39_run16_eq (box35120_0_gram39_run24_eq)))

def box35120_0_gram39 : Tree 11 := .close 29 0x92a6a253a59652639670639886537653607296706370639876536072528196706370978392839083957382738073865376537581327071306320
private theorem box35120_0_gram39_checked : box35120_0_gram39.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram38_left = true :=
  Tree.checkToFrom_close_eq box35120_0_gram39_run (by decide +kernel)

private def box35120_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram38_right.bind (run row35120Orientation.signs 8 0x70939076607276217620612060726021218097838073765382717130))).map Grid.toRows)
private def box35120_0_gram40_run0 : Option (Grid 11) := box35120_0_gram40_run0Rows.map Grid.ofRows
private theorem box35120_0_gram40_run0_eq : (box35120_0_gram38_right.bind (run row35120Orientation.signs 8 0x70939076607276217620612060726021218097838073765382717130)) = box35120_0_gram40_run0 := by decide +kernel

private def box35120_0_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram40_run0.bind (run row35120Orientation.signs 6 0x709390766072762176206120))).map Grid.toRows)
private def box35120_0_gram40_run8 : Option (Grid 11) := box35120_0_gram40_run8Rows.map Grid.ofRows
private theorem box35120_0_gram40_run8_eq : (box35120_0_gram40_run0.bind (run row35120Orientation.signs 6 0x709390766072762176206120)) = box35120_0_gram40_run8 := by decide +kernel

private theorem box35120_0_gram40_run : box35120_0_gram38_right.bind (run row35120Orientation.signs 14 0x70939076607276217620612060726021218097838073765382717130) = box35120_0_gram40_run8 :=
  run_from_eq row35120Orientation.signs 8 6 0x70939076607276217620612060726021218097838073765382717130 box35120_0_gram40_run0_eq (box35120_0_gram40_run8_eq)

def box35120_0_gram40 : Tree 11 := .close 14 0x70939076607276217620612060726021218097838073765382717130
private theorem box35120_0_gram40_checked : box35120_0_gram40.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram38_right = true :=
  Tree.checkToFrom_close_eq box35120_0_gram40_run (by decide +kernel)

def box35120_0_gram38 : Tree 11 := .split 11 0x60727653632060727653213063206072758132707130 3 7 (119229662738392) box35120_0_gram39 box35120_0_gram40
private theorem box35120_0_gram38_checked : box35120_0_gram38.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram37_left = true :=
  Tree.checkToFrom_split_eq box35120_0_gram38_run box35120_0_gram38_left_eq box35120_0_gram38_right_eq box35120_0_gram39_checked box35120_0_gram40_checked

private theorem box35120_0_gram41_run : box35120_0_gram37_right.bind (run row35120Orientation.signs 0 0x0) = box35120_0_gram37_right :=
  run_from_zero row35120Orientation.signs 0 box35120_0_gram37_right

private def box35120_0_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram37_right 0 0 3 7 (119229662738392) false).map Grid.toRows)
private def box35120_0_gram41_left : Option (Grid 11) := box35120_0_gram41_leftRows.map Grid.ofRows
private theorem box35120_0_gram41_left_eq : splitChild? row35120Orientation.signs box35120_0_gram37_right 0 0 3 7 (119229662738392) false = box35120_0_gram41_left := by decide +kernel

private def box35120_0_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram37_right 0 0 3 7 (119229662738392) true).map Grid.toRows)
private def box35120_0_gram41_right : Option (Grid 11) := box35120_0_gram41_rightRows.map Grid.ofRows
private theorem box35120_0_gram41_right_eq : splitChild? row35120Orientation.signs box35120_0_gram37_right 0 0 3 7 (119229662738392) true = box35120_0_gram41_right := by decide +kernel

private def box35120_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram41_left.bind (run row35120Orientation.signs 8 0x765363206072765363209783758132707130))).map Grid.toRows)
private def box35120_0_gram42_run0 : Option (Grid 11) := box35120_0_gram42_run0Rows.map Grid.ofRows
private theorem box35120_0_gram42_run0_eq : (box35120_0_gram41_left.bind (run row35120Orientation.signs 8 0x765363206072765363209783758132707130)) = box35120_0_gram42_run0 := by decide +kernel

private def box35120_0_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram42_run0.bind (run row35120Orientation.signs 1 0x7653))).map Grid.toRows)
private def box35120_0_gram42_run8 : Option (Grid 11) := box35120_0_gram42_run8Rows.map Grid.ofRows
private theorem box35120_0_gram42_run8_eq : (box35120_0_gram42_run0.bind (run row35120Orientation.signs 1 0x7653)) = box35120_0_gram42_run8 := by decide +kernel

private theorem box35120_0_gram42_run : box35120_0_gram41_left.bind (run row35120Orientation.signs 9 0x765363206072765363209783758132707130) = box35120_0_gram42_run8 :=
  run_from_eq row35120Orientation.signs 8 1 0x765363206072765363209783758132707130 box35120_0_gram42_run0_eq (box35120_0_gram42_run8_eq)

private def box35120_0_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram42_run8 0 0 0 7 (181641217566152) false).map Grid.toRows)
private def box35120_0_gram42_left : Option (Grid 11) := box35120_0_gram42_leftRows.map Grid.ofRows
private theorem box35120_0_gram42_left_eq : splitChild? row35120Orientation.signs box35120_0_gram42_run8 0 0 0 7 (181641217566152) false = box35120_0_gram42_left := by decide +kernel

private def box35120_0_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram42_run8 0 0 0 7 (181641217566152) true).map Grid.toRows)
private def box35120_0_gram42_right : Option (Grid 11) := box35120_0_gram42_rightRows.map Grid.ofRows
private theorem box35120_0_gram42_right_eq : splitChild? row35120Orientation.signs box35120_0_gram42_run8 0 0 0 7 (181641217566152) true = box35120_0_gram42_right := by decide +kernel

private def box35120_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram42_left.bind (run row35120Orientation.signs 8 0xa184a893a182a362a28163a9a398a194a893a352a59652639670946064a96398765360728632967063206398865376536072967063206398865376536072967063207653607294718271948021806320908395738273527391738073765360727581847132707130))).map Grid.toRows)
private def box35120_0_gram43_run0 : Option (Grid 11) := box35120_0_gram43_run0Rows.map Grid.ofRows
private theorem box35120_0_gram43_run0_eq : (box35120_0_gram42_left.bind (run row35120Orientation.signs 8 0xa184a893a182a362a28163a9a398a194a893a352a59652639670946064a96398765360728632967063206398865376536072967063206398865376536072967063207653607294718271948021806320908395738273527391738073765360727581847132707130)) = box35120_0_gram43_run0 := by decide +kernel

private def box35120_0_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram43_run0.bind (run row35120Orientation.signs 8 0xa184a893a182a362a28163a9a398a194a893a352a59652639670946064a963987653607286329670632063988653765360729670632063988653765360729670632076536072947182719480218063209083957382735273))).map Grid.toRows)
private def box35120_0_gram43_run8 : Option (Grid 11) := box35120_0_gram43_run8Rows.map Grid.ofRows
private theorem box35120_0_gram43_run8_eq : (box35120_0_gram43_run0.bind (run row35120Orientation.signs 8 0xa184a893a182a362a28163a9a398a194a893a352a59652639670946064a963987653607286329670632063988653765360729670632063988653765360729670632076536072947182719480218063209083957382735273)) = box35120_0_gram43_run8 := by decide +kernel

private def box35120_0_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram43_run8.bind (run row35120Orientation.signs 8 0xa184a893a182a362a28163a9a398a194a893a352a59652639670946064a9639876536072863296706320639886537653607296706320639886537653607296706320765360729471))).map Grid.toRows)
private def box35120_0_gram43_run16 : Option (Grid 11) := box35120_0_gram43_run16Rows.map Grid.ofRows
private theorem box35120_0_gram43_run16_eq : (box35120_0_gram43_run8.bind (run row35120Orientation.signs 8 0xa184a893a182a362a28163a9a398a194a893a352a59652639670946064a9639876536072863296706320639886537653607296706320639886537653607296706320765360729471)) = box35120_0_gram43_run16 := by decide +kernel

private def box35120_0_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram43_run16.bind (run row35120Orientation.signs 8 0xa184a893a182a362a28163a9a398a194a893a352a59652639670946064a96398765360728632967063206398865376536072967063206398))).map Grid.toRows)
private def box35120_0_gram43_run24 : Option (Grid 11) := box35120_0_gram43_run24Rows.map Grid.ofRows
private theorem box35120_0_gram43_run24_eq : (box35120_0_gram43_run16.bind (run row35120Orientation.signs 8 0xa184a893a182a362a28163a9a398a194a893a352a59652639670946064a96398765360728632967063206398865376536072967063206398)) = box35120_0_gram43_run24 := by decide +kernel

private def box35120_0_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram43_run24.bind (run row35120Orientation.signs 8 0xa184a893a182a362a28163a9a398a194a893a352a59652639670946064a963987653607286329670))).map Grid.toRows)
private def box35120_0_gram43_run32 : Option (Grid 11) := box35120_0_gram43_run32Rows.map Grid.ofRows
private theorem box35120_0_gram43_run32_eq : (box35120_0_gram43_run24.bind (run row35120Orientation.signs 8 0xa184a893a182a362a28163a9a398a194a893a352a59652639670946064a963987653607286329670)) = box35120_0_gram43_run32 := by decide +kernel

private def box35120_0_gram43_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram43_run32.bind (run row35120Orientation.signs 8 0xa184a893a182a362a28163a9a398a194a893a352a5965263))).map Grid.toRows)
private def box35120_0_gram43_run40 : Option (Grid 11) := box35120_0_gram43_run40Rows.map Grid.ofRows
private theorem box35120_0_gram43_run40_eq : (box35120_0_gram43_run32.bind (run row35120Orientation.signs 8 0xa184a893a182a362a28163a9a398a194a893a352a5965263)) = box35120_0_gram43_run40 := by decide +kernel

private def box35120_0_gram43_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram43_run40.bind (run row35120Orientation.signs 4 0xa184a893a182a362))).map Grid.toRows)
private def box35120_0_gram43_run48 : Option (Grid 11) := box35120_0_gram43_run48Rows.map Grid.ofRows
private theorem box35120_0_gram43_run48_eq : (box35120_0_gram43_run40.bind (run row35120Orientation.signs 4 0xa184a893a182a362)) = box35120_0_gram43_run48 := by decide +kernel

private theorem box35120_0_gram43_run : box35120_0_gram42_left.bind (run row35120Orientation.signs 52 0xa184a893a182a362a28163a9a398a194a893a352a59652639670946064a96398765360728632967063206398865376536072967063206398865376536072967063207653607294718271948021806320908395738273527391738073765360727581847132707130) = box35120_0_gram43_run48 :=
  run_from_eq row35120Orientation.signs 8 44 0xa184a893a182a362a28163a9a398a194a893a352a59652639670946064a96398765360728632967063206398865376536072967063206398865376536072967063207653607294718271948021806320908395738273527391738073765360727581847132707130 box35120_0_gram43_run0_eq (run_from_eq row35120Orientation.signs 8 36 0xa184a893a182a362a28163a9a398a194a893a352a59652639670946064a963987653607286329670632063988653765360729670632063988653765360729670632076536072947182719480218063209083957382735273 box35120_0_gram43_run8_eq (run_from_eq row35120Orientation.signs 8 28 0xa184a893a182a362a28163a9a398a194a893a352a59652639670946064a9639876536072863296706320639886537653607296706320639886537653607296706320765360729471 box35120_0_gram43_run16_eq (run_from_eq row35120Orientation.signs 8 20 0xa184a893a182a362a28163a9a398a194a893a352a59652639670946064a96398765360728632967063206398865376536072967063206398 box35120_0_gram43_run24_eq (run_from_eq row35120Orientation.signs 8 12 0xa184a893a182a362a28163a9a398a194a893a352a59652639670946064a963987653607286329670 box35120_0_gram43_run32_eq (run_from_eq row35120Orientation.signs 8 4 0xa184a893a182a362a28163a9a398a194a893a352a5965263 box35120_0_gram43_run40_eq (box35120_0_gram43_run48_eq))))))

def box35120_0_gram43 : Tree 11 := .close 52 0xa184a893a182a362a28163a9a398a194a893a352a59652639670946064a96398765360728632967063206398865376536072967063206398865376536072967063207653607294718271948021806320908395738273527391738073765360727581847132707130
private theorem box35120_0_gram43_checked : box35120_0_gram43.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram42_left = true :=
  Tree.checkToFrom_close_eq box35120_0_gram43_run (by decide +kernel)

private def box35120_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram42_right.bind (run row35120Orientation.signs 8 0x765360726320908380737653758132707130))).map Grid.toRows)
private def box35120_0_gram44_run0 : Option (Grid 11) := box35120_0_gram44_run0Rows.map Grid.ofRows
private theorem box35120_0_gram44_run0_eq : (box35120_0_gram42_right.bind (run row35120Orientation.signs 8 0x765360726320908380737653758132707130)) = box35120_0_gram44_run0 := by decide +kernel

private def box35120_0_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram44_run0.bind (run row35120Orientation.signs 1 0x7653))).map Grid.toRows)
private def box35120_0_gram44_run8 : Option (Grid 11) := box35120_0_gram44_run8Rows.map Grid.ofRows
private theorem box35120_0_gram44_run8_eq : (box35120_0_gram44_run0.bind (run row35120Orientation.signs 1 0x7653)) = box35120_0_gram44_run8 := by decide +kernel

private theorem box35120_0_gram44_run : box35120_0_gram42_right.bind (run row35120Orientation.signs 9 0x765360726320908380737653758132707130) = box35120_0_gram44_run8 :=
  run_from_eq row35120Orientation.signs 8 1 0x765360726320908380737653758132707130 box35120_0_gram44_run0_eq (box35120_0_gram44_run8_eq)

private def box35120_0_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram44_run8 0 0 3 7 (106660006695400) false).map Grid.toRows)
private def box35120_0_gram44_left : Option (Grid 11) := box35120_0_gram44_leftRows.map Grid.ofRows
private theorem box35120_0_gram44_left_eq : splitChild? row35120Orientation.signs box35120_0_gram44_run8 0 0 3 7 (106660006695400) false = box35120_0_gram44_left := by decide +kernel

private def box35120_0_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram44_run8 0 0 3 7 (106660006695400) true).map Grid.toRows)
private def box35120_0_gram44_right : Option (Grid 11) := box35120_0_gram44_rightRows.map Grid.ofRows
private theorem box35120_0_gram44_right_eq : splitChild? row35120Orientation.signs box35120_0_gram44_run8 0 0 3 7 (106660006695400) true = box35120_0_gram44_right := by decide +kernel

private def box35120_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram44_left.bind (run row35120Orientation.signs 8 0x92a6a274a791428121809685928395738273917386538471))).map Grid.toRows)
private def box35120_0_gram45_run0 : Option (Grid 11) := box35120_0_gram45_run0Rows.map Grid.ofRows
private theorem box35120_0_gram45_run0_eq : (box35120_0_gram44_left.bind (run row35120Orientation.signs 8 0x92a6a274a791428121809685928395738273917386538471)) = box35120_0_gram45_run0 := by decide +kernel

private def box35120_0_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram45_run0.bind (run row35120Orientation.signs 4 0x92a6a274a7914281))).map Grid.toRows)
private def box35120_0_gram45_run8 : Option (Grid 11) := box35120_0_gram45_run8Rows.map Grid.ofRows
private theorem box35120_0_gram45_run8_eq : (box35120_0_gram45_run0.bind (run row35120Orientation.signs 4 0x92a6a274a7914281)) = box35120_0_gram45_run8 := by decide +kernel

private theorem box35120_0_gram45_run : box35120_0_gram44_left.bind (run row35120Orientation.signs 12 0x92a6a274a791428121809685928395738273917386538471) = box35120_0_gram45_run8 :=
  run_from_eq row35120Orientation.signs 8 4 0x92a6a274a791428121809685928395738273917386538471 box35120_0_gram45_run0_eq (box35120_0_gram45_run8_eq)

def box35120_0_gram45 : Tree 11 := .close 12 0x92a6a274a791428121809685928395738273917386538471
private theorem box35120_0_gram45_checked : box35120_0_gram45.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram44_left = true :=
  Tree.checkToFrom_close_eq box35120_0_gram45_run (by decide +kernel)

private def box35120_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram44_right.bind (run row35120Orientation.signs 8 0x92a6a2749283a7914281827391738471967032707130))).map Grid.toRows)
private def box35120_0_gram46_run0 : Option (Grid 11) := box35120_0_gram46_run0Rows.map Grid.ofRows
private theorem box35120_0_gram46_run0_eq : (box35120_0_gram44_right.bind (run row35120Orientation.signs 8 0x92a6a2749283a7914281827391738471967032707130)) = box35120_0_gram46_run0 := by decide +kernel

private def box35120_0_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram46_run0.bind (run row35120Orientation.signs 3 0x92a6a2749283))).map Grid.toRows)
private def box35120_0_gram46_run8 : Option (Grid 11) := box35120_0_gram46_run8Rows.map Grid.ofRows
private theorem box35120_0_gram46_run8_eq : (box35120_0_gram46_run0.bind (run row35120Orientation.signs 3 0x92a6a2749283)) = box35120_0_gram46_run8 := by decide +kernel

private theorem box35120_0_gram46_run : box35120_0_gram44_right.bind (run row35120Orientation.signs 11 0x92a6a2749283a7914281827391738471967032707130) = box35120_0_gram46_run8 :=
  run_from_eq row35120Orientation.signs 8 3 0x92a6a2749283a7914281827391738471967032707130 box35120_0_gram46_run0_eq (box35120_0_gram46_run8_eq)

def box35120_0_gram46 : Tree 11 := .close 11 0x92a6a2749283a7914281827391738471967032707130
private theorem box35120_0_gram46_checked : box35120_0_gram46.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram44_right = true :=
  Tree.checkToFrom_close_eq box35120_0_gram46_run (by decide +kernel)

def box35120_0_gram44 : Tree 11 := .split 9 0x765360726320908380737653758132707130 3 7 (106660006695400) box35120_0_gram45 box35120_0_gram46
private theorem box35120_0_gram44_checked : box35120_0_gram44.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram42_right = true :=
  Tree.checkToFrom_split_eq box35120_0_gram44_run box35120_0_gram44_left_eq box35120_0_gram44_right_eq box35120_0_gram45_checked box35120_0_gram46_checked

def box35120_0_gram42 : Tree 11 := .split 9 0x765363206072765363209783758132707130 0 7 (181641217566152) box35120_0_gram43 box35120_0_gram44
private theorem box35120_0_gram42_checked : box35120_0_gram42.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram41_left = true :=
  Tree.checkToFrom_split_eq box35120_0_gram42_run box35120_0_gram42_left_eq box35120_0_gram42_right_eq box35120_0_gram43_checked box35120_0_gram44_checked

private def box35120_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram41_right.bind (run row35120Orientation.signs 8 0x60727653632097838073758132707130))).map Grid.toRows)
private def box35120_0_gram47_run0 : Option (Grid 11) := box35120_0_gram47_run0Rows.map Grid.ofRows
private theorem box35120_0_gram47_run0_eq : (box35120_0_gram41_right.bind (run row35120Orientation.signs 8 0x60727653632097838073758132707130)) = box35120_0_gram47_run0 := by decide +kernel

private theorem box35120_0_gram47_run : box35120_0_gram41_right.bind (run row35120Orientation.signs 8 0x60727653632097838073758132707130) = box35120_0_gram47_run0 :=
  box35120_0_gram47_run0_eq

private def box35120_0_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram47_run0 0 0 0 7 (181641217566152) false).map Grid.toRows)
private def box35120_0_gram47_left : Option (Grid 11) := box35120_0_gram47_leftRows.map Grid.ofRows
private theorem box35120_0_gram47_left_eq : splitChild? row35120Orientation.signs box35120_0_gram47_run0 0 0 0 7 (181641217566152) false = box35120_0_gram47_left := by decide +kernel

private def box35120_0_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram47_run0 0 0 0 7 (181641217566152) true).map Grid.toRows)
private def box35120_0_gram47_right : Option (Grid 11) := box35120_0_gram47_rightRows.map Grid.ofRows
private theorem box35120_0_gram47_right_eq : splitChild? row35120Orientation.signs box35120_0_gram47_run0 0 0 0 7 (181641217566152) true = box35120_0_gram47_right := by decide +kernel

private def box35120_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram47_left.bind (run row35120Orientation.signs 8 0x91309176907661856072862176216185768281328271862161206072813282712180908391738073765375818271327071306320))).map Grid.toRows)
private def box35120_0_gram48_run0 : Option (Grid 11) := box35120_0_gram48_run0Rows.map Grid.ofRows
private theorem box35120_0_gram48_run0_eq : (box35120_0_gram47_left.bind (run row35120Orientation.signs 8 0x91309176907661856072862176216185768281328271862161206072813282712180908391738073765375818271327071306320)) = box35120_0_gram48_run0 := by decide +kernel

private def box35120_0_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram48_run0.bind (run row35120Orientation.signs 8 0x913091769076618560728621762161857682813282718621612060728132827121809083))).map Grid.toRows)
private def box35120_0_gram48_run8 : Option (Grid 11) := box35120_0_gram48_run8Rows.map Grid.ofRows
private theorem box35120_0_gram48_run8_eq : (box35120_0_gram48_run0.bind (run row35120Orientation.signs 8 0x913091769076618560728621762161857682813282718621612060728132827121809083)) = box35120_0_gram48_run8 := by decide +kernel

private def box35120_0_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram48_run8.bind (run row35120Orientation.signs 8 0x9130917690766185607286217621618576828132))).map Grid.toRows)
private def box35120_0_gram48_run16 : Option (Grid 11) := box35120_0_gram48_run16Rows.map Grid.ofRows
private theorem box35120_0_gram48_run16_eq : (box35120_0_gram48_run8.bind (run row35120Orientation.signs 8 0x9130917690766185607286217621618576828132)) = box35120_0_gram48_run16 := by decide +kernel

private def box35120_0_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram48_run16.bind (run row35120Orientation.signs 2 0x91309176))).map Grid.toRows)
private def box35120_0_gram48_run24 : Option (Grid 11) := box35120_0_gram48_run24Rows.map Grid.ofRows
private theorem box35120_0_gram48_run24_eq : (box35120_0_gram48_run16.bind (run row35120Orientation.signs 2 0x91309176)) = box35120_0_gram48_run24 := by decide +kernel

private theorem box35120_0_gram48_run : box35120_0_gram47_left.bind (run row35120Orientation.signs 26 0x91309176907661856072862176216185768281328271862161206072813282712180908391738073765375818271327071306320) = box35120_0_gram48_run24 :=
  run_from_eq row35120Orientation.signs 8 18 0x91309176907661856072862176216185768281328271862161206072813282712180908391738073765375818271327071306320 box35120_0_gram48_run0_eq (run_from_eq row35120Orientation.signs 8 10 0x913091769076618560728621762161857682813282718621612060728132827121809083 box35120_0_gram48_run8_eq (run_from_eq row35120Orientation.signs 8 2 0x9130917690766185607286217621618576828132 box35120_0_gram48_run16_eq (box35120_0_gram48_run24_eq)))

def box35120_0_gram48 : Tree 11 := .close 26 0x91309176907661856072862176216185768281328271862161206072813282712180908391738073765375818271327071306320
private theorem box35120_0_gram48_checked : box35120_0_gram48.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram47_left = true :=
  Tree.checkToFrom_close_eq box35120_0_gram48_run (by decide +kernel)

private def box35120_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram47_right.bind (run row35120Orientation.signs 8 0x96829283865382712180827132707130))).map Grid.toRows)
private def box35120_0_gram49_run0 : Option (Grid 11) := box35120_0_gram49_run0Rows.map Grid.ofRows
private theorem box35120_0_gram49_run0_eq : (box35120_0_gram47_right.bind (run row35120Orientation.signs 8 0x96829283865382712180827132707130)) = box35120_0_gram49_run0 := by decide +kernel

private theorem box35120_0_gram49_run : box35120_0_gram47_right.bind (run row35120Orientation.signs 8 0x96829283865382712180827132707130) = box35120_0_gram49_run0 :=
  box35120_0_gram49_run0_eq

private def box35120_0_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram49_run0 0 0 3 7 (131799318781384) false).map Grid.toRows)
private def box35120_0_gram49_left : Option (Grid 11) := box35120_0_gram49_leftRows.map Grid.ofRows
private theorem box35120_0_gram49_left_eq : splitChild? row35120Orientation.signs box35120_0_gram49_run0 0 0 3 7 (131799318781384) false = box35120_0_gram49_left := by decide +kernel

private def box35120_0_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram49_run0 0 0 3 7 (131799318781384) true).map Grid.toRows)
private def box35120_0_gram49_right : Option (Grid 11) := box35120_0_gram49_rightRows.map Grid.ofRows
private theorem box35120_0_gram49_right_eq : splitChild? row35120Orientation.signs box35120_0_gram49_run0 0 0 3 7 (131799318781384) true = box35120_0_gram49_right := by decide +kernel

private def box35120_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram49_left.bind (run row35120Orientation.signs 8 0x92a4a2749283a791428194719480918021809783917380738132847132707130))).map Grid.toRows)
private def box35120_0_gram50_run0 : Option (Grid 11) := box35120_0_gram50_run0Rows.map Grid.ofRows
private theorem box35120_0_gram50_run0_eq : (box35120_0_gram49_left.bind (run row35120Orientation.signs 8 0x92a4a2749283a791428194719480918021809783917380738132847132707130)) = box35120_0_gram50_run0 := by decide +kernel

private def box35120_0_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram50_run0.bind (run row35120Orientation.signs 8 0x92a4a2749283a7914281947194809180))).map Grid.toRows)
private def box35120_0_gram50_run8 : Option (Grid 11) := box35120_0_gram50_run8Rows.map Grid.ofRows
private theorem box35120_0_gram50_run8_eq : (box35120_0_gram50_run0.bind (run row35120Orientation.signs 8 0x92a4a2749283a7914281947194809180)) = box35120_0_gram50_run8 := by decide +kernel

private theorem box35120_0_gram50_run : box35120_0_gram49_left.bind (run row35120Orientation.signs 16 0x92a4a2749283a791428194719480918021809783917380738132847132707130) = box35120_0_gram50_run8 :=
  run_from_eq row35120Orientation.signs 8 8 0x92a4a2749283a791428194719480918021809783917380738132847132707130 box35120_0_gram50_run0_eq (box35120_0_gram50_run8_eq)

def box35120_0_gram50 : Tree 11 := .close 16 0x92a4a2749283a791428194719480918021809783917380738132847132707130
private theorem box35120_0_gram50_checked : box35120_0_gram50.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram49_left = true :=
  Tree.checkToFrom_close_eq box35120_0_gram50_run (by decide +kernel)

private def box35120_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram49_right.bind (run row35120Orientation.signs 6 0x92a6a274a791428184719173))).map Grid.toRows)
private def box35120_0_gram51_run0 : Option (Grid 11) := box35120_0_gram51_run0Rows.map Grid.ofRows
private theorem box35120_0_gram51_run0_eq : (box35120_0_gram49_right.bind (run row35120Orientation.signs 6 0x92a6a274a791428184719173)) = box35120_0_gram51_run0 := by decide +kernel

private theorem box35120_0_gram51_run : box35120_0_gram49_right.bind (run row35120Orientation.signs 6 0x92a6a274a791428184719173) = box35120_0_gram51_run0 :=
  box35120_0_gram51_run0_eq

def box35120_0_gram51 : Tree 11 := .close 6 0x92a6a274a791428184719173
private theorem box35120_0_gram51_checked : box35120_0_gram51.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram49_right = true :=
  Tree.checkToFrom_close_eq box35120_0_gram51_run (by decide +kernel)

def box35120_0_gram49 : Tree 11 := .split 8 0x96829283865382712180827132707130 3 7 (131799318781384) box35120_0_gram50 box35120_0_gram51
private theorem box35120_0_gram49_checked : box35120_0_gram49.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram47_right = true :=
  Tree.checkToFrom_split_eq box35120_0_gram49_run box35120_0_gram49_left_eq box35120_0_gram49_right_eq box35120_0_gram50_checked box35120_0_gram51_checked

def box35120_0_gram47 : Tree 11 := .split 8 0x60727653632097838073758132707130 0 7 (181641217566152) box35120_0_gram48 box35120_0_gram49
private theorem box35120_0_gram47_checked : box35120_0_gram47.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram41_right = true :=
  Tree.checkToFrom_split_eq box35120_0_gram47_run box35120_0_gram47_left_eq box35120_0_gram47_right_eq box35120_0_gram48_checked box35120_0_gram49_checked

def box35120_0_gram41 : Tree 11 := .split 0 0x0 3 7 (119229662738392) box35120_0_gram42 box35120_0_gram47
private theorem box35120_0_gram41_checked : box35120_0_gram41.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram37_right = true :=
  Tree.checkToFrom_split_eq box35120_0_gram41_run box35120_0_gram41_left_eq box35120_0_gram41_right_eq box35120_0_gram42_checked box35120_0_gram47_checked

def box35120_0_gram37 : Tree 11 := .split 0 0x0 0 7 (168634836135957) box35120_0_gram38 box35120_0_gram41
private theorem box35120_0_gram37_checked : box35120_0_gram37.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram36_left = true :=
  Tree.checkToFrom_split_eq box35120_0_gram37_run box35120_0_gram37_left_eq box35120_0_gram37_right_eq box35120_0_gram38_checked box35120_0_gram41_checked

private def box35120_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram36_right.bind (run row35120Orientation.signs 1 0x3287))).map Grid.toRows)
private def box35120_0_gram52_run0 : Option (Grid 11) := box35120_0_gram52_run0Rows.map Grid.ofRows
private theorem box35120_0_gram52_run0_eq : (box35120_0_gram36_right.bind (run row35120Orientation.signs 1 0x3287)) = box35120_0_gram52_run0 := by decide +kernel

private theorem box35120_0_gram52_run : box35120_0_gram36_right.bind (run row35120Orientation.signs 1 0x3287) = box35120_0_gram52_run0 :=
  box35120_0_gram52_run0_eq

private def box35120_0_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram52_run0 0 0 0 7 (168634836135957) false).map Grid.toRows)
private def box35120_0_gram52_left : Option (Grid 11) := box35120_0_gram52_leftRows.map Grid.ofRows
private theorem box35120_0_gram52_left_eq : splitChild? row35120Orientation.signs box35120_0_gram52_run0 0 0 0 7 (168634836135957) false = box35120_0_gram52_left := by decide +kernel

private def box35120_0_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram52_run0 0 0 0 7 (168634836135957) true).map Grid.toRows)
private def box35120_0_gram52_right : Option (Grid 11) := box35120_0_gram52_rightRows.map Grid.ofRows
private theorem box35120_0_gram52_right_eq : splitChild? row35120Orientation.signs box35120_0_gram52_run0 0 0 0 7 (168634836135957) true = box35120_0_gram52_right := by decide +kernel

private def box35120_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram52_left.bind (run row35120Orientation.signs 8 0x6072768286216120607276818621612060727681862161206072827121808271213080737130))).map Grid.toRows)
private def box35120_0_gram53_run0 : Option (Grid 11) := box35120_0_gram53_run0Rows.map Grid.ofRows
private theorem box35120_0_gram53_run0_eq : (box35120_0_gram52_left.bind (run row35120Orientation.signs 8 0x6072768286216120607276818621612060727681862161206072827121808271213080737130)) = box35120_0_gram53_run0 := by decide +kernel

private def box35120_0_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram53_run0.bind (run row35120Orientation.signs 8 0x60727682862161206072768186216120607276818621))).map Grid.toRows)
private def box35120_0_gram53_run8 : Option (Grid 11) := box35120_0_gram53_run8Rows.map Grid.ofRows
private theorem box35120_0_gram53_run8_eq : (box35120_0_gram53_run0.bind (run row35120Orientation.signs 8 0x60727682862161206072768186216120607276818621)) = box35120_0_gram53_run8 := by decide +kernel

private def box35120_0_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram53_run8.bind (run row35120Orientation.signs 3 0x607276828621))).map Grid.toRows)
private def box35120_0_gram53_run16 : Option (Grid 11) := box35120_0_gram53_run16Rows.map Grid.ofRows
private theorem box35120_0_gram53_run16_eq : (box35120_0_gram53_run8.bind (run row35120Orientation.signs 3 0x607276828621)) = box35120_0_gram53_run16 := by decide +kernel

private theorem box35120_0_gram53_run : box35120_0_gram52_left.bind (run row35120Orientation.signs 19 0x6072768286216120607276818621612060727681862161206072827121808271213080737130) = box35120_0_gram53_run16 :=
  run_from_eq row35120Orientation.signs 8 11 0x6072768286216120607276818621612060727681862161206072827121808271213080737130 box35120_0_gram53_run0_eq (run_from_eq row35120Orientation.signs 8 3 0x60727682862161206072768186216120607276818621 box35120_0_gram53_run8_eq (box35120_0_gram53_run16_eq))

private def box35120_0_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram53_run16 0 0 3 7 (169508286910362) false).map Grid.toRows)
private def box35120_0_gram53_left : Option (Grid 11) := box35120_0_gram53_leftRows.map Grid.ofRows
private theorem box35120_0_gram53_left_eq : splitChild? row35120Orientation.signs box35120_0_gram53_run16 0 0 3 7 (169508286910362) false = box35120_0_gram53_left := by decide +kernel

private def box35120_0_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram53_run16 0 0 3 7 (169508286910362) true).map Grid.toRows)
private def box35120_0_gram53_right : Option (Grid 11) := box35120_0_gram53_rightRows.map Grid.ofRows
private theorem box35120_0_gram53_right_eq : splitChild? row35120Orientation.signs box35120_0_gram53_run16 0 0 3 7 (169508286910362) true = box35120_0_gram53_right := by decide +kernel

private def box35120_0_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram53_left.bind (run row35120Orientation.signs 8 0x92a6a2749283a7914281827191802180967097838073847132707130))).map Grid.toRows)
private def box35120_0_gram54_run0 : Option (Grid 11) := box35120_0_gram54_run0Rows.map Grid.ofRows
private theorem box35120_0_gram54_run0_eq : (box35120_0_gram53_left.bind (run row35120Orientation.signs 8 0x92a6a2749283a7914281827191802180967097838073847132707130)) = box35120_0_gram54_run0 := by decide +kernel

private def box35120_0_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram54_run0.bind (run row35120Orientation.signs 6 0x92a6a2749283a79142818271))).map Grid.toRows)
private def box35120_0_gram54_run8 : Option (Grid 11) := box35120_0_gram54_run8Rows.map Grid.ofRows
private theorem box35120_0_gram54_run8_eq : (box35120_0_gram54_run0.bind (run row35120Orientation.signs 6 0x92a6a2749283a79142818271)) = box35120_0_gram54_run8 := by decide +kernel

private theorem box35120_0_gram54_run : box35120_0_gram53_left.bind (run row35120Orientation.signs 14 0x92a6a2749283a7914281827191802180967097838073847132707130) = box35120_0_gram54_run8 :=
  run_from_eq row35120Orientation.signs 8 6 0x92a6a2749283a7914281827191802180967097838073847132707130 box35120_0_gram54_run0_eq (box35120_0_gram54_run8_eq)

def box35120_0_gram54 : Tree 11 := .close 14 0x92a6a2749283a7914281827191802180967097838073847132707130
private theorem box35120_0_gram54_checked : box35120_0_gram54.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram53_left = true :=
  Tree.checkToFrom_close_eq box35120_0_gram54_run (by decide +kernel)

private def box35120_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram53_right.bind (run row35120Orientation.signs 8 0x867282717690218097606097978380736072762171306120))).map Grid.toRows)
private def box35120_0_gram55_run0 : Option (Grid 11) := box35120_0_gram55_run0Rows.map Grid.ofRows
private theorem box35120_0_gram55_run0_eq : (box35120_0_gram53_right.bind (run row35120Orientation.signs 8 0x867282717690218097606097978380736072762171306120)) = box35120_0_gram55_run0 := by decide +kernel

private def box35120_0_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram55_run0.bind (run row35120Orientation.signs 4 0x8672827176902180))).map Grid.toRows)
private def box35120_0_gram55_run8 : Option (Grid 11) := box35120_0_gram55_run8Rows.map Grid.ofRows
private theorem box35120_0_gram55_run8_eq : (box35120_0_gram55_run0.bind (run row35120Orientation.signs 4 0x8672827176902180)) = box35120_0_gram55_run8 := by decide +kernel

private theorem box35120_0_gram55_run : box35120_0_gram53_right.bind (run row35120Orientation.signs 12 0x867282717690218097606097978380736072762171306120) = box35120_0_gram55_run8 :=
  run_from_eq row35120Orientation.signs 8 4 0x867282717690218097606097978380736072762171306120 box35120_0_gram55_run0_eq (box35120_0_gram55_run8_eq)

def box35120_0_gram55 : Tree 11 := .close 12 0x867282717690218097606097978380736072762171306120
private theorem box35120_0_gram55_checked : box35120_0_gram55.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram53_right = true :=
  Tree.checkToFrom_close_eq box35120_0_gram55_run (by decide +kernel)

def box35120_0_gram53 : Tree 11 := .split 19 0x6072768286216120607276818621612060727681862161206072827121808271213080737130 3 7 (169508286910362) box35120_0_gram54 box35120_0_gram55
private theorem box35120_0_gram53_checked : box35120_0_gram53.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram52_left = true :=
  Tree.checkToFrom_split_eq box35120_0_gram53_run box35120_0_gram53_left_eq box35120_0_gram53_right_eq box35120_0_gram54_checked box35120_0_gram55_checked

private def box35120_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram52_right.bind (run row35120Orientation.signs 8 0x60727682862161206072768286216120607276828621612060727682862161206072768286216120865382712130632032707130))).map Grid.toRows)
private def box35120_0_gram56_run0 : Option (Grid 11) := box35120_0_gram56_run0Rows.map Grid.ofRows
private theorem box35120_0_gram56_run0_eq : (box35120_0_gram52_right.bind (run row35120Orientation.signs 8 0x60727682862161206072768286216120607276828621612060727682862161206072768286216120865382712130632032707130)) = box35120_0_gram56_run0 := by decide +kernel

private def box35120_0_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram56_run0.bind (run row35120Orientation.signs 8 0x607276828621612060727682862161206072768286216120607276828621612060727682))).map Grid.toRows)
private def box35120_0_gram56_run8 : Option (Grid 11) := box35120_0_gram56_run8Rows.map Grid.ofRows
private theorem box35120_0_gram56_run8_eq : (box35120_0_gram56_run0.bind (run row35120Orientation.signs 8 0x607276828621612060727682862161206072768286216120607276828621612060727682)) = box35120_0_gram56_run8 := by decide +kernel

private def box35120_0_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram56_run8.bind (run row35120Orientation.signs 8 0x6072768286216120607276828621612060727682))).map Grid.toRows)
private def box35120_0_gram56_run16 : Option (Grid 11) := box35120_0_gram56_run16Rows.map Grid.ofRows
private theorem box35120_0_gram56_run16_eq : (box35120_0_gram56_run8.bind (run row35120Orientation.signs 8 0x6072768286216120607276828621612060727682)) = box35120_0_gram56_run16 := by decide +kernel

private def box35120_0_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram56_run16.bind (run row35120Orientation.signs 2 0x60727682))).map Grid.toRows)
private def box35120_0_gram56_run24 : Option (Grid 11) := box35120_0_gram56_run24Rows.map Grid.ofRows
private theorem box35120_0_gram56_run24_eq : (box35120_0_gram56_run16.bind (run row35120Orientation.signs 2 0x60727682)) = box35120_0_gram56_run24 := by decide +kernel

private theorem box35120_0_gram56_run : box35120_0_gram52_right.bind (run row35120Orientation.signs 26 0x60727682862161206072768286216120607276828621612060727682862161206072768286216120865382712130632032707130) = box35120_0_gram56_run24 :=
  run_from_eq row35120Orientation.signs 8 18 0x60727682862161206072768286216120607276828621612060727682862161206072768286216120865382712130632032707130 box35120_0_gram56_run0_eq (run_from_eq row35120Orientation.signs 8 10 0x607276828621612060727682862161206072768286216120607276828621612060727682 box35120_0_gram56_run8_eq (run_from_eq row35120Orientation.signs 8 2 0x6072768286216120607276828621612060727682 box35120_0_gram56_run16_eq (box35120_0_gram56_run24_eq)))

private def box35120_0_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram56_run24 0 0 3 7 (169508286910362) false).map Grid.toRows)
private def box35120_0_gram56_left : Option (Grid 11) := box35120_0_gram56_leftRows.map Grid.ofRows
private theorem box35120_0_gram56_left_eq : splitChild? row35120Orientation.signs box35120_0_gram56_run24 0 0 3 7 (169508286910362) false = box35120_0_gram56_left := by decide +kernel

private def box35120_0_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_0_gram56_run24 0 0 3 7 (169508286910362) true).map Grid.toRows)
private def box35120_0_gram56_right : Option (Grid 11) := box35120_0_gram56_rightRows.map Grid.ofRows
private theorem box35120_0_gram56_right_eq : splitChild? row35120Orientation.signs box35120_0_gram56_run24 0 0 3 7 (169508286910362) true = box35120_0_gram56_right := by decide +kernel

private def box35120_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram56_left.bind (run row35120Orientation.signs 8 0x8076807386726072706276906097908380726072762121309783807332706120))).map Grid.toRows)
private def box35120_0_gram57_run0 : Option (Grid 11) := box35120_0_gram57_run0Rows.map Grid.ofRows
private theorem box35120_0_gram57_run0_eq : (box35120_0_gram56_left.bind (run row35120Orientation.signs 8 0x8076807386726072706276906097908380726072762121309783807332706120)) = box35120_0_gram57_run0 := by decide +kernel

private def box35120_0_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram57_run0.bind (run row35120Orientation.signs 8 0x80768073867260727062769060979083))).map Grid.toRows)
private def box35120_0_gram57_run8 : Option (Grid 11) := box35120_0_gram57_run8Rows.map Grid.ofRows
private theorem box35120_0_gram57_run8_eq : (box35120_0_gram57_run0.bind (run row35120Orientation.signs 8 0x80768073867260727062769060979083)) = box35120_0_gram57_run8 := by decide +kernel

private theorem box35120_0_gram57_run : box35120_0_gram56_left.bind (run row35120Orientation.signs 16 0x8076807386726072706276906097908380726072762121309783807332706120) = box35120_0_gram57_run8 :=
  run_from_eq row35120Orientation.signs 8 8 0x8076807386726072706276906097908380726072762121309783807332706120 box35120_0_gram57_run0_eq (box35120_0_gram57_run8_eq)

def box35120_0_gram57 : Tree 11 := .close 16 0x8076807386726072706276906097908380726072762121309783807332706120
private theorem box35120_0_gram57_checked : box35120_0_gram57.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram56_left = true :=
  Tree.checkToFrom_close_eq box35120_0_gram57_run (by decide +kernel)

private def box35120_0_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram56_right.bind (run row35120Orientation.signs 8 0x9760609797839083807380726072762171306120))).map Grid.toRows)
private def box35120_0_gram58_run0 : Option (Grid 11) := box35120_0_gram58_run0Rows.map Grid.ofRows
private theorem box35120_0_gram58_run0_eq : (box35120_0_gram56_right.bind (run row35120Orientation.signs 8 0x9760609797839083807380726072762171306120)) = box35120_0_gram58_run0 := by decide +kernel

private def box35120_0_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_0_gram58_run0.bind (run row35120Orientation.signs 2 0x97606097))).map Grid.toRows)
private def box35120_0_gram58_run8 : Option (Grid 11) := box35120_0_gram58_run8Rows.map Grid.ofRows
private theorem box35120_0_gram58_run8_eq : (box35120_0_gram58_run0.bind (run row35120Orientation.signs 2 0x97606097)) = box35120_0_gram58_run8 := by decide +kernel

private theorem box35120_0_gram58_run : box35120_0_gram56_right.bind (run row35120Orientation.signs 10 0x9760609797839083807380726072762171306120) = box35120_0_gram58_run8 :=
  run_from_eq row35120Orientation.signs 8 2 0x9760609797839083807380726072762171306120 box35120_0_gram58_run0_eq (box35120_0_gram58_run8_eq)

def box35120_0_gram58 : Tree 11 := .close 10 0x9760609797839083807380726072762171306120
private theorem box35120_0_gram58_checked : box35120_0_gram58.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram56_right = true :=
  Tree.checkToFrom_close_eq box35120_0_gram58_run (by decide +kernel)

def box35120_0_gram56 : Tree 11 := .split 26 0x60727682862161206072768286216120607276828621612060727682862161206072768286216120865382712130632032707130 3 7 (169508286910362) box35120_0_gram57 box35120_0_gram58
private theorem box35120_0_gram56_checked : box35120_0_gram56.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram52_right = true :=
  Tree.checkToFrom_split_eq box35120_0_gram56_run box35120_0_gram56_left_eq box35120_0_gram56_right_eq box35120_0_gram57_checked box35120_0_gram58_checked

def box35120_0_gram52 : Tree 11 := .split 1 0x3287 0 7 (168634836135957) box35120_0_gram53 box35120_0_gram56
private theorem box35120_0_gram52_checked : box35120_0_gram52.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram36_right = true :=
  Tree.checkToFrom_split_eq box35120_0_gram52_run box35120_0_gram52_left_eq box35120_0_gram52_right_eq box35120_0_gram53_checked box35120_0_gram56_checked

def box35120_0_gram36 : Tree 11 := .split 1 0x6072 3 7 (144368974824377) box35120_0_gram37 box35120_0_gram52
private theorem box35120_0_gram36_checked : box35120_0_gram36.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram26_right = true :=
  Tree.checkToFrom_split_eq box35120_0_gram36_run box35120_0_gram36_left_eq box35120_0_gram36_right_eq box35120_0_gram37_checked box35120_0_gram52_checked

def box35120_0_gram26 : Tree 11 := .split 0 0x0 0 7 (142622073275567) box35120_0_gram27 box35120_0_gram36
private theorem box35120_0_gram26_checked : box35120_0_gram26.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box35120_0_gram26_run box35120_0_gram26_left_eq box35120_0_gram26_right_eq box35120_0_gram27_checked box35120_0_gram36_checked

def box35120_0_gram8 : Tree 11 := .split 1 0x6072 3 7 (94090350652408) box35120_0_gram9 box35120_0_gram26
private theorem box35120_0_gram8_checked : box35120_0_gram8.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box35120_0_gram8_run box35120_0_gram8_left_eq box35120_0_gram8_right_eq box35120_0_gram9_checked box35120_0_gram26_checked

def box35120_0_gram0 : Tree 11 := .split 10 0x6320321063859583918354818031503121303210 0 7 (90596547554787) box35120_0_gram1 box35120_0_gram8
private theorem box35120_0_gram0_checked : box35120_0_gram0.checkToFrom row35120Orientation.signs (fun _ => false) box35120_0_start = true :=
  Tree.checkToFrom_split_eq box35120_0_gram0_run box35120_0_gram0_left_eq box35120_0_gram0_right_eq box35120_0_gram1_checked box35120_0_gram8_checked

def box35120_0 : CoherenceTree 11 := .box box35120_0_gram0

theorem box35120_0_checked : box35120_0.withAngles row35120Pattern row35120Orientation.signs row35120Cuts
    (fun _ _ => false) (194217733930352, 194647598996347) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35120Pattern) (s := row35120Orientation.signs) (cuts := row35120Cuts)
    (finish := (fun _ _ => false)) (b := (194217733930352, 194647598996347)) (t := box35120_0_gram0)
    box35120_0_start_eq box35120_0_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
