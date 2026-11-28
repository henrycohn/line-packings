module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18838 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18838_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18838Pattern row18838Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box18838_13_start : Option (Grid 12) := box18838_13_startRows.map Grid.ofRows
private theorem box18838_13_start_eq : (some (angleStart row18838Pattern row18838Cuts (208590549928640, 208959985835573))) = box18838_13_start := by decide +kernel

private def box18838_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_start.bind (run row18838Orientation.signs 13 0x2130321021532130321021532130321092632153326021303210))).map Grid.toRows)
private def box18838_13_gram0_run0 : Option (Grid 12) := box18838_13_gram0_run0Rows.map Grid.ofRows
private theorem box18838_13_gram0_run0_eq : (box18838_13_start.bind (run row18838Orientation.signs 13 0x2130321021532130321021532130321092632153326021303210)) = box18838_13_gram0_run0 := by decide +kernel

private theorem box18838_13_gram0_run : box18838_13_start.bind (run row18838Orientation.signs 13 0x2130321021532130321021532130321092632153326021303210) = box18838_13_gram0_run0 :=
  box18838_13_gram0_run0_eq

private def box18838_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram0_run0 0 0 8 9 (113807947509048) false).map Grid.toRows)
private def box18838_13_gram0_left : Option (Grid 12) := box18838_13_gram0_leftRows.map Grid.ofRows
private theorem box18838_13_gram0_left_eq : splitChild? row18838Orientation.signs box18838_13_gram0_run0 0 0 8 9 (113807947509048) false = box18838_13_gram0_left := by decide +kernel

private def box18838_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram0_run0 0 0 8 9 (113807947509048) true).map Grid.toRows)
private def box18838_13_gram0_right : Option (Grid 12) := box18838_13_gram0_rightRows.map Grid.ofRows
private theorem box18838_13_gram0_right_eq : splitChild? row18838Orientation.signs box18838_13_gram0_run0 0 0 8 9 (113807947509048) true = box18838_13_gram0_right := by decide +kernel

private def box18838_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram0_left.bind (run row18838Orientation.signs 20 0x502121303210a2652153213032102153603221303210215321303210215321303210215321303210))).map Grid.toRows)
private def box18838_13_gram1_run0 : Option (Grid 12) := box18838_13_gram1_run0Rows.map Grid.ofRows
private theorem box18838_13_gram1_run0_eq : (box18838_13_gram0_left.bind (run row18838Orientation.signs 20 0x502121303210a2652153213032102153603221303210215321303210215321303210215321303210)) = box18838_13_gram1_run0 := by decide +kernel

private theorem box18838_13_gram1_run : box18838_13_gram0_left.bind (run row18838Orientation.signs 20 0x502121303210a2652153213032102153603221303210215321303210215321303210215321303210) = box18838_13_gram1_run0 :=
  box18838_13_gram1_run0_eq

private def box18838_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram1_run0 0 0 7 8 (115808682528918) false).map Grid.toRows)
private def box18838_13_gram1_left : Option (Grid 12) := box18838_13_gram1_leftRows.map Grid.ofRows
private theorem box18838_13_gram1_left_eq : splitChild? row18838Orientation.signs box18838_13_gram1_run0 0 0 7 8 (115808682528918) false = box18838_13_gram1_left := by decide +kernel

private def box18838_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram1_run0 0 0 7 8 (115808682528918) true).map Grid.toRows)
private def box18838_13_gram1_right : Option (Grid 12) := box18838_13_gram1_rightRows.map Grid.ofRows
private theorem box18838_13_gram1_right_eq : splitChild? row18838Orientation.signs box18838_13_gram1_run0 0 0 7 8 (115808682528918) true = box18838_13_gram1_right := by decide +kernel

private theorem box18838_13_gram2_run : box18838_13_gram1_left.bind (run row18838Orientation.signs 0 0x0) = box18838_13_gram1_left :=
  run_from_zero row18838Orientation.signs 0 box18838_13_gram1_left

private def box18838_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram1_left 0 0 8 9 (70745119805688) false).map Grid.toRows)
private def box18838_13_gram2_left : Option (Grid 12) := box18838_13_gram2_leftRows.map Grid.ofRows
private theorem box18838_13_gram2_left_eq : splitChild? row18838Orientation.signs box18838_13_gram1_left 0 0 8 9 (70745119805688) false = box18838_13_gram2_left := by decide +kernel

private def box18838_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram1_left 0 0 8 9 (70745119805688) true).map Grid.toRows)
private def box18838_13_gram2_right : Option (Grid 12) := box18838_13_gram2_rightRows.map Grid.ofRows
private theorem box18838_13_gram2_right_eq : splitChild? row18838Orientation.signs box18838_13_gram1_left 0 0 8 9 (70745119805688) true = box18838_13_gram2_right := by decide +kernel

private def box18838_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram2_left.bind (run row18838Orientation.signs 2 0x96846498))).map Grid.toRows)
private def box18838_13_gram3_run0 : Option (Grid 12) := box18838_13_gram3_run0Rows.map Grid.ofRows
private theorem box18838_13_gram3_run0_eq : (box18838_13_gram2_left.bind (run row18838Orientation.signs 2 0x96846498)) = box18838_13_gram3_run0 := by decide +kernel

private theorem box18838_13_gram3_run : box18838_13_gram2_left.bind (run row18838Orientation.signs 2 0x96846498) = box18838_13_gram3_run0 :=
  box18838_13_gram3_run0_eq

def box18838_13_gram3 : Tree 12 := .close 2 0x96846498
private theorem box18838_13_gram3_checked : box18838_13_gram3.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box18838_13_gram3_run (by decide +kernel)

private def box18838_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram2_right.bind (run row18838Orientation.signs 1 0x8296))).map Grid.toRows)
private def box18838_13_gram4_run0 : Option (Grid 12) := box18838_13_gram4_run0Rows.map Grid.ofRows
private theorem box18838_13_gram4_run0_eq : (box18838_13_gram2_right.bind (run row18838Orientation.signs 1 0x8296)) = box18838_13_gram4_run0 := by decide +kernel

private theorem box18838_13_gram4_run : box18838_13_gram2_right.bind (run row18838Orientation.signs 1 0x8296) = box18838_13_gram4_run0 :=
  box18838_13_gram4_run0_eq

private def box18838_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram4_run0 0 0 7 8 (73746222335493) false).map Grid.toRows)
private def box18838_13_gram4_left : Option (Grid 12) := box18838_13_gram4_leftRows.map Grid.ofRows
private theorem box18838_13_gram4_left_eq : splitChild? row18838Orientation.signs box18838_13_gram4_run0 0 0 7 8 (73746222335493) false = box18838_13_gram4_left := by decide +kernel

private def box18838_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram4_run0 0 0 7 8 (73746222335493) true).map Grid.toRows)
private def box18838_13_gram4_right : Option (Grid 12) := box18838_13_gram4_rightRows.map Grid.ofRows
private theorem box18838_13_gram4_right_eq : splitChild? row18838Orientation.signs box18838_13_gram4_run0 0 0 7 8 (73746222335493) true = box18838_13_gram4_right := by decide +kernel

private def box18838_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram4_left.bind (run row18838Orientation.signs 10 0x819791849871918787b37183b387918481748173))).map Grid.toRows)
private def box18838_13_gram5_run0 : Option (Grid 12) := box18838_13_gram5_run0Rows.map Grid.ofRows
private theorem box18838_13_gram5_run0_eq : (box18838_13_gram4_left.bind (run row18838Orientation.signs 10 0x819791849871918787b37183b387918481748173)) = box18838_13_gram5_run0 := by decide +kernel

private theorem box18838_13_gram5_run : box18838_13_gram4_left.bind (run row18838Orientation.signs 10 0x819791849871918787b37183b387918481748173) = box18838_13_gram5_run0 :=
  box18838_13_gram5_run0_eq

def box18838_13_gram5 : Tree 12 := .close 10 0x819791849871918787b37183b387918481748173
private theorem box18838_13_gram5_checked : box18838_13_gram5.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box18838_13_gram5_run (by decide +kernel)

private theorem box18838_13_gram6_run : box18838_13_gram4_right.bind (run row18838Orientation.signs 0 0x0) = box18838_13_gram4_right :=
  run_from_zero row18838Orientation.signs 0 box18838_13_gram4_right

private def box18838_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram4_right 0 0 8 9 (92276533657368) false).map Grid.toRows)
private def box18838_13_gram6_left : Option (Grid 12) := box18838_13_gram6_leftRows.map Grid.ofRows
private theorem box18838_13_gram6_left_eq : splitChild? row18838Orientation.signs box18838_13_gram4_right 0 0 8 9 (92276533657368) false = box18838_13_gram6_left := by decide +kernel

private def box18838_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram4_right 0 0 8 9 (92276533657368) true).map Grid.toRows)
private def box18838_13_gram6_right : Option (Grid 12) := box18838_13_gram6_rightRows.map Grid.ofRows
private theorem box18838_13_gram6_right_eq : splitChild? row18838Orientation.signs box18838_13_gram4_right 0 0 8 9 (92276533657368) true = box18838_13_gram6_right := by decide +kernel

private def box18838_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram6_left.bind (run row18838Orientation.signs 3 0x612060846498))).map Grid.toRows)
private def box18838_13_gram7_run0 : Option (Grid 12) := box18838_13_gram7_run0Rows.map Grid.ofRows
private theorem box18838_13_gram7_run0_eq : (box18838_13_gram6_left.bind (run row18838Orientation.signs 3 0x612060846498)) = box18838_13_gram7_run0 := by decide +kernel

private theorem box18838_13_gram7_run : box18838_13_gram6_left.bind (run row18838Orientation.signs 3 0x612060846498) = box18838_13_gram7_run0 :=
  box18838_13_gram7_run0_eq

private def box18838_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram7_run0 0 0 7 8 (94777452432205) false).map Grid.toRows)
private def box18838_13_gram7_left : Option (Grid 12) := box18838_13_gram7_leftRows.map Grid.ofRows
private theorem box18838_13_gram7_left_eq : splitChild? row18838Orientation.signs box18838_13_gram7_run0 0 0 7 8 (94777452432205) false = box18838_13_gram7_left := by decide +kernel

private def box18838_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram7_run0 0 0 7 8 (94777452432205) true).map Grid.toRows)
private def box18838_13_gram7_right : Option (Grid 12) := box18838_13_gram7_rightRows.map Grid.ofRows
private theorem box18838_13_gram7_right_eq : splitChild? row18838Orientation.signs box18838_13_gram7_run0 0 0 7 8 (94777452432205) true = box18838_13_gram7_right := by decide +kernel

private def box18838_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram7_left.bind (run row18838Orientation.signs 32 0xa19791878196a165918471846184816465326132a7615361326163212130321021636532326121303210a165216365326132213032102163613221306120321021637698618481748173))).map Grid.toRows)
private def box18838_13_gram8_run0 : Option (Grid 12) := box18838_13_gram8_run0Rows.map Grid.ofRows
private theorem box18838_13_gram8_run0_eq : (box18838_13_gram7_left.bind (run row18838Orientation.signs 32 0xa19791878196a165918471846184816465326132a7615361326163212130321021636532326121303210a165216365326132213032102163613221306120321021637698618481748173)) = box18838_13_gram8_run0 := by decide +kernel

private def box18838_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram8_run0.bind (run row18838Orientation.signs 5 0xa19791878196a1659184))).map Grid.toRows)
private def box18838_13_gram8_run32 : Option (Grid 12) := box18838_13_gram8_run32Rows.map Grid.ofRows
private theorem box18838_13_gram8_run32_eq : (box18838_13_gram8_run0.bind (run row18838Orientation.signs 5 0xa19791878196a1659184)) = box18838_13_gram8_run32 := by decide +kernel

private theorem box18838_13_gram8_run : box18838_13_gram7_left.bind (run row18838Orientation.signs 37 0xa19791878196a165918471846184816465326132a7615361326163212130321021636532326121303210a165216365326132213032102163613221306120321021637698618481748173) = box18838_13_gram8_run32 :=
  run_from_eq row18838Orientation.signs 32 5 0xa19791878196a165918471846184816465326132a7615361326163212130321021636532326121303210a165216365326132213032102163613221306120321021637698618481748173 box18838_13_gram8_run0_eq (box18838_13_gram8_run32_eq)

def box18838_13_gram8 : Tree 12 := .close 37 0xa19791878196a165918471846184816465326132a7615361326163212130321021636532326121303210a165216365326132213032102163613221306120321021637698618481748173
private theorem box18838_13_gram8_checked : box18838_13_gram8.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box18838_13_gram8_run (by decide +kernel)

private theorem box18838_13_gram9_run : box18838_13_gram7_right.bind (run row18838Orientation.signs 0 0x0) = box18838_13_gram7_right :=
  run_from_zero row18838Orientation.signs 0 box18838_13_gram7_right

private def box18838_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram7_right 0 0 8 9 (81510826731528) false).map Grid.toRows)
private def box18838_13_gram9_left : Option (Grid 12) := box18838_13_gram9_leftRows.map Grid.ofRows
private theorem box18838_13_gram9_left_eq : splitChild? row18838Orientation.signs box18838_13_gram7_right 0 0 8 9 (81510826731528) false = box18838_13_gram9_left := by decide +kernel

private def box18838_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram7_right 0 0 8 9 (81510826731528) true).map Grid.toRows)
private def box18838_13_gram9_right : Option (Grid 12) := box18838_13_gram9_rightRows.map Grid.ofRows
private theorem box18838_13_gram9_right_eq : splitChild? row18838Orientation.signs box18838_13_gram7_right 0 0 8 9 (81510826731528) true = box18838_13_gram9_right := by decide +kernel

private def box18838_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram9_left.bind (run row18838Orientation.signs 1 0x6498))).map Grid.toRows)
private def box18838_13_gram10_run0 : Option (Grid 12) := box18838_13_gram10_run0Rows.map Grid.ofRows
private theorem box18838_13_gram10_run0_eq : (box18838_13_gram9_left.bind (run row18838Orientation.signs 1 0x6498)) = box18838_13_gram10_run0 := by decide +kernel

private theorem box18838_13_gram10_run : box18838_13_gram9_left.bind (run row18838Orientation.signs 1 0x6498) = box18838_13_gram10_run0 :=
  box18838_13_gram10_run0_eq

private def box18838_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram10_run0 0 0 7 8 (105293067480561) false).map Grid.toRows)
private def box18838_13_gram10_left : Option (Grid 12) := box18838_13_gram10_leftRows.map Grid.ofRows
private theorem box18838_13_gram10_left_eq : splitChild? row18838Orientation.signs box18838_13_gram10_run0 0 0 7 8 (105293067480561) false = box18838_13_gram10_left := by decide +kernel

private def box18838_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram10_run0 0 0 7 8 (105293067480561) true).map Grid.toRows)
private def box18838_13_gram10_right : Option (Grid 12) := box18838_13_gram10_rightRows.map Grid.ofRows
private theorem box18838_13_gram10_right_eq : splitChild? row18838Orientation.signs box18838_13_gram10_run0 0 0 7 8 (105293067480561) true = box18838_13_gram10_right := by decide +kernel

private def box18838_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram10_left.bind (run row18838Orientation.signs 17 0x6321213061203210639893879384608421634031438761848174749843b7b3878173))).map Grid.toRows)
private def box18838_13_gram11_run0 : Option (Grid 12) := box18838_13_gram11_run0Rows.map Grid.ofRows
private theorem box18838_13_gram11_run0_eq : (box18838_13_gram10_left.bind (run row18838Orientation.signs 17 0x6321213061203210639893879384608421634031438761848174749843b7b3878173)) = box18838_13_gram11_run0 := by decide +kernel

private theorem box18838_13_gram11_run : box18838_13_gram10_left.bind (run row18838Orientation.signs 17 0x6321213061203210639893879384608421634031438761848174749843b7b3878173) = box18838_13_gram11_run0 :=
  box18838_13_gram11_run0_eq

def box18838_13_gram11 : Tree 12 := .close 17 0x6321213061203210639893879384608421634031438761848174749843b7b3878173
private theorem box18838_13_gram11_checked : box18838_13_gram11.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box18838_13_gram11_run (by decide +kernel)

private def box18838_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram10_right.bind (run row18838Orientation.signs 5 0xb6a8a8b7a3b7a798b387))).map Grid.toRows)
private def box18838_13_gram12_run0 : Option (Grid 12) := box18838_13_gram12_run0Rows.map Grid.ofRows
private theorem box18838_13_gram12_run0_eq : (box18838_13_gram10_right.bind (run row18838Orientation.signs 5 0xb6a8a8b7a3b7a798b387)) = box18838_13_gram12_run0 := by decide +kernel

private theorem box18838_13_gram12_run : box18838_13_gram10_right.bind (run row18838Orientation.signs 5 0xb6a8a8b7a3b7a798b387) = box18838_13_gram12_run0 :=
  box18838_13_gram12_run0_eq

private def box18838_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram12_run0 0 0 8 9 (76127973268608) false).map Grid.toRows)
private def box18838_13_gram12_left : Option (Grid 12) := box18838_13_gram12_leftRows.map Grid.ofRows
private theorem box18838_13_gram12_left_eq : splitChild? row18838Orientation.signs box18838_13_gram12_run0 0 0 8 9 (76127973268608) false = box18838_13_gram12_left := by decide +kernel

private def box18838_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram12_run0 0 0 8 9 (76127973268608) true).map Grid.toRows)
private def box18838_13_gram12_right : Option (Grid 12) := box18838_13_gram12_rightRows.map Grid.ofRows
private theorem box18838_13_gram12_right_eq : splitChild? row18838Orientation.signs box18838_13_gram12_run0 0 0 8 9 (76127973268608) true = box18838_13_gram12_right := by decide +kernel

private def box18838_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram12_left.bind (run row18838Orientation.signs 18 0x32a993879384926442314387749843b674a9a49892864286a47682a3a25376986498a398))).map Grid.toRows)
private def box18838_13_gram13_run0 : Option (Grid 12) := box18838_13_gram13_run0Rows.map Grid.ofRows
private theorem box18838_13_gram13_run0_eq : (box18838_13_gram12_left.bind (run row18838Orientation.signs 18 0x32a993879384926442314387749843b674a9a49892864286a47682a3a25376986498a398)) = box18838_13_gram13_run0 := by decide +kernel

private theorem box18838_13_gram13_run : box18838_13_gram12_left.bind (run row18838Orientation.signs 18 0x32a993879384926442314387749843b674a9a49892864286a47682a3a25376986498a398) = box18838_13_gram13_run0 :=
  box18838_13_gram13_run0_eq

def box18838_13_gram13 : Tree 12 := .close 18 0x32a993879384926442314387749843b674a9a49892864286a47682a3a25376986498a398
private theorem box18838_13_gram13_checked : box18838_13_gram13.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box18838_13_gram13_run (by decide +kernel)

private def box18838_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram12_right.bind (run row18838Orientation.signs 32 0x60426032423140314321213032104387428660842174403172a8749843878296428692a382a374a993a8a4984398a8b743b68296a47692a37263a25393a8a7987698a398))).map Grid.toRows)
private def box18838_13_gram14_run0 : Option (Grid 12) := box18838_13_gram14_run0Rows.map Grid.ofRows
private theorem box18838_13_gram14_run0_eq : (box18838_13_gram12_right.bind (run row18838Orientation.signs 32 0x60426032423140314321213032104387428660842174403172a8749843878296428692a382a374a993a8a4984398a8b743b68296a47692a37263a25393a8a7987698a398)) = box18838_13_gram14_run0 := by decide +kernel

private def box18838_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram14_run0.bind (run row18838Orientation.signs 2 0x60426032))).map Grid.toRows)
private def box18838_13_gram14_run32 : Option (Grid 12) := box18838_13_gram14_run32Rows.map Grid.ofRows
private theorem box18838_13_gram14_run32_eq : (box18838_13_gram14_run0.bind (run row18838Orientation.signs 2 0x60426032)) = box18838_13_gram14_run32 := by decide +kernel

private theorem box18838_13_gram14_run : box18838_13_gram12_right.bind (run row18838Orientation.signs 34 0x60426032423140314321213032104387428660842174403172a8749843878296428692a382a374a993a8a4984398a8b743b68296a47692a37263a25393a8a7987698a398) = box18838_13_gram14_run32 :=
  run_from_eq row18838Orientation.signs 32 2 0x60426032423140314321213032104387428660842174403172a8749843878296428692a382a374a993a8a4984398a8b743b68296a47692a37263a25393a8a7987698a398 box18838_13_gram14_run0_eq (box18838_13_gram14_run32_eq)

def box18838_13_gram14 : Tree 12 := .close 34 0x60426032423140314321213032104387428660842174403172a8749843878296428692a382a374a993a8a4984398a8b743b68296a47692a37263a25393a8a7987698a398
private theorem box18838_13_gram14_checked : box18838_13_gram14.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box18838_13_gram14_run (by decide +kernel)

def box18838_13_gram12 : Tree 12 := .split 5 0xb6a8a8b7a3b7a798b387 8 9 (76127973268608) box18838_13_gram13 box18838_13_gram14
private theorem box18838_13_gram12_checked : box18838_13_gram12.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box18838_13_gram12_run box18838_13_gram12_left_eq box18838_13_gram12_right_eq box18838_13_gram13_checked box18838_13_gram14_checked

def box18838_13_gram10 : Tree 12 := .split 1 0x6498 7 8 (105293067480561) box18838_13_gram11 box18838_13_gram12
private theorem box18838_13_gram10_checked : box18838_13_gram10.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box18838_13_gram10_run box18838_13_gram10_left_eq box18838_13_gram10_right_eq box18838_13_gram11_checked box18838_13_gram12_checked

private def box18838_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram9_right.bind (run row18838Orientation.signs 6 0x61206084a7986498a3984398))).map Grid.toRows)
private def box18838_13_gram15_run0 : Option (Grid 12) := box18838_13_gram15_run0Rows.map Grid.ofRows
private theorem box18838_13_gram15_run0_eq : (box18838_13_gram9_right.bind (run row18838Orientation.signs 6 0x61206084a7986498a3984398)) = box18838_13_gram15_run0 := by decide +kernel

private theorem box18838_13_gram15_run : box18838_13_gram9_right.bind (run row18838Orientation.signs 6 0x61206084a7986498a3984398) = box18838_13_gram15_run0 :=
  box18838_13_gram15_run0_eq

private def box18838_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram15_run0 0 0 7 8 (105293067480561) false).map Grid.toRows)
private def box18838_13_gram15_left : Option (Grid 12) := box18838_13_gram15_leftRows.map Grid.ofRows
private theorem box18838_13_gram15_left_eq : splitChild? row18838Orientation.signs box18838_13_gram15_run0 0 0 7 8 (105293067480561) false = box18838_13_gram15_left := by decide +kernel

private def box18838_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram15_run0 0 0 7 8 (105293067480561) true).map Grid.toRows)
private def box18838_13_gram15_right : Option (Grid 12) := box18838_13_gram15_rightRows.map Grid.ofRows
private theorem box18838_13_gram15_right_eq : splitChild? row18838Orientation.signs box18838_13_gram15_run0 0 0 7 8 (105293067480561) true = box18838_13_gram15_right := by decide +kernel

private def box18838_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram15_left.bind (run row18838Orientation.signs 32 0x21a9a1979286a1658294918461848174926492a3a2937183a253814393426532423143212130321074a963b8438743b692864286a365817482a32163a253b6436532a43243212130321074a943b682964286a36592a382a32163a2536532a4324321213032108296428692a382a32163a25321303210829692a32163a25361322130612032102163213061203210216360322130612032102163603221306120321021636032213061203210216360322130612032102163b6a893a8a498a8b7a3b7b387618481748173))).map Grid.toRows)
private def box18838_13_gram16_run0 : Option (Grid 12) := box18838_13_gram16_run0Rows.map Grid.ofRows
private theorem box18838_13_gram16_run0_eq : (box18838_13_gram15_left.bind (run row18838Orientation.signs 32 0x21a9a1979286a1658294918461848174926492a3a2937183a253814393426532423143212130321074a963b8438743b692864286a365817482a32163a253b6436532a43243212130321074a943b682964286a36592a382a32163a2536532a4324321213032108296428692a382a32163a25321303210829692a32163a25361322130612032102163213061203210216360322130612032102163603221306120321021636032213061203210216360322130612032102163b6a893a8a498a8b7a3b7b387618481748173)) = box18838_13_gram16_run0 := by decide +kernel

private def box18838_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram16_run0.bind (run row18838Orientation.signs 32 0x21a9a1979286a1658294918461848174926492a3a2937183a253814393426532423143212130321074a963b8438743b692864286a365817482a32163a253b6436532a43243212130321074a943b682964286a36592a382a32163a2536532a4324321213032108296428692a382a32163a25321303210829692a32163a253613221306120321021632130))).map Grid.toRows)
private def box18838_13_gram16_run32 : Option (Grid 12) := box18838_13_gram16_run32Rows.map Grid.ofRows
private theorem box18838_13_gram16_run32_eq : (box18838_13_gram16_run0.bind (run row18838Orientation.signs 32 0x21a9a1979286a1658294918461848174926492a3a2937183a253814393426532423143212130321074a963b8438743b692864286a365817482a32163a253b6436532a43243212130321074a943b682964286a36592a382a32163a2536532a4324321213032108296428692a382a32163a25321303210829692a32163a253613221306120321021632130)) = box18838_13_gram16_run32 := by decide +kernel

private def box18838_13_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram16_run32.bind (run row18838Orientation.signs 32 0x21a9a1979286a1658294918461848174926492a3a2937183a253814393426532423143212130321074a963b8438743b692864286a365817482a32163a253b6436532a432432121303210))).map Grid.toRows)
private def box18838_13_gram16_run64 : Option (Grid 12) := box18838_13_gram16_run64Rows.map Grid.ofRows
private theorem box18838_13_gram16_run64_eq : (box18838_13_gram16_run32.bind (run row18838Orientation.signs 32 0x21a9a1979286a1658294918461848174926492a3a2937183a253814393426532423143212130321074a963b8438743b692864286a365817482a32163a253b6436532a432432121303210)) = box18838_13_gram16_run64 := by decide +kernel

private def box18838_13_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram16_run64.bind (run row18838Orientation.signs 5 0x21a9a1979286a1658294))).map Grid.toRows)
private def box18838_13_gram16_run96 : Option (Grid 12) := box18838_13_gram16_run96Rows.map Grid.ofRows
private theorem box18838_13_gram16_run96_eq : (box18838_13_gram16_run64.bind (run row18838Orientation.signs 5 0x21a9a1979286a1658294)) = box18838_13_gram16_run96 := by decide +kernel

private theorem box18838_13_gram16_run : box18838_13_gram15_left.bind (run row18838Orientation.signs 101 0x21a9a1979286a1658294918461848174926492a3a2937183a253814393426532423143212130321074a963b8438743b692864286a365817482a32163a253b6436532a43243212130321074a943b682964286a36592a382a32163a2536532a4324321213032108296428692a382a32163a25321303210829692a32163a25361322130612032102163213061203210216360322130612032102163603221306120321021636032213061203210216360322130612032102163b6a893a8a498a8b7a3b7b387618481748173) = box18838_13_gram16_run96 :=
  run_from_eq row18838Orientation.signs 32 69 0x21a9a1979286a1658294918461848174926492a3a2937183a253814393426532423143212130321074a963b8438743b692864286a365817482a32163a253b6436532a43243212130321074a943b682964286a36592a382a32163a2536532a4324321213032108296428692a382a32163a25321303210829692a32163a25361322130612032102163213061203210216360322130612032102163603221306120321021636032213061203210216360322130612032102163b6a893a8a498a8b7a3b7b387618481748173 box18838_13_gram16_run0_eq (run_from_eq row18838Orientation.signs 32 37 0x21a9a1979286a1658294918461848174926492a3a2937183a253814393426532423143212130321074a963b8438743b692864286a365817482a32163a253b6436532a43243212130321074a943b682964286a36592a382a32163a2536532a4324321213032108296428692a382a32163a25321303210829692a32163a253613221306120321021632130 box18838_13_gram16_run32_eq (run_from_eq row18838Orientation.signs 32 5 0x21a9a1979286a1658294918461848174926492a3a2937183a253814393426532423143212130321074a963b8438743b692864286a365817482a32163a253b6436532a432432121303210 box18838_13_gram16_run64_eq (box18838_13_gram16_run96_eq)))

def box18838_13_gram16 : Tree 12 := .close 101 0x21a9a1979286a1658294918461848174926492a3a2937183a253814393426532423143212130321074a963b8438743b692864286a365817482a32163a253b6436532a43243212130321074a943b682964286a36592a382a32163a2536532a4324321213032108296428692a382a32163a25321303210829692a32163a25361322130612032102163213061203210216360322130612032102163603221306120321021636032213061203210216360322130612032102163b6a893a8a498a8b7a3b7b387618481748173
private theorem box18838_13_gram16_checked : box18838_13_gram16.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box18838_13_gram16_run (by decide +kernel)

private def box18838_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram15_right.bind (run row18838Orientation.signs 24 0x74327241324142314321213072a832a87298a8b7a3b743b682964296928692a382a3a253b6a893a8a798a8b7a3b7b387))).map Grid.toRows)
private def box18838_13_gram17_run0 : Option (Grid 12) := box18838_13_gram17_run0Rows.map Grid.ofRows
private theorem box18838_13_gram17_run0_eq : (box18838_13_gram15_right.bind (run row18838Orientation.signs 24 0x74327241324142314321213072a832a87298a8b7a3b743b682964296928692a382a3a253b6a893a8a798a8b7a3b7b387)) = box18838_13_gram17_run0 := by decide +kernel

private theorem box18838_13_gram17_run : box18838_13_gram15_right.bind (run row18838Orientation.signs 24 0x74327241324142314321213072a832a87298a8b7a3b743b682964296928692a382a3a253b6a893a8a798a8b7a3b7b387) = box18838_13_gram17_run0 :=
  box18838_13_gram17_run0_eq

def box18838_13_gram17 : Tree 12 := .close 24 0x74327241324142314321213072a832a87298a8b7a3b743b682964296928692a382a3a253b6a893a8a798a8b7a3b7b387
private theorem box18838_13_gram17_checked : box18838_13_gram17.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box18838_13_gram17_run (by decide +kernel)

def box18838_13_gram15 : Tree 12 := .split 6 0x61206084a7986498a3984398 7 8 (105293067480561) box18838_13_gram16 box18838_13_gram17
private theorem box18838_13_gram15_checked : box18838_13_gram15.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box18838_13_gram15_run box18838_13_gram15_left_eq box18838_13_gram15_right_eq box18838_13_gram16_checked box18838_13_gram17_checked

def box18838_13_gram9 : Tree 12 := .split 0 0x0 8 9 (81510826731528) box18838_13_gram10 box18838_13_gram15
private theorem box18838_13_gram9_checked : box18838_13_gram9.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box18838_13_gram9_run box18838_13_gram9_left_eq box18838_13_gram9_right_eq box18838_13_gram10_checked box18838_13_gram15_checked

def box18838_13_gram7 : Tree 12 := .split 3 0x612060846498 7 8 (94777452432205) box18838_13_gram8 box18838_13_gram9
private theorem box18838_13_gram7_checked : box18838_13_gram7.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box18838_13_gram7_run box18838_13_gram7_left_eq box18838_13_gram7_right_eq box18838_13_gram8_checked box18838_13_gram9_checked

private def box18838_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram6_right.bind (run row18838Orientation.signs 5 0x612060846498a3984398))).map Grid.toRows)
private def box18838_13_gram18_run0 : Option (Grid 12) := box18838_13_gram18_run0Rows.map Grid.ofRows
private theorem box18838_13_gram18_run0_eq : (box18838_13_gram6_right.bind (run row18838Orientation.signs 5 0x612060846498a3984398)) = box18838_13_gram18_run0 := by decide +kernel

private theorem box18838_13_gram18_run : box18838_13_gram6_right.bind (run row18838Orientation.signs 5 0x612060846498a3984398) = box18838_13_gram18_run0 :=
  box18838_13_gram18_run0_eq

private def box18838_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram18_run0 0 0 7 8 (94777452432205) false).map Grid.toRows)
private def box18838_13_gram18_left : Option (Grid 12) := box18838_13_gram18_leftRows.map Grid.ofRows
private theorem box18838_13_gram18_left_eq : splitChild? row18838Orientation.signs box18838_13_gram18_run0 0 0 7 8 (94777452432205) false = box18838_13_gram18_left := by decide +kernel

private def box18838_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram18_run0 0 0 7 8 (94777452432205) true).map Grid.toRows)
private def box18838_13_gram18_right : Option (Grid 12) := box18838_13_gram18_rightRows.map Grid.ofRows
private theorem box18838_13_gram18_right_eq : splitChild? row18838Orientation.signs box18838_13_gram18_run0 0 0 7 8 (94777452432205) true = box18838_13_gram18_right := by decide +kernel

private def box18838_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram18_left.bind (run row18838Orientation.signs 10 0x6321213032102163613232102163618481748173))).map Grid.toRows)
private def box18838_13_gram19_run0 : Option (Grid 12) := box18838_13_gram19_run0Rows.map Grid.ofRows
private theorem box18838_13_gram19_run0_eq : (box18838_13_gram18_left.bind (run row18838Orientation.signs 10 0x6321213032102163613232102163618481748173)) = box18838_13_gram19_run0 := by decide +kernel

private theorem box18838_13_gram19_run : box18838_13_gram18_left.bind (run row18838Orientation.signs 10 0x6321213032102163613232102163618481748173) = box18838_13_gram19_run0 :=
  box18838_13_gram19_run0_eq

def box18838_13_gram19 : Tree 12 := .close 10 0x6321213032102163613232102163618481748173
private theorem box18838_13_gram19_checked : box18838_13_gram19.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box18838_13_gram19_run (by decide +kernel)

private def box18838_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram18_right.bind (run row18838Orientation.signs 32 0x1073704371427042703242717241432172402130321042862174704242314031432172a8729843b682964296928692a382a3a253b6a893a8a8b7a3b7a798b387))).map Grid.toRows)
private def box18838_13_gram20_run0 : Option (Grid 12) := box18838_13_gram20_run0Rows.map Grid.ofRows
private theorem box18838_13_gram20_run0_eq : (box18838_13_gram18_right.bind (run row18838Orientation.signs 32 0x1073704371427042703242717241432172402130321042862174704242314031432172a8729843b682964296928692a382a3a253b6a893a8a8b7a3b7a798b387)) = box18838_13_gram20_run0 := by decide +kernel

private theorem box18838_13_gram20_run : box18838_13_gram18_right.bind (run row18838Orientation.signs 32 0x1073704371427042703242717241432172402130321042862174704242314031432172a8729843b682964296928692a382a3a253b6a893a8a8b7a3b7a798b387) = box18838_13_gram20_run0 :=
  box18838_13_gram20_run0_eq

def box18838_13_gram20 : Tree 12 := .close 32 0x1073704371427042703242717241432172402130321042862174704242314031432172a8729843b682964296928692a382a3a253b6a893a8a8b7a3b7a798b387
private theorem box18838_13_gram20_checked : box18838_13_gram20.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box18838_13_gram20_run (by decide +kernel)

def box18838_13_gram18 : Tree 12 := .split 5 0x612060846498a3984398 7 8 (94777452432205) box18838_13_gram19 box18838_13_gram20
private theorem box18838_13_gram18_checked : box18838_13_gram18.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box18838_13_gram18_run box18838_13_gram18_left_eq box18838_13_gram18_right_eq box18838_13_gram19_checked box18838_13_gram20_checked

def box18838_13_gram6 : Tree 12 := .split 0 0x0 8 9 (92276533657368) box18838_13_gram7 box18838_13_gram18
private theorem box18838_13_gram6_checked : box18838_13_gram6.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box18838_13_gram6_run box18838_13_gram6_left_eq box18838_13_gram6_right_eq box18838_13_gram7_checked box18838_13_gram18_checked

def box18838_13_gram4 : Tree 12 := .split 1 0x8296 7 8 (73746222335493) box18838_13_gram5 box18838_13_gram6
private theorem box18838_13_gram4_checked : box18838_13_gram4.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box18838_13_gram4_run box18838_13_gram4_left_eq box18838_13_gram4_right_eq box18838_13_gram5_checked box18838_13_gram6_checked

def box18838_13_gram2 : Tree 12 := .split 0 0x0 8 9 (70745119805688) box18838_13_gram3 box18838_13_gram4
private theorem box18838_13_gram2_checked : box18838_13_gram2.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box18838_13_gram2_run box18838_13_gram2_left_eq box18838_13_gram2_right_eq box18838_13_gram3_checked box18838_13_gram4_checked

private theorem box18838_13_gram21_run : box18838_13_gram1_right.bind (run row18838Orientation.signs 0 0x0) = box18838_13_gram1_right :=
  run_from_zero row18838Orientation.signs 0 box18838_13_gram1_right

private def box18838_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram1_right 0 0 8 9 (70745119805688) false).map Grid.toRows)
private def box18838_13_gram21_left : Option (Grid 12) := box18838_13_gram21_leftRows.map Grid.ofRows
private theorem box18838_13_gram21_left_eq : splitChild? row18838Orientation.signs box18838_13_gram1_right 0 0 8 9 (70745119805688) false = box18838_13_gram21_left := by decide +kernel

private def box18838_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram1_right 0 0 8 9 (70745119805688) true).map Grid.toRows)
private def box18838_13_gram21_right : Option (Grid 12) := box18838_13_gram21_rightRows.map Grid.ofRows
private theorem box18838_13_gram21_right_eq : splitChild? row18838Orientation.signs box18838_13_gram1_right 0 0 8 9 (70745119805688) true = box18838_13_gram21_right := by decide +kernel

private def box18838_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram21_left.bind (run row18838Orientation.signs 2 0x96846498))).map Grid.toRows)
private def box18838_13_gram22_run0 : Option (Grid 12) := box18838_13_gram22_run0Rows.map Grid.ofRows
private theorem box18838_13_gram22_run0_eq : (box18838_13_gram21_left.bind (run row18838Orientation.signs 2 0x96846498)) = box18838_13_gram22_run0 := by decide +kernel

private theorem box18838_13_gram22_run : box18838_13_gram21_left.bind (run row18838Orientation.signs 2 0x96846498) = box18838_13_gram22_run0 :=
  box18838_13_gram22_run0_eq

def box18838_13_gram22 : Tree 12 := .close 2 0x96846498
private theorem box18838_13_gram22_checked : box18838_13_gram22.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box18838_13_gram22_run (by decide +kernel)

private def box18838_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram21_right.bind (run row18838Orientation.signs 1 0xa798))).map Grid.toRows)
private def box18838_13_gram23_run0 : Option (Grid 12) := box18838_13_gram23_run0Rows.map Grid.ofRows
private theorem box18838_13_gram23_run0_eq : (box18838_13_gram21_right.bind (run row18838Orientation.signs 1 0xa798)) = box18838_13_gram23_run0 := by decide +kernel

private theorem box18838_13_gram23_run : box18838_13_gram21_right.bind (run row18838Orientation.signs 1 0xa798) = box18838_13_gram23_run0 :=
  box18838_13_gram23_run0_eq

private def box18838_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram23_run0 0 0 7 8 (157444208052341) false).map Grid.toRows)
private def box18838_13_gram23_left : Option (Grid 12) := box18838_13_gram23_leftRows.map Grid.ofRows
private theorem box18838_13_gram23_left_eq : splitChild? row18838Orientation.signs box18838_13_gram23_run0 0 0 7 8 (157444208052341) false = box18838_13_gram23_left := by decide +kernel

private def box18838_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram23_run0 0 0 7 8 (157444208052341) true).map Grid.toRows)
private def box18838_13_gram23_right : Option (Grid 12) := box18838_13_gram23_rightRows.map Grid.ofRows
private theorem box18838_13_gram23_right_eq : splitChild? row18838Orientation.signs box18838_13_gram23_run0 0 0 7 8 (157444208052341) true = box18838_13_gram23_right := by decide +kernel

private theorem box18838_13_gram24_run : box18838_13_gram23_left.bind (run row18838Orientation.signs 0 0x0) = box18838_13_gram23_left :=
  run_from_zero row18838Orientation.signs 0 box18838_13_gram23_left

private def box18838_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram23_left 0 0 8 9 (92276533657368) false).map Grid.toRows)
private def box18838_13_gram24_left : Option (Grid 12) := box18838_13_gram24_leftRows.map Grid.ofRows
private theorem box18838_13_gram24_left_eq : splitChild? row18838Orientation.signs box18838_13_gram23_left 0 0 8 9 (92276533657368) false = box18838_13_gram24_left := by decide +kernel

private def box18838_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram23_left 0 0 8 9 (92276533657368) true).map Grid.toRows)
private def box18838_13_gram24_right : Option (Grid 12) := box18838_13_gram24_rightRows.map Grid.ofRows
private theorem box18838_13_gram24_right_eq : splitChild? row18838Orientation.signs box18838_13_gram23_left 0 0 8 9 (92276533657368) true = box18838_13_gram24_right := by decide +kernel

private theorem box18838_13_gram25_run : box18838_13_gram24_left.bind (run row18838Orientation.signs 0 0x0) = box18838_13_gram24_left :=
  run_from_zero row18838Orientation.signs 0 box18838_13_gram24_left

private def box18838_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram24_left 0 0 7 8 (136626445290629) false).map Grid.toRows)
private def box18838_13_gram25_left : Option (Grid 12) := box18838_13_gram25_leftRows.map Grid.ofRows
private theorem box18838_13_gram25_left_eq : splitChild? row18838Orientation.signs box18838_13_gram24_left 0 0 7 8 (136626445290629) false = box18838_13_gram25_left := by decide +kernel

private def box18838_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram24_left 0 0 7 8 (136626445290629) true).map Grid.toRows)
private def box18838_13_gram25_right : Option (Grid 12) := box18838_13_gram25_rightRows.map Grid.ofRows
private theorem box18838_13_gram25_right_eq : splitChild? row18838Orientation.signs box18838_13_gram24_left 0 0 7 8 (136626445290629) true = box18838_13_gram25_right := by decide +kernel

private def box18838_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram25_left.bind (run row18838Orientation.signs 5 0xa053b6a8a8b7a3b7b387))).map Grid.toRows)
private def box18838_13_gram26_run0 : Option (Grid 12) := box18838_13_gram26_run0Rows.map Grid.ofRows
private theorem box18838_13_gram26_run0_eq : (box18838_13_gram25_left.bind (run row18838Orientation.signs 5 0xa053b6a8a8b7a3b7b387)) = box18838_13_gram26_run0 := by decide +kernel

private theorem box18838_13_gram26_run : box18838_13_gram25_left.bind (run row18838Orientation.signs 5 0xa053b6a8a8b7a3b7b387) = box18838_13_gram26_run0 :=
  box18838_13_gram26_run0_eq

private def box18838_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram26_run0 0 0 8 9 (81510826731528) false).map Grid.toRows)
private def box18838_13_gram26_left : Option (Grid 12) := box18838_13_gram26_leftRows.map Grid.ofRows
private theorem box18838_13_gram26_left_eq : splitChild? row18838Orientation.signs box18838_13_gram26_run0 0 0 8 9 (81510826731528) false = box18838_13_gram26_left := by decide +kernel

private def box18838_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram26_run0 0 0 8 9 (81510826731528) true).map Grid.toRows)
private def box18838_13_gram26_right : Option (Grid 12) := box18838_13_gram26_rightRows.map Grid.ofRows
private theorem box18838_13_gram26_right_eq : splitChild? row18838Orientation.signs box18838_13_gram26_run0 0 0 8 9 (81510826731528) true = box18838_13_gram26_right := by decide +kernel

private def box18838_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram26_left.bind (run row18838Orientation.signs 13 0xa062608442314031439843b64286a476a25393a876986498a398))).map Grid.toRows)
private def box18838_13_gram27_run0 : Option (Grid 12) := box18838_13_gram27_run0Rows.map Grid.ofRows
private theorem box18838_13_gram27_run0_eq : (box18838_13_gram26_left.bind (run row18838Orientation.signs 13 0xa062608442314031439843b64286a476a25393a876986498a398)) = box18838_13_gram27_run0 := by decide +kernel

private theorem box18838_13_gram27_run : box18838_13_gram26_left.bind (run row18838Orientation.signs 13 0xa062608442314031439843b64286a476a25393a876986498a398) = box18838_13_gram27_run0 :=
  box18838_13_gram27_run0_eq

private def box18838_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram27_run0 0 0 7 8 (126217563909773) false).map Grid.toRows)
private def box18838_13_gram27_left : Option (Grid 12) := box18838_13_gram27_leftRows.map Grid.ofRows
private theorem box18838_13_gram27_left_eq : splitChild? row18838Orientation.signs box18838_13_gram27_run0 0 0 7 8 (126217563909773) false = box18838_13_gram27_left := by decide +kernel

private def box18838_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_13_gram27_run0 0 0 7 8 (126217563909773) true).map Grid.toRows)
private def box18838_13_gram27_right : Option (Grid 12) := box18838_13_gram27_rightRows.map Grid.ofRows
private theorem box18838_13_gram27_right_eq : splitChild? row18838Orientation.signs box18838_13_gram27_run0 0 0 7 8 (126217563909773) true = box18838_13_gram27_right := by decide +kernel

private def box18838_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram27_left.bind (run row18838Orientation.signs 32 0xa653536265326320321060842174718380738143704240314321724072a84398729882964296928665a392a382a3a253403174a993a870a8a498a8b7a3b743b7b387))).map Grid.toRows)
private def box18838_13_gram28_run0 : Option (Grid 12) := box18838_13_gram28_run0Rows.map Grid.ofRows
private theorem box18838_13_gram28_run0_eq : (box18838_13_gram27_left.bind (run row18838Orientation.signs 32 0xa653536265326320321060842174718380738143704240314321724072a84398729882964296928665a392a382a3a253403174a993a870a8a498a8b7a3b743b7b387)) = box18838_13_gram28_run0 := by decide +kernel

private def box18838_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram28_run0.bind (run row18838Orientation.signs 1 0xa653))).map Grid.toRows)
private def box18838_13_gram28_run32 : Option (Grid 12) := box18838_13_gram28_run32Rows.map Grid.ofRows
private theorem box18838_13_gram28_run32_eq : (box18838_13_gram28_run0.bind (run row18838Orientation.signs 1 0xa653)) = box18838_13_gram28_run32 := by decide +kernel

private theorem box18838_13_gram28_run : box18838_13_gram27_left.bind (run row18838Orientation.signs 33 0xa653536265326320321060842174718380738143704240314321724072a84398729882964296928665a392a382a3a253403174a993a870a8a498a8b7a3b743b7b387) = box18838_13_gram28_run32 :=
  run_from_eq row18838Orientation.signs 32 1 0xa653536265326320321060842174718380738143704240314321724072a84398729882964296928665a392a382a3a253403174a993a870a8a498a8b7a3b743b7b387 box18838_13_gram28_run0_eq (box18838_13_gram28_run32_eq)

def box18838_13_gram28 : Tree 12 := .close 33 0xa653536265326320321060842174718380738143704240314321724072a84398729882964296928665a392a382a3a253403174a993a870a8a498a8b7a3b743b7b387
private theorem box18838_13_gram28_checked : box18838_13_gram28.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box18838_13_gram28_run (by decide +kernel)

private def box18838_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram27_right.bind (run row18838Orientation.signs 11 0x32a9928682a3a25393a8a398a3b793b7a897b987b387))).map Grid.toRows)
private def box18838_13_gram29_run0 : Option (Grid 12) := box18838_13_gram29_run0Rows.map Grid.ofRows
private theorem box18838_13_gram29_run0_eq : (box18838_13_gram27_right.bind (run row18838Orientation.signs 11 0x32a9928682a3a25393a8a398a3b793b7a897b987b387)) = box18838_13_gram29_run0 := by decide +kernel

private theorem box18838_13_gram29_run : box18838_13_gram27_right.bind (run row18838Orientation.signs 11 0x32a9928682a3a25393a8a398a3b793b7a897b987b387) = box18838_13_gram29_run0 :=
  box18838_13_gram29_run0_eq

def box18838_13_gram29 : Tree 12 := .close 11 0x32a9928682a3a25393a8a398a3b793b7a897b987b387
private theorem box18838_13_gram29_checked : box18838_13_gram29.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box18838_13_gram29_run (by decide +kernel)

def box18838_13_gram27 : Tree 12 := .split 13 0xa062608442314031439843b64286a476a25393a876986498a398 7 8 (126217563909773) box18838_13_gram28 box18838_13_gram29
private theorem box18838_13_gram27_checked : box18838_13_gram27.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box18838_13_gram27_run box18838_13_gram27_left_eq box18838_13_gram27_right_eq box18838_13_gram28_checked box18838_13_gram29_checked

private def box18838_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram26_right.bind (run row18838Orientation.signs 12 0x312032a8a8b7a3b7829692a382a3a25393a8a798a398a897))).map Grid.toRows)
private def box18838_13_gram30_run0 : Option (Grid 12) := box18838_13_gram30_run0Rows.map Grid.ofRows
private theorem box18838_13_gram30_run0_eq : (box18838_13_gram26_right.bind (run row18838Orientation.signs 12 0x312032a8a8b7a3b7829692a382a3a25393a8a798a398a897)) = box18838_13_gram30_run0 := by decide +kernel

private theorem box18838_13_gram30_run : box18838_13_gram26_right.bind (run row18838Orientation.signs 12 0x312032a8a8b7a3b7829692a382a3a25393a8a798a398a897) = box18838_13_gram30_run0 :=
  box18838_13_gram30_run0_eq

def box18838_13_gram30 : Tree 12 := .close 12 0x312032a8a8b7a3b7829692a382a3a25393a8a798a398a897
private theorem box18838_13_gram30_checked : box18838_13_gram30.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box18838_13_gram30_run (by decide +kernel)

def box18838_13_gram26 : Tree 12 := .split 5 0xa053b6a8a8b7a3b7b387 8 9 (81510826731528) box18838_13_gram27 box18838_13_gram30
private theorem box18838_13_gram26_checked : box18838_13_gram26.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box18838_13_gram26_run box18838_13_gram26_left_eq box18838_13_gram26_right_eq box18838_13_gram27_checked box18838_13_gram30_checked

private def box18838_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram25_right.bind (run row18838Orientation.signs 1 0x9087))).map Grid.toRows)
private def box18838_13_gram31_run0 : Option (Grid 12) := box18838_13_gram31_run0Rows.map Grid.ofRows
private theorem box18838_13_gram31_run0_eq : (box18838_13_gram25_right.bind (run row18838Orientation.signs 1 0x9087)) = box18838_13_gram31_run0 := by decide +kernel

private theorem box18838_13_gram31_run : box18838_13_gram25_right.bind (run row18838Orientation.signs 1 0x9087) = box18838_13_gram31_run0 :=
  box18838_13_gram31_run0_eq

def box18838_13_gram31 : Tree 12 := .close 1 0x9087
private theorem box18838_13_gram31_checked : box18838_13_gram31.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box18838_13_gram31_run (by decide +kernel)

def box18838_13_gram25 : Tree 12 := .split 0 0x0 7 8 (136626445290629) box18838_13_gram26 box18838_13_gram31
private theorem box18838_13_gram25_checked : box18838_13_gram25.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box18838_13_gram25_run box18838_13_gram25_left_eq box18838_13_gram25_right_eq box18838_13_gram26_checked box18838_13_gram31_checked

private def box18838_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram24_right.bind (run row18838Orientation.signs 1 0x9087))).map Grid.toRows)
private def box18838_13_gram32_run0 : Option (Grid 12) := box18838_13_gram32_run0Rows.map Grid.ofRows
private theorem box18838_13_gram32_run0_eq : (box18838_13_gram24_right.bind (run row18838Orientation.signs 1 0x9087)) = box18838_13_gram32_run0 := by decide +kernel

private theorem box18838_13_gram32_run : box18838_13_gram24_right.bind (run row18838Orientation.signs 1 0x9087) = box18838_13_gram32_run0 :=
  box18838_13_gram32_run0_eq

def box18838_13_gram32 : Tree 12 := .close 1 0x9087
private theorem box18838_13_gram32_checked : box18838_13_gram32.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box18838_13_gram32_run (by decide +kernel)

def box18838_13_gram24 : Tree 12 := .split 0 0x0 8 9 (92276533657368) box18838_13_gram25 box18838_13_gram32
private theorem box18838_13_gram24_checked : box18838_13_gram24.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box18838_13_gram24_run box18838_13_gram24_left_eq box18838_13_gram24_right_eq box18838_13_gram25_checked box18838_13_gram32_checked

private def box18838_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram23_right.bind (run row18838Orientation.signs 2 0x84767684))).map Grid.toRows)
private def box18838_13_gram33_run0 : Option (Grid 12) := box18838_13_gram33_run0Rows.map Grid.ofRows
private theorem box18838_13_gram33_run0_eq : (box18838_13_gram23_right.bind (run row18838Orientation.signs 2 0x84767684)) = box18838_13_gram33_run0 := by decide +kernel

private theorem box18838_13_gram33_run : box18838_13_gram23_right.bind (run row18838Orientation.signs 2 0x84767684) = box18838_13_gram33_run0 :=
  box18838_13_gram33_run0_eq

def box18838_13_gram33 : Tree 12 := .close 2 0x84767684
private theorem box18838_13_gram33_checked : box18838_13_gram33.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box18838_13_gram33_run (by decide +kernel)

def box18838_13_gram23 : Tree 12 := .split 1 0xa798 7 8 (157444208052341) box18838_13_gram24 box18838_13_gram33
private theorem box18838_13_gram23_checked : box18838_13_gram23.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box18838_13_gram23_run box18838_13_gram23_left_eq box18838_13_gram23_right_eq box18838_13_gram24_checked box18838_13_gram33_checked

def box18838_13_gram21 : Tree 12 := .split 0 0x0 8 9 (70745119805688) box18838_13_gram22 box18838_13_gram23
private theorem box18838_13_gram21_checked : box18838_13_gram21.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box18838_13_gram21_run box18838_13_gram21_left_eq box18838_13_gram21_right_eq box18838_13_gram22_checked box18838_13_gram23_checked

def box18838_13_gram1 : Tree 12 := .split 20 0x502121303210a2652153213032102153603221303210215321303210215321303210215321303210 7 8 (115808682528918) box18838_13_gram2 box18838_13_gram21
private theorem box18838_13_gram1_checked : box18838_13_gram1.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box18838_13_gram1_run box18838_13_gram1_left_eq box18838_13_gram1_right_eq box18838_13_gram2_checked box18838_13_gram21_checked

private def box18838_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram0_right.bind (run row18838Orientation.signs 32 0x92312130321032a8829692869284918482a32193a253819242312130321043b68296429691842193819292304210b6a893a882969286918482a3a893819292302130321093a882969286918482a3a8938193a253215392302130321093a8a89321532130321093a86498908498a3a893215321303210a3b7a265a798b398a39893869083215321303210))).map Grid.toRows)
private def box18838_13_gram34_run0 : Option (Grid 12) := box18838_13_gram34_run0Rows.map Grid.ofRows
private theorem box18838_13_gram34_run0_eq : (box18838_13_gram0_right.bind (run row18838Orientation.signs 32 0x92312130321032a8829692869284918482a32193a253819242312130321043b68296429691842193819292304210b6a893a882969286918482a3a893819292302130321093a882969286918482a3a8938193a253215392302130321093a8a89321532130321093a86498908498a3a893215321303210a3b7a265a798b398a39893869083215321303210)) = box18838_13_gram34_run0 := by decide +kernel

private def box18838_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram34_run0.bind (run row18838Orientation.signs 32 0x92312130321032a8829692869284918482a32193a253819242312130321043b68296429691842193819292304210b6a893a882969286918482a3a893819292302130321093a882969286))).map Grid.toRows)
private def box18838_13_gram34_run32 : Option (Grid 12) := box18838_13_gram34_run32Rows.map Grid.ofRows
private theorem box18838_13_gram34_run32_eq : (box18838_13_gram34_run0.bind (run row18838Orientation.signs 32 0x92312130321032a8829692869284918482a32193a253819242312130321043b68296429691842193819292304210b6a893a882969286918482a3a893819292302130321093a882969286)) = box18838_13_gram34_run32 := by decide +kernel

private def box18838_13_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_13_gram34_run32.bind (run row18838Orientation.signs 5 0x92312130321032a88296))).map Grid.toRows)
private def box18838_13_gram34_run64 : Option (Grid 12) := box18838_13_gram34_run64Rows.map Grid.ofRows
private theorem box18838_13_gram34_run64_eq : (box18838_13_gram34_run32.bind (run row18838Orientation.signs 5 0x92312130321032a88296)) = box18838_13_gram34_run64 := by decide +kernel

private theorem box18838_13_gram34_run : box18838_13_gram0_right.bind (run row18838Orientation.signs 69 0x92312130321032a8829692869284918482a32193a253819242312130321043b68296429691842193819292304210b6a893a882969286918482a3a893819292302130321093a882969286918482a3a8938193a253215392302130321093a8a89321532130321093a86498908498a3a893215321303210a3b7a265a798b398a39893869083215321303210) = box18838_13_gram34_run64 :=
  run_from_eq row18838Orientation.signs 32 37 0x92312130321032a8829692869284918482a32193a253819242312130321043b68296429691842193819292304210b6a893a882969286918482a3a893819292302130321093a882969286918482a3a8938193a253215392302130321093a8a89321532130321093a86498908498a3a893215321303210a3b7a265a798b398a39893869083215321303210 box18838_13_gram34_run0_eq (run_from_eq row18838Orientation.signs 32 5 0x92312130321032a8829692869284918482a32193a253819242312130321043b68296429691842193819292304210b6a893a882969286918482a3a893819292302130321093a882969286 box18838_13_gram34_run32_eq (box18838_13_gram34_run64_eq))

def box18838_13_gram34 : Tree 12 := .close 69 0x92312130321032a8829692869284918482a32193a253819242312130321043b68296429691842193819292304210b6a893a882969286918482a3a893819292302130321093a882969286918482a3a8938193a253215392302130321093a8a89321532130321093a86498908498a3a893215321303210a3b7a265a798b398a39893869083215321303210
private theorem box18838_13_gram34_checked : box18838_13_gram34.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box18838_13_gram34_run (by decide +kernel)

def box18838_13_gram0 : Tree 12 := .split 13 0x2130321021532130321021532130321092632153326021303210 8 9 (113807947509048) box18838_13_gram1 box18838_13_gram34
private theorem box18838_13_gram0_checked : box18838_13_gram0.checkToFrom row18838Orientation.signs (fun _ => false) box18838_13_start = true :=
  Tree.checkToFrom_split_eq box18838_13_gram0_run box18838_13_gram0_left_eq box18838_13_gram0_right_eq box18838_13_gram1_checked box18838_13_gram34_checked

def box18838_13 : CoherenceTree 12 := .box box18838_13_gram0

theorem box18838_13_checked : box18838_13.withAngles row18838Pattern row18838Orientation.signs row18838Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18838Pattern) (s := row18838Orientation.signs) (cuts := row18838Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box18838_13_gram0)
    box18838_13_start_eq box18838_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
