module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 34449 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box34449_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row34449Pattern row34449Cuts (199805979788291, 200235844854287)))).map Grid.toRows)
private def box34449_13_start : Option (Grid 11) := box34449_13_startRows.map Grid.ofRows
private theorem box34449_13_start_eq : (some (angleStart row34449Pattern row34449Cuts (199805979788291, 200235844854287))) = box34449_13_start := by decide +kernel

private def box34449_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_start.bind (run row34449Orientation.signs 4 0x3270703260313270))).map Grid.toRows)
private def box34449_13_gram0_run0 : Option (Grid 11) := box34449_13_gram0_run0Rows.map Grid.ofRows
private theorem box34449_13_gram0_run0_eq : (box34449_13_start.bind (run row34449Orientation.signs 4 0x3270703260313270)) = box34449_13_gram0_run0 := by decide +kernel

private theorem box34449_13_gram0_run : box34449_13_start.bind (run row34449Orientation.signs 4 0x3270703260313270) = box34449_13_gram0_run0 :=
  box34449_13_gram0_run0_eq

private def box34449_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram0_run0 0 0 1 9 (101213395657588) false).map Grid.toRows)
private def box34449_13_gram0_left : Option (Grid 11) := box34449_13_gram0_leftRows.map Grid.ofRows
private theorem box34449_13_gram0_left_eq : splitChild? row34449Orientation.signs box34449_13_gram0_run0 0 0 1 9 (101213395657588) false = box34449_13_gram0_left := by decide +kernel

private def box34449_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram0_run0 0 0 1 9 (101213395657588) true).map Grid.toRows)
private def box34449_13_gram0_right : Option (Grid 11) := box34449_13_gram0_rightRows.map Grid.ofRows
private theorem box34449_13_gram0_right_eq : splitChild? row34449Orientation.signs box34449_13_gram0_run0 0 0 1 9 (101213395657588) true = box34449_13_gram0_right := by decide +kernel

private theorem box34449_13_gram1_run : box34449_13_gram0_left.bind (run row34449Orientation.signs 0 0x0) = box34449_13_gram0_left :=
  run_from_zero row34449Orientation.signs 0 box34449_13_gram0_left

private def box34449_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram0_left 0 0 3 9 (-101213395657589) false).map Grid.toRows)
private def box34449_13_gram1_left : Option (Grid 11) := box34449_13_gram1_leftRows.map Grid.ofRows
private theorem box34449_13_gram1_left_eq : splitChild? row34449Orientation.signs box34449_13_gram0_left 0 0 3 9 (-101213395657589) false = box34449_13_gram1_left := by decide +kernel

private def box34449_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram0_left 0 0 3 9 (-101213395657589) true).map Grid.toRows)
private def box34449_13_gram1_right : Option (Grid 11) := box34449_13_gram1_rightRows.map Grid.ofRows
private theorem box34449_13_gram1_right_eq : splitChild? row34449Orientation.signs box34449_13_gram0_left 0 0 3 9 (-101213395657589) true = box34449_13_gram1_right := by decide +kernel

private def box34449_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram1_left.bind (run row34449Orientation.signs 2 0xa9539043))).map Grid.toRows)
private def box34449_13_gram2_run0 : Option (Grid 11) := box34449_13_gram2_run0Rows.map Grid.ofRows
private theorem box34449_13_gram2_run0_eq : (box34449_13_gram1_left.bind (run row34449Orientation.signs 2 0xa9539043)) = box34449_13_gram2_run0 := by decide +kernel

private theorem box34449_13_gram2_run : box34449_13_gram1_left.bind (run row34449Orientation.signs 2 0xa9539043) = box34449_13_gram2_run0 :=
  box34449_13_gram2_run0_eq

private def box34449_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram2_run0 0 0 1 9 (51702171059239) false).map Grid.toRows)
private def box34449_13_gram2_left : Option (Grid 11) := box34449_13_gram2_leftRows.map Grid.ofRows
private theorem box34449_13_gram2_left_eq : splitChild? row34449Orientation.signs box34449_13_gram2_run0 0 0 1 9 (51702171059239) false = box34449_13_gram2_left := by decide +kernel

private def box34449_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram2_run0 0 0 1 9 (51702171059239) true).map Grid.toRows)
private def box34449_13_gram2_right : Option (Grid 11) := box34449_13_gram2_rightRows.map Grid.ofRows
private theorem box34449_13_gram2_right_eq : splitChild? row34449Orientation.signs box34449_13_gram2_run0 0 0 1 9 (51702171059239) true = box34449_13_gram2_right := by decide +kernel

private theorem box34449_13_gram3_run : box34449_13_gram2_left.bind (run row34449Orientation.signs 0 0x0) = box34449_13_gram2_left :=
  run_from_zero row34449Orientation.signs 0 box34449_13_gram2_left

private def box34449_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram2_left 0 0 3 9 (-147867152124729) false).map Grid.toRows)
private def box34449_13_gram3_left : Option (Grid 11) := box34449_13_gram3_leftRows.map Grid.ofRows
private theorem box34449_13_gram3_left_eq : splitChild? row34449Orientation.signs box34449_13_gram2_left 0 0 3 9 (-147867152124729) false = box34449_13_gram3_left := by decide +kernel

private def box34449_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram2_left 0 0 3 9 (-147867152124729) true).map Grid.toRows)
private def box34449_13_gram3_right : Option (Grid 11) := box34449_13_gram3_rightRows.map Grid.ofRows
private theorem box34449_13_gram3_right_eq : splitChild? row34449Orientation.signs box34449_13_gram2_left 0 0 3 9 (-147867152124729) true = box34449_13_gram3_right := by decide +kernel

private def box34449_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram3_left.bind (run row34449Orientation.signs 1 0x7398))).map Grid.toRows)
private def box34449_13_gram4_run0 : Option (Grid 11) := box34449_13_gram4_run0Rows.map Grid.ofRows
private theorem box34449_13_gram4_run0_eq : (box34449_13_gram3_left.bind (run row34449Orientation.signs 1 0x7398)) = box34449_13_gram4_run0 := by decide +kernel

private theorem box34449_13_gram4_run : box34449_13_gram3_left.bind (run row34449Orientation.signs 1 0x7398) = box34449_13_gram4_run0 :=
  box34449_13_gram4_run0_eq

def box34449_13_gram4 : Tree 11 := .close 1 0x7398
private theorem box34449_13_gram4_checked : box34449_13_gram4.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box34449_13_gram4_run (by decide +kernel)

private def box34449_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram3_right.bind (run row34449Orientation.signs 1 0x8793))).map Grid.toRows)
private def box34449_13_gram5_run0 : Option (Grid 11) := box34449_13_gram5_run0Rows.map Grid.ofRows
private theorem box34449_13_gram5_run0_eq : (box34449_13_gram3_right.bind (run row34449Orientation.signs 1 0x8793)) = box34449_13_gram5_run0 := by decide +kernel

private theorem box34449_13_gram5_run : box34449_13_gram3_right.bind (run row34449Orientation.signs 1 0x8793) = box34449_13_gram5_run0 :=
  box34449_13_gram5_run0_eq

private def box34449_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram5_run0 0 0 1 9 (26946558760064) false).map Grid.toRows)
private def box34449_13_gram5_left : Option (Grid 11) := box34449_13_gram5_leftRows.map Grid.ofRows
private theorem box34449_13_gram5_left_eq : splitChild? row34449Orientation.signs box34449_13_gram5_run0 0 0 1 9 (26946558760064) false = box34449_13_gram5_left := by decide +kernel

private def box34449_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram5_run0 0 0 1 9 (26946558760064) true).map Grid.toRows)
private def box34449_13_gram5_right : Option (Grid 11) := box34449_13_gram5_rightRows.map Grid.ofRows
private theorem box34449_13_gram5_right_eq : splitChild? row34449Orientation.signs box34449_13_gram5_run0 0 0 1 9 (26946558760064) true = box34449_13_gram5_right := by decide +kernel

private def box34449_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram5_left.bind (run row34449Orientation.signs 8 0xa398879176919681a951a16571948691965196419431))).map Grid.toRows)
private def box34449_13_gram6_run0 : Option (Grid 11) := box34449_13_gram6_run0Rows.map Grid.ofRows
private theorem box34449_13_gram6_run0_eq : (box34449_13_gram5_left.bind (run row34449Orientation.signs 8 0xa398879176919681a951a16571948691965196419431)) = box34449_13_gram6_run0 := by decide +kernel

private def box34449_13_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram6_run0.bind (run row34449Orientation.signs 3 0xa39887917691))).map Grid.toRows)
private def box34449_13_gram6_run8 : Option (Grid 11) := box34449_13_gram6_run8Rows.map Grid.ofRows
private theorem box34449_13_gram6_run8_eq : (box34449_13_gram6_run0.bind (run row34449Orientation.signs 3 0xa39887917691)) = box34449_13_gram6_run8 := by decide +kernel

private theorem box34449_13_gram6_run : box34449_13_gram5_left.bind (run row34449Orientation.signs 11 0xa398879176919681a951a16571948691965196419431) = box34449_13_gram6_run8 :=
  run_from_eq row34449Orientation.signs 8 3 0xa398879176919681a951a16571948691965196419431 box34449_13_gram6_run0_eq (box34449_13_gram6_run8_eq)

private def box34449_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram6_run8 0 0 3 9 (-124540273891159) false).map Grid.toRows)
private def box34449_13_gram6_left : Option (Grid 11) := box34449_13_gram6_leftRows.map Grid.ofRows
private theorem box34449_13_gram6_left_eq : splitChild? row34449Orientation.signs box34449_13_gram6_run8 0 0 3 9 (-124540273891159) false = box34449_13_gram6_left := by decide +kernel

private def box34449_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram6_run8 0 0 3 9 (-124540273891159) true).map Grid.toRows)
private def box34449_13_gram6_right : Option (Grid 11) := box34449_13_gram6_rightRows.map Grid.ofRows
private theorem box34449_13_gram6_right_eq : splitChild? row34449Orientation.signs box34449_13_gram6_run8 0 0 3 9 (-124540273891159) true = box34449_13_gram6_right := by decide +kernel

private def box34449_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram6_left.bind (run row34449Orientation.signs 8 0x709696746074906470649473907360727032769196719431327076407130938791a57194706487939473607270327691a981968132707130739870987194967481938093a98394319031))).map Grid.toRows)
private def box34449_13_gram7_run0 : Option (Grid 11) := box34449_13_gram7_run0Rows.map Grid.ofRows
private theorem box34449_13_gram7_run0_eq : (box34449_13_gram6_left.bind (run row34449Orientation.signs 8 0x709696746074906470649473907360727032769196719431327076407130938791a57194706487939473607270327691a981968132707130739870987194967481938093a98394319031)) = box34449_13_gram7_run0 := by decide +kernel

private def box34449_13_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram7_run0.bind (run row34449Orientation.signs 8 0x709696746074906470649473907360727032769196719431327076407130938791a57194706487939473607270327691a9819681327071307398))).map Grid.toRows)
private def box34449_13_gram7_run8 : Option (Grid 11) := box34449_13_gram7_run8Rows.map Grid.ofRows
private theorem box34449_13_gram7_run8_eq : (box34449_13_gram7_run0.bind (run row34449Orientation.signs 8 0x709696746074906470649473907360727032769196719431327076407130938791a57194706487939473607270327691a9819681327071307398)) = box34449_13_gram7_run8 := by decide +kernel

private def box34449_13_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram7_run8.bind (run row34449Orientation.signs 8 0x709696746074906470649473907360727032769196719431327076407130938791a57194706487939473))).map Grid.toRows)
private def box34449_13_gram7_run16 : Option (Grid 11) := box34449_13_gram7_run16Rows.map Grid.ofRows
private theorem box34449_13_gram7_run16_eq : (box34449_13_gram7_run8.bind (run row34449Orientation.signs 8 0x709696746074906470649473907360727032769196719431327076407130938791a57194706487939473)) = box34449_13_gram7_run16 := by decide +kernel

private def box34449_13_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram7_run16.bind (run row34449Orientation.signs 8 0x7096967460749064706494739073607270327691967194313270))).map Grid.toRows)
private def box34449_13_gram7_run24 : Option (Grid 11) := box34449_13_gram7_run24Rows.map Grid.ofRows
private theorem box34449_13_gram7_run24_eq : (box34449_13_gram7_run16.bind (run row34449Orientation.signs 8 0x7096967460749064706494739073607270327691967194313270)) = box34449_13_gram7_run24 := by decide +kernel

private def box34449_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram7_run24.bind (run row34449Orientation.signs 5 0x70969674607490647064))).map Grid.toRows)
private def box34449_13_gram7_run32 : Option (Grid 11) := box34449_13_gram7_run32Rows.map Grid.ofRows
private theorem box34449_13_gram7_run32_eq : (box34449_13_gram7_run24.bind (run row34449Orientation.signs 5 0x70969674607490647064)) = box34449_13_gram7_run32 := by decide +kernel

private theorem box34449_13_gram7_run : box34449_13_gram6_left.bind (run row34449Orientation.signs 37 0x709696746074906470649473907360727032769196719431327076407130938791a57194706487939473607270327691a981968132707130739870987194967481938093a98394319031) = box34449_13_gram7_run32 :=
  run_from_eq row34449Orientation.signs 8 29 0x709696746074906470649473907360727032769196719431327076407130938791a57194706487939473607270327691a981968132707130739870987194967481938093a98394319031 box34449_13_gram7_run0_eq (run_from_eq row34449Orientation.signs 8 21 0x709696746074906470649473907360727032769196719431327076407130938791a57194706487939473607270327691a9819681327071307398 box34449_13_gram7_run8_eq (run_from_eq row34449Orientation.signs 8 13 0x709696746074906470649473907360727032769196719431327076407130938791a57194706487939473 box34449_13_gram7_run16_eq (run_from_eq row34449Orientation.signs 8 5 0x7096967460749064706494739073607270327691967194313270 box34449_13_gram7_run24_eq (box34449_13_gram7_run32_eq))))

def box34449_13_gram7 : Tree 11 := .close 37 0x709696746074906470649473907360727032769196719431327076407130938791a57194706487939473607270327691a981968132707130739870987194967481938093a98394319031
private theorem box34449_13_gram7_checked : box34449_13_gram7.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box34449_13_gram7_run (by decide +kernel)

private def box34449_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram6_right.bind (run row34449Orientation.signs 8 0x607470646072769171949674709394319031))).map Grid.toRows)
private def box34449_13_gram8_run0 : Option (Grid 11) := box34449_13_gram8_run0Rows.map Grid.ofRows
private theorem box34449_13_gram8_run0_eq : (box34449_13_gram6_right.bind (run row34449Orientation.signs 8 0x607470646072769171949674709394319031)) = box34449_13_gram8_run0 := by decide +kernel

private def box34449_13_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram8_run0.bind (run row34449Orientation.signs 1 0x6074))).map Grid.toRows)
private def box34449_13_gram8_run8 : Option (Grid 11) := box34449_13_gram8_run8Rows.map Grid.ofRows
private theorem box34449_13_gram8_run8_eq : (box34449_13_gram8_run0.bind (run row34449Orientation.signs 1 0x6074)) = box34449_13_gram8_run8 := by decide +kernel

private theorem box34449_13_gram8_run : box34449_13_gram6_right.bind (run row34449Orientation.signs 9 0x607470646072769171949674709394319031) = box34449_13_gram8_run8 :=
  run_from_eq row34449Orientation.signs 8 1 0x607470646072769171949674709394319031 box34449_13_gram8_run0_eq (box34449_13_gram8_run8_eq)

def box34449_13_gram8 : Tree 11 := .close 9 0x607470646072769171949674709394319031
private theorem box34449_13_gram8_checked : box34449_13_gram8.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box34449_13_gram8_run (by decide +kernel)

def box34449_13_gram6 : Tree 11 := .split 11 0xa398879176919681a951a16571948691965196419431 3 9 (-124540273891159) box34449_13_gram7 box34449_13_gram8
private theorem box34449_13_gram6_checked : box34449_13_gram6.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box34449_13_gram6_run box34449_13_gram6_left_eq box34449_13_gram6_right_eq box34449_13_gram7_checked box34449_13_gram8_checked

private theorem box34449_13_gram9_run : box34449_13_gram5_right.bind (run row34449Orientation.signs 0 0x0) = box34449_13_gram5_right :=
  run_from_zero row34449Orientation.signs 0 box34449_13_gram5_right

private def box34449_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram5_right 0 0 3 9 (-124540273891159) false).map Grid.toRows)
private def box34449_13_gram9_left : Option (Grid 11) := box34449_13_gram9_leftRows.map Grid.ofRows
private theorem box34449_13_gram9_left_eq : splitChild? row34449Orientation.signs box34449_13_gram5_right 0 0 3 9 (-124540273891159) false = box34449_13_gram9_left := by decide +kernel

private def box34449_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram5_right 0 0 3 9 (-124540273891159) true).map Grid.toRows)
private def box34449_13_gram9_right : Option (Grid 11) := box34449_13_gram9_rightRows.map Grid.ofRows
private theorem box34449_13_gram9_right_eq : splitChild? row34449Orientation.signs box34449_13_gram5_right 0 0 3 9 (-124540273891159) true = box34449_13_gram9_right := by decide +kernel

private def box34449_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram9_left.bind (run row34449Orientation.signs 8 0x96a89672861093878793857392738073607270327681327093878793714370437398))).map Grid.toRows)
private def box34449_13_gram10_run0 : Option (Grid 11) := box34449_13_gram10_run0Rows.map Grid.ofRows
private theorem box34449_13_gram10_run0_eq : (box34449_13_gram9_left.bind (run row34449Orientation.signs 8 0x96a89672861093878793857392738073607270327681327093878793714370437398)) = box34449_13_gram10_run0 := by decide +kernel

private def box34449_13_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram10_run0.bind (run row34449Orientation.signs 8 0x96a896728610938787938573927380736072))).map Grid.toRows)
private def box34449_13_gram10_run8 : Option (Grid 11) := box34449_13_gram10_run8Rows.map Grid.ofRows
private theorem box34449_13_gram10_run8_eq : (box34449_13_gram10_run0.bind (run row34449Orientation.signs 8 0x96a896728610938787938573927380736072)) = box34449_13_gram10_run8 := by decide +kernel

private def box34449_13_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram10_run8.bind (run row34449Orientation.signs 1 0x96a8))).map Grid.toRows)
private def box34449_13_gram10_run16 : Option (Grid 11) := box34449_13_gram10_run16Rows.map Grid.ofRows
private theorem box34449_13_gram10_run16_eq : (box34449_13_gram10_run8.bind (run row34449Orientation.signs 1 0x96a8)) = box34449_13_gram10_run16 := by decide +kernel

private theorem box34449_13_gram10_run : box34449_13_gram9_left.bind (run row34449Orientation.signs 17 0x96a89672861093878793857392738073607270327681327093878793714370437398) = box34449_13_gram10_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0x96a89672861093878793857392738073607270327681327093878793714370437398 box34449_13_gram10_run0_eq (run_from_eq row34449Orientation.signs 8 1 0x96a896728610938787938573927380736072 box34449_13_gram10_run8_eq (box34449_13_gram10_run16_eq))

private def box34449_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram10_run16 0 0 1 9 (39324364909651) false).map Grid.toRows)
private def box34449_13_gram10_left : Option (Grid 11) := box34449_13_gram10_leftRows.map Grid.ofRows
private theorem box34449_13_gram10_left_eq : splitChild? row34449Orientation.signs box34449_13_gram10_run16 0 0 1 9 (39324364909651) false = box34449_13_gram10_left := by decide +kernel

private def box34449_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram10_run16 0 0 1 9 (39324364909651) true).map Grid.toRows)
private def box34449_13_gram10_right : Option (Grid 11) := box34449_13_gram10_rightRows.map Grid.ofRows
private theorem box34449_13_gram10_right_eq : splitChild? row34449Orientation.signs box34449_13_gram10_run16 0 0 1 9 (39324364909651) true = box34449_13_gram10_right := by decide +kernel

private def box34449_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram10_left.bind (run row34449Orientation.signs 8 0x6074607270627691968160819640861071946194819370938073607276919681943190317180))).map Grid.toRows)
private def box34449_13_gram11_run0 : Option (Grid 11) := box34449_13_gram11_run0Rows.map Grid.ofRows
private theorem box34449_13_gram11_run0_eq : (box34449_13_gram10_left.bind (run row34449Orientation.signs 8 0x6074607270627691968160819640861071946194819370938073607276919681943190317180)) = box34449_13_gram11_run0 := by decide +kernel

private def box34449_13_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram11_run0.bind (run row34449Orientation.signs 8 0x60746072706276919681608196408610719461948193))).map Grid.toRows)
private def box34449_13_gram11_run8 : Option (Grid 11) := box34449_13_gram11_run8Rows.map Grid.ofRows
private theorem box34449_13_gram11_run8_eq : (box34449_13_gram11_run0.bind (run row34449Orientation.signs 8 0x60746072706276919681608196408610719461948193)) = box34449_13_gram11_run8 := by decide +kernel

private def box34449_13_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram11_run8.bind (run row34449Orientation.signs 3 0x607460727062))).map Grid.toRows)
private def box34449_13_gram11_run16 : Option (Grid 11) := box34449_13_gram11_run16Rows.map Grid.ofRows
private theorem box34449_13_gram11_run16_eq : (box34449_13_gram11_run8.bind (run row34449Orientation.signs 3 0x607460727062)) = box34449_13_gram11_run16 := by decide +kernel

private theorem box34449_13_gram11_run : box34449_13_gram10_left.bind (run row34449Orientation.signs 19 0x6074607270627691968160819640861071946194819370938073607276919681943190317180) = box34449_13_gram11_run16 :=
  run_from_eq row34449Orientation.signs 8 11 0x6074607270627691968160819640861071946194819370938073607276919681943190317180 box34449_13_gram11_run0_eq (run_from_eq row34449Orientation.signs 8 3 0x60746072706276919681608196408610719461948193 box34449_13_gram11_run8_eq (box34449_13_gram11_run16_eq))

def box34449_13_gram11 : Tree 11 := .close 19 0x6074607270627691968160819640861071946194819370938073607276919681943190317180
private theorem box34449_13_gram11_checked : box34449_13_gram11.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box34449_13_gram11_run (by decide +kernel)

private def box34449_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram10_right.bind (run row34449Orientation.signs 8 0x85a686a586919640654060945043607276918591659154915091968190419431))).map Grid.toRows)
private def box34449_13_gram12_run0 : Option (Grid 11) := box34449_13_gram12_run0Rows.map Grid.ofRows
private theorem box34449_13_gram12_run0_eq : (box34449_13_gram10_right.bind (run row34449Orientation.signs 8 0x85a686a586919640654060945043607276918591659154915091968190419431)) = box34449_13_gram12_run0 := by decide +kernel

private def box34449_13_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram12_run0.bind (run row34449Orientation.signs 8 0x85a686a5869196406540609450436072))).map Grid.toRows)
private def box34449_13_gram12_run8 : Option (Grid 11) := box34449_13_gram12_run8Rows.map Grid.ofRows
private theorem box34449_13_gram12_run8_eq : (box34449_13_gram12_run0.bind (run row34449Orientation.signs 8 0x85a686a5869196406540609450436072)) = box34449_13_gram12_run8 := by decide +kernel

private theorem box34449_13_gram12_run : box34449_13_gram10_right.bind (run row34449Orientation.signs 16 0x85a686a586919640654060945043607276918591659154915091968190419431) = box34449_13_gram12_run8 :=
  run_from_eq row34449Orientation.signs 8 8 0x85a686a586919640654060945043607276918591659154915091968190419431 box34449_13_gram12_run0_eq (box34449_13_gram12_run8_eq)

def box34449_13_gram12 : Tree 11 := .close 16 0x85a686a586919640654060945043607276918591659154915091968190419431
private theorem box34449_13_gram12_checked : box34449_13_gram12.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box34449_13_gram12_run (by decide +kernel)

def box34449_13_gram10 : Tree 11 := .split 17 0x96a89672861093878793857392738073607270327681327093878793714370437398 1 9 (39324364909651) box34449_13_gram11 box34449_13_gram12
private theorem box34449_13_gram10_checked : box34449_13_gram10.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box34449_13_gram10_run box34449_13_gram10_left_eq box34449_13_gram10_right_eq box34449_13_gram11_checked box34449_13_gram12_checked

private def box34449_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram9_right.bind (run row34449Orientation.signs 8 0x7064607270327691967132707640706460727691968186717031719496748793819396419431))).map Grid.toRows)
private def box34449_13_gram13_run0 : Option (Grid 11) := box34449_13_gram13_run0Rows.map Grid.ofRows
private theorem box34449_13_gram13_run0_eq : (box34449_13_gram9_right.bind (run row34449Orientation.signs 8 0x7064607270327691967132707640706460727691968186717031719496748793819396419431)) = box34449_13_gram13_run0 := by decide +kernel

private def box34449_13_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram13_run0.bind (run row34449Orientation.signs 8 0x70646072703276919671327076407064607276919681))).map Grid.toRows)
private def box34449_13_gram13_run8 : Option (Grid 11) := box34449_13_gram13_run8Rows.map Grid.ofRows
private theorem box34449_13_gram13_run8_eq : (box34449_13_gram13_run0.bind (run row34449Orientation.signs 8 0x70646072703276919671327076407064607276919681)) = box34449_13_gram13_run8 := by decide +kernel

private def box34449_13_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram13_run8.bind (run row34449Orientation.signs 3 0x706460727032))).map Grid.toRows)
private def box34449_13_gram13_run16 : Option (Grid 11) := box34449_13_gram13_run16Rows.map Grid.ofRows
private theorem box34449_13_gram13_run16_eq : (box34449_13_gram13_run8.bind (run row34449Orientation.signs 3 0x706460727032)) = box34449_13_gram13_run16 := by decide +kernel

private theorem box34449_13_gram13_run : box34449_13_gram9_right.bind (run row34449Orientation.signs 19 0x7064607270327691967132707640706460727691968186717031719496748793819396419431) = box34449_13_gram13_run16 :=
  run_from_eq row34449Orientation.signs 8 11 0x7064607270327691967132707640706460727691968186717031719496748793819396419431 box34449_13_gram13_run0_eq (run_from_eq row34449Orientation.signs 8 3 0x70646072703276919671327076407064607276919681 box34449_13_gram13_run8_eq (box34449_13_gram13_run16_eq))

def box34449_13_gram13 : Tree 11 := .close 19 0x7064607270327691967132707640706460727691968186717031719496748793819396419431
private theorem box34449_13_gram13_checked : box34449_13_gram13.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box34449_13_gram13_run (by decide +kernel)

def box34449_13_gram9 : Tree 11 := .split 0 0x0 3 9 (-124540273891159) box34449_13_gram10 box34449_13_gram13
private theorem box34449_13_gram9_checked : box34449_13_gram9.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box34449_13_gram9_run box34449_13_gram9_left_eq box34449_13_gram9_right_eq box34449_13_gram10_checked box34449_13_gram13_checked

def box34449_13_gram5 : Tree 11 := .split 1 0x8793 1 9 (26946558760064) box34449_13_gram6 box34449_13_gram9
private theorem box34449_13_gram5_checked : box34449_13_gram5.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box34449_13_gram5_run box34449_13_gram5_left_eq box34449_13_gram5_right_eq box34449_13_gram6_checked box34449_13_gram9_checked

def box34449_13_gram3 : Tree 11 := .split 0 0x0 3 9 (-147867152124729) box34449_13_gram4 box34449_13_gram5
private theorem box34449_13_gram3_checked : box34449_13_gram3.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box34449_13_gram3_run box34449_13_gram3_left_eq box34449_13_gram3_right_eq box34449_13_gram4_checked box34449_13_gram5_checked

private def box34449_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram2_right.bind (run row34449Orientation.signs 2 0xa3989341))).map Grid.toRows)
private def box34449_13_gram14_run0 : Option (Grid 11) := box34449_13_gram14_run0Rows.map Grid.ofRows
private theorem box34449_13_gram14_run0_eq : (box34449_13_gram2_right.bind (run row34449Orientation.signs 2 0xa3989341)) = box34449_13_gram14_run0 := by decide +kernel

private theorem box34449_13_gram14_run : box34449_13_gram2_right.bind (run row34449Orientation.signs 2 0xa3989341) = box34449_13_gram14_run0 :=
  box34449_13_gram14_run0_eq

private def box34449_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram14_run0 0 0 3 9 (-136150265141458) false).map Grid.toRows)
private def box34449_13_gram14_left : Option (Grid 11) := box34449_13_gram14_leftRows.map Grid.ofRows
private theorem box34449_13_gram14_left_eq : splitChild? row34449Orientation.signs box34449_13_gram14_run0 0 0 3 9 (-136150265141458) false = box34449_13_gram14_left := by decide +kernel

private def box34449_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram14_run0 0 0 3 9 (-136150265141458) true).map Grid.toRows)
private def box34449_13_gram14_right : Option (Grid 11) := box34449_13_gram14_rightRows.map Grid.ofRows
private theorem box34449_13_gram14_right_eq : splitChild? row34449Orientation.signs box34449_13_gram14_run0 0 0 3 9 (-136150265141458) true = box34449_13_gram14_right := by decide +kernel

private def box34449_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram14_left.bind (run row34449Orientation.signs 8 0x80648093907386436372607284917681904132709387879394738473714370437398))).map Grid.toRows)
private def box34449_13_gram15_run0 : Option (Grid 11) := box34449_13_gram15_run0Rows.map Grid.ofRows
private theorem box34449_13_gram15_run0_eq : (box34449_13_gram14_left.bind (run row34449Orientation.signs 8 0x80648093907386436372607284917681904132709387879394738473714370437398)) = box34449_13_gram15_run0 := by decide +kernel

private def box34449_13_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram15_run0.bind (run row34449Orientation.signs 8 0x806480939073864363726072849176819041))).map Grid.toRows)
private def box34449_13_gram15_run8 : Option (Grid 11) := box34449_13_gram15_run8Rows.map Grid.ofRows
private theorem box34449_13_gram15_run8_eq : (box34449_13_gram15_run0.bind (run row34449Orientation.signs 8 0x806480939073864363726072849176819041)) = box34449_13_gram15_run8 := by decide +kernel

private def box34449_13_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram15_run8.bind (run row34449Orientation.signs 1 0x8064))).map Grid.toRows)
private def box34449_13_gram15_run16 : Option (Grid 11) := box34449_13_gram15_run16Rows.map Grid.ofRows
private theorem box34449_13_gram15_run16_eq : (box34449_13_gram15_run8.bind (run row34449Orientation.signs 1 0x8064)) = box34449_13_gram15_run16 := by decide +kernel

private theorem box34449_13_gram15_run : box34449_13_gram14_left.bind (run row34449Orientation.signs 17 0x80648093907386436372607284917681904132709387879394738473714370437398) = box34449_13_gram15_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0x80648093907386436372607284917681904132709387879394738473714370437398 box34449_13_gram15_run0_eq (run_from_eq row34449Orientation.signs 8 1 0x806480939073864363726072849176819041 box34449_13_gram15_run8_eq (box34449_13_gram15_run16_eq))

def box34449_13_gram15 : Tree 11 := .close 17 0x80648093907386436372607284917681904132709387879394738473714370437398
private theorem box34449_13_gram15_checked : box34449_13_gram15.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box34449_13_gram15_run (by decide +kernel)

private def box34449_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram14_right.bind (run row34449Orientation.signs 2 0x85738793))).map Grid.toRows)
private def box34449_13_gram16_run0 : Option (Grid 11) := box34449_13_gram16_run0Rows.map Grid.ofRows
private theorem box34449_13_gram16_run0_eq : (box34449_13_gram14_right.bind (run row34449Orientation.signs 2 0x85738793)) = box34449_13_gram16_run0 := by decide +kernel

private theorem box34449_13_gram16_run : box34449_13_gram14_right.bind (run row34449Orientation.signs 2 0x85738793) = box34449_13_gram16_run0 :=
  box34449_13_gram16_run0_eq

private def box34449_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram16_run0 0 0 1 9 (76457783358413) false).map Grid.toRows)
private def box34449_13_gram16_left : Option (Grid 11) := box34449_13_gram16_leftRows.map Grid.ofRows
private theorem box34449_13_gram16_left_eq : splitChild? row34449Orientation.signs box34449_13_gram16_run0 0 0 1 9 (76457783358413) false = box34449_13_gram16_left := by decide +kernel

private def box34449_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram16_run0 0 0 1 9 (76457783358413) true).map Grid.toRows)
private def box34449_13_gram16_right : Option (Grid 11) := box34449_13_gram16_rightRows.map Grid.ofRows
private theorem box34449_13_gram16_right_eq : splitChild? row34449Orientation.signs box34449_13_gram16_run0 0 0 1 9 (76457783358413) true = box34449_13_gram16_right := by decide +kernel

private theorem box34449_13_gram17_run : box34449_13_gram16_left.bind (run row34449Orientation.signs 0 0x0) = box34449_13_gram16_left :=
  run_from_zero row34449Orientation.signs 0 box34449_13_gram16_left

private def box34449_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram16_left 0 0 3 9 (-118681830399524) false).map Grid.toRows)
private def box34449_13_gram17_left : Option (Grid 11) := box34449_13_gram17_leftRows.map Grid.ofRows
private theorem box34449_13_gram17_left_eq : splitChild? row34449Orientation.signs box34449_13_gram16_left 0 0 3 9 (-118681830399524) false = box34449_13_gram17_left := by decide +kernel

private def box34449_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram16_left 0 0 3 9 (-118681830399524) true).map Grid.toRows)
private def box34449_13_gram17_right : Option (Grid 11) := box34449_13_gram17_rightRows.map Grid.ofRows
private theorem box34449_13_gram17_right_eq : splitChild? row34449Orientation.signs box34449_13_gram16_left 0 0 3 9 (-118681830399524) true = box34449_13_gram17_right := by decide +kernel

private def box34449_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram17_left.bind (run row34449Orientation.signs 8 0x86709273607276813270879371437043a798a398739871938093a953904194319031))).map Grid.toRows)
private def box34449_13_gram18_run0 : Option (Grid 11) := box34449_13_gram18_run0Rows.map Grid.ofRows
private theorem box34449_13_gram18_run0_eq : (box34449_13_gram17_left.bind (run row34449Orientation.signs 8 0x86709273607276813270879371437043a798a398739871938093a953904194319031)) = box34449_13_gram18_run0 := by decide +kernel

private def box34449_13_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram18_run0.bind (run row34449Orientation.signs 8 0x86709273607276813270879371437043a798))).map Grid.toRows)
private def box34449_13_gram18_run8 : Option (Grid 11) := box34449_13_gram18_run8Rows.map Grid.ofRows
private theorem box34449_13_gram18_run8_eq : (box34449_13_gram18_run0.bind (run row34449Orientation.signs 8 0x86709273607276813270879371437043a798)) = box34449_13_gram18_run8 := by decide +kernel

private def box34449_13_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram18_run8.bind (run row34449Orientation.signs 1 0x8670))).map Grid.toRows)
private def box34449_13_gram18_run16 : Option (Grid 11) := box34449_13_gram18_run16Rows.map Grid.ofRows
private theorem box34449_13_gram18_run16_eq : (box34449_13_gram18_run8.bind (run row34449Orientation.signs 1 0x8670)) = box34449_13_gram18_run16 := by decide +kernel

private theorem box34449_13_gram18_run : box34449_13_gram17_left.bind (run row34449Orientation.signs 17 0x86709273607276813270879371437043a798a398739871938093a953904194319031) = box34449_13_gram18_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0x86709273607276813270879371437043a798a398739871938093a953904194319031 box34449_13_gram18_run0_eq (run_from_eq row34449Orientation.signs 8 1 0x86709273607276813270879371437043a798 box34449_13_gram18_run8_eq (box34449_13_gram18_run16_eq))

private def box34449_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram18_run16 0 0 1 9 (64079977208826) false).map Grid.toRows)
private def box34449_13_gram18_left : Option (Grid 11) := box34449_13_gram18_leftRows.map Grid.ofRows
private theorem box34449_13_gram18_left_eq : splitChild? row34449Orientation.signs box34449_13_gram18_run16 0 0 1 9 (64079977208826) false = box34449_13_gram18_left := by decide +kernel

private def box34449_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram18_run16 0 0 1 9 (64079977208826) true).map Grid.toRows)
private def box34449_13_gram18_right : Option (Grid 11) := box34449_13_gram18_rightRows.map Grid.ofRows
private theorem box34449_13_gram18_right_eq : splitChild? row34449Orientation.signs box34449_13_gram18_run16 0 0 1 9 (64079977208826) true = box34449_13_gram18_right := by decide +kernel

private def box34449_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram18_left.bind (run row34449Orientation.signs 8 0xa795a97575a3a973a7627691a2617180218021609640764082a6a165a273a753607270628691769196816081a261329096a8a19571949674a7647593819380937093a953a4535491539194319031))).map Grid.toRows)
private def box34449_13_gram19_run0 : Option (Grid 11) := box34449_13_gram19_run0Rows.map Grid.ofRows
private theorem box34449_13_gram19_run0_eq : (box34449_13_gram18_left.bind (run row34449Orientation.signs 8 0xa795a97575a3a973a7627691a2617180218021609640764082a6a165a273a753607270628691769196816081a261329096a8a19571949674a7647593819380937093a953a4535491539194319031)) = box34449_13_gram19_run0 := by decide +kernel

private def box34449_13_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram19_run0.bind (run row34449Orientation.signs 8 0xa795a97575a3a973a7627691a2617180218021609640764082a6a165a273a753607270628691769196816081a261329096a8a19571949674a76475938193))).map Grid.toRows)
private def box34449_13_gram19_run8 : Option (Grid 11) := box34449_13_gram19_run8Rows.map Grid.ofRows
private theorem box34449_13_gram19_run8_eq : (box34449_13_gram19_run0.bind (run row34449Orientation.signs 8 0xa795a97575a3a973a7627691a2617180218021609640764082a6a165a273a753607270628691769196816081a261329096a8a19571949674a76475938193)) = box34449_13_gram19_run8 := by decide +kernel

private def box34449_13_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram19_run8.bind (run row34449Orientation.signs 8 0xa795a97575a3a973a7627691a2617180218021609640764082a6a165a273a753607270628691769196816081a261))).map Grid.toRows)
private def box34449_13_gram19_run16 : Option (Grid 11) := box34449_13_gram19_run16Rows.map Grid.ofRows
private theorem box34449_13_gram19_run16_eq : (box34449_13_gram19_run8.bind (run row34449Orientation.signs 8 0xa795a97575a3a973a7627691a2617180218021609640764082a6a165a273a753607270628691769196816081a261)) = box34449_13_gram19_run16 := by decide +kernel

private def box34449_13_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram19_run16.bind (run row34449Orientation.signs 8 0xa795a97575a3a973a7627691a2617180218021609640764082a6a165a273))).map Grid.toRows)
private def box34449_13_gram19_run24 : Option (Grid 11) := box34449_13_gram19_run24Rows.map Grid.ofRows
private theorem box34449_13_gram19_run24_eq : (box34449_13_gram19_run16.bind (run row34449Orientation.signs 8 0xa795a97575a3a973a7627691a2617180218021609640764082a6a165a273)) = box34449_13_gram19_run24 := by decide +kernel

private def box34449_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram19_run24.bind (run row34449Orientation.signs 7 0xa795a97575a3a973a7627691a261))).map Grid.toRows)
private def box34449_13_gram19_run32 : Option (Grid 11) := box34449_13_gram19_run32Rows.map Grid.ofRows
private theorem box34449_13_gram19_run32_eq : (box34449_13_gram19_run24.bind (run row34449Orientation.signs 7 0xa795a97575a3a973a7627691a261)) = box34449_13_gram19_run32 := by decide +kernel

private theorem box34449_13_gram19_run : box34449_13_gram18_left.bind (run row34449Orientation.signs 39 0xa795a97575a3a973a7627691a2617180218021609640764082a6a165a273a753607270628691769196816081a261329096a8a19571949674a7647593819380937093a953a4535491539194319031) = box34449_13_gram19_run32 :=
  run_from_eq row34449Orientation.signs 8 31 0xa795a97575a3a973a7627691a2617180218021609640764082a6a165a273a753607270628691769196816081a261329096a8a19571949674a7647593819380937093a953a4535491539194319031 box34449_13_gram19_run0_eq (run_from_eq row34449Orientation.signs 8 23 0xa795a97575a3a973a7627691a2617180218021609640764082a6a165a273a753607270628691769196816081a261329096a8a19571949674a76475938193 box34449_13_gram19_run8_eq (run_from_eq row34449Orientation.signs 8 15 0xa795a97575a3a973a7627691a2617180218021609640764082a6a165a273a753607270628691769196816081a261 box34449_13_gram19_run16_eq (run_from_eq row34449Orientation.signs 8 7 0xa795a97575a3a973a7627691a2617180218021609640764082a6a165a273 box34449_13_gram19_run24_eq (box34449_13_gram19_run32_eq))))

def box34449_13_gram19 : Tree 11 := .close 39 0xa795a97575a3a973a7627691a2617180218021609640764082a6a165a273a753607270628691769196816081a261329096a8a19571949674a7647593819380937093a953a4535491539194319031
private theorem box34449_13_gram19_checked : box34449_13_gram19.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box34449_13_gram19_run (by decide +kernel)

private def box34449_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram18_right.bind (run row34449Orientation.signs 8 0x65919681867096a870628691608196a8a98580939672859190419431))).map Grid.toRows)
private def box34449_13_gram20_run0 : Option (Grid 11) := box34449_13_gram20_run0Rows.map Grid.ofRows
private theorem box34449_13_gram20_run0_eq : (box34449_13_gram18_right.bind (run row34449Orientation.signs 8 0x65919681867096a870628691608196a8a98580939672859190419431)) = box34449_13_gram20_run0 := by decide +kernel

private def box34449_13_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram20_run0.bind (run row34449Orientation.signs 6 0x65919681867096a870628691))).map Grid.toRows)
private def box34449_13_gram20_run8 : Option (Grid 11) := box34449_13_gram20_run8Rows.map Grid.ofRows
private theorem box34449_13_gram20_run8_eq : (box34449_13_gram20_run0.bind (run row34449Orientation.signs 6 0x65919681867096a870628691)) = box34449_13_gram20_run8 := by decide +kernel

private theorem box34449_13_gram20_run : box34449_13_gram18_right.bind (run row34449Orientation.signs 14 0x65919681867096a870628691608196a8a98580939672859190419431) = box34449_13_gram20_run8 :=
  run_from_eq row34449Orientation.signs 8 6 0x65919681867096a870628691608196a8a98580939672859190419431 box34449_13_gram20_run0_eq (box34449_13_gram20_run8_eq)

private def box34449_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram20_run8 0 0 3 9 (-127416047770491) false).map Grid.toRows)
private def box34449_13_gram20_left : Option (Grid 11) := box34449_13_gram20_leftRows.map Grid.ofRows
private theorem box34449_13_gram20_left_eq : splitChild? row34449Orientation.signs box34449_13_gram20_run8 0 0 3 9 (-127416047770491) false = box34449_13_gram20_left := by decide +kernel

private def box34449_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram20_run8 0 0 3 9 (-127416047770491) true).map Grid.toRows)
private def box34449_13_gram20_right : Option (Grid 11) := box34449_13_gram20_rightRows.map Grid.ofRows
private theorem box34449_13_gram20_right_eq : splitChild? row34449Orientation.signs box34449_13_gram20_run8 0 0 3 9 (-127416047770491) true = box34449_13_gram20_right := by decide +kernel

private def box34449_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram20_left.bind (run row34449Orientation.signs 8 0x942042a6a2739273a7537598a3987398a76487937593a953a453549190419431))).map Grid.toRows)
private def box34449_13_gram21_run0 : Option (Grid 11) := box34449_13_gram21_run0Rows.map Grid.ofRows
private theorem box34449_13_gram21_run0_eq : (box34449_13_gram20_left.bind (run row34449Orientation.signs 8 0x942042a6a2739273a7537598a3987398a76487937593a953a453549190419431)) = box34449_13_gram21_run0 := by decide +kernel

private def box34449_13_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram21_run0.bind (run row34449Orientation.signs 8 0x942042a6a2739273a7537598a3987398))).map Grid.toRows)
private def box34449_13_gram21_run8 : Option (Grid 11) := box34449_13_gram21_run8Rows.map Grid.ofRows
private theorem box34449_13_gram21_run8_eq : (box34449_13_gram21_run0.bind (run row34449Orientation.signs 8 0x942042a6a2739273a7537598a3987398)) = box34449_13_gram21_run8 := by decide +kernel

private theorem box34449_13_gram21_run : box34449_13_gram20_left.bind (run row34449Orientation.signs 16 0x942042a6a2739273a7537598a3987398a76487937593a953a453549190419431) = box34449_13_gram21_run8 :=
  run_from_eq row34449Orientation.signs 8 8 0x942042a6a2739273a7537598a3987398a76487937593a953a453549190419431 box34449_13_gram21_run0_eq (box34449_13_gram21_run8_eq)

def box34449_13_gram21 : Tree 11 := .close 16 0x942042a6a2739273a7537598a3987398a76487937593a953a453549190419431
private theorem box34449_13_gram21_checked : box34449_13_gram21.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box34449_13_gram21_run (by decide +kernel)

private def box34449_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram20_right.bind (run row34449Orientation.signs 8 0x706276919681608186a5719496746574859375938193809370935491539194319031))).map Grid.toRows)
private def box34449_13_gram22_run0 : Option (Grid 11) := box34449_13_gram22_run0Rows.map Grid.ofRows
private theorem box34449_13_gram22_run0_eq : (box34449_13_gram20_right.bind (run row34449Orientation.signs 8 0x706276919681608186a5719496746574859375938193809370935491539194319031)) = box34449_13_gram22_run0 := by decide +kernel

private def box34449_13_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram22_run0.bind (run row34449Orientation.signs 8 0x706276919681608186a57194967465748593))).map Grid.toRows)
private def box34449_13_gram22_run8 : Option (Grid 11) := box34449_13_gram22_run8Rows.map Grid.ofRows
private theorem box34449_13_gram22_run8_eq : (box34449_13_gram22_run0.bind (run row34449Orientation.signs 8 0x706276919681608186a57194967465748593)) = box34449_13_gram22_run8 := by decide +kernel

private def box34449_13_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram22_run8.bind (run row34449Orientation.signs 1 0x7062))).map Grid.toRows)
private def box34449_13_gram22_run16 : Option (Grid 11) := box34449_13_gram22_run16Rows.map Grid.ofRows
private theorem box34449_13_gram22_run16_eq : (box34449_13_gram22_run8.bind (run row34449Orientation.signs 1 0x7062)) = box34449_13_gram22_run16 := by decide +kernel

private theorem box34449_13_gram22_run : box34449_13_gram20_right.bind (run row34449Orientation.signs 17 0x706276919681608186a5719496746574859375938193809370935491539194319031) = box34449_13_gram22_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0x706276919681608186a5719496746574859375938193809370935491539194319031 box34449_13_gram22_run0_eq (run_from_eq row34449Orientation.signs 8 1 0x706276919681608186a57194967465748593 box34449_13_gram22_run8_eq (box34449_13_gram22_run16_eq))

def box34449_13_gram22 : Tree 11 := .close 17 0x706276919681608186a5719496746574859375938193809370935491539194319031
private theorem box34449_13_gram22_checked : box34449_13_gram22.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box34449_13_gram22_run (by decide +kernel)

def box34449_13_gram20 : Tree 11 := .split 14 0x65919681867096a870628691608196a8a98580939672859190419431 3 9 (-127416047770491) box34449_13_gram21 box34449_13_gram22
private theorem box34449_13_gram20_checked : box34449_13_gram20.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box34449_13_gram20_run box34449_13_gram20_left_eq box34449_13_gram20_right_eq box34449_13_gram21_checked box34449_13_gram22_checked

def box34449_13_gram18 : Tree 11 := .split 17 0x86709273607276813270879371437043a798a398739871938093a953904194319031 1 9 (64079977208826) box34449_13_gram19 box34449_13_gram20
private theorem box34449_13_gram18_checked : box34449_13_gram18.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box34449_13_gram18_run box34449_13_gram18_left_eq box34449_13_gram18_right_eq box34449_13_gram19_checked box34449_13_gram20_checked

private def box34449_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram17_right.bind (run row34449Orientation.signs 8 0x807686a570646072869176916591967171807640714065a87064607270327064607232707064607270646072869176919681718096a89674859176818671719487938593819380937093a953539194319031))).map Grid.toRows)
private def box34449_13_gram23_run0 : Option (Grid 11) := box34449_13_gram23_run0Rows.map Grid.ofRows
private theorem box34449_13_gram23_run0_eq : (box34449_13_gram17_right.bind (run row34449Orientation.signs 8 0x807686a570646072869176916591967171807640714065a87064607270327064607232707064607270646072869176919681718096a89674859176818671719487938593819380937093a953539194319031)) = box34449_13_gram23_run0 := by decide +kernel

private def box34449_13_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram23_run0.bind (run row34449Orientation.signs 8 0x807686a570646072869176916591967171807640714065a87064607270327064607232707064607270646072869176919681718096a8967485917681867171948793))).map Grid.toRows)
private def box34449_13_gram23_run8 : Option (Grid 11) := box34449_13_gram23_run8Rows.map Grid.ofRows
private theorem box34449_13_gram23_run8_eq : (box34449_13_gram23_run0.bind (run row34449Orientation.signs 8 0x807686a570646072869176916591967171807640714065a87064607270327064607232707064607270646072869176919681718096a8967485917681867171948793)) = box34449_13_gram23_run8 := by decide +kernel

private def box34449_13_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram23_run8.bind (run row34449Orientation.signs 8 0x807686a570646072869176916591967171807640714065a87064607270327064607232707064607270646072869176919681))).map Grid.toRows)
private def box34449_13_gram23_run16 : Option (Grid 11) := box34449_13_gram23_run16Rows.map Grid.ofRows
private theorem box34449_13_gram23_run16_eq : (box34449_13_gram23_run8.bind (run row34449Orientation.signs 8 0x807686a570646072869176916591967171807640714065a87064607270327064607232707064607270646072869176919681)) = box34449_13_gram23_run16 := by decide +kernel

private def box34449_13_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram23_run16.bind (run row34449Orientation.signs 8 0x807686a570646072869176916591967171807640714065a870646072703270646072))).map Grid.toRows)
private def box34449_13_gram23_run24 : Option (Grid 11) := box34449_13_gram23_run24Rows.map Grid.ofRows
private theorem box34449_13_gram23_run24_eq : (box34449_13_gram23_run16.bind (run row34449Orientation.signs 8 0x807686a570646072869176916591967171807640714065a870646072703270646072)) = box34449_13_gram23_run24 := by decide +kernel

private def box34449_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram23_run24.bind (run row34449Orientation.signs 8 0x807686a57064607286917691659196717180))).map Grid.toRows)
private def box34449_13_gram23_run32 : Option (Grid 11) := box34449_13_gram23_run32Rows.map Grid.ofRows
private theorem box34449_13_gram23_run32_eq : (box34449_13_gram23_run24.bind (run row34449Orientation.signs 8 0x807686a57064607286917691659196717180)) = box34449_13_gram23_run32 := by decide +kernel

private def box34449_13_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram23_run32.bind (run row34449Orientation.signs 1 0x8076))).map Grid.toRows)
private def box34449_13_gram23_run40 : Option (Grid 11) := box34449_13_gram23_run40Rows.map Grid.ofRows
private theorem box34449_13_gram23_run40_eq : (box34449_13_gram23_run32.bind (run row34449Orientation.signs 1 0x8076)) = box34449_13_gram23_run40 := by decide +kernel

private theorem box34449_13_gram23_run : box34449_13_gram17_right.bind (run row34449Orientation.signs 41 0x807686a570646072869176916591967171807640714065a87064607270327064607232707064607270646072869176919681718096a89674859176818671719487938593819380937093a953539194319031) = box34449_13_gram23_run40 :=
  run_from_eq row34449Orientation.signs 8 33 0x807686a570646072869176916591967171807640714065a87064607270327064607232707064607270646072869176919681718096a89674859176818671719487938593819380937093a953539194319031 box34449_13_gram23_run0_eq (run_from_eq row34449Orientation.signs 8 25 0x807686a570646072869176916591967171807640714065a87064607270327064607232707064607270646072869176919681718096a8967485917681867171948793 box34449_13_gram23_run8_eq (run_from_eq row34449Orientation.signs 8 17 0x807686a570646072869176916591967171807640714065a87064607270327064607232707064607270646072869176919681 box34449_13_gram23_run16_eq (run_from_eq row34449Orientation.signs 8 9 0x807686a570646072869176916591967171807640714065a870646072703270646072 box34449_13_gram23_run24_eq (run_from_eq row34449Orientation.signs 8 1 0x807686a57064607286917691659196717180 box34449_13_gram23_run32_eq (box34449_13_gram23_run40_eq)))))

def box34449_13_gram23 : Tree 11 := .close 41 0x807686a570646072869176916591967171807640714065a87064607270327064607232707064607270646072869176919681718096a89674859176818671719487938593819380937093a953539194319031
private theorem box34449_13_gram23_checked : box34449_13_gram23.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box34449_13_gram23_run (by decide +kernel)

def box34449_13_gram17 : Tree 11 := .split 0 0x0 3 9 (-118681830399524) box34449_13_gram18 box34449_13_gram23
private theorem box34449_13_gram17_checked : box34449_13_gram17.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box34449_13_gram17_run box34449_13_gram17_left_eq box34449_13_gram17_right_eq box34449_13_gram18_checked box34449_13_gram23_checked

private theorem box34449_13_gram24_run : box34449_13_gram16_right.bind (run row34449Orientation.signs 0 0x0) = box34449_13_gram16_right :=
  run_from_zero row34449Orientation.signs 0 box34449_13_gram16_right

private def box34449_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram16_right 0 0 3 9 (-118681830399524) false).map Grid.toRows)
private def box34449_13_gram24_left : Option (Grid 11) := box34449_13_gram24_leftRows.map Grid.ofRows
private theorem box34449_13_gram24_left_eq : splitChild? row34449Orientation.signs box34449_13_gram16_right 0 0 3 9 (-118681830399524) false = box34449_13_gram24_left := by decide +kernel

private def box34449_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram16_right 0 0 3 9 (-118681830399524) true).map Grid.toRows)
private def box34449_13_gram24_right : Option (Grid 11) := box34449_13_gram24_rightRows.map Grid.ofRows
private theorem box34449_13_gram24_right_eq : splitChild? row34449Orientation.signs box34449_13_gram16_right 0 0 3 9 (-118681830399524) true = box34449_13_gram24_right := by decide +kernel

private def box34449_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram24_left.bind (run row34449Orientation.signs 8 0x607270627681327021608793759392738273714370436081a798a398739871938093a95390419431))).map Grid.toRows)
private def box34449_13_gram25_run0 : Option (Grid 11) := box34449_13_gram25_run0Rows.map Grid.ofRows
private theorem box34449_13_gram25_run0_eq : (box34449_13_gram24_left.bind (run row34449Orientation.signs 8 0x607270627681327021608793759392738273714370436081a798a398739871938093a95390419431)) = box34449_13_gram25_run0 := by decide +kernel

private def box34449_13_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram25_run0.bind (run row34449Orientation.signs 8 0x607270627681327021608793759392738273714370436081))).map Grid.toRows)
private def box34449_13_gram25_run8 : Option (Grid 11) := box34449_13_gram25_run8Rows.map Grid.ofRows
private theorem box34449_13_gram25_run8_eq : (box34449_13_gram25_run0.bind (run row34449Orientation.signs 8 0x607270627681327021608793759392738273714370436081)) = box34449_13_gram25_run8 := by decide +kernel

private def box34449_13_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram25_run8.bind (run row34449Orientation.signs 4 0x6072706276813270))).map Grid.toRows)
private def box34449_13_gram25_run16 : Option (Grid 11) := box34449_13_gram25_run16Rows.map Grid.ofRows
private theorem box34449_13_gram25_run16_eq : (box34449_13_gram25_run8.bind (run row34449Orientation.signs 4 0x6072706276813270)) = box34449_13_gram25_run16 := by decide +kernel

private theorem box34449_13_gram25_run : box34449_13_gram24_left.bind (run row34449Orientation.signs 20 0x607270627681327021608793759392738273714370436081a798a398739871938093a95390419431) = box34449_13_gram25_run16 :=
  run_from_eq row34449Orientation.signs 8 12 0x607270627681327021608793759392738273714370436081a798a398739871938093a95390419431 box34449_13_gram25_run0_eq (run_from_eq row34449Orientation.signs 8 4 0x607270627681327021608793759392738273714370436081 box34449_13_gram25_run8_eq (box34449_13_gram25_run16_eq))

private def box34449_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram25_run16 0 0 1 9 (88835589508000) false).map Grid.toRows)
private def box34449_13_gram25_left : Option (Grid 11) := box34449_13_gram25_leftRows.map Grid.ofRows
private theorem box34449_13_gram25_left_eq : splitChild? row34449Orientation.signs box34449_13_gram25_run16 0 0 1 9 (88835589508000) false = box34449_13_gram25_left := by decide +kernel

private def box34449_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram25_run16 0 0 1 9 (88835589508000) true).map Grid.toRows)
private def box34449_13_gram25_right : Option (Grid 11) := box34449_13_gram25_rightRows.map Grid.ofRows
private theorem box34449_13_gram25_right_eq : splitChild? row34449Orientation.signs box34449_13_gram25_run16 0 0 1 9 (88835589508000) true = box34449_13_gram25_right := by decide +kernel

private def box34449_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram25_left.bind (run row34449Orientation.signs 8 0x942042a6a2739273a7539072a76276427591a2612180327076409240714082a642a6a273706276816081a261429021808670a195a7648093a753a4537591549190419431))).map Grid.toRows)
private def box34449_13_gram26_run0 : Option (Grid 11) := box34449_13_gram26_run0Rows.map Grid.ofRows
private theorem box34449_13_gram26_run0_eq : (box34449_13_gram25_left.bind (run row34449Orientation.signs 8 0x942042a6a2739273a7539072a76276427591a2612180327076409240714082a642a6a273706276816081a261429021808670a195a7648093a753a4537591549190419431)) = box34449_13_gram26_run0 := by decide +kernel

private def box34449_13_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram26_run0.bind (run row34449Orientation.signs 8 0x942042a6a2739273a7539072a76276427591a2612180327076409240714082a642a6a273706276816081a261429021808670a195))).map Grid.toRows)
private def box34449_13_gram26_run8 : Option (Grid 11) := box34449_13_gram26_run8Rows.map Grid.ofRows
private theorem box34449_13_gram26_run8_eq : (box34449_13_gram26_run0.bind (run row34449Orientation.signs 8 0x942042a6a2739273a7539072a76276427591a2612180327076409240714082a642a6a273706276816081a261429021808670a195)) = box34449_13_gram26_run8 := by decide +kernel

private def box34449_13_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram26_run8.bind (run row34449Orientation.signs 8 0x942042a6a2739273a7539072a76276427591a2612180327076409240714082a642a6a273))).map Grid.toRows)
private def box34449_13_gram26_run16 : Option (Grid 11) := box34449_13_gram26_run16Rows.map Grid.ofRows
private theorem box34449_13_gram26_run16_eq : (box34449_13_gram26_run8.bind (run row34449Orientation.signs 8 0x942042a6a2739273a7539072a76276427591a2612180327076409240714082a642a6a273)) = box34449_13_gram26_run16 := by decide +kernel

private def box34449_13_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram26_run16.bind (run row34449Orientation.signs 8 0x942042a6a2739273a7539072a76276427591a261))).map Grid.toRows)
private def box34449_13_gram26_run24 : Option (Grid 11) := box34449_13_gram26_run24Rows.map Grid.ofRows
private theorem box34449_13_gram26_run24_eq : (box34449_13_gram26_run16.bind (run row34449Orientation.signs 8 0x942042a6a2739273a7539072a76276427591a261)) = box34449_13_gram26_run24 := by decide +kernel

private def box34449_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram26_run24.bind (run row34449Orientation.signs 2 0x942042a6))).map Grid.toRows)
private def box34449_13_gram26_run32 : Option (Grid 11) := box34449_13_gram26_run32Rows.map Grid.ofRows
private theorem box34449_13_gram26_run32_eq : (box34449_13_gram26_run24.bind (run row34449Orientation.signs 2 0x942042a6)) = box34449_13_gram26_run32 := by decide +kernel

private theorem box34449_13_gram26_run : box34449_13_gram25_left.bind (run row34449Orientation.signs 34 0x942042a6a2739273a7539072a76276427591a2612180327076409240714082a642a6a273706276816081a261429021808670a195a7648093a753a4537591549190419431) = box34449_13_gram26_run32 :=
  run_from_eq row34449Orientation.signs 8 26 0x942042a6a2739273a7539072a76276427591a2612180327076409240714082a642a6a273706276816081a261429021808670a195a7648093a753a4537591549190419431 box34449_13_gram26_run0_eq (run_from_eq row34449Orientation.signs 8 18 0x942042a6a2739273a7539072a76276427591a2612180327076409240714082a642a6a273706276816081a261429021808670a195 box34449_13_gram26_run8_eq (run_from_eq row34449Orientation.signs 8 10 0x942042a6a2739273a7539072a76276427591a2612180327076409240714082a642a6a273 box34449_13_gram26_run16_eq (run_from_eq row34449Orientation.signs 8 2 0x942042a6a2739273a7539072a76276427591a261 box34449_13_gram26_run24_eq (box34449_13_gram26_run32_eq))))

def box34449_13_gram26 : Tree 11 := .close 34 0x942042a6a2739273a7539072a76276427591a2612180327076409240714082a642a6a273706276816081a261429021808670a195a7648093a753a4537591549190419431
private theorem box34449_13_gram26_checked : box34449_13_gram26.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box34449_13_gram26_run (by decide +kernel)

private def box34449_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram25_right.bind (run row34449Orientation.signs 8 0x3210328782a621a661747683a2738273a75386a17591a261861032102197a19563a46174a76471938093a453549194319031))).map Grid.toRows)
private def box34449_13_gram27_run0 : Option (Grid 11) := box34449_13_gram27_run0Rows.map Grid.ofRows
private theorem box34449_13_gram27_run0_eq : (box34449_13_gram25_right.bind (run row34449Orientation.signs 8 0x3210328782a621a661747683a2738273a75386a17591a261861032102197a19563a46174a76471938093a453549194319031)) = box34449_13_gram27_run0 := by decide +kernel

private def box34449_13_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram27_run0.bind (run row34449Orientation.signs 8 0x3210328782a621a661747683a2738273a75386a17591a261861032102197a19563a4))).map Grid.toRows)
private def box34449_13_gram27_run8 : Option (Grid 11) := box34449_13_gram27_run8Rows.map Grid.ofRows
private theorem box34449_13_gram27_run8_eq : (box34449_13_gram27_run0.bind (run row34449Orientation.signs 8 0x3210328782a621a661747683a2738273a75386a17591a261861032102197a19563a4)) = box34449_13_gram27_run8 := by decide +kernel

private def box34449_13_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram27_run8.bind (run row34449Orientation.signs 8 0x3210328782a621a661747683a2738273a753))).map Grid.toRows)
private def box34449_13_gram27_run16 : Option (Grid 11) := box34449_13_gram27_run16Rows.map Grid.ofRows
private theorem box34449_13_gram27_run16_eq : (box34449_13_gram27_run8.bind (run row34449Orientation.signs 8 0x3210328782a621a661747683a2738273a753)) = box34449_13_gram27_run16 := by decide +kernel

private def box34449_13_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram27_run16.bind (run row34449Orientation.signs 1 0x3210))).map Grid.toRows)
private def box34449_13_gram27_run24 : Option (Grid 11) := box34449_13_gram27_run24Rows.map Grid.ofRows
private theorem box34449_13_gram27_run24_eq : (box34449_13_gram27_run16.bind (run row34449Orientation.signs 1 0x3210)) = box34449_13_gram27_run24 := by decide +kernel

private theorem box34449_13_gram27_run : box34449_13_gram25_right.bind (run row34449Orientation.signs 25 0x3210328782a621a661747683a2738273a75386a17591a261861032102197a19563a46174a76471938093a453549194319031) = box34449_13_gram27_run24 :=
  run_from_eq row34449Orientation.signs 8 17 0x3210328782a621a661747683a2738273a75386a17591a261861032102197a19563a46174a76471938093a453549194319031 box34449_13_gram27_run0_eq (run_from_eq row34449Orientation.signs 8 9 0x3210328782a621a661747683a2738273a75386a17591a261861032102197a19563a4 box34449_13_gram27_run8_eq (run_from_eq row34449Orientation.signs 8 1 0x3210328782a621a661747683a2738273a753 box34449_13_gram27_run16_eq (box34449_13_gram27_run24_eq)))

def box34449_13_gram27 : Tree 11 := .close 25 0x3210328782a621a661747683a2738273a75386a17591a261861032102197a19563a46174a76471938093a453549194319031
private theorem box34449_13_gram27_checked : box34449_13_gram27.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box34449_13_gram27_run (by decide +kernel)

def box34449_13_gram25 : Tree 11 := .split 20 0x607270627681327021608793759392738273714370436081a798a398739871938093a95390419431 1 9 (88835589508000) box34449_13_gram26 box34449_13_gram27
private theorem box34449_13_gram25_checked : box34449_13_gram25.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box34449_13_gram25_run box34449_13_gram25_left_eq box34449_13_gram25_right_eq box34449_13_gram26_checked box34449_13_gram27_checked

private def box34449_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram24_right.bind (run row34449Orientation.signs 3 0xa79587937593))).map Grid.toRows)
private def box34449_13_gram28_run0 : Option (Grid 11) := box34449_13_gram28_run0Rows.map Grid.ofRows
private theorem box34449_13_gram28_run0_eq : (box34449_13_gram24_right.bind (run row34449Orientation.signs 3 0xa79587937593)) = box34449_13_gram28_run0 := by decide +kernel

private theorem box34449_13_gram28_run : box34449_13_gram24_right.bind (run row34449Orientation.signs 3 0xa79587937593) = box34449_13_gram28_run0 :=
  box34449_13_gram28_run0_eq

private def box34449_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram28_run0 0 0 1 9 (88835589508000) false).map Grid.toRows)
private def box34449_13_gram28_left : Option (Grid 11) := box34449_13_gram28_leftRows.map Grid.ofRows
private theorem box34449_13_gram28_left_eq : splitChild? row34449Orientation.signs box34449_13_gram28_run0 0 0 1 9 (88835589508000) false = box34449_13_gram28_left := by decide +kernel

private def box34449_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram28_run0 0 0 1 9 (88835589508000) true).map Grid.toRows)
private def box34449_13_gram28_right : Option (Grid 11) := box34449_13_gram28_rightRows.map Grid.ofRows
private theorem box34449_13_gram28_right_eq : splitChild? row34449Orientation.signs box34449_13_gram28_run0 0 0 1 9 (88835589508000) true = box34449_13_gram28_right := by decide +kernel

private def box34449_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram28_left.bind (run row34449Orientation.signs 2 0x76818193))).map Grid.toRows)
private def box34449_13_gram29_run0 : Option (Grid 11) := box34449_13_gram29_run0Rows.map Grid.ofRows
private theorem box34449_13_gram29_run0_eq : (box34449_13_gram28_left.bind (run row34449Orientation.signs 2 0x76818193)) = box34449_13_gram29_run0 := by decide +kernel

private theorem box34449_13_gram29_run : box34449_13_gram28_left.bind (run row34449Orientation.signs 2 0x76818193) = box34449_13_gram29_run0 :=
  box34449_13_gram29_run0_eq

private def box34449_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram29_run0 0 0 3 9 (-109947613028557) false).map Grid.toRows)
private def box34449_13_gram29_left : Option (Grid 11) := box34449_13_gram29_leftRows.map Grid.ofRows
private theorem box34449_13_gram29_left_eq : splitChild? row34449Orientation.signs box34449_13_gram29_run0 0 0 3 9 (-109947613028557) false = box34449_13_gram29_left := by decide +kernel

private def box34449_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram29_run0 0 0 3 9 (-109947613028557) true).map Grid.toRows)
private def box34449_13_gram29_right : Option (Grid 11) := box34449_13_gram29_rightRows.map Grid.ofRows
private theorem box34449_13_gram29_right_eq : splitChild? row34449Orientation.signs box34449_13_gram29_run0 0 0 3 9 (-109947613028557) true = box34449_13_gram29_right := by decide +kernel

private def box34449_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram29_left.bind (run row34449Orientation.signs 8 0x906490736072706296a1769196816081704194707140713096a586a5a19596746574907475937093a953706265a176816081a3987398a19571948793859381938093a9535491539194319031))).map Grid.toRows)
private def box34449_13_gram30_run0 : Option (Grid 11) := box34449_13_gram30_run0Rows.map Grid.ofRows
private theorem box34449_13_gram30_run0_eq : (box34449_13_gram29_left.bind (run row34449Orientation.signs 8 0x906490736072706296a1769196816081704194707140713096a586a5a19596746574907475937093a953706265a176816081a3987398a19571948793859381938093a9535491539194319031)) = box34449_13_gram30_run0 := by decide +kernel

private def box34449_13_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram30_run0.bind (run row34449Orientation.signs 8 0x906490736072706296a1769196816081704194707140713096a586a5a19596746574907475937093a953706265a176816081a3987398a19571948793))).map Grid.toRows)
private def box34449_13_gram30_run8 : Option (Grid 11) := box34449_13_gram30_run8Rows.map Grid.ofRows
private theorem box34449_13_gram30_run8_eq : (box34449_13_gram30_run0.bind (run row34449Orientation.signs 8 0x906490736072706296a1769196816081704194707140713096a586a5a19596746574907475937093a953706265a176816081a3987398a19571948793)) = box34449_13_gram30_run8 := by decide +kernel

private def box34449_13_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram30_run8.bind (run row34449Orientation.signs 8 0x906490736072706296a1769196816081704194707140713096a586a5a19596746574907475937093a9537062))).map Grid.toRows)
private def box34449_13_gram30_run16 : Option (Grid 11) := box34449_13_gram30_run16Rows.map Grid.ofRows
private theorem box34449_13_gram30_run16_eq : (box34449_13_gram30_run8.bind (run row34449Orientation.signs 8 0x906490736072706296a1769196816081704194707140713096a586a5a19596746574907475937093a9537062)) = box34449_13_gram30_run16 := by decide +kernel

private def box34449_13_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram30_run16.bind (run row34449Orientation.signs 8 0x906490736072706296a1769196816081704194707140713096a586a5))).map Grid.toRows)
private def box34449_13_gram30_run24 : Option (Grid 11) := box34449_13_gram30_run24Rows.map Grid.ofRows
private theorem box34449_13_gram30_run24_eq : (box34449_13_gram30_run16.bind (run row34449Orientation.signs 8 0x906490736072706296a1769196816081704194707140713096a586a5)) = box34449_13_gram30_run24 := by decide +kernel

private def box34449_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram30_run24.bind (run row34449Orientation.signs 6 0x906490736072706296a17691))).map Grid.toRows)
private def box34449_13_gram30_run32 : Option (Grid 11) := box34449_13_gram30_run32Rows.map Grid.ofRows
private theorem box34449_13_gram30_run32_eq : (box34449_13_gram30_run24.bind (run row34449Orientation.signs 6 0x906490736072706296a17691)) = box34449_13_gram30_run32 := by decide +kernel

private theorem box34449_13_gram30_run : box34449_13_gram29_left.bind (run row34449Orientation.signs 38 0x906490736072706296a1769196816081704194707140713096a586a5a19596746574907475937093a953706265a176816081a3987398a19571948793859381938093a9535491539194319031) = box34449_13_gram30_run32 :=
  run_from_eq row34449Orientation.signs 8 30 0x906490736072706296a1769196816081704194707140713096a586a5a19596746574907475937093a953706265a176816081a3987398a19571948793859381938093a9535491539194319031 box34449_13_gram30_run0_eq (run_from_eq row34449Orientation.signs 8 22 0x906490736072706296a1769196816081704194707140713096a586a5a19596746574907475937093a953706265a176816081a3987398a19571948793 box34449_13_gram30_run8_eq (run_from_eq row34449Orientation.signs 8 14 0x906490736072706296a1769196816081704194707140713096a586a5a19596746574907475937093a9537062 box34449_13_gram30_run16_eq (run_from_eq row34449Orientation.signs 8 6 0x906490736072706296a1769196816081704194707140713096a586a5 box34449_13_gram30_run24_eq (box34449_13_gram30_run32_eq))))

def box34449_13_gram30 : Tree 11 := .close 38 0x906490736072706296a1769196816081704194707140713096a586a5a19596746574907475937093a953706265a176816081a3987398a19571948793859381938093a9535491539194319031
private theorem box34449_13_gram30_checked : box34449_13_gram30.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box34449_13_gram30_run (by decide +kernel)

private def box34449_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram29_right.bind (run row34449Orientation.signs 8 0x6072769196817081608196a586a57194967465748593759381938093a95365435491539194319031))).map Grid.toRows)
private def box34449_13_gram31_run0 : Option (Grid 11) := box34449_13_gram31_run0Rows.map Grid.ofRows
private theorem box34449_13_gram31_run0_eq : (box34449_13_gram29_right.bind (run row34449Orientation.signs 8 0x6072769196817081608196a586a57194967465748593759381938093a95365435491539194319031)) = box34449_13_gram31_run0 := by decide +kernel

private def box34449_13_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram31_run0.bind (run row34449Orientation.signs 8 0x6072769196817081608196a586a571949674657485937593))).map Grid.toRows)
private def box34449_13_gram31_run8 : Option (Grid 11) := box34449_13_gram31_run8Rows.map Grid.ofRows
private theorem box34449_13_gram31_run8_eq : (box34449_13_gram31_run0.bind (run row34449Orientation.signs 8 0x6072769196817081608196a586a571949674657485937593)) = box34449_13_gram31_run8 := by decide +kernel

private def box34449_13_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram31_run8.bind (run row34449Orientation.signs 4 0x6072769196817081))).map Grid.toRows)
private def box34449_13_gram31_run16 : Option (Grid 11) := box34449_13_gram31_run16Rows.map Grid.ofRows
private theorem box34449_13_gram31_run16_eq : (box34449_13_gram31_run8.bind (run row34449Orientation.signs 4 0x6072769196817081)) = box34449_13_gram31_run16 := by decide +kernel

private theorem box34449_13_gram31_run : box34449_13_gram29_right.bind (run row34449Orientation.signs 20 0x6072769196817081608196a586a57194967465748593759381938093a95365435491539194319031) = box34449_13_gram31_run16 :=
  run_from_eq row34449Orientation.signs 8 12 0x6072769196817081608196a586a57194967465748593759381938093a95365435491539194319031 box34449_13_gram31_run0_eq (run_from_eq row34449Orientation.signs 8 4 0x6072769196817081608196a586a571949674657485937593 box34449_13_gram31_run8_eq (box34449_13_gram31_run16_eq))

def box34449_13_gram31 : Tree 11 := .close 20 0x6072769196817081608196a586a57194967465748593759381938093a95365435491539194319031
private theorem box34449_13_gram31_checked : box34449_13_gram31.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box34449_13_gram31_run (by decide +kernel)

def box34449_13_gram29 : Tree 11 := .split 2 0x76818193 3 9 (-109947613028557) box34449_13_gram30 box34449_13_gram31
private theorem box34449_13_gram29_checked : box34449_13_gram29.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box34449_13_gram29_run box34449_13_gram29_left_eq box34449_13_gram29_right_eq box34449_13_gram30_checked box34449_13_gram31_checked

private def box34449_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram28_right.bind (run row34449Orientation.signs 1 0x2160))).map Grid.toRows)
private def box34449_13_gram32_run0 : Option (Grid 11) := box34449_13_gram32_run0Rows.map Grid.ofRows
private theorem box34449_13_gram32_run0_eq : (box34449_13_gram28_right.bind (run row34449Orientation.signs 1 0x2160)) = box34449_13_gram32_run0 := by decide +kernel

private theorem box34449_13_gram32_run : box34449_13_gram28_right.bind (run row34449Orientation.signs 1 0x2160) = box34449_13_gram32_run0 :=
  box34449_13_gram32_run0_eq

private def box34449_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram32_run0 0 0 3 9 (-109947613028557) false).map Grid.toRows)
private def box34449_13_gram32_left : Option (Grid 11) := box34449_13_gram32_leftRows.map Grid.ofRows
private theorem box34449_13_gram32_left_eq : splitChild? row34449Orientation.signs box34449_13_gram32_run0 0 0 3 9 (-109947613028557) false = box34449_13_gram32_left := by decide +kernel

private def box34449_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram32_run0 0 0 3 9 (-109947613028557) true).map Grid.toRows)
private def box34449_13_gram32_right : Option (Grid 11) := box34449_13_gram32_rightRows.map Grid.ofRows
private theorem box34449_13_gram32_right_eq : splitChild? row34449Orientation.signs box34449_13_gram32_run0 0 0 3 9 (-109947613028557) true = box34449_13_gram32_right := by decide +kernel

private def box34449_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram32_left.bind (run row34449Orientation.signs 8 0x9273827376813210218087938273a39873988093849190419431))).map Grid.toRows)
private def box34449_13_gram33_run0 : Option (Grid 11) := box34449_13_gram33_run0Rows.map Grid.ofRows
private theorem box34449_13_gram33_run0_eq : (box34449_13_gram32_left.bind (run row34449Orientation.signs 8 0x9273827376813210218087938273a39873988093849190419431)) = box34449_13_gram33_run0 := by decide +kernel

private def box34449_13_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram33_run0.bind (run row34449Orientation.signs 5 0x92738273768132102180))).map Grid.toRows)
private def box34449_13_gram33_run8 : Option (Grid 11) := box34449_13_gram33_run8Rows.map Grid.ofRows
private theorem box34449_13_gram33_run8_eq : (box34449_13_gram33_run0.bind (run row34449Orientation.signs 5 0x92738273768132102180)) = box34449_13_gram33_run8 := by decide +kernel

private theorem box34449_13_gram33_run : box34449_13_gram32_left.bind (run row34449Orientation.signs 13 0x9273827376813210218087938273a39873988093849190419431) = box34449_13_gram33_run8 :=
  run_from_eq row34449Orientation.signs 8 5 0x9273827376813210218087938273a39873988093849190419431 box34449_13_gram33_run0_eq (box34449_13_gram33_run8_eq)

private def box34449_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram33_run8 0 0 1 9 (95024492582794) false).map Grid.toRows)
private def box34449_13_gram33_left : Option (Grid 11) := box34449_13_gram33_leftRows.map Grid.ofRows
private theorem box34449_13_gram33_left_eq : splitChild? row34449Orientation.signs box34449_13_gram33_run8 0 0 1 9 (95024492582794) false = box34449_13_gram33_left := by decide +kernel

private def box34449_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram33_run8 0 0 1 9 (95024492582794) true).map Grid.toRows)
private def box34449_13_gram33_right : Option (Grid 11) := box34449_13_gram33_rightRows.map Grid.ofRows
private theorem box34449_13_gram33_right_eq : splitChild? row34449Orientation.signs box34449_13_gram33_run8 0 0 1 9 (95024492582794) true = box34449_13_gram33_right := by decide +kernel

private def box34449_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram33_left.bind (run row34449Orientation.signs 7 0x3210218081438493809390419431))).map Grid.toRows)
private def box34449_13_gram34_run0 : Option (Grid 11) := box34449_13_gram34_run0Rows.map Grid.ofRows
private theorem box34449_13_gram34_run0_eq : (box34449_13_gram33_left.bind (run row34449Orientation.signs 7 0x3210218081438493809390419431)) = box34449_13_gram34_run0 := by decide +kernel

private theorem box34449_13_gram34_run : box34449_13_gram33_left.bind (run row34449Orientation.signs 7 0x3210218081438493809390419431) = box34449_13_gram34_run0 :=
  box34449_13_gram34_run0_eq

private def box34449_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram34_run0 0 0 3 9 (-114314721714041) false).map Grid.toRows)
private def box34449_13_gram34_left : Option (Grid 11) := box34449_13_gram34_leftRows.map Grid.ofRows
private theorem box34449_13_gram34_left_eq : splitChild? row34449Orientation.signs box34449_13_gram34_run0 0 0 3 9 (-114314721714041) false = box34449_13_gram34_left := by decide +kernel

private def box34449_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram34_run0 0 0 3 9 (-114314721714041) true).map Grid.toRows)
private def box34449_13_gram34_right : Option (Grid 11) := box34449_13_gram34_rightRows.map Grid.ofRows
private theorem box34449_13_gram34_right_eq : splitChild? row34449Orientation.signs box34449_13_gram34_run0 0 0 3 9 (-114314721714041) true = box34449_13_gram34_right := by decide +kernel

private def box34449_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram34_left.bind (run row34449Orientation.signs 8 0x324042303210328782a642a6a2738273a753a453864386a1a2612180a3987398a195a7647593849381938093a953a4535491539194319031))).map Grid.toRows)
private def box34449_13_gram35_run0 : Option (Grid 11) := box34449_13_gram35_run0Rows.map Grid.ofRows
private theorem box34449_13_gram35_run0_eq : (box34449_13_gram34_left.bind (run row34449Orientation.signs 8 0x324042303210328782a642a6a2738273a753a453864386a1a2612180a3987398a195a7647593849381938093a953a4535491539194319031)) = box34449_13_gram35_run0 := by decide +kernel

private def box34449_13_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram35_run0.bind (run row34449Orientation.signs 8 0x324042303210328782a642a6a2738273a753a453864386a1a2612180a3987398a195a76475938493))).map Grid.toRows)
private def box34449_13_gram35_run8 : Option (Grid 11) := box34449_13_gram35_run8Rows.map Grid.ofRows
private theorem box34449_13_gram35_run8_eq : (box34449_13_gram35_run0.bind (run row34449Orientation.signs 8 0x324042303210328782a642a6a2738273a753a453864386a1a2612180a3987398a195a76475938493)) = box34449_13_gram35_run8 := by decide +kernel

private def box34449_13_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram35_run8.bind (run row34449Orientation.signs 8 0x324042303210328782a642a6a2738273a753a453864386a1))).map Grid.toRows)
private def box34449_13_gram35_run16 : Option (Grid 11) := box34449_13_gram35_run16Rows.map Grid.ofRows
private theorem box34449_13_gram35_run16_eq : (box34449_13_gram35_run8.bind (run row34449Orientation.signs 8 0x324042303210328782a642a6a2738273a753a453864386a1)) = box34449_13_gram35_run16 := by decide +kernel

private def box34449_13_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram35_run16.bind (run row34449Orientation.signs 4 0x3240423032103287))).map Grid.toRows)
private def box34449_13_gram35_run24 : Option (Grid 11) := box34449_13_gram35_run24Rows.map Grid.ofRows
private theorem box34449_13_gram35_run24_eq : (box34449_13_gram35_run16.bind (run row34449Orientation.signs 4 0x3240423032103287)) = box34449_13_gram35_run24 := by decide +kernel

private theorem box34449_13_gram35_run : box34449_13_gram34_left.bind (run row34449Orientation.signs 28 0x324042303210328782a642a6a2738273a753a453864386a1a2612180a3987398a195a7647593849381938093a953a4535491539194319031) = box34449_13_gram35_run24 :=
  run_from_eq row34449Orientation.signs 8 20 0x324042303210328782a642a6a2738273a753a453864386a1a2612180a3987398a195a7647593849381938093a953a4535491539194319031 box34449_13_gram35_run0_eq (run_from_eq row34449Orientation.signs 8 12 0x324042303210328782a642a6a2738273a753a453864386a1a2612180a3987398a195a76475938493 box34449_13_gram35_run8_eq (run_from_eq row34449Orientation.signs 8 4 0x324042303210328782a642a6a2738273a753a453864386a1 box34449_13_gram35_run16_eq (box34449_13_gram35_run24_eq)))

def box34449_13_gram35 : Tree 11 := .close 28 0x324042303210328782a642a6a2738273a753a453864386a1a2612180a3987398a195a7647593849381938093a953a4535491539194319031
private theorem box34449_13_gram35_checked : box34449_13_gram35.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box34449_13_gram35_run (by decide +kernel)

private def box34449_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram34_right.bind (run row34449Orientation.signs 8 0x7062768160816021218086a571947094657485937593819380935491539194319031))).map Grid.toRows)
private def box34449_13_gram36_run0 : Option (Grid 11) := box34449_13_gram36_run0Rows.map Grid.ofRows
private theorem box34449_13_gram36_run0_eq : (box34449_13_gram34_right.bind (run row34449Orientation.signs 8 0x7062768160816021218086a571947094657485937593819380935491539194319031)) = box34449_13_gram36_run0 := by decide +kernel

private def box34449_13_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram36_run0.bind (run row34449Orientation.signs 8 0x7062768160816021218086a5719470946574))).map Grid.toRows)
private def box34449_13_gram36_run8 : Option (Grid 11) := box34449_13_gram36_run8Rows.map Grid.ofRows
private theorem box34449_13_gram36_run8_eq : (box34449_13_gram36_run0.bind (run row34449Orientation.signs 8 0x7062768160816021218086a5719470946574)) = box34449_13_gram36_run8 := by decide +kernel

private def box34449_13_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram36_run8.bind (run row34449Orientation.signs 1 0x7062))).map Grid.toRows)
private def box34449_13_gram36_run16 : Option (Grid 11) := box34449_13_gram36_run16Rows.map Grid.ofRows
private theorem box34449_13_gram36_run16_eq : (box34449_13_gram36_run8.bind (run row34449Orientation.signs 1 0x7062)) = box34449_13_gram36_run16 := by decide +kernel

private theorem box34449_13_gram36_run : box34449_13_gram34_right.bind (run row34449Orientation.signs 17 0x7062768160816021218086a571947094657485937593819380935491539194319031) = box34449_13_gram36_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0x7062768160816021218086a571947094657485937593819380935491539194319031 box34449_13_gram36_run0_eq (run_from_eq row34449Orientation.signs 8 1 0x7062768160816021218086a5719470946574 box34449_13_gram36_run8_eq (box34449_13_gram36_run16_eq))

def box34449_13_gram36 : Tree 11 := .close 17 0x7062768160816021218086a571947094657485937593819380935491539194319031
private theorem box34449_13_gram36_checked : box34449_13_gram36.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box34449_13_gram36_run (by decide +kernel)

def box34449_13_gram34 : Tree 11 := .split 7 0x3210218081438493809390419431 3 9 (-114314721714041) box34449_13_gram35 box34449_13_gram36
private theorem box34449_13_gram34_checked : box34449_13_gram34.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram33_left = true :=
  Tree.checkToFrom_split_eq box34449_13_gram34_run box34449_13_gram34_left_eq box34449_13_gram34_right_eq box34449_13_gram35_checked box34449_13_gram36_checked

private def box34449_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram33_right.bind (run row34449Orientation.signs 8 0xa162a1525291a2819281a261826152612180824082a642a6a273a753a453864386a1a2614290a398a1956574a76475938493a953a4535491539194319031))).map Grid.toRows)
private def box34449_13_gram37_run0 : Option (Grid 11) := box34449_13_gram37_run0Rows.map Grid.ofRows
private theorem box34449_13_gram37_run0_eq : (box34449_13_gram33_right.bind (run row34449Orientation.signs 8 0xa162a1525291a2819281a261826152612180824082a642a6a273a753a453864386a1a2614290a398a1956574a76475938493a953a4535491539194319031)) = box34449_13_gram37_run0 := by decide +kernel

private def box34449_13_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram37_run0.bind (run row34449Orientation.signs 8 0xa162a1525291a2819281a261826152612180824082a642a6a273a753a453864386a1a2614290a398a1956574a764))).map Grid.toRows)
private def box34449_13_gram37_run8 : Option (Grid 11) := box34449_13_gram37_run8Rows.map Grid.ofRows
private theorem box34449_13_gram37_run8_eq : (box34449_13_gram37_run0.bind (run row34449Orientation.signs 8 0xa162a1525291a2819281a261826152612180824082a642a6a273a753a453864386a1a2614290a398a1956574a764)) = box34449_13_gram37_run8 := by decide +kernel

private def box34449_13_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram37_run8.bind (run row34449Orientation.signs 8 0xa162a1525291a2819281a261826152612180824082a642a6a273a753a453))).map Grid.toRows)
private def box34449_13_gram37_run16 : Option (Grid 11) := box34449_13_gram37_run16Rows.map Grid.ofRows
private theorem box34449_13_gram37_run16_eq : (box34449_13_gram37_run8.bind (run row34449Orientation.signs 8 0xa162a1525291a2819281a261826152612180824082a642a6a273a753a453)) = box34449_13_gram37_run16 := by decide +kernel

private def box34449_13_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram37_run16.bind (run row34449Orientation.signs 7 0xa162a1525291a2819281a2618261))).map Grid.toRows)
private def box34449_13_gram37_run24 : Option (Grid 11) := box34449_13_gram37_run24Rows.map Grid.ofRows
private theorem box34449_13_gram37_run24_eq : (box34449_13_gram37_run16.bind (run row34449Orientation.signs 7 0xa162a1525291a2819281a2618261)) = box34449_13_gram37_run24 := by decide +kernel

private theorem box34449_13_gram37_run : box34449_13_gram33_right.bind (run row34449Orientation.signs 31 0xa162a1525291a2819281a261826152612180824082a642a6a273a753a453864386a1a2614290a398a1956574a76475938493a953a4535491539194319031) = box34449_13_gram37_run24 :=
  run_from_eq row34449Orientation.signs 8 23 0xa162a1525291a2819281a261826152612180824082a642a6a273a753a453864386a1a2614290a398a1956574a76475938493a953a4535491539194319031 box34449_13_gram37_run0_eq (run_from_eq row34449Orientation.signs 8 15 0xa162a1525291a2819281a261826152612180824082a642a6a273a753a453864386a1a2614290a398a1956574a764 box34449_13_gram37_run8_eq (run_from_eq row34449Orientation.signs 8 7 0xa162a1525291a2819281a261826152612180824082a642a6a273a753a453 box34449_13_gram37_run16_eq (box34449_13_gram37_run24_eq)))

def box34449_13_gram37 : Tree 11 := .close 31 0xa162a1525291a2819281a261826152612180824082a642a6a273a753a453864386a1a2614290a398a1956574a76475938493a953a4535491539194319031
private theorem box34449_13_gram37_checked : box34449_13_gram37.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box34449_13_gram37_run (by decide +kernel)

def box34449_13_gram33 : Tree 11 := .split 13 0x9273827376813210218087938273a39873988093849190419431 1 9 (95024492582794) box34449_13_gram34 box34449_13_gram37
private theorem box34449_13_gram33_checked : box34449_13_gram33.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box34449_13_gram33_run box34449_13_gram33_left_eq box34449_13_gram33_right_eq box34449_13_gram34_checked box34449_13_gram37_checked

private def box34449_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram32_right.bind (run row34449Orientation.signs 8 0x7064765465a3607270625491768187906340714076209410a39886a560949674907480939073607270627691659196816081a9617180947065a89674706286a186917681608186a5a195a9536591968196a865a8a398a9538691a39896a596746574a95365a17681a398a195879385937593819380937093a9535491539194319031))).map Grid.toRows)
private def box34449_13_gram38_run0 : Option (Grid 11) := box34449_13_gram38_run0Rows.map Grid.ofRows
private theorem box34449_13_gram38_run0_eq : (box34449_13_gram32_right.bind (run row34449Orientation.signs 8 0x7064765465a3607270625491768187906340714076209410a39886a560949674907480939073607270627691659196816081a9617180947065a89674706286a186917681608186a5a195a9536591968196a865a8a398a9538691a39896a596746574a95365a17681a398a195879385937593819380937093a9535491539194319031)) = box34449_13_gram38_run0 := by decide +kernel

private def box34449_13_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram38_run0.bind (run row34449Orientation.signs 8 0x7064765465a3607270625491768187906340714076209410a39886a560949674907480939073607270627691659196816081a9617180947065a89674706286a186917681608186a5a195a9536591968196a865a8a398a9538691a39896a596746574a95365a17681a398a195879385937593))).map Grid.toRows)
private def box34449_13_gram38_run8 : Option (Grid 11) := box34449_13_gram38_run8Rows.map Grid.ofRows
private theorem box34449_13_gram38_run8_eq : (box34449_13_gram38_run0.bind (run row34449Orientation.signs 8 0x7064765465a3607270625491768187906340714076209410a39886a560949674907480939073607270627691659196816081a9617180947065a89674706286a186917681608186a5a195a9536591968196a865a8a398a9538691a39896a596746574a95365a17681a398a195879385937593)) = box34449_13_gram38_run8 := by decide +kernel

private def box34449_13_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram38_run8.bind (run row34449Orientation.signs 8 0x7064765465a3607270625491768187906340714076209410a39886a560949674907480939073607270627691659196816081a9617180947065a89674706286a186917681608186a5a195a9536591968196a865a8a398a9538691a39896a596746574))).map Grid.toRows)
private def box34449_13_gram38_run16 : Option (Grid 11) := box34449_13_gram38_run16Rows.map Grid.ofRows
private theorem box34449_13_gram38_run16_eq : (box34449_13_gram38_run8.bind (run row34449Orientation.signs 8 0x7064765465a3607270625491768187906340714076209410a39886a560949674907480939073607270627691659196816081a9617180947065a89674706286a186917681608186a5a195a9536591968196a865a8a398a9538691a39896a596746574)) = box34449_13_gram38_run16 := by decide +kernel

private def box34449_13_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram38_run16.bind (run row34449Orientation.signs 8 0x7064765465a3607270625491768187906340714076209410a39886a560949674907480939073607270627691659196816081a9617180947065a89674706286a186917681608186a5a195a9536591968196a8))).map Grid.toRows)
private def box34449_13_gram38_run24 : Option (Grid 11) := box34449_13_gram38_run24Rows.map Grid.ofRows
private theorem box34449_13_gram38_run24_eq : (box34449_13_gram38_run16.bind (run row34449Orientation.signs 8 0x7064765465a3607270625491768187906340714076209410a39886a560949674907480939073607270627691659196816081a9617180947065a89674706286a186917681608186a5a195a9536591968196a8)) = box34449_13_gram38_run24 := by decide +kernel

private def box34449_13_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram38_run24.bind (run row34449Orientation.signs 8 0x7064765465a3607270625491768187906340714076209410a39886a560949674907480939073607270627691659196816081a9617180947065a89674706286a18691))).map Grid.toRows)
private def box34449_13_gram38_run32 : Option (Grid 11) := box34449_13_gram38_run32Rows.map Grid.ofRows
private theorem box34449_13_gram38_run32_eq : (box34449_13_gram38_run24.bind (run row34449Orientation.signs 8 0x7064765465a3607270625491768187906340714076209410a39886a560949674907480939073607270627691659196816081a9617180947065a89674706286a18691)) = box34449_13_gram38_run32 := by decide +kernel

private def box34449_13_gram38_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram38_run32.bind (run row34449Orientation.signs 8 0x7064765465a3607270625491768187906340714076209410a39886a560949674907480939073607270627691659196816081))).map Grid.toRows)
private def box34449_13_gram38_run40 : Option (Grid 11) := box34449_13_gram38_run40Rows.map Grid.ofRows
private theorem box34449_13_gram38_run40_eq : (box34449_13_gram38_run32.bind (run row34449Orientation.signs 8 0x7064765465a3607270625491768187906340714076209410a39886a560949674907480939073607270627691659196816081)) = box34449_13_gram38_run40 := by decide +kernel

private def box34449_13_gram38_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram38_run40.bind (run row34449Orientation.signs 8 0x7064765465a3607270625491768187906340714076209410a39886a5609496749074))).map Grid.toRows)
private def box34449_13_gram38_run48 : Option (Grid 11) := box34449_13_gram38_run48Rows.map Grid.ofRows
private theorem box34449_13_gram38_run48_eq : (box34449_13_gram38_run40.bind (run row34449Orientation.signs 8 0x7064765465a3607270625491768187906340714076209410a39886a5609496749074)) = box34449_13_gram38_run48 := by decide +kernel

private def box34449_13_gram38_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram38_run48.bind (run row34449Orientation.signs 8 0x7064765465a3607270625491768187906340))).map Grid.toRows)
private def box34449_13_gram38_run56 : Option (Grid 11) := box34449_13_gram38_run56Rows.map Grid.ofRows
private theorem box34449_13_gram38_run56_eq : (box34449_13_gram38_run48.bind (run row34449Orientation.signs 8 0x7064765465a3607270625491768187906340)) = box34449_13_gram38_run56 := by decide +kernel

private def box34449_13_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram38_run56.bind (run row34449Orientation.signs 1 0x7064))).map Grid.toRows)
private def box34449_13_gram38_run64 : Option (Grid 11) := box34449_13_gram38_run64Rows.map Grid.ofRows
private theorem box34449_13_gram38_run64_eq : (box34449_13_gram38_run56.bind (run row34449Orientation.signs 1 0x7064)) = box34449_13_gram38_run64 := by decide +kernel

private theorem box34449_13_gram38_run : box34449_13_gram32_right.bind (run row34449Orientation.signs 65 0x7064765465a3607270625491768187906340714076209410a39886a560949674907480939073607270627691659196816081a9617180947065a89674706286a186917681608186a5a195a9536591968196a865a8a398a9538691a39896a596746574a95365a17681a398a195879385937593819380937093a9535491539194319031) = box34449_13_gram38_run64 :=
  run_from_eq row34449Orientation.signs 8 57 0x7064765465a3607270625491768187906340714076209410a39886a560949674907480939073607270627691659196816081a9617180947065a89674706286a186917681608186a5a195a9536591968196a865a8a398a9538691a39896a596746574a95365a17681a398a195879385937593819380937093a9535491539194319031 box34449_13_gram38_run0_eq (run_from_eq row34449Orientation.signs 8 49 0x7064765465a3607270625491768187906340714076209410a39886a560949674907480939073607270627691659196816081a9617180947065a89674706286a186917681608186a5a195a9536591968196a865a8a398a9538691a39896a596746574a95365a17681a398a195879385937593 box34449_13_gram38_run8_eq (run_from_eq row34449Orientation.signs 8 41 0x7064765465a3607270625491768187906340714076209410a39886a560949674907480939073607270627691659196816081a9617180947065a89674706286a186917681608186a5a195a9536591968196a865a8a398a9538691a39896a596746574 box34449_13_gram38_run16_eq (run_from_eq row34449Orientation.signs 8 33 0x7064765465a3607270625491768187906340714076209410a39886a560949674907480939073607270627691659196816081a9617180947065a89674706286a186917681608186a5a195a9536591968196a8 box34449_13_gram38_run24_eq (run_from_eq row34449Orientation.signs 8 25 0x7064765465a3607270625491768187906340714076209410a39886a560949674907480939073607270627691659196816081a9617180947065a89674706286a18691 box34449_13_gram38_run32_eq (run_from_eq row34449Orientation.signs 8 17 0x7064765465a3607270625491768187906340714076209410a39886a560949674907480939073607270627691659196816081 box34449_13_gram38_run40_eq (run_from_eq row34449Orientation.signs 8 9 0x7064765465a3607270625491768187906340714076209410a39886a5609496749074 box34449_13_gram38_run48_eq (run_from_eq row34449Orientation.signs 8 1 0x7064765465a3607270625491768187906340 box34449_13_gram38_run56_eq (box34449_13_gram38_run64_eq))))))))

def box34449_13_gram38 : Tree 11 := .close 65 0x7064765465a3607270625491768187906340714076209410a39886a560949674907480939073607270627691659196816081a9617180947065a89674706286a186917681608186a5a195a9536591968196a865a8a398a9538691a39896a596746574a95365a17681a398a195879385937593819380937093a9535491539194319031
private theorem box34449_13_gram38_checked : box34449_13_gram38.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box34449_13_gram38_run (by decide +kernel)

def box34449_13_gram32 : Tree 11 := .split 1 0x2160 3 9 (-109947613028557) box34449_13_gram33 box34449_13_gram38
private theorem box34449_13_gram32_checked : box34449_13_gram32.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box34449_13_gram32_run box34449_13_gram32_left_eq box34449_13_gram32_right_eq box34449_13_gram33_checked box34449_13_gram38_checked

def box34449_13_gram28 : Tree 11 := .split 3 0xa79587937593 1 9 (88835589508000) box34449_13_gram29 box34449_13_gram32
private theorem box34449_13_gram28_checked : box34449_13_gram28.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box34449_13_gram28_run box34449_13_gram28_left_eq box34449_13_gram28_right_eq box34449_13_gram29_checked box34449_13_gram32_checked

def box34449_13_gram24 : Tree 11 := .split 0 0x0 3 9 (-118681830399524) box34449_13_gram25 box34449_13_gram28
private theorem box34449_13_gram24_checked : box34449_13_gram24.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box34449_13_gram24_run box34449_13_gram24_left_eq box34449_13_gram24_right_eq box34449_13_gram25_checked box34449_13_gram28_checked

def box34449_13_gram16 : Tree 11 := .split 2 0x85738793 1 9 (76457783358413) box34449_13_gram17 box34449_13_gram24
private theorem box34449_13_gram16_checked : box34449_13_gram16.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box34449_13_gram16_run box34449_13_gram16_left_eq box34449_13_gram16_right_eq box34449_13_gram17_checked box34449_13_gram24_checked

def box34449_13_gram14 : Tree 11 := .split 2 0xa3989341 3 9 (-136150265141458) box34449_13_gram15 box34449_13_gram16
private theorem box34449_13_gram14_checked : box34449_13_gram14.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box34449_13_gram14_run box34449_13_gram14_left_eq box34449_13_gram14_right_eq box34449_13_gram15_checked box34449_13_gram16_checked

def box34449_13_gram2 : Tree 11 := .split 2 0xa9539043 1 9 (51702171059239) box34449_13_gram3 box34449_13_gram14
private theorem box34449_13_gram2_checked : box34449_13_gram2.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box34449_13_gram2_run box34449_13_gram2_left_eq box34449_13_gram2_right_eq box34449_13_gram3_checked box34449_13_gram14_checked

private theorem box34449_13_gram39_run : box34449_13_gram1_right.bind (run row34449Orientation.signs 0 0x0) = box34449_13_gram1_right :=
  run_from_zero row34449Orientation.signs 0 box34449_13_gram1_right

private def box34449_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram1_right 0 0 3 9 (-51702171059240) false).map Grid.toRows)
private def box34449_13_gram39_left : Option (Grid 11) := box34449_13_gram39_leftRows.map Grid.ofRows
private theorem box34449_13_gram39_left_eq : splitChild? row34449Orientation.signs box34449_13_gram1_right 0 0 3 9 (-51702171059240) false = box34449_13_gram39_left := by decide +kernel

private def box34449_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram1_right 0 0 3 9 (-51702171059240) true).map Grid.toRows)
private def box34449_13_gram39_right : Option (Grid 11) := box34449_13_gram39_rightRows.map Grid.ofRows
private theorem box34449_13_gram39_right_eq : splitChild? row34449Orientation.signs box34449_13_gram1_right 0 0 3 9 (-51702171059240) true = box34449_13_gram39_right := by decide +kernel

private def box34449_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram39_left.bind (run row34449Orientation.signs 3 0x857387937593))).map Grid.toRows)
private def box34449_13_gram40_run0 : Option (Grid 11) := box34449_13_gram40_run0Rows.map Grid.ofRows
private theorem box34449_13_gram40_run0_eq : (box34449_13_gram39_left.bind (run row34449Orientation.signs 3 0x857387937593)) = box34449_13_gram40_run0 := by decide +kernel

private theorem box34449_13_gram40_run : box34449_13_gram39_left.bind (run row34449Orientation.signs 3 0x857387937593) = box34449_13_gram40_run0 :=
  box34449_13_gram40_run0_eq

private def box34449_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram40_run0 0 0 1 9 (51702171059239) false).map Grid.toRows)
private def box34449_13_gram40_left : Option (Grid 11) := box34449_13_gram40_leftRows.map Grid.ofRows
private theorem box34449_13_gram40_left_eq : splitChild? row34449Orientation.signs box34449_13_gram40_run0 0 0 1 9 (51702171059239) false = box34449_13_gram40_left := by decide +kernel

private def box34449_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram40_run0 0 0 1 9 (51702171059239) true).map Grid.toRows)
private def box34449_13_gram40_right : Option (Grid 11) := box34449_13_gram40_rightRows.map Grid.ofRows
private theorem box34449_13_gram40_right_eq : splitChild? row34449Orientation.signs box34449_13_gram40_run0 0 0 1 9 (51702171059239) true = box34449_13_gram40_right := by decide +kernel

private def box34449_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram40_left.bind (run row34449Orientation.signs 8 0x43212140213032104297219392733270216092307053504190319043504354919431))).map Grid.toRows)
private def box34449_13_gram41_run0 : Option (Grid 11) := box34449_13_gram41_run0Rows.map Grid.ofRows
private theorem box34449_13_gram41_run0_eq : (box34449_13_gram40_left.bind (run row34449Orientation.signs 8 0x43212140213032104297219392733270216092307053504190319043504354919431)) = box34449_13_gram41_run0 := by decide +kernel

private def box34449_13_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram41_run0.bind (run row34449Orientation.signs 8 0x432121402130321042972193927332702160))).map Grid.toRows)
private def box34449_13_gram41_run8 : Option (Grid 11) := box34449_13_gram41_run8Rows.map Grid.ofRows
private theorem box34449_13_gram41_run8_eq : (box34449_13_gram41_run0.bind (run row34449Orientation.signs 8 0x432121402130321042972193927332702160)) = box34449_13_gram41_run8 := by decide +kernel

private def box34449_13_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram41_run8.bind (run row34449Orientation.signs 1 0x4321))).map Grid.toRows)
private def box34449_13_gram41_run16 : Option (Grid 11) := box34449_13_gram41_run16Rows.map Grid.ofRows
private theorem box34449_13_gram41_run16_eq : (box34449_13_gram41_run8.bind (run row34449Orientation.signs 1 0x4321)) = box34449_13_gram41_run16 := by decide +kernel

private theorem box34449_13_gram41_run : box34449_13_gram40_left.bind (run row34449Orientation.signs 17 0x43212140213032104297219392733270216092307053504190319043504354919431) = box34449_13_gram41_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0x43212140213032104297219392733270216092307053504190319043504354919431 box34449_13_gram41_run0_eq (run_from_eq row34449Orientation.signs 8 1 0x432121402130321042972193927332702160 box34449_13_gram41_run8_eq (box34449_13_gram41_run16_eq))

def box34449_13_gram41 : Tree 11 := .close 17 0x43212140213032104297219392733270216092307053504190319043504354919431
private theorem box34449_13_gram41_checked : box34449_13_gram41.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box34449_13_gram41_run (by decide +kernel)

private def box34449_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram40_right.bind (run row34449Orientation.signs 2 0x90439431))).map Grid.toRows)
private def box34449_13_gram42_run0 : Option (Grid 11) := box34449_13_gram42_run0Rows.map Grid.ofRows
private theorem box34449_13_gram42_run0_eq : (box34449_13_gram40_right.bind (run row34449Orientation.signs 2 0x90439431)) = box34449_13_gram42_run0 := by decide +kernel

private theorem box34449_13_gram42_run : box34449_13_gram40_right.bind (run row34449Orientation.signs 2 0x90439431) = box34449_13_gram42_run0 :=
  box34449_13_gram42_run0_eq

private def box34449_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram42_run0 0 0 1 9 (76457783358413) false).map Grid.toRows)
private def box34449_13_gram42_left : Option (Grid 11) := box34449_13_gram42_leftRows.map Grid.ofRows
private theorem box34449_13_gram42_left_eq : splitChild? row34449Orientation.signs box34449_13_gram42_run0 0 0 1 9 (76457783358413) false = box34449_13_gram42_left := by decide +kernel

private def box34449_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram42_run0 0 0 1 9 (76457783358413) true).map Grid.toRows)
private def box34449_13_gram42_right : Option (Grid 11) := box34449_13_gram42_rightRows.map Grid.ofRows
private theorem box34449_13_gram42_right_eq : splitChild? row34449Orientation.signs box34449_13_gram42_run0 0 0 1 9 (76457783358413) true = box34449_13_gram42_right := by decide +kernel

private def box34449_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram42_left.bind (run row34449Orientation.signs 8 0x7086807686a5706480736072879186916591967176407340714065a87064607286917691967470646072769196818671967470538791768150419640719485915491509194319031))).map Grid.toRows)
private def box34449_13_gram43_run0 : Option (Grid 11) := box34449_13_gram43_run0Rows.map Grid.ofRows
private theorem box34449_13_gram43_run0_eq : (box34449_13_gram42_left.bind (run row34449Orientation.signs 8 0x7086807686a5706480736072879186916591967176407340714065a87064607286917691967470646072769196818671967470538791768150419640719485915491509194319031)) = box34449_13_gram43_run0 := by decide +kernel

private def box34449_13_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram43_run0.bind (run row34449Orientation.signs 8 0x7086807686a5706480736072879186916591967176407340714065a870646072869176919674706460727691968186719674705387917681))).map Grid.toRows)
private def box34449_13_gram43_run8 : Option (Grid 11) := box34449_13_gram43_run8Rows.map Grid.ofRows
private theorem box34449_13_gram43_run8_eq : (box34449_13_gram43_run0.bind (run row34449Orientation.signs 8 0x7086807686a5706480736072879186916591967176407340714065a870646072869176919674706460727691968186719674705387917681)) = box34449_13_gram43_run8 := by decide +kernel

private def box34449_13_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram43_run8.bind (run row34449Orientation.signs 8 0x7086807686a5706480736072879186916591967176407340714065a8706460728691769196747064))).map Grid.toRows)
private def box34449_13_gram43_run16 : Option (Grid 11) := box34449_13_gram43_run16Rows.map Grid.ofRows
private theorem box34449_13_gram43_run16_eq : (box34449_13_gram43_run8.bind (run row34449Orientation.signs 8 0x7086807686a5706480736072879186916591967176407340714065a8706460728691769196747064)) = box34449_13_gram43_run16 := by decide +kernel

private def box34449_13_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram43_run16.bind (run row34449Orientation.signs 8 0x7086807686a5706480736072879186916591967176407340))).map Grid.toRows)
private def box34449_13_gram43_run24 : Option (Grid 11) := box34449_13_gram43_run24Rows.map Grid.ofRows
private theorem box34449_13_gram43_run24_eq : (box34449_13_gram43_run16.bind (run row34449Orientation.signs 8 0x7086807686a5706480736072879186916591967176407340)) = box34449_13_gram43_run24 := by decide +kernel

private def box34449_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram43_run24.bind (run row34449Orientation.signs 4 0x7086807686a57064))).map Grid.toRows)
private def box34449_13_gram43_run32 : Option (Grid 11) := box34449_13_gram43_run32Rows.map Grid.ofRows
private theorem box34449_13_gram43_run32_eq : (box34449_13_gram43_run24.bind (run row34449Orientation.signs 4 0x7086807686a57064)) = box34449_13_gram43_run32 := by decide +kernel

private theorem box34449_13_gram43_run : box34449_13_gram42_left.bind (run row34449Orientation.signs 36 0x7086807686a5706480736072879186916591967176407340714065a87064607286917691967470646072769196818671967470538791768150419640719485915491509194319031) = box34449_13_gram43_run32 :=
  run_from_eq row34449Orientation.signs 8 28 0x7086807686a5706480736072879186916591967176407340714065a87064607286917691967470646072769196818671967470538791768150419640719485915491509194319031 box34449_13_gram43_run0_eq (run_from_eq row34449Orientation.signs 8 20 0x7086807686a5706480736072879186916591967176407340714065a870646072869176919674706460727691968186719674705387917681 box34449_13_gram43_run8_eq (run_from_eq row34449Orientation.signs 8 12 0x7086807686a5706480736072879186916591967176407340714065a8706460728691769196747064 box34449_13_gram43_run16_eq (run_from_eq row34449Orientation.signs 8 4 0x7086807686a5706480736072879186916591967176407340 box34449_13_gram43_run24_eq (box34449_13_gram43_run32_eq))))

def box34449_13_gram43 : Tree 11 := .close 36 0x7086807686a5706480736072879186916591967176407340714065a87064607286917691967470646072769196818671967470538791768150419640719485915491509194319031
private theorem box34449_13_gram43_checked : box34449_13_gram43.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box34449_13_gram43_run (by decide +kernel)

private def box34449_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram42_right.bind (run row34449Orientation.signs 2 0x90419431))).map Grid.toRows)
private def box34449_13_gram44_run0 : Option (Grid 11) := box34449_13_gram44_run0Rows.map Grid.ofRows
private theorem box34449_13_gram44_run0_eq : (box34449_13_gram42_right.bind (run row34449Orientation.signs 2 0x90419431)) = box34449_13_gram44_run0 := by decide +kernel

private theorem box34449_13_gram44_run : box34449_13_gram42_right.bind (run row34449Orientation.signs 2 0x90419431) = box34449_13_gram44_run0 :=
  box34449_13_gram44_run0_eq

private def box34449_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram44_run0 0 0 3 9 (-76457783358415) false).map Grid.toRows)
private def box34449_13_gram44_left : Option (Grid 11) := box34449_13_gram44_leftRows.map Grid.ofRows
private theorem box34449_13_gram44_left_eq : splitChild? row34449Orientation.signs box34449_13_gram44_run0 0 0 3 9 (-76457783358415) false = box34449_13_gram44_left := by decide +kernel

private def box34449_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram44_run0 0 0 3 9 (-76457783358415) true).map Grid.toRows)
private def box34449_13_gram44_right : Option (Grid 11) := box34449_13_gram44_rightRows.map Grid.ofRows
private theorem box34449_13_gram44_right_eq : splitChild? row34449Orientation.signs box34449_13_gram44_run0 0 0 3 9 (-76457783358415) true = box34449_13_gram44_right := by decide +kernel

private def box34449_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram44_left.bind (run row34449Orientation.signs 2 0x76818793))).map Grid.toRows)
private def box34449_13_gram45_run0 : Option (Grid 11) := box34449_13_gram45_run0Rows.map Grid.ofRows
private theorem box34449_13_gram45_run0_eq : (box34449_13_gram44_left.bind (run row34449Orientation.signs 2 0x76818793)) = box34449_13_gram45_run0 := by decide +kernel

private theorem box34449_13_gram45_run : box34449_13_gram44_left.bind (run row34449Orientation.signs 2 0x76818793) = box34449_13_gram45_run0 :=
  box34449_13_gram45_run0_eq

private def box34449_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram45_run0 0 0 1 9 (88835589508000) false).map Grid.toRows)
private def box34449_13_gram45_left : Option (Grid 11) := box34449_13_gram45_leftRows.map Grid.ofRows
private theorem box34449_13_gram45_left_eq : splitChild? row34449Orientation.signs box34449_13_gram45_run0 0 0 1 9 (88835589508000) false = box34449_13_gram45_left := by decide +kernel

private def box34449_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram45_run0 0 0 1 9 (88835589508000) true).map Grid.toRows)
private def box34449_13_gram45_right : Option (Grid 11) := box34449_13_gram45_rightRows.map Grid.ofRows
private theorem box34449_13_gram45_right_eq : splitChild? row34449Orientation.signs box34449_13_gram45_run0 0 0 1 9 (88835589508000) true = box34449_13_gram45_right := by decide +kernel

private def box34449_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram45_left.bind (run row34449Orientation.signs 8 0x95419470546065a885a686a5907460747064607286917691859165919681708196718671504196407194967481938093549194319031))).map Grid.toRows)
private def box34449_13_gram46_run0 : Option (Grid 11) := box34449_13_gram46_run0Rows.map Grid.ofRows
private theorem box34449_13_gram46_run0_eq : (box34449_13_gram45_left.bind (run row34449Orientation.signs 8 0x95419470546065a885a686a5907460747064607286917691859165919681708196718671504196407194967481938093549194319031)) = box34449_13_gram46_run0 := by decide +kernel

private def box34449_13_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram46_run0.bind (run row34449Orientation.signs 8 0x95419470546065a885a686a59074607470646072869176918591659196817081967186715041))).map Grid.toRows)
private def box34449_13_gram46_run8 : Option (Grid 11) := box34449_13_gram46_run8Rows.map Grid.ofRows
private theorem box34449_13_gram46_run8_eq : (box34449_13_gram46_run0.bind (run row34449Orientation.signs 8 0x95419470546065a885a686a59074607470646072869176918591659196817081967186715041)) = box34449_13_gram46_run8 := by decide +kernel

private def box34449_13_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram46_run8.bind (run row34449Orientation.signs 8 0x95419470546065a885a686a590746074706460728691))).map Grid.toRows)
private def box34449_13_gram46_run16 : Option (Grid 11) := box34449_13_gram46_run16Rows.map Grid.ofRows
private theorem box34449_13_gram46_run16_eq : (box34449_13_gram46_run8.bind (run row34449Orientation.signs 8 0x95419470546065a885a686a590746074706460728691)) = box34449_13_gram46_run16 := by decide +kernel

private def box34449_13_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram46_run16.bind (run row34449Orientation.signs 3 0x954194705460))).map Grid.toRows)
private def box34449_13_gram46_run24 : Option (Grid 11) := box34449_13_gram46_run24Rows.map Grid.ofRows
private theorem box34449_13_gram46_run24_eq : (box34449_13_gram46_run16.bind (run row34449Orientation.signs 3 0x954194705460)) = box34449_13_gram46_run24 := by decide +kernel

private theorem box34449_13_gram46_run : box34449_13_gram45_left.bind (run row34449Orientation.signs 27 0x95419470546065a885a686a5907460747064607286917691859165919681708196718671504196407194967481938093549194319031) = box34449_13_gram46_run24 :=
  run_from_eq row34449Orientation.signs 8 19 0x95419470546065a885a686a5907460747064607286917691859165919681708196718671504196407194967481938093549194319031 box34449_13_gram46_run0_eq (run_from_eq row34449Orientation.signs 8 11 0x95419470546065a885a686a59074607470646072869176918591659196817081967186715041 box34449_13_gram46_run8_eq (run_from_eq row34449Orientation.signs 8 3 0x95419470546065a885a686a590746074706460728691 box34449_13_gram46_run16_eq (box34449_13_gram46_run24_eq)))

def box34449_13_gram46 : Tree 11 := .close 27 0x95419470546065a885a686a5907460747064607286917691859165919681708196718671504196407194967481938093549194319031
private theorem box34449_13_gram46_checked : box34449_13_gram46.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram45_left = true :=
  Tree.checkToFrom_close_eq box34449_13_gram46_run (by decide +kernel)

private def box34449_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram45_right.bind (run row34449Orientation.signs 8 0x9074706276919681608196a586a5967465746072768165a886a5a98565748591a98176818671719475938193809370935491539194319031))).map Grid.toRows)
private def box34449_13_gram47_run0 : Option (Grid 11) := box34449_13_gram47_run0Rows.map Grid.ofRows
private theorem box34449_13_gram47_run0_eq : (box34449_13_gram45_right.bind (run row34449Orientation.signs 8 0x9074706276919681608196a586a5967465746072768165a886a5a98565748591a98176818671719475938193809370935491539194319031)) = box34449_13_gram47_run0 := by decide +kernel

private def box34449_13_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram47_run0.bind (run row34449Orientation.signs 8 0x9074706276919681608196a586a5967465746072768165a886a5a98565748591a981768186717194))).map Grid.toRows)
private def box34449_13_gram47_run8 : Option (Grid 11) := box34449_13_gram47_run8Rows.map Grid.ofRows
private theorem box34449_13_gram47_run8_eq : (box34449_13_gram47_run0.bind (run row34449Orientation.signs 8 0x9074706276919681608196a586a5967465746072768165a886a5a98565748591a981768186717194)) = box34449_13_gram47_run8 := by decide +kernel

private def box34449_13_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram47_run8.bind (run row34449Orientation.signs 8 0x9074706276919681608196a586a5967465746072768165a8))).map Grid.toRows)
private def box34449_13_gram47_run16 : Option (Grid 11) := box34449_13_gram47_run16Rows.map Grid.ofRows
private theorem box34449_13_gram47_run16_eq : (box34449_13_gram47_run8.bind (run row34449Orientation.signs 8 0x9074706276919681608196a586a5967465746072768165a8)) = box34449_13_gram47_run16 := by decide +kernel

private def box34449_13_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram47_run16.bind (run row34449Orientation.signs 4 0x9074706276919681))).map Grid.toRows)
private def box34449_13_gram47_run24 : Option (Grid 11) := box34449_13_gram47_run24Rows.map Grid.ofRows
private theorem box34449_13_gram47_run24_eq : (box34449_13_gram47_run16.bind (run row34449Orientation.signs 4 0x9074706276919681)) = box34449_13_gram47_run24 := by decide +kernel

private theorem box34449_13_gram47_run : box34449_13_gram45_right.bind (run row34449Orientation.signs 28 0x9074706276919681608196a586a5967465746072768165a886a5a98565748591a98176818671719475938193809370935491539194319031) = box34449_13_gram47_run24 :=
  run_from_eq row34449Orientation.signs 8 20 0x9074706276919681608196a586a5967465746072768165a886a5a98565748591a98176818671719475938193809370935491539194319031 box34449_13_gram47_run0_eq (run_from_eq row34449Orientation.signs 8 12 0x9074706276919681608196a586a5967465746072768165a886a5a98565748591a981768186717194 box34449_13_gram47_run8_eq (run_from_eq row34449Orientation.signs 8 4 0x9074706276919681608196a586a5967465746072768165a8 box34449_13_gram47_run16_eq (box34449_13_gram47_run24_eq)))

def box34449_13_gram47 : Tree 11 := .close 28 0x9074706276919681608196a586a5967465746072768165a886a5a98565748591a98176818671719475938193809370935491539194319031
private theorem box34449_13_gram47_checked : box34449_13_gram47.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram45_right = true :=
  Tree.checkToFrom_close_eq box34449_13_gram47_run (by decide +kernel)

def box34449_13_gram45 : Tree 11 := .split 2 0x76818793 1 9 (88835589508000) box34449_13_gram46 box34449_13_gram47
private theorem box34449_13_gram45_checked : box34449_13_gram45.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram44_left = true :=
  Tree.checkToFrom_split_eq box34449_13_gram45_run box34449_13_gram45_left_eq box34449_13_gram45_right_eq box34449_13_gram46_checked box34449_13_gram47_checked

private def box34449_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram44_right.bind (run row34449Orientation.signs 8 0x86a56591968196718671764065a8967471936072768186717194879385938193709394319031))).map Grid.toRows)
private def box34449_13_gram48_run0 : Option (Grid 11) := box34449_13_gram48_run0Rows.map Grid.ofRows
private theorem box34449_13_gram48_run0_eq : (box34449_13_gram44_right.bind (run row34449Orientation.signs 8 0x86a56591968196718671764065a8967471936072768186717194879385938193709394319031)) = box34449_13_gram48_run0 := by decide +kernel

private def box34449_13_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram48_run0.bind (run row34449Orientation.signs 8 0x86a56591968196718671764065a89674719360727681))).map Grid.toRows)
private def box34449_13_gram48_run8 : Option (Grid 11) := box34449_13_gram48_run8Rows.map Grid.ofRows
private theorem box34449_13_gram48_run8_eq : (box34449_13_gram48_run0.bind (run row34449Orientation.signs 8 0x86a56591968196718671764065a89674719360727681)) = box34449_13_gram48_run8 := by decide +kernel

private def box34449_13_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram48_run8.bind (run row34449Orientation.signs 3 0x86a565919681))).map Grid.toRows)
private def box34449_13_gram48_run16 : Option (Grid 11) := box34449_13_gram48_run16Rows.map Grid.ofRows
private theorem box34449_13_gram48_run16_eq : (box34449_13_gram48_run8.bind (run row34449Orientation.signs 3 0x86a565919681)) = box34449_13_gram48_run16 := by decide +kernel

private theorem box34449_13_gram48_run : box34449_13_gram44_right.bind (run row34449Orientation.signs 19 0x86a56591968196718671764065a8967471936072768186717194879385938193709394319031) = box34449_13_gram48_run16 :=
  run_from_eq row34449Orientation.signs 8 11 0x86a56591968196718671764065a8967471936072768186717194879385938193709394319031 box34449_13_gram48_run0_eq (run_from_eq row34449Orientation.signs 8 3 0x86a56591968196718671764065a89674719360727681 box34449_13_gram48_run8_eq (box34449_13_gram48_run16_eq))

def box34449_13_gram48 : Tree 11 := .close 19 0x86a56591968196718671764065a8967471936072768186717194879385938193709394319031
private theorem box34449_13_gram48_checked : box34449_13_gram48.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box34449_13_gram48_run (by decide +kernel)

def box34449_13_gram44 : Tree 11 := .split 2 0x90419431 3 9 (-76457783358415) box34449_13_gram45 box34449_13_gram48
private theorem box34449_13_gram44_checked : box34449_13_gram44.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box34449_13_gram44_run box34449_13_gram44_left_eq box34449_13_gram44_right_eq box34449_13_gram45_checked box34449_13_gram48_checked

def box34449_13_gram42 : Tree 11 := .split 2 0x90439431 1 9 (76457783358413) box34449_13_gram43 box34449_13_gram44
private theorem box34449_13_gram42_checked : box34449_13_gram42.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram40_right = true :=
  Tree.checkToFrom_split_eq box34449_13_gram42_run box34449_13_gram42_left_eq box34449_13_gram42_right_eq box34449_13_gram43_checked box34449_13_gram44_checked

def box34449_13_gram40 : Tree 11 := .split 3 0x857387937593 1 9 (51702171059239) box34449_13_gram41 box34449_13_gram42
private theorem box34449_13_gram40_checked : box34449_13_gram40.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box34449_13_gram40_run box34449_13_gram40_left_eq box34449_13_gram40_right_eq box34449_13_gram41_checked box34449_13_gram42_checked

private def box34449_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram39_right.bind (run row34449Orientation.signs 8 0x312021939273329092309031917575939273907390439431))).map Grid.toRows)
private def box34449_13_gram49_run0 : Option (Grid 11) := box34449_13_gram49_run0Rows.map Grid.ofRows
private theorem box34449_13_gram49_run0_eq : (box34449_13_gram39_right.bind (run row34449Orientation.signs 8 0x312021939273329092309031917575939273907390439431)) = box34449_13_gram49_run0 := by decide +kernel

private def box34449_13_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram49_run0.bind (run row34449Orientation.signs 4 0x3120219392733290))).map Grid.toRows)
private def box34449_13_gram49_run8 : Option (Grid 11) := box34449_13_gram49_run8Rows.map Grid.ofRows
private theorem box34449_13_gram49_run8_eq : (box34449_13_gram49_run0.bind (run row34449Orientation.signs 4 0x3120219392733290)) = box34449_13_gram49_run8 := by decide +kernel

private theorem box34449_13_gram49_run : box34449_13_gram39_right.bind (run row34449Orientation.signs 12 0x312021939273329092309031917575939273907390439431) = box34449_13_gram49_run8 :=
  run_from_eq row34449Orientation.signs 8 4 0x312021939273329092309031917575939273907390439431 box34449_13_gram49_run0_eq (box34449_13_gram49_run8_eq)

def box34449_13_gram49 : Tree 11 := .close 12 0x312021939273329092309031917575939273907390439431
private theorem box34449_13_gram49_checked : box34449_13_gram49.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box34449_13_gram49_run (by decide +kernel)

def box34449_13_gram39 : Tree 11 := .split 0 0x0 3 9 (-51702171059240) box34449_13_gram40 box34449_13_gram49
private theorem box34449_13_gram39_checked : box34449_13_gram39.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box34449_13_gram39_run box34449_13_gram39_left_eq box34449_13_gram39_right_eq box34449_13_gram40_checked box34449_13_gram49_checked

def box34449_13_gram1 : Tree 11 := .split 0 0x0 3 9 (-101213395657589) box34449_13_gram2 box34449_13_gram39
private theorem box34449_13_gram1_checked : box34449_13_gram1.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box34449_13_gram1_run box34449_13_gram1_left_eq box34449_13_gram1_right_eq box34449_13_gram2_checked box34449_13_gram39_checked

private def box34449_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram0_right.bind (run row34449Orientation.signs 1 0xa981))).map Grid.toRows)
private def box34449_13_gram50_run0 : Option (Grid 11) := box34449_13_gram50_run0Rows.map Grid.ofRows
private theorem box34449_13_gram50_run0_eq : (box34449_13_gram0_right.bind (run row34449Orientation.signs 1 0xa981)) = box34449_13_gram50_run0 := by decide +kernel

private theorem box34449_13_gram50_run : box34449_13_gram0_right.bind (run row34449Orientation.signs 1 0xa981) = box34449_13_gram50_run0 :=
  box34449_13_gram50_run0_eq

private def box34449_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram50_run0 0 0 3 9 (-79334443617484) false).map Grid.toRows)
private def box34449_13_gram50_left : Option (Grid 11) := box34449_13_gram50_leftRows.map Grid.ofRows
private theorem box34449_13_gram50_left_eq : splitChild? row34449Orientation.signs box34449_13_gram50_run0 0 0 3 9 (-79334443617484) false = box34449_13_gram50_left := by decide +kernel

private def box34449_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram50_run0 0 0 3 9 (-79334443617484) true).map Grid.toRows)
private def box34449_13_gram50_right : Option (Grid 11) := box34449_13_gram50_rightRows.map Grid.ofRows
private theorem box34449_13_gram50_right_eq : splitChild? row34449Orientation.signs box34449_13_gram50_run0 0 0 3 9 (-79334443617484) true = box34449_13_gram50_right := by decide +kernel

private def box34449_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram50_left.bind (run row34449Orientation.signs 1 0x9043))).map Grid.toRows)
private def box34449_13_gram51_run0 : Option (Grid 11) := box34449_13_gram51_run0Rows.map Grid.ofRows
private theorem box34449_13_gram51_run0_eq : (box34449_13_gram50_left.bind (run row34449Orientation.signs 1 0x9043)) = box34449_13_gram51_run0 := by decide +kernel

private theorem box34449_13_gram51_run : box34449_13_gram50_left.bind (run row34449Orientation.signs 1 0x9043) = box34449_13_gram51_run0 :=
  box34449_13_gram51_run0_eq

private def box34449_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram51_run0 0 0 1 9 (143144477117569) false).map Grid.toRows)
private def box34449_13_gram51_left : Option (Grid 11) := box34449_13_gram51_leftRows.map Grid.ofRows
private theorem box34449_13_gram51_left_eq : splitChild? row34449Orientation.signs box34449_13_gram51_run0 0 0 1 9 (143144477117569) false = box34449_13_gram51_left := by decide +kernel

private def box34449_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram51_run0 0 0 1 9 (143144477117569) true).map Grid.toRows)
private def box34449_13_gram51_right : Option (Grid 11) := box34449_13_gram51_rightRows.map Grid.ofRows
private theorem box34449_13_gram51_right_eq : splitChild? row34449Orientation.signs box34449_13_gram51_run0 0 0 1 9 (143144477117569) true = box34449_13_gram51_right := by decide +kernel

private def box34449_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram51_left.bind (run row34449Orientation.signs 4 0x86a1a19590419431))).map Grid.toRows)
private def box34449_13_gram52_run0 : Option (Grid 11) := box34449_13_gram52_run0Rows.map Grid.ofRows
private theorem box34449_13_gram52_run0_eq : (box34449_13_gram51_left.bind (run row34449Orientation.signs 4 0x86a1a19590419431)) = box34449_13_gram52_run0 := by decide +kernel

private theorem box34449_13_gram52_run : box34449_13_gram51_left.bind (run row34449Orientation.signs 4 0x86a1a19590419431) = box34449_13_gram52_run0 :=
  box34449_13_gram52_run0_eq

private def box34449_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram52_run0 0 0 3 9 (-109375880745549) false).map Grid.toRows)
private def box34449_13_gram52_left : Option (Grid 11) := box34449_13_gram52_leftRows.map Grid.ofRows
private theorem box34449_13_gram52_left_eq : splitChild? row34449Orientation.signs box34449_13_gram52_run0 0 0 3 9 (-109375880745549) false = box34449_13_gram52_left := by decide +kernel

private def box34449_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram52_run0 0 0 3 9 (-109375880745549) true).map Grid.toRows)
private def box34449_13_gram52_right : Option (Grid 11) := box34449_13_gram52_rightRows.map Grid.ofRows
private theorem box34449_13_gram52_right_eq : splitChild? row34449Orientation.signs box34449_13_gram52_run0 0 0 3 9 (-109375880745549) true = box34449_13_gram52_right := by decide +kernel

private def box34449_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram52_left.bind (run row34449Orientation.signs 8 0x873282613261862187902180612032102197638782a663846074867382738073864391438143706276816081a261934190416021879084902180947082707340634071403210219780938273706286a176816081934190419431879091307398a1957193809370939273a9539043934190419431))).map Grid.toRows)
private def box34449_13_gram53_run0 : Option (Grid 11) := box34449_13_gram53_run0Rows.map Grid.ofRows
private theorem box34449_13_gram53_run0_eq : (box34449_13_gram52_left.bind (run row34449Orientation.signs 8 0x873282613261862187902180612032102197638782a663846074867382738073864391438143706276816081a261934190416021879084902180947082707340634071403210219780938273706286a176816081934190419431879091307398a1957193809370939273a9539043934190419431)) = box34449_13_gram53_run0 := by decide +kernel

private def box34449_13_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram53_run0.bind (run row34449Orientation.signs 8 0x873282613261862187902180612032102197638782a663846074867382738073864391438143706276816081a261934190416021879084902180947082707340634071403210219780938273706286a176816081934190419431879091307398a1957193))).map Grid.toRows)
private def box34449_13_gram53_run8 : Option (Grid 11) := box34449_13_gram53_run8Rows.map Grid.ofRows
private theorem box34449_13_gram53_run8_eq : (box34449_13_gram53_run0.bind (run row34449Orientation.signs 8 0x873282613261862187902180612032102197638782a663846074867382738073864391438143706276816081a261934190416021879084902180947082707340634071403210219780938273706286a176816081934190419431879091307398a1957193)) = box34449_13_gram53_run8 := by decide +kernel

private def box34449_13_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram53_run8.bind (run row34449Orientation.signs 8 0x873282613261862187902180612032102197638782a663846074867382738073864391438143706276816081a261934190416021879084902180947082707340634071403210219780938273706286a176816081))).map Grid.toRows)
private def box34449_13_gram53_run16 : Option (Grid 11) := box34449_13_gram53_run16Rows.map Grid.ofRows
private theorem box34449_13_gram53_run16_eq : (box34449_13_gram53_run8.bind (run row34449Orientation.signs 8 0x873282613261862187902180612032102197638782a663846074867382738073864391438143706276816081a261934190416021879084902180947082707340634071403210219780938273706286a176816081)) = box34449_13_gram53_run16 := by decide +kernel

private def box34449_13_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram53_run16.bind (run row34449Orientation.signs 8 0x873282613261862187902180612032102197638782a663846074867382738073864391438143706276816081a26193419041602187908490218094708270734063407140))).map Grid.toRows)
private def box34449_13_gram53_run24 : Option (Grid 11) := box34449_13_gram53_run24Rows.map Grid.ofRows
private theorem box34449_13_gram53_run24_eq : (box34449_13_gram53_run16.bind (run row34449Orientation.signs 8 0x873282613261862187902180612032102197638782a663846074867382738073864391438143706276816081a26193419041602187908490218094708270734063407140)) = box34449_13_gram53_run24 := by decide +kernel

private def box34449_13_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram53_run24.bind (run row34449Orientation.signs 8 0x873282613261862187902180612032102197638782a663846074867382738073864391438143706276816081a261934190416021))).map Grid.toRows)
private def box34449_13_gram53_run32 : Option (Grid 11) := box34449_13_gram53_run32Rows.map Grid.ofRows
private theorem box34449_13_gram53_run32_eq : (box34449_13_gram53_run24.bind (run row34449Orientation.signs 8 0x873282613261862187902180612032102197638782a663846074867382738073864391438143706276816081a261934190416021)) = box34449_13_gram53_run32 := by decide +kernel

private def box34449_13_gram53_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram53_run32.bind (run row34449Orientation.signs 8 0x873282613261862187902180612032102197638782a66384607486738273807386439143))).map Grid.toRows)
private def box34449_13_gram53_run40 : Option (Grid 11) := box34449_13_gram53_run40Rows.map Grid.ofRows
private theorem box34449_13_gram53_run40_eq : (box34449_13_gram53_run32.bind (run row34449Orientation.signs 8 0x873282613261862187902180612032102197638782a66384607486738273807386439143)) = box34449_13_gram53_run40 := by decide +kernel

private def box34449_13_gram53_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram53_run40.bind (run row34449Orientation.signs 8 0x8732826132618621879021806120321021976387))).map Grid.toRows)
private def box34449_13_gram53_run48 : Option (Grid 11) := box34449_13_gram53_run48Rows.map Grid.ofRows
private theorem box34449_13_gram53_run48_eq : (box34449_13_gram53_run40.bind (run row34449Orientation.signs 8 0x8732826132618621879021806120321021976387)) = box34449_13_gram53_run48 := by decide +kernel

private def box34449_13_gram53_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram53_run48.bind (run row34449Orientation.signs 2 0x87328261))).map Grid.toRows)
private def box34449_13_gram53_run56 : Option (Grid 11) := box34449_13_gram53_run56Rows.map Grid.ofRows
private theorem box34449_13_gram53_run56_eq : (box34449_13_gram53_run48.bind (run row34449Orientation.signs 2 0x87328261)) = box34449_13_gram53_run56 := by decide +kernel

private theorem box34449_13_gram53_run : box34449_13_gram52_left.bind (run row34449Orientation.signs 58 0x873282613261862187902180612032102197638782a663846074867382738073864391438143706276816081a261934190416021879084902180947082707340634071403210219780938273706286a176816081934190419431879091307398a1957193809370939273a9539043934190419431) = box34449_13_gram53_run56 :=
  run_from_eq row34449Orientation.signs 8 50 0x873282613261862187902180612032102197638782a663846074867382738073864391438143706276816081a261934190416021879084902180947082707340634071403210219780938273706286a176816081934190419431879091307398a1957193809370939273a9539043934190419431 box34449_13_gram53_run0_eq (run_from_eq row34449Orientation.signs 8 42 0x873282613261862187902180612032102197638782a663846074867382738073864391438143706276816081a261934190416021879084902180947082707340634071403210219780938273706286a176816081934190419431879091307398a1957193 box34449_13_gram53_run8_eq (run_from_eq row34449Orientation.signs 8 34 0x873282613261862187902180612032102197638782a663846074867382738073864391438143706276816081a261934190416021879084902180947082707340634071403210219780938273706286a176816081 box34449_13_gram53_run16_eq (run_from_eq row34449Orientation.signs 8 26 0x873282613261862187902180612032102197638782a663846074867382738073864391438143706276816081a26193419041602187908490218094708270734063407140 box34449_13_gram53_run24_eq (run_from_eq row34449Orientation.signs 8 18 0x873282613261862187902180612032102197638782a663846074867382738073864391438143706276816081a261934190416021 box34449_13_gram53_run32_eq (run_from_eq row34449Orientation.signs 8 10 0x873282613261862187902180612032102197638782a66384607486738273807386439143 box34449_13_gram53_run40_eq (run_from_eq row34449Orientation.signs 8 2 0x8732826132618621879021806120321021976387 box34449_13_gram53_run48_eq (box34449_13_gram53_run56_eq)))))))

def box34449_13_gram53 : Tree 11 := .close 58 0x873282613261862187902180612032102197638782a663846074867382738073864391438143706276816081a261934190416021879084902180947082707340634071403210219780938273706286a176816081934190419431879091307398a1957193809370939273a9539043934190419431
private theorem box34449_13_gram53_checked : box34449_13_gram53.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram52_left = true :=
  Tree.checkToFrom_close_eq box34449_13_gram53_run (by decide +kernel)

private def box34449_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram52_right.bind (run row34449Orientation.signs 8 0x706260818093904194707062608180939041947070626081809390419470706260818093904194707062608180939041947070627681608187938093))).map Grid.toRows)
private def box34449_13_gram54_run0 : Option (Grid 11) := box34449_13_gram54_run0Rows.map Grid.ofRows
private theorem box34449_13_gram54_run0_eq : (box34449_13_gram52_right.bind (run row34449Orientation.signs 8 0x706260818093904194707062608180939041947070626081809390419470706260818093904194707062608180939041947070627681608187938093)) = box34449_13_gram54_run0 := by decide +kernel

private def box34449_13_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram54_run0.bind (run row34449Orientation.signs 8 0x7062608180939041947070626081809390419470706260818093904194707062608180939041947070626081))).map Grid.toRows)
private def box34449_13_gram54_run8 : Option (Grid 11) := box34449_13_gram54_run8Rows.map Grid.ofRows
private theorem box34449_13_gram54_run8_eq : (box34449_13_gram54_run0.bind (run row34449Orientation.signs 8 0x7062608180939041947070626081809390419470706260818093904194707062608180939041947070626081)) = box34449_13_gram54_run8 := by decide +kernel

private def box34449_13_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram54_run8.bind (run row34449Orientation.signs 8 0x70626081809390419470706260818093904194707062608180939041))).map Grid.toRows)
private def box34449_13_gram54_run16 : Option (Grid 11) := box34449_13_gram54_run16Rows.map Grid.ofRows
private theorem box34449_13_gram54_run16_eq : (box34449_13_gram54_run8.bind (run row34449Orientation.signs 8 0x70626081809390419470706260818093904194707062608180939041)) = box34449_13_gram54_run16 := by decide +kernel

private def box34449_13_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram54_run16.bind (run row34449Orientation.signs 6 0x706260818093904194707062))).map Grid.toRows)
private def box34449_13_gram54_run24 : Option (Grid 11) := box34449_13_gram54_run24Rows.map Grid.ofRows
private theorem box34449_13_gram54_run24_eq : (box34449_13_gram54_run16.bind (run row34449Orientation.signs 6 0x706260818093904194707062)) = box34449_13_gram54_run24 := by decide +kernel

private theorem box34449_13_gram54_run : box34449_13_gram52_right.bind (run row34449Orientation.signs 30 0x706260818093904194707062608180939041947070626081809390419470706260818093904194707062608180939041947070627681608187938093) = box34449_13_gram54_run24 :=
  run_from_eq row34449Orientation.signs 8 22 0x706260818093904194707062608180939041947070626081809390419470706260818093904194707062608180939041947070627681608187938093 box34449_13_gram54_run0_eq (run_from_eq row34449Orientation.signs 8 14 0x7062608180939041947070626081809390419470706260818093904194707062608180939041947070626081 box34449_13_gram54_run8_eq (run_from_eq row34449Orientation.signs 8 6 0x70626081809390419470706260818093904194707062608180939041 box34449_13_gram54_run16_eq (box34449_13_gram54_run24_eq)))

private def box34449_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram54_run24 0 0 1 9 (122178936387578) false).map Grid.toRows)
private def box34449_13_gram54_left : Option (Grid 11) := box34449_13_gram54_leftRows.map Grid.ofRows
private theorem box34449_13_gram54_left_eq : splitChild? row34449Orientation.signs box34449_13_gram54_run24 0 0 1 9 (122178936387578) false = box34449_13_gram54_left := by decide +kernel

private def box34449_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram54_run24 0 0 1 9 (122178936387578) true).map Grid.toRows)
private def box34449_13_gram54_right : Option (Grid 11) := box34449_13_gram54_rightRows.map Grid.ofRows
private theorem box34449_13_gram54_right_eq : splitChild? row34449Orientation.signs box34449_13_gram54_run24 0 0 1 9 (122178936387578) true = box34449_13_gram54_right := by decide +kernel

private def box34449_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram54_left.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a981768192818261904186218790947082707140321021978273814380437062768160819041879084909470714032102197804370627681608190418790947071408493927380437062608190419470849380937062768160819041947084707140809370627681608190519041504194707130809370625491608190519041504194708093706254917681904194707130))).map Grid.toRows)
private def box34449_13_gram55_run0 : Option (Grid 11) := box34449_13_gram55_run0Rows.map Grid.ofRows
private theorem box34449_13_gram55_run0_eq : (box34449_13_gram54_left.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a981768192818261904186218790947082707140321021978273814380437062768160819041879084909470714032102197804370627681608190418790947071408493927380437062608190419470849380937062768160819041947084707140809370627681608190519041504194707130809370625491608190519041504194708093706254917681904194707130)) = box34449_13_gram55_run0 := by decide +kernel

private def box34449_13_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram55_run0.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a9817681928182619041862187909470827071403210219782738143804370627681608190418790849094707140321021978043706276816081904187909470714084939273804370626081904194708493809370627681608190419470847071408093706276816081905190415041947071308093706254916081905190415041))).map Grid.toRows)
private def box34449_13_gram55_run8 : Option (Grid 11) := box34449_13_gram55_run8Rows.map Grid.ofRows
private theorem box34449_13_gram55_run8_eq : (box34449_13_gram55_run0.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a9817681928182619041862187909470827071403210219782738143804370627681608190418790849094707140321021978043706276816081904187909470714084939273804370626081904194708493809370627681608190419470847071408093706276816081905190415041947071308093706254916081905190415041)) = box34449_13_gram55_run8 := by decide +kernel

private def box34449_13_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram55_run8.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a98176819281826190418621879094708270714032102197827381438043706276816081904187908490947071403210219780437062768160819041879094707140849392738043706260819041947084938093706276816081904194708470714080937062768160819051904150419470))).map Grid.toRows)
private def box34449_13_gram55_run16 : Option (Grid 11) := box34449_13_gram55_run16Rows.map Grid.ofRows
private theorem box34449_13_gram55_run16_eq : (box34449_13_gram55_run8.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a98176819281826190418621879094708270714032102197827381438043706276816081904187908490947071403210219780437062768160819041879094707140849392738043706260819041947084938093706276816081904194708470714080937062768160819051904150419470)) = box34449_13_gram55_run16 := by decide +kernel

private def box34449_13_gram55_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram55_run16.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a981768192818261904186218790947082707140321021978273814380437062768160819041879084909470714032102197804370627681608190418790947071408493927380437062608190419470849380937062768160819041947084707140))).map Grid.toRows)
private def box34449_13_gram55_run24 : Option (Grid 11) := box34449_13_gram55_run24Rows.map Grid.ofRows
private theorem box34449_13_gram55_run24_eq : (box34449_13_gram55_run16.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a981768192818261904186218790947082707140321021978273814380437062768160819041879084909470714032102197804370627681608190418790947071408493927380437062608190419470849380937062768160819041947084707140)) = box34449_13_gram55_run24 := by decide +kernel

private def box34449_13_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram55_run24.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a9817681928182619041862187909470827071403210219782738143804370627681608190418790849094707140321021978043706276816081904187909470714084939273804370626081904194708493))).map Grid.toRows)
private def box34449_13_gram55_run32 : Option (Grid 11) := box34449_13_gram55_run32Rows.map Grid.ofRows
private theorem box34449_13_gram55_run32_eq : (box34449_13_gram55_run24.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a9817681928182619041862187909470827071403210219782738143804370627681608190418790849094707140321021978043706276816081904187909470714084939273804370626081904194708493)) = box34449_13_gram55_run32 := by decide +kernel

private def box34449_13_gram55_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram55_run32.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a98176819281826190418621879094708270714032102197827381438043706276816081904187908490947071403210219780437062768160819041879094707140))).map Grid.toRows)
private def box34449_13_gram55_run40 : Option (Grid 11) := box34449_13_gram55_run40Rows.map Grid.ofRows
private theorem box34449_13_gram55_run40_eq : (box34449_13_gram55_run32.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a98176819281826190418621879094708270714032102197827381438043706276816081904187908490947071403210219780437062768160819041879094707140)) = box34449_13_gram55_run40 := by decide +kernel

private def box34449_13_gram55_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram55_run40.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a981768192818261904186218790947082707140321021978273814380437062768160819041879084909470714032102197))).map Grid.toRows)
private def box34449_13_gram55_run48 : Option (Grid 11) := box34449_13_gram55_run48Rows.map Grid.ofRows
private theorem box34449_13_gram55_run48_eq : (box34449_13_gram55_run40.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a981768192818261904186218790947082707140321021978273814380437062768160819041879084909470714032102197)) = box34449_13_gram55_run48 := by decide +kernel

private def box34449_13_gram55_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram55_run48.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a9817681928182619041862187909470827071403210219782738143804370627681))).map Grid.toRows)
private def box34449_13_gram55_run56 : Option (Grid 11) := box34449_13_gram55_run56Rows.map Grid.ofRows
private theorem box34449_13_gram55_run56_eq : (box34449_13_gram55_run48.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a9817681928182619041862187909470827071403210219782738143804370627681)) = box34449_13_gram55_run56 := by decide +kernel

private def box34449_13_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram55_run56.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a98176819281826190418621879094708270))).map Grid.toRows)
private def box34449_13_gram55_run64 : Option (Grid 11) := box34449_13_gram55_run64Rows.map Grid.ofRows
private theorem box34449_13_gram55_run64_eq : (box34449_13_gram55_run56.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a98176819281826190418621879094708270)) = box34449_13_gram55_run64 := by decide +kernel

private def box34449_13_gram55_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram55_run64.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a981))).map Grid.toRows)
private def box34449_13_gram55_run72 : Option (Grid 11) := box34449_13_gram55_run72Rows.map Grid.ofRows
private theorem box34449_13_gram55_run72_eq : (box34449_13_gram55_run64.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a981)) = box34449_13_gram55_run72 := by decide +kernel

private def box34449_13_gram55_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram55_run72.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121305210321065a821973287))).map Grid.toRows)
private def box34449_13_gram55_run80 : Option (Grid 11) := box34449_13_gram55_run80Rows.map Grid.ofRows
private theorem box34449_13_gram55_run80_eq : (box34449_13_gram55_run72.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121305210321065a821973287)) = box34449_13_gram55_run80 := by decide +kernel

private def box34449_13_gram55_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram55_run80.bind (run row34449Orientation.signs 3 0xa162a152a281))).map Grid.toRows)
private def box34449_13_gram55_run88 : Option (Grid 11) := box34449_13_gram55_run88Rows.map Grid.ofRows
private theorem box34449_13_gram55_run88_eq : (box34449_13_gram55_run80.bind (run row34449Orientation.signs 3 0xa162a152a281)) = box34449_13_gram55_run88 := by decide +kernel

private theorem box34449_13_gram55_run : box34449_13_gram54_left.bind (run row34449Orientation.signs 91 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a981768192818261904186218790947082707140321021978273814380437062768160819041879084909470714032102197804370627681608190418790947071408493927380437062608190419470849380937062768160819041947084707140809370627681608190519041504194707130809370625491608190519041504194708093706254917681904194707130) = box34449_13_gram55_run88 :=
  run_from_eq row34449Orientation.signs 8 83 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a981768192818261904186218790947082707140321021978273814380437062768160819041879084909470714032102197804370627681608190418790947071408493927380437062608190419470849380937062768160819041947084707140809370627681608190519041504194707130809370625491608190519041504194708093706254917681904194707130 box34449_13_gram55_run0_eq (run_from_eq row34449Orientation.signs 8 75 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a9817681928182619041862187909470827071403210219782738143804370627681608190418790849094707140321021978043706276816081904187909470714084939273804370626081904194708493809370627681608190419470847071408093706276816081905190415041947071308093706254916081905190415041 box34449_13_gram55_run8_eq (run_from_eq row34449Orientation.signs 8 67 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a98176819281826190418621879094708270714032102197827381438043706276816081904187908490947071403210219780437062768160819041879094707140849392738043706260819041947084938093706276816081904194708470714080937062768160819051904150419470 box34449_13_gram55_run16_eq (run_from_eq row34449Orientation.signs 8 59 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a981768192818261904186218790947082707140321021978273814380437062768160819041879084909470714032102197804370627681608190418790947071408493927380437062608190419470849380937062768160819041947084707140 box34449_13_gram55_run24_eq (run_from_eq row34449Orientation.signs 8 51 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a9817681928182619041862187909470827071403210219782738143804370627681608190418790849094707140321021978043706276816081904187909470714084939273804370626081904194708493 box34449_13_gram55_run32_eq (run_from_eq row34449Orientation.signs 8 43 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a98176819281826190418621879094708270714032102197827381438043706276816081904187908490947071403210219780437062768160819041879094707140 box34449_13_gram55_run40_eq (run_from_eq row34449Orientation.signs 8 35 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a981768192818261904186218790947082707140321021978273814380437062768160819041879084909470714032102197 box34449_13_gram55_run48_eq (run_from_eq row34449Orientation.signs 8 27 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a9817681928182619041862187909470827071403210219782738143804370627681 box34449_13_gram55_run56_eq (run_from_eq row34449Orientation.signs 8 19 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a98176819281826190418621879094708270 box34449_13_gram55_run64_eq (run_from_eq row34449Orientation.signs 8 11 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a981 box34449_13_gram55_run72_eq (run_from_eq row34449Orientation.signs 8 3 0xa162a152a281a261526121305210321065a821973287 box34449_13_gram55_run80_eq (box34449_13_gram55_run88_eq)))))))))))

def box34449_13_gram55 : Tree 11 := .close 91 0xa162a152a281a261526121305210321065a821973287a195509492738273854386725491a981768192818261904186218790947082707140321021978273814380437062768160819041879084909470714032102197804370627681608190418790947071408493927380437062608190419470849380937062768160819041947084707140809370627681608190519041504194707130809370625491608190519041504194708093706254917681904194707130
private theorem box34449_13_gram55_checked : box34449_13_gram55.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram54_left = true :=
  Tree.checkToFrom_close_eq box34449_13_gram55_run (by decide +kernel)

private def box34449_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram54_right.bind (run row34449Orientation.signs 8 0x90838072826190412180947082a680938273706286a16081a26190512160a195509480935491a98190419431))).map Grid.toRows)
private def box34449_13_gram56_run0 : Option (Grid 11) := box34449_13_gram56_run0Rows.map Grid.ofRows
private theorem box34449_13_gram56_run0_eq : (box34449_13_gram54_right.bind (run row34449Orientation.signs 8 0x90838072826190412180947082a680938273706286a16081a26190512160a195509480935491a98190419431)) = box34449_13_gram56_run0 := by decide +kernel

private def box34449_13_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram56_run0.bind (run row34449Orientation.signs 8 0x90838072826190412180947082a680938273706286a16081a2619051))).map Grid.toRows)
private def box34449_13_gram56_run8 : Option (Grid 11) := box34449_13_gram56_run8Rows.map Grid.ofRows
private theorem box34449_13_gram56_run8_eq : (box34449_13_gram56_run0.bind (run row34449Orientation.signs 8 0x90838072826190412180947082a680938273706286a16081a2619051)) = box34449_13_gram56_run8 := by decide +kernel

private def box34449_13_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram56_run8.bind (run row34449Orientation.signs 6 0x908380728261904121809470))).map Grid.toRows)
private def box34449_13_gram56_run16 : Option (Grid 11) := box34449_13_gram56_run16Rows.map Grid.ofRows
private theorem box34449_13_gram56_run16_eq : (box34449_13_gram56_run8.bind (run row34449Orientation.signs 6 0x908380728261904121809470)) = box34449_13_gram56_run16 := by decide +kernel

private theorem box34449_13_gram56_run : box34449_13_gram54_right.bind (run row34449Orientation.signs 22 0x90838072826190412180947082a680938273706286a16081a26190512160a195509480935491a98190419431) = box34449_13_gram56_run16 :=
  run_from_eq row34449Orientation.signs 8 14 0x90838072826190412180947082a680938273706286a16081a26190512160a195509480935491a98190419431 box34449_13_gram56_run0_eq (run_from_eq row34449Orientation.signs 8 6 0x90838072826190412180947082a680938273706286a16081a2619051 box34449_13_gram56_run8_eq (box34449_13_gram56_run16_eq))

def box34449_13_gram56 : Tree 11 := .close 22 0x90838072826190412180947082a680938273706286a16081a26190512160a195509480935491a98190419431
private theorem box34449_13_gram56_checked : box34449_13_gram56.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram54_right = true :=
  Tree.checkToFrom_close_eq box34449_13_gram56_run (by decide +kernel)

def box34449_13_gram54 : Tree 11 := .split 30 0x706260818093904194707062608180939041947070626081809390419470706260818093904194707062608180939041947070627681608187938093 1 9 (122178936387578) box34449_13_gram55 box34449_13_gram56
private theorem box34449_13_gram54_checked : box34449_13_gram54.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram52_right = true :=
  Tree.checkToFrom_split_eq box34449_13_gram54_run box34449_13_gram54_left_eq box34449_13_gram54_right_eq box34449_13_gram55_checked box34449_13_gram56_checked

def box34449_13_gram52 : Tree 11 := .split 4 0x86a1a19590419431 3 9 (-109375880745549) box34449_13_gram53 box34449_13_gram54
private theorem box34449_13_gram52_checked : box34449_13_gram52.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram51_left = true :=
  Tree.checkToFrom_split_eq box34449_13_gram52_run box34449_13_gram52_left_eq box34449_13_gram52_right_eq box34449_13_gram53_checked box34449_13_gram54_checked

private def box34449_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram51_right.bind (run row34449Orientation.signs 1 0x9031))).map Grid.toRows)
private def box34449_13_gram57_run0 : Option (Grid 11) := box34449_13_gram57_run0Rows.map Grid.ofRows
private theorem box34449_13_gram57_run0_eq : (box34449_13_gram51_right.bind (run row34449Orientation.signs 1 0x9031)) = box34449_13_gram57_run0 := by decide +kernel

private theorem box34449_13_gram57_run : box34449_13_gram51_right.bind (run row34449Orientation.signs 1 0x9031) = box34449_13_gram57_run0 :=
  box34449_13_gram57_run0_eq

def box34449_13_gram57 : Tree 11 := .close 1 0x9031
private theorem box34449_13_gram57_checked : box34449_13_gram57.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box34449_13_gram57_run (by decide +kernel)

def box34449_13_gram51 : Tree 11 := .split 1 0x9043 1 9 (143144477117569) box34449_13_gram52 box34449_13_gram57
private theorem box34449_13_gram51_checked : box34449_13_gram51.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram50_left = true :=
  Tree.checkToFrom_split_eq box34449_13_gram51_run box34449_13_gram51_left_eq box34449_13_gram51_right_eq box34449_13_gram52_checked box34449_13_gram57_checked

private theorem box34449_13_gram58_run : box34449_13_gram50_right.bind (run row34449Orientation.signs 0 0x0) = box34449_13_gram50_right :=
  run_from_zero row34449Orientation.signs 0 box34449_13_gram50_right

private def box34449_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram50_right 0 0 1 9 (150724620255937) false).map Grid.toRows)
private def box34449_13_gram58_left : Option (Grid 11) := box34449_13_gram58_leftRows.map Grid.ofRows
private theorem box34449_13_gram58_left_eq : splitChild? row34449Orientation.signs box34449_13_gram50_right 0 0 1 9 (150724620255937) false = box34449_13_gram58_left := by decide +kernel

private def box34449_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram50_right 0 0 1 9 (150724620255937) true).map Grid.toRows)
private def box34449_13_gram58_right : Option (Grid 11) := box34449_13_gram58_rightRows.map Grid.ofRows
private theorem box34449_13_gram58_right_eq : splitChild? row34449Orientation.signs box34449_13_gram50_right 0 0 1 9 (150724620255937) true = box34449_13_gram58_right := by decide +kernel

private def box34449_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram58_left.bind (run row34449Orientation.signs 2 0x86a1a195))).map Grid.toRows)
private def box34449_13_gram59_run0 : Option (Grid 11) := box34449_13_gram59_run0Rows.map Grid.ofRows
private theorem box34449_13_gram59_run0_eq : (box34449_13_gram58_left.bind (run row34449Orientation.signs 2 0x86a1a195)) = box34449_13_gram59_run0 := by decide +kernel

private theorem box34449_13_gram59_run : box34449_13_gram58_left.bind (run row34449Orientation.signs 2 0x86a1a195) = box34449_13_gram59_run0 :=
  box34449_13_gram59_run0_eq

private def box34449_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram59_run0 0 0 3 9 (-40762695039187) false).map Grid.toRows)
private def box34449_13_gram59_left : Option (Grid 11) := box34449_13_gram59_leftRows.map Grid.ofRows
private theorem box34449_13_gram59_left_eq : splitChild? row34449Orientation.signs box34449_13_gram59_run0 0 0 3 9 (-40762695039187) false = box34449_13_gram59_left := by decide +kernel

private def box34449_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram59_run0 0 0 3 9 (-40762695039187) true).map Grid.toRows)
private def box34449_13_gram59_right : Option (Grid 11) := box34449_13_gram59_rightRows.map Grid.ofRows
private theorem box34449_13_gram59_right_eq : splitChild? row34449Orientation.signs box34449_13_gram59_run0 0 0 3 9 (-40762695039187) true = box34449_13_gram59_right := by decide +kernel

private def box34449_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram59_left.bind (run row34449Orientation.signs 3 0x879375939043))).map Grid.toRows)
private def box34449_13_gram60_run0 : Option (Grid 11) := box34449_13_gram60_run0Rows.map Grid.ofRows
private theorem box34449_13_gram60_run0_eq : (box34449_13_gram59_left.bind (run row34449Orientation.signs 3 0x879375939043)) = box34449_13_gram60_run0 := by decide +kernel

private theorem box34449_13_gram60_run : box34449_13_gram59_left.bind (run row34449Orientation.signs 3 0x879375939043) = box34449_13_gram60_run0 :=
  box34449_13_gram60_run0_eq

private def box34449_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram60_run0 0 0 1 9 (125969007956762) false).map Grid.toRows)
private def box34449_13_gram60_left : Option (Grid 11) := box34449_13_gram60_leftRows.map Grid.ofRows
private theorem box34449_13_gram60_left_eq : splitChild? row34449Orientation.signs box34449_13_gram60_run0 0 0 1 9 (125969007956762) false = box34449_13_gram60_left := by decide +kernel

private def box34449_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram60_run0 0 0 1 9 (125969007956762) true).map Grid.toRows)
private def box34449_13_gram60_right : Option (Grid 11) := box34449_13_gram60_rightRows.map Grid.ofRows
private theorem box34449_13_gram60_right_eq : splitChild? row34449Orientation.signs box34449_13_gram60_run0 0 0 1 9 (125969007956762) true = box34449_13_gram60_right := by decide +kernel

private def box34449_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram60_left.bind (run row34449Orientation.signs 3 0x719590419431))).map Grid.toRows)
private def box34449_13_gram61_run0 : Option (Grid 11) := box34449_13_gram61_run0Rows.map Grid.ofRows
private theorem box34449_13_gram61_run0_eq : (box34449_13_gram60_left.bind (run row34449Orientation.signs 3 0x719590419431)) = box34449_13_gram61_run0 := by decide +kernel

private theorem box34449_13_gram61_run : box34449_13_gram60_left.bind (run row34449Orientation.signs 3 0x719590419431) = box34449_13_gram61_run0 :=
  box34449_13_gram61_run0_eq

private def box34449_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram61_run0 0 0 3 9 (-60048569328336) false).map Grid.toRows)
private def box34449_13_gram61_left : Option (Grid 11) := box34449_13_gram61_leftRows.map Grid.ofRows
private theorem box34449_13_gram61_left_eq : splitChild? row34449Orientation.signs box34449_13_gram61_run0 0 0 3 9 (-60048569328336) false = box34449_13_gram61_left := by decide +kernel

private def box34449_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram61_run0 0 0 3 9 (-60048569328336) true).map Grid.toRows)
private def box34449_13_gram61_right : Option (Grid 11) := box34449_13_gram61_rightRows.map Grid.ofRows
private theorem box34449_13_gram61_right_eq : splitChild? row34449Orientation.signs box34449_13_gram61_run0 0 0 3 9 (-60048569328336) true = box34449_13_gram61_right := by decide +kernel

private def box34449_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram61_left.bind (run row34449Orientation.signs 8 0x762060747064607270627681608187938193809370939031))).map Grid.toRows)
private def box34449_13_gram62_run0 : Option (Grid 11) := box34449_13_gram62_run0Rows.map Grid.ofRows
private theorem box34449_13_gram62_run0_eq : (box34449_13_gram61_left.bind (run row34449Orientation.signs 8 0x762060747064607270627681608187938193809370939031)) = box34449_13_gram62_run0 := by decide +kernel

private def box34449_13_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram62_run0.bind (run row34449Orientation.signs 4 0x7620607470646072))).map Grid.toRows)
private def box34449_13_gram62_run8 : Option (Grid 11) := box34449_13_gram62_run8Rows.map Grid.ofRows
private theorem box34449_13_gram62_run8_eq : (box34449_13_gram62_run0.bind (run row34449Orientation.signs 4 0x7620607470646072)) = box34449_13_gram62_run8 := by decide +kernel

private theorem box34449_13_gram62_run : box34449_13_gram61_left.bind (run row34449Orientation.signs 12 0x762060747064607270627681608187938193809370939031) = box34449_13_gram62_run8 :=
  run_from_eq row34449Orientation.signs 8 4 0x762060747064607270627681608187938193809370939031 box34449_13_gram62_run0_eq (box34449_13_gram62_run8_eq)

def box34449_13_gram62 : Tree 11 := .close 12 0x762060747064607270627681608187938193809370939031
private theorem box34449_13_gram62_checked : box34449_13_gram62.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram61_left = true :=
  Tree.checkToFrom_close_eq box34449_13_gram62_run (by decide +kernel)

private def box34449_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram61_right.bind (run row34449Orientation.signs 8 0x30989074806470646072703286a176818671327071948793849381938093709394319031))).map Grid.toRows)
private def box34449_13_gram63_run0 : Option (Grid 11) := box34449_13_gram63_run0Rows.map Grid.ofRows
private theorem box34449_13_gram63_run0_eq : (box34449_13_gram61_right.bind (run row34449Orientation.signs 8 0x30989074806470646072703286a176818671327071948793849381938093709394319031)) = box34449_13_gram63_run0 := by decide +kernel

private def box34449_13_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram63_run0.bind (run row34449Orientation.signs 8 0x30989074806470646072703286a1768186713270))).map Grid.toRows)
private def box34449_13_gram63_run8 : Option (Grid 11) := box34449_13_gram63_run8Rows.map Grid.ofRows
private theorem box34449_13_gram63_run8_eq : (box34449_13_gram63_run0.bind (run row34449Orientation.signs 8 0x30989074806470646072703286a1768186713270)) = box34449_13_gram63_run8 := by decide +kernel

private def box34449_13_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram63_run8.bind (run row34449Orientation.signs 2 0x30989074))).map Grid.toRows)
private def box34449_13_gram63_run16 : Option (Grid 11) := box34449_13_gram63_run16Rows.map Grid.ofRows
private theorem box34449_13_gram63_run16_eq : (box34449_13_gram63_run8.bind (run row34449Orientation.signs 2 0x30989074)) = box34449_13_gram63_run16 := by decide +kernel

private theorem box34449_13_gram63_run : box34449_13_gram61_right.bind (run row34449Orientation.signs 18 0x30989074806470646072703286a176818671327071948793849381938093709394319031) = box34449_13_gram63_run16 :=
  run_from_eq row34449Orientation.signs 8 10 0x30989074806470646072703286a176818671327071948793849381938093709394319031 box34449_13_gram63_run0_eq (run_from_eq row34449Orientation.signs 8 2 0x30989074806470646072703286a1768186713270 box34449_13_gram63_run8_eq (box34449_13_gram63_run16_eq))

def box34449_13_gram63 : Tree 11 := .close 18 0x30989074806470646072703286a176818671327071948793849381938093709394319031
private theorem box34449_13_gram63_checked : box34449_13_gram63.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram61_right = true :=
  Tree.checkToFrom_close_eq box34449_13_gram63_run (by decide +kernel)

def box34449_13_gram61 : Tree 11 := .split 3 0x719590419431 3 9 (-60048569328336) box34449_13_gram62 box34449_13_gram63
private theorem box34449_13_gram61_checked : box34449_13_gram61.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram60_left = true :=
  Tree.checkToFrom_split_eq box34449_13_gram61_run box34449_13_gram61_left_eq box34449_13_gram61_right_eq box34449_13_gram62_checked box34449_13_gram63_checked

private def box34449_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram60_right.bind (run row34449Orientation.signs 8 0x7360734076206398639460949674907493547054549396839453706254919470634060749073607270627681608171867054809386a1905190415041a1955491a98194519431))).map Grid.toRows)
private def box34449_13_gram64_run0 : Option (Grid 11) := box34449_13_gram64_run0Rows.map Grid.ofRows
private theorem box34449_13_gram64_run0_eq : (box34449_13_gram60_right.bind (run row34449Orientation.signs 8 0x7360734076206398639460949674907493547054549396839453706254919470634060749073607270627681608171867054809386a1905190415041a1955491a98194519431)) = box34449_13_gram64_run0 := by decide +kernel

private def box34449_13_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram64_run0.bind (run row34449Orientation.signs 8 0x7360734076206398639460949674907493547054549396839453706254919470634060749073607270627681608171867054809386a1))).map Grid.toRows)
private def box34449_13_gram64_run8 : Option (Grid 11) := box34449_13_gram64_run8Rows.map Grid.ofRows
private theorem box34449_13_gram64_run8_eq : (box34449_13_gram64_run0.bind (run row34449Orientation.signs 8 0x7360734076206398639460949674907493547054549396839453706254919470634060749073607270627681608171867054809386a1)) = box34449_13_gram64_run8 := by decide +kernel

private def box34449_13_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram64_run8.bind (run row34449Orientation.signs 8 0x7360734076206398639460949674907493547054549396839453706254919470634060749073))).map Grid.toRows)
private def box34449_13_gram64_run16 : Option (Grid 11) := box34449_13_gram64_run16Rows.map Grid.ofRows
private theorem box34449_13_gram64_run16_eq : (box34449_13_gram64_run8.bind (run row34449Orientation.signs 8 0x7360734076206398639460949674907493547054549396839453706254919470634060749073)) = box34449_13_gram64_run16 := by decide +kernel

private def box34449_13_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram64_run16.bind (run row34449Orientation.signs 8 0x73607340762063986394609496749074935470545493))).map Grid.toRows)
private def box34449_13_gram64_run24 : Option (Grid 11) := box34449_13_gram64_run24Rows.map Grid.ofRows
private theorem box34449_13_gram64_run24_eq : (box34449_13_gram64_run16.bind (run row34449Orientation.signs 8 0x73607340762063986394609496749074935470545493)) = box34449_13_gram64_run24 := by decide +kernel

private def box34449_13_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram64_run24.bind (run row34449Orientation.signs 3 0x736073407620))).map Grid.toRows)
private def box34449_13_gram64_run32 : Option (Grid 11) := box34449_13_gram64_run32Rows.map Grid.ofRows
private theorem box34449_13_gram64_run32_eq : (box34449_13_gram64_run24.bind (run row34449Orientation.signs 3 0x736073407620)) = box34449_13_gram64_run32 := by decide +kernel

private theorem box34449_13_gram64_run : box34449_13_gram60_right.bind (run row34449Orientation.signs 35 0x7360734076206398639460949674907493547054549396839453706254919470634060749073607270627681608171867054809386a1905190415041a1955491a98194519431) = box34449_13_gram64_run32 :=
  run_from_eq row34449Orientation.signs 8 27 0x7360734076206398639460949674907493547054549396839453706254919470634060749073607270627681608171867054809386a1905190415041a1955491a98194519431 box34449_13_gram64_run0_eq (run_from_eq row34449Orientation.signs 8 19 0x7360734076206398639460949674907493547054549396839453706254919470634060749073607270627681608171867054809386a1 box34449_13_gram64_run8_eq (run_from_eq row34449Orientation.signs 8 11 0x7360734076206398639460949674907493547054549396839453706254919470634060749073 box34449_13_gram64_run16_eq (run_from_eq row34449Orientation.signs 8 3 0x73607340762063986394609496749074935470545493 box34449_13_gram64_run24_eq (box34449_13_gram64_run32_eq))))

def box34449_13_gram64 : Tree 11 := .close 35 0x7360734076206398639460949674907493547054549396839453706254919470634060749073607270627681608171867054809386a1905190415041a1955491a98194519431
private theorem box34449_13_gram64_checked : box34449_13_gram64.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram60_right = true :=
  Tree.checkToFrom_close_eq box34449_13_gram64_run (by decide +kernel)

def box34449_13_gram60 : Tree 11 := .split 3 0x879375939043 1 9 (125969007956762) box34449_13_gram61 box34449_13_gram64
private theorem box34449_13_gram60_checked : box34449_13_gram60.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram59_left = true :=
  Tree.checkToFrom_split_eq box34449_13_gram60_run box34449_13_gram60_left_eq box34449_13_gram60_right_eq box34449_13_gram61_checked box34449_13_gram64_checked

private def box34449_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram59_right.bind (run row34449Orientation.signs 8 0x3298927382a1a261a25121303210a195219392739132a92121303210219392738273a261a251213032102193927352733290213092739073703232909031905150735297759392739073))).map Grid.toRows)
private def box34449_13_gram65_run0 : Option (Grid 11) := box34449_13_gram65_run0Rows.map Grid.ofRows
private theorem box34449_13_gram65_run0_eq : (box34449_13_gram59_right.bind (run row34449Orientation.signs 8 0x3298927382a1a261a25121303210a195219392739132a92121303210219392738273a261a251213032102193927352733290213092739073703232909031905150735297759392739073)) = box34449_13_gram65_run0 := by decide +kernel

private def box34449_13_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram65_run0.bind (run row34449Orientation.signs 8 0x3298927382a1a261a25121303210a195219392739132a92121303210219392738273a261a2512130321021939273527332902130927390737032))).map Grid.toRows)
private def box34449_13_gram65_run8 : Option (Grid 11) := box34449_13_gram65_run8Rows.map Grid.ofRows
private theorem box34449_13_gram65_run8_eq : (box34449_13_gram65_run0.bind (run row34449Orientation.signs 8 0x3298927382a1a261a25121303210a195219392739132a92121303210219392738273a261a2512130321021939273527332902130927390737032)) = box34449_13_gram65_run8 := by decide +kernel

private def box34449_13_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram65_run8.bind (run row34449Orientation.signs 8 0x3298927382a1a261a25121303210a195219392739132a92121303210219392738273a261a25121303210))).map Grid.toRows)
private def box34449_13_gram65_run16 : Option (Grid 11) := box34449_13_gram65_run16Rows.map Grid.ofRows
private theorem box34449_13_gram65_run16_eq : (box34449_13_gram65_run8.bind (run row34449Orientation.signs 8 0x3298927382a1a261a25121303210a195219392739132a92121303210219392738273a261a25121303210)) = box34449_13_gram65_run16 := by decide +kernel

private def box34449_13_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram65_run16.bind (run row34449Orientation.signs 8 0x3298927382a1a261a25121303210a195219392739132a9212130))).map Grid.toRows)
private def box34449_13_gram65_run24 : Option (Grid 11) := box34449_13_gram65_run24Rows.map Grid.ofRows
private theorem box34449_13_gram65_run24_eq : (box34449_13_gram65_run16.bind (run row34449Orientation.signs 8 0x3298927382a1a261a25121303210a195219392739132a9212130)) = box34449_13_gram65_run24 := by decide +kernel

private def box34449_13_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram65_run24.bind (run row34449Orientation.signs 5 0x3298927382a1a261a251))).map Grid.toRows)
private def box34449_13_gram65_run32 : Option (Grid 11) := box34449_13_gram65_run32Rows.map Grid.ofRows
private theorem box34449_13_gram65_run32_eq : (box34449_13_gram65_run24.bind (run row34449Orientation.signs 5 0x3298927382a1a261a251)) = box34449_13_gram65_run32 := by decide +kernel

private theorem box34449_13_gram65_run : box34449_13_gram59_right.bind (run row34449Orientation.signs 37 0x3298927382a1a261a25121303210a195219392739132a92121303210219392738273a261a251213032102193927352733290213092739073703232909031905150735297759392739073) = box34449_13_gram65_run32 :=
  run_from_eq row34449Orientation.signs 8 29 0x3298927382a1a261a25121303210a195219392739132a92121303210219392738273a261a251213032102193927352733290213092739073703232909031905150735297759392739073 box34449_13_gram65_run0_eq (run_from_eq row34449Orientation.signs 8 21 0x3298927382a1a261a25121303210a195219392739132a92121303210219392738273a261a2512130321021939273527332902130927390737032 box34449_13_gram65_run8_eq (run_from_eq row34449Orientation.signs 8 13 0x3298927382a1a261a25121303210a195219392739132a92121303210219392738273a261a25121303210 box34449_13_gram65_run16_eq (run_from_eq row34449Orientation.signs 8 5 0x3298927382a1a261a25121303210a195219392739132a9212130 box34449_13_gram65_run24_eq (box34449_13_gram65_run32_eq))))

def box34449_13_gram65 : Tree 11 := .close 37 0x3298927382a1a261a25121303210a195219392739132a92121303210219392738273a261a251213032102193927352733290213092739073703232909031905150735297759392739073
private theorem box34449_13_gram65_checked : box34449_13_gram65.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram59_right = true :=
  Tree.checkToFrom_close_eq box34449_13_gram65_run (by decide +kernel)

def box34449_13_gram59 : Tree 11 := .split 2 0x86a1a195 3 9 (-40762695039187) box34449_13_gram60 box34449_13_gram65
private theorem box34449_13_gram59_checked : box34449_13_gram59.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram58_left = true :=
  Tree.checkToFrom_split_eq box34449_13_gram59_run box34449_13_gram59_left_eq box34449_13_gram59_right_eq box34449_13_gram60_checked box34449_13_gram65_checked

private def box34449_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram58_right.bind (run row34449Orientation.signs 7 0xa195a951a195a951a195a9819451))).map Grid.toRows)
private def box34449_13_gram66_run0 : Option (Grid 11) := box34449_13_gram66_run0Rows.map Grid.ofRows
private theorem box34449_13_gram66_run0_eq : (box34449_13_gram58_right.bind (run row34449Orientation.signs 7 0xa195a951a195a951a195a9819451)) = box34449_13_gram66_run0 := by decide +kernel

private theorem box34449_13_gram66_run : box34449_13_gram58_right.bind (run row34449Orientation.signs 7 0xa195a951a195a951a195a9819451) = box34449_13_gram66_run0 :=
  box34449_13_gram66_run0_eq

private def box34449_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram66_run0 0 0 3 9 (-40762695039187) false).map Grid.toRows)
private def box34449_13_gram66_left : Option (Grid 11) := box34449_13_gram66_leftRows.map Grid.ofRows
private theorem box34449_13_gram66_left_eq : splitChild? row34449Orientation.signs box34449_13_gram66_run0 0 0 3 9 (-40762695039187) false = box34449_13_gram66_left := by decide +kernel

private def box34449_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram66_run0 0 0 3 9 (-40762695039187) true).map Grid.toRows)
private def box34449_13_gram66_right : Option (Grid 11) := box34449_13_gram66_rightRows.map Grid.ofRows
private theorem box34449_13_gram66_right_eq : splitChild? row34449Orientation.signs box34449_13_gram66_run0 0 0 3 9 (-40762695039187) true = box34449_13_gram66_right := by decide +kernel

private def box34449_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram66_left.bind (run row34449Orientation.signs 8 0x94709450541090745074706276816081879375938093904386a1549190419431))).map Grid.toRows)
private def box34449_13_gram67_run0 : Option (Grid 11) := box34449_13_gram67_run0Rows.map Grid.ofRows
private theorem box34449_13_gram67_run0_eq : (box34449_13_gram66_left.bind (run row34449Orientation.signs 8 0x94709450541090745074706276816081879375938093904386a1549190419431)) = box34449_13_gram67_run0 := by decide +kernel

private def box34449_13_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram67_run0.bind (run row34449Orientation.signs 8 0x94709450541090745074706276816081))).map Grid.toRows)
private def box34449_13_gram67_run8 : Option (Grid 11) := box34449_13_gram67_run8Rows.map Grid.ofRows
private theorem box34449_13_gram67_run8_eq : (box34449_13_gram67_run0.bind (run row34449Orientation.signs 8 0x94709450541090745074706276816081)) = box34449_13_gram67_run8 := by decide +kernel

private theorem box34449_13_gram67_run : box34449_13_gram66_left.bind (run row34449Orientation.signs 16 0x94709450541090745074706276816081879375938093904386a1549190419431) = box34449_13_gram67_run8 :=
  run_from_eq row34449Orientation.signs 8 8 0x94709450541090745074706276816081879375938093904386a1549190419431 box34449_13_gram67_run0_eq (box34449_13_gram67_run8_eq)

def box34449_13_gram67 : Tree 11 := .close 16 0x94709450541090745074706276816081879375938093904386a1549190419431
private theorem box34449_13_gram67_checked : box34449_13_gram67.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram66_left = true :=
  Tree.checkToFrom_close_eq box34449_13_gram67_run (by decide +kernel)

private def box34449_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram66_right.bind (run row34449Orientation.signs 6 0x82a6a261213086a187937593))).map Grid.toRows)
private def box34449_13_gram68_run0 : Option (Grid 11) := box34449_13_gram68_run0Rows.map Grid.ofRows
private theorem box34449_13_gram68_run0_eq : (box34449_13_gram66_right.bind (run row34449Orientation.signs 6 0x82a6a261213086a187937593)) = box34449_13_gram68_run0 := by decide +kernel

private theorem box34449_13_gram68_run : box34449_13_gram66_right.bind (run row34449Orientation.signs 6 0x82a6a261213086a187937593) = box34449_13_gram68_run0 :=
  box34449_13_gram68_run0_eq

private def box34449_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram68_run0 0 0 1 9 (175480232555112) false).map Grid.toRows)
private def box34449_13_gram68_left : Option (Grid 11) := box34449_13_gram68_leftRows.map Grid.ofRows
private theorem box34449_13_gram68_left_eq : splitChild? row34449Orientation.signs box34449_13_gram68_run0 0 0 1 9 (175480232555112) false = box34449_13_gram68_left := by decide +kernel

private def box34449_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_13_gram68_run0 0 0 1 9 (175480232555112) true).map Grid.toRows)
private def box34449_13_gram68_right : Option (Grid 11) := box34449_13_gram68_rightRows.map Grid.ofRows
private theorem box34449_13_gram68_right_eq : splitChild? row34449Orientation.signs box34449_13_gram68_run0 0 0 1 9 (175480232555112) true = box34449_13_gram68_right := by decide +kernel

private def box34449_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram68_left.bind (run row34449Orientation.signs 8 0x312032982196618496747693968394839273826132908460216076406340843063106084967480649273607276819051327071408430705486a150a1a0618061a19560727681a95186a1a1957154705484938093945350435491a95194319031))).map Grid.toRows)
private def box34449_13_gram69_run0 : Option (Grid 11) := box34449_13_gram69_run0Rows.map Grid.ofRows
private theorem box34449_13_gram69_run0_eq : (box34449_13_gram68_left.bind (run row34449Orientation.signs 8 0x312032982196618496747693968394839273826132908460216076406340843063106084967480649273607276819051327071408430705486a150a1a0618061a19560727681a95186a1a1957154705484938093945350435491a95194319031)) = box34449_13_gram69_run0 := by decide +kernel

private def box34449_13_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram69_run0.bind (run row34449Orientation.signs 8 0x312032982196618496747693968394839273826132908460216076406340843063106084967480649273607276819051327071408430705486a150a1a0618061a19560727681a95186a1a19571547054))).map Grid.toRows)
private def box34449_13_gram69_run8 : Option (Grid 11) := box34449_13_gram69_run8Rows.map Grid.ofRows
private theorem box34449_13_gram69_run8_eq : (box34449_13_gram69_run0.bind (run row34449Orientation.signs 8 0x312032982196618496747693968394839273826132908460216076406340843063106084967480649273607276819051327071408430705486a150a1a0618061a19560727681a95186a1a19571547054)) = box34449_13_gram69_run8 := by decide +kernel

private def box34449_13_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram69_run8.bind (run row34449Orientation.signs 8 0x312032982196618496747693968394839273826132908460216076406340843063106084967480649273607276819051327071408430705486a150a1a0618061))).map Grid.toRows)
private def box34449_13_gram69_run16 : Option (Grid 11) := box34449_13_gram69_run16Rows.map Grid.ofRows
private theorem box34449_13_gram69_run16_eq : (box34449_13_gram69_run8.bind (run row34449Orientation.signs 8 0x312032982196618496747693968394839273826132908460216076406340843063106084967480649273607276819051327071408430705486a150a1a0618061)) = box34449_13_gram69_run16 := by decide +kernel

private def box34449_13_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram69_run16.bind (run row34449Orientation.signs 8 0x312032982196618496747693968394839273826132908460216076406340843063106084967480649273607276819051))).map Grid.toRows)
private def box34449_13_gram69_run24 : Option (Grid 11) := box34449_13_gram69_run24Rows.map Grid.ofRows
private theorem box34449_13_gram69_run24_eq : (box34449_13_gram69_run16.bind (run row34449Orientation.signs 8 0x312032982196618496747693968394839273826132908460216076406340843063106084967480649273607276819051)) = box34449_13_gram69_run24 := by decide +kernel

private def box34449_13_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram69_run24.bind (run row34449Orientation.signs 8 0x3120329821966184967476939683948392738261329084602160764063408430))).map Grid.toRows)
private def box34449_13_gram69_run32 : Option (Grid 11) := box34449_13_gram69_run32Rows.map Grid.ofRows
private theorem box34449_13_gram69_run32_eq : (box34449_13_gram69_run24.bind (run row34449Orientation.signs 8 0x3120329821966184967476939683948392738261329084602160764063408430)) = box34449_13_gram69_run32 := by decide +kernel

private def box34449_13_gram69_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram69_run32.bind (run row34449Orientation.signs 8 0x31203298219661849674769396839483))).map Grid.toRows)
private def box34449_13_gram69_run40 : Option (Grid 11) := box34449_13_gram69_run40Rows.map Grid.ofRows
private theorem box34449_13_gram69_run40_eq : (box34449_13_gram69_run32.bind (run row34449Orientation.signs 8 0x31203298219661849674769396839483)) = box34449_13_gram69_run40 := by decide +kernel

private theorem box34449_13_gram69_run : box34449_13_gram68_left.bind (run row34449Orientation.signs 48 0x312032982196618496747693968394839273826132908460216076406340843063106084967480649273607276819051327071408430705486a150a1a0618061a19560727681a95186a1a1957154705484938093945350435491a95194319031) = box34449_13_gram69_run40 :=
  run_from_eq row34449Orientation.signs 8 40 0x312032982196618496747693968394839273826132908460216076406340843063106084967480649273607276819051327071408430705486a150a1a0618061a19560727681a95186a1a1957154705484938093945350435491a95194319031 box34449_13_gram69_run0_eq (run_from_eq row34449Orientation.signs 8 32 0x312032982196618496747693968394839273826132908460216076406340843063106084967480649273607276819051327071408430705486a150a1a0618061a19560727681a95186a1a19571547054 box34449_13_gram69_run8_eq (run_from_eq row34449Orientation.signs 8 24 0x312032982196618496747693968394839273826132908460216076406340843063106084967480649273607276819051327071408430705486a150a1a0618061 box34449_13_gram69_run16_eq (run_from_eq row34449Orientation.signs 8 16 0x312032982196618496747693968394839273826132908460216076406340843063106084967480649273607276819051 box34449_13_gram69_run24_eq (run_from_eq row34449Orientation.signs 8 8 0x3120329821966184967476939683948392738261329084602160764063408430 box34449_13_gram69_run32_eq (box34449_13_gram69_run40_eq)))))

def box34449_13_gram69 : Tree 11 := .close 48 0x312032982196618496747693968394839273826132908460216076406340843063106084967480649273607276819051327071408430705486a150a1a0618061a19560727681a95186a1a1957154705484938093945350435491a95194319031
private theorem box34449_13_gram69_checked : box34449_13_gram69.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram68_left = true :=
  Tree.checkToFrom_close_eq box34449_13_gram69_run (by decide +kernel)

private def box34449_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram68_right.bind (run row34449Orientation.signs 8 0x864084308064607286a176817140a1957054849380935491a981a951945190419431))).map Grid.toRows)
private def box34449_13_gram70_run0 : Option (Grid 11) := box34449_13_gram70_run0Rows.map Grid.ofRows
private theorem box34449_13_gram70_run0_eq : (box34449_13_gram68_right.bind (run row34449Orientation.signs 8 0x864084308064607286a176817140a1957054849380935491a981a951945190419431)) = box34449_13_gram70_run0 := by decide +kernel

private def box34449_13_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram70_run0.bind (run row34449Orientation.signs 8 0x864084308064607286a176817140a1957054))).map Grid.toRows)
private def box34449_13_gram70_run8 : Option (Grid 11) := box34449_13_gram70_run8Rows.map Grid.ofRows
private theorem box34449_13_gram70_run8_eq : (box34449_13_gram70_run0.bind (run row34449Orientation.signs 8 0x864084308064607286a176817140a1957054)) = box34449_13_gram70_run8 := by decide +kernel

private def box34449_13_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_13_gram70_run8.bind (run row34449Orientation.signs 1 0x8640))).map Grid.toRows)
private def box34449_13_gram70_run16 : Option (Grid 11) := box34449_13_gram70_run16Rows.map Grid.ofRows
private theorem box34449_13_gram70_run16_eq : (box34449_13_gram70_run8.bind (run row34449Orientation.signs 1 0x8640)) = box34449_13_gram70_run16 := by decide +kernel

private theorem box34449_13_gram70_run : box34449_13_gram68_right.bind (run row34449Orientation.signs 17 0x864084308064607286a176817140a1957054849380935491a981a951945190419431) = box34449_13_gram70_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0x864084308064607286a176817140a1957054849380935491a981a951945190419431 box34449_13_gram70_run0_eq (run_from_eq row34449Orientation.signs 8 1 0x864084308064607286a176817140a1957054 box34449_13_gram70_run8_eq (box34449_13_gram70_run16_eq))

def box34449_13_gram70 : Tree 11 := .close 17 0x864084308064607286a176817140a1957054849380935491a981a951945190419431
private theorem box34449_13_gram70_checked : box34449_13_gram70.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram68_right = true :=
  Tree.checkToFrom_close_eq box34449_13_gram70_run (by decide +kernel)

def box34449_13_gram68 : Tree 11 := .split 6 0x82a6a261213086a187937593 1 9 (175480232555112) box34449_13_gram69 box34449_13_gram70
private theorem box34449_13_gram68_checked : box34449_13_gram68.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram66_right = true :=
  Tree.checkToFrom_split_eq box34449_13_gram68_run box34449_13_gram68_left_eq box34449_13_gram68_right_eq box34449_13_gram69_checked box34449_13_gram70_checked

def box34449_13_gram66 : Tree 11 := .split 7 0xa195a951a195a951a195a9819451 3 9 (-40762695039187) box34449_13_gram67 box34449_13_gram68
private theorem box34449_13_gram66_checked : box34449_13_gram66.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram58_right = true :=
  Tree.checkToFrom_split_eq box34449_13_gram66_run box34449_13_gram66_left_eq box34449_13_gram66_right_eq box34449_13_gram67_checked box34449_13_gram68_checked

def box34449_13_gram58 : Tree 11 := .split 0 0x0 1 9 (150724620255937) box34449_13_gram59 box34449_13_gram66
private theorem box34449_13_gram58_checked : box34449_13_gram58.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram50_right = true :=
  Tree.checkToFrom_split_eq box34449_13_gram58_run box34449_13_gram58_left_eq box34449_13_gram58_right_eq box34449_13_gram59_checked box34449_13_gram66_checked

def box34449_13_gram50 : Tree 11 := .split 1 0xa981 3 9 (-79334443617484) box34449_13_gram51 box34449_13_gram58
private theorem box34449_13_gram50_checked : box34449_13_gram50.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box34449_13_gram50_run box34449_13_gram50_left_eq box34449_13_gram50_right_eq box34449_13_gram51_checked box34449_13_gram58_checked

def box34449_13_gram0 : Tree 11 := .split 4 0x3270703260313270 1 9 (101213395657588) box34449_13_gram1 box34449_13_gram50
private theorem box34449_13_gram0_checked : box34449_13_gram0.checkToFrom row34449Orientation.signs (fun _ => false) box34449_13_start = true :=
  Tree.checkToFrom_split_eq box34449_13_gram0_run box34449_13_gram0_left_eq box34449_13_gram0_right_eq box34449_13_gram1_checked box34449_13_gram50_checked

def box34449_13 : CoherenceTree 11 := .box box34449_13_gram0

theorem box34449_13_checked : box34449_13.withAngles row34449Pattern row34449Orientation.signs row34449Cuts
    (fun _ _ => false) (199805979788291, 200235844854287) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row34449Pattern) (s := row34449Orientation.signs) (cuts := row34449Cuts)
    (finish := (fun _ _ => false)) (b := (199805979788291, 200235844854287)) (t := box34449_13_gram0)
    box34449_13_start_eq box34449_13_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
