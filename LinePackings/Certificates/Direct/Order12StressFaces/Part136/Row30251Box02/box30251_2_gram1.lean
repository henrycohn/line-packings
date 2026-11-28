module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box02.Bounds

/-! # Gram checks for row 30251 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30251_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram0_left.bind (run row30251Orientation.signs 2 0xa0512150))).map Grid.toRows)
private def box30251_2_gram1_run0 : Option (Grid 12) := box30251_2_gram1_run0Rows.map Grid.ofRows
private theorem box30251_2_gram1_run0_eq : (box30251_2_gram0_left.bind (run row30251Orientation.signs 2 0xa0512150)) = box30251_2_gram1_run0 := by decide +kernel

private theorem box30251_2_gram1_run : box30251_2_gram0_left.bind (run row30251Orientation.signs 2 0xa0512150) = box30251_2_gram1_run0 :=
  box30251_2_gram1_run0_eq

private def box30251_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram1_run0 0 0 3 5 (-110324860391599) false).map Grid.toRows)
private def box30251_2_gram1_left : Option (Grid 12) := box30251_2_gram1_leftRows.map Grid.ofRows
private theorem box30251_2_gram1_left_eq : splitChild? row30251Orientation.signs box30251_2_gram1_run0 0 0 3 5 (-110324860391599) false = box30251_2_gram1_left := by decide +kernel

private def box30251_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram1_run0 0 0 3 5 (-110324860391599) true).map Grid.toRows)
private def box30251_2_gram1_right : Option (Grid 12) := box30251_2_gram1_rightRows.map Grid.ofRows
private theorem box30251_2_gram1_right_eq : splitChild? row30251Orientation.signs box30251_2_gram1_run0 0 0 3 5 (-110324860391599) true = box30251_2_gram1_right := by decide +kernel

private theorem box30251_2_gram2_run : box30251_2_gram1_left.bind (run row30251Orientation.signs 0 0x0) = box30251_2_gram1_left :=
  run_from_zero row30251Orientation.signs 0 box30251_2_gram1_left

private def box30251_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram1_left 0 0 3 10 (-110324860391599) false).map Grid.toRows)
private def box30251_2_gram2_left : Option (Grid 12) := box30251_2_gram2_leftRows.map Grid.ofRows
private theorem box30251_2_gram2_left_eq : splitChild? row30251Orientation.signs box30251_2_gram1_left 0 0 3 10 (-110324860391599) false = box30251_2_gram2_left := by decide +kernel

private def box30251_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram1_left 0 0 3 10 (-110324860391599) true).map Grid.toRows)
private def box30251_2_gram2_right : Option (Grid 12) := box30251_2_gram2_rightRows.map Grid.ofRows
private theorem box30251_2_gram2_right_eq : splitChild? row30251Orientation.signs box30251_2_gram1_left 0 0 3 10 (-110324860391599) true = box30251_2_gram2_right := by decide +kernel

private theorem box30251_2_gram3_run : box30251_2_gram2_left.bind (run row30251Orientation.signs 0 0x0) = box30251_2_gram2_left :=
  run_from_zero row30251Orientation.signs 0 box30251_2_gram2_left

private def box30251_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram2_left 0 0 0 5 (63039195157742) false).map Grid.toRows)
private def box30251_2_gram3_left : Option (Grid 12) := box30251_2_gram3_leftRows.map Grid.ofRows
private theorem box30251_2_gram3_left_eq : splitChild? row30251Orientation.signs box30251_2_gram2_left 0 0 0 5 (63039195157742) false = box30251_2_gram3_left := by decide +kernel

private def box30251_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram2_left 0 0 0 5 (63039195157742) true).map Grid.toRows)
private def box30251_2_gram3_right : Option (Grid 12) := box30251_2_gram3_rightRows.map Grid.ofRows
private theorem box30251_2_gram3_right_eq : splitChild? row30251Orientation.signs box30251_2_gram2_left 0 0 0 5 (63039195157742) true = box30251_2_gram3_right := by decide +kernel

private def box30251_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram3_left.bind (run row30251Orientation.signs 32 0x76317650715031507530653053a771a57163502176507150315021507530653053a7a186a673a65250217650215075306530612060325021325021505021215050212150))).map Grid.toRows)
private def box30251_2_gram4_run0 : Option (Grid 12) := box30251_2_gram4_run0Rows.map Grid.ofRows
private theorem box30251_2_gram4_run0_eq : (box30251_2_gram3_left.bind (run row30251Orientation.signs 32 0x76317650715031507530653053a771a57163502176507150315021507530653053a7a186a673a65250217650215075306530612060325021325021505021215050212150)) = box30251_2_gram4_run0 := by decide +kernel

private def box30251_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram4_run0.bind (run row30251Orientation.signs 2 0x76317650))).map Grid.toRows)
private def box30251_2_gram4_run32 : Option (Grid 12) := box30251_2_gram4_run32Rows.map Grid.ofRows
private theorem box30251_2_gram4_run32_eq : (box30251_2_gram4_run0.bind (run row30251Orientation.signs 2 0x76317650)) = box30251_2_gram4_run32 := by decide +kernel

private theorem box30251_2_gram4_run : box30251_2_gram3_left.bind (run row30251Orientation.signs 34 0x76317650715031507530653053a771a57163502176507150315021507530653053a7a186a673a65250217650215075306530612060325021325021505021215050212150) = box30251_2_gram4_run32 :=
  run_from_eq row30251Orientation.signs 32 2 0x76317650715031507530653053a771a57163502176507150315021507530653053a7a186a673a65250217650215075306530612060325021325021505021215050212150 box30251_2_gram4_run0_eq (box30251_2_gram4_run32_eq)

def box30251_2_gram4 : Tree 12 := .close 34 0x76317650715031507530653053a771a57163502176507150315021507530653053a7a186a673a65250217650215075306530612060325021325021505021215050212150
private theorem box30251_2_gram4_checked : box30251_2_gram4.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box30251_2_gram4_run (by decide +kernel)

private def box30251_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram3_right.bind (run row30251Orientation.signs 5 0x605353a7753053a77530))).map Grid.toRows)
private def box30251_2_gram5_run0 : Option (Grid 12) := box30251_2_gram5_run0Rows.map Grid.ofRows
private theorem box30251_2_gram5_run0_eq : (box30251_2_gram3_right.bind (run row30251Orientation.signs 5 0x605353a7753053a77530)) = box30251_2_gram5_run0 := by decide +kernel

private theorem box30251_2_gram5_run : box30251_2_gram3_right.bind (run row30251Orientation.signs 5 0x605353a7753053a77530) = box30251_2_gram5_run0 :=
  box30251_2_gram5_run0_eq

def box30251_2_gram5 : Tree 12 := .close 5 0x605353a7753053a77530
private theorem box30251_2_gram5_checked : box30251_2_gram5.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box30251_2_gram5_run (by decide +kernel)

def box30251_2_gram3 : Tree 12 := .split 0 0x0 0 5 (63039195157742) box30251_2_gram4 box30251_2_gram5
private theorem box30251_2_gram3_checked : box30251_2_gram3.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box30251_2_gram3_run box30251_2_gram3_left_eq box30251_2_gram3_right_eq box30251_2_gram4_checked box30251_2_gram5_checked

private def box30251_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram2_right.bind (run row30251Orientation.signs 17 0x7681713071a5316575a3a651a186a8538753a6536153a652536165316120603232a5))).map Grid.toRows)
private def box30251_2_gram6_run0 : Option (Grid 12) := box30251_2_gram6_run0Rows.map Grid.ofRows
private theorem box30251_2_gram6_run0_eq : (box30251_2_gram2_right.bind (run row30251Orientation.signs 17 0x7681713071a5316575a3a651a186a8538753a6536153a652536165316120603232a5)) = box30251_2_gram6_run0 := by decide +kernel

private theorem box30251_2_gram6_run : box30251_2_gram2_right.bind (run row30251Orientation.signs 17 0x7681713071a5316575a3a651a186a8538753a6536153a652536165316120603232a5) = box30251_2_gram6_run0 :=
  box30251_2_gram6_run0_eq

private def box30251_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram6_run0 0 0 3 10 (-63039195157743) false).map Grid.toRows)
private def box30251_2_gram6_left : Option (Grid 12) := box30251_2_gram6_leftRows.map Grid.ofRows
private theorem box30251_2_gram6_left_eq : splitChild? row30251Orientation.signs box30251_2_gram6_run0 0 0 3 10 (-63039195157743) false = box30251_2_gram6_left := by decide +kernel

private def box30251_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram6_run0 0 0 3 10 (-63039195157743) true).map Grid.toRows)
private def box30251_2_gram6_right : Option (Grid 12) := box30251_2_gram6_rightRows.map Grid.ofRows
private theorem box30251_2_gram6_right_eq : splitChild? row30251Orientation.signs box30251_2_gram6_run0 0 0 3 10 (-63039195157743) true = box30251_2_gram6_right := by decide +kernel

private def box30251_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram6_left.bind (run row30251Orientation.signs 3 0x81a6a673a853))).map Grid.toRows)
private def box30251_2_gram7_run0 : Option (Grid 12) := box30251_2_gram7_run0Rows.map Grid.ofRows
private theorem box30251_2_gram7_run0_eq : (box30251_2_gram6_left.bind (run row30251Orientation.signs 3 0x81a6a673a853)) = box30251_2_gram7_run0 := by decide +kernel

private theorem box30251_2_gram7_run : box30251_2_gram6_left.bind (run row30251Orientation.signs 3 0x81a6a673a853) = box30251_2_gram7_run0 :=
  box30251_2_gram7_run0_eq

def box30251_2_gram7 : Tree 12 := .close 3 0x81a6a673a853
private theorem box30251_2_gram7_checked : box30251_2_gram7.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box30251_2_gram7_run (by decide +kernel)

private def box30251_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram6_right.bind (run row30251Orientation.signs 2 0x632032a5))).map Grid.toRows)
private def box30251_2_gram8_run0 : Option (Grid 12) := box30251_2_gram8_run0Rows.map Grid.ofRows
private theorem box30251_2_gram8_run0_eq : (box30251_2_gram6_right.bind (run row30251Orientation.signs 2 0x632032a5)) = box30251_2_gram8_run0 := by decide +kernel

private theorem box30251_2_gram8_run : box30251_2_gram6_right.bind (run row30251Orientation.signs 2 0x632032a5) = box30251_2_gram8_run0 :=
  box30251_2_gram8_run0_eq

def box30251_2_gram8 : Tree 12 := .close 2 0x632032a5
private theorem box30251_2_gram8_checked : box30251_2_gram8.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box30251_2_gram8_run (by decide +kernel)

def box30251_2_gram6 : Tree 12 := .split 17 0x7681713071a5316575a3a651a186a8538753a6536153a652536165316120603232a5 3 10 (-63039195157743) box30251_2_gram7 box30251_2_gram8
private theorem box30251_2_gram6_checked : box30251_2_gram6.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box30251_2_gram6_run box30251_2_gram6_left_eq box30251_2_gram6_right_eq box30251_2_gram7_checked box30251_2_gram8_checked

def box30251_2_gram2 : Tree 12 := .split 0 0x0 3 10 (-110324860391599) box30251_2_gram3 box30251_2_gram6
private theorem box30251_2_gram2_checked : box30251_2_gram2.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box30251_2_gram2_run box30251_2_gram2_left_eq box30251_2_gram2_right_eq box30251_2_gram3_checked box30251_2_gram6_checked

private theorem box30251_2_gram9_run : box30251_2_gram1_right.bind (run row30251Orientation.signs 0 0x0) = box30251_2_gram1_right :=
  run_from_zero row30251Orientation.signs 0 box30251_2_gram1_right

private def box30251_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram1_right 0 0 3 10 (-110324860391599) false).map Grid.toRows)
private def box30251_2_gram9_left : Option (Grid 12) := box30251_2_gram9_leftRows.map Grid.ofRows
private theorem box30251_2_gram9_left_eq : splitChild? row30251Orientation.signs box30251_2_gram1_right 0 0 3 10 (-110324860391599) false = box30251_2_gram9_left := by decide +kernel

private def box30251_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram1_right 0 0 3 10 (-110324860391599) true).map Grid.toRows)
private def box30251_2_gram9_right : Option (Grid 12) := box30251_2_gram9_rightRows.map Grid.ofRows
private theorem box30251_2_gram9_right_eq : splitChild? row30251Orientation.signs box30251_2_gram1_right 0 0 3 10 (-110324860391599) true = box30251_2_gram9_right := by decide +kernel

private theorem box30251_2_gram10_run : box30251_2_gram9_left.bind (run row30251Orientation.signs 0 0x0) = box30251_2_gram9_left :=
  run_from_zero row30251Orientation.signs 0 box30251_2_gram9_left

private def box30251_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram9_left 0 0 0 5 (63039195157742) false).map Grid.toRows)
private def box30251_2_gram10_left : Option (Grid 12) := box30251_2_gram10_leftRows.map Grid.ofRows
private theorem box30251_2_gram10_left_eq : splitChild? row30251Orientation.signs box30251_2_gram9_left 0 0 0 5 (63039195157742) false = box30251_2_gram10_left := by decide +kernel

private def box30251_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram9_left 0 0 0 5 (63039195157742) true).map Grid.toRows)
private def box30251_2_gram10_right : Option (Grid 12) := box30251_2_gram10_rightRows.map Grid.ofRows
private theorem box30251_2_gram10_right_eq : splitChild? row30251Orientation.signs box30251_2_gram9_left 0 0 0 5 (63039195157742) true = box30251_2_gram10_right := by decide +kernel

private def box30251_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram10_left.bind (run row30251Orientation.signs 2 0x50212150))).map Grid.toRows)
private def box30251_2_gram11_run0 : Option (Grid 12) := box30251_2_gram11_run0Rows.map Grid.ofRows
private theorem box30251_2_gram11_run0_eq : (box30251_2_gram10_left.bind (run row30251Orientation.signs 2 0x50212150)) = box30251_2_gram11_run0 := by decide +kernel

private theorem box30251_2_gram11_run : box30251_2_gram10_left.bind (run row30251Orientation.signs 2 0x50212150) = box30251_2_gram11_run0 :=
  box30251_2_gram11_run0_eq

private def box30251_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram11_run0 0 0 3 5 (-63039195157743) false).map Grid.toRows)
private def box30251_2_gram11_left : Option (Grid 12) := box30251_2_gram11_leftRows.map Grid.ofRows
private theorem box30251_2_gram11_left_eq : splitChild? row30251Orientation.signs box30251_2_gram11_run0 0 0 3 5 (-63039195157743) false = box30251_2_gram11_left := by decide +kernel

private def box30251_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram11_run0 0 0 3 5 (-63039195157743) true).map Grid.toRows)
private def box30251_2_gram11_right : Option (Grid 12) := box30251_2_gram11_rightRows.map Grid.ofRows
private theorem box30251_2_gram11_right_eq : splitChild? row30251Orientation.signs box30251_2_gram11_run0 0 0 3 5 (-63039195157743) true = box30251_2_gram11_right := by decide +kernel

private def box30251_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram11_left.bind (run row30251Orientation.signs 8 0xa0526032802150212150321050212150))).map Grid.toRows)
private def box30251_2_gram12_run0 : Option (Grid 12) := box30251_2_gram12_run0Rows.map Grid.ofRows
private theorem box30251_2_gram12_run0_eq : (box30251_2_gram11_left.bind (run row30251Orientation.signs 8 0xa0526032802150212150321050212150)) = box30251_2_gram12_run0 := by decide +kernel

private theorem box30251_2_gram12_run : box30251_2_gram11_left.bind (run row30251Orientation.signs 8 0xa0526032802150212150321050212150) = box30251_2_gram12_run0 :=
  box30251_2_gram12_run0_eq

private def box30251_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram12_run0 0 0 3 10 (-157610525625456) false).map Grid.toRows)
private def box30251_2_gram12_left : Option (Grid 12) := box30251_2_gram12_leftRows.map Grid.ofRows
private theorem box30251_2_gram12_left_eq : splitChild? row30251Orientation.signs box30251_2_gram12_run0 0 0 3 10 (-157610525625456) false = box30251_2_gram12_left := by decide +kernel

private def box30251_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram12_run0 0 0 3 10 (-157610525625456) true).map Grid.toRows)
private def box30251_2_gram12_right : Option (Grid 12) := box30251_2_gram12_rightRows.map Grid.ofRows
private theorem box30251_2_gram12_right_eq : splitChild? row30251Orientation.signs box30251_2_gram12_run0 0 0 3 10 (-157610525625456) true = box30251_2_gram12_right := by decide +kernel

private def box30251_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram12_left.bind (run row30251Orientation.signs 11 0xa186a67376506120603232103180807387a375a3a853))).map Grid.toRows)
private def box30251_2_gram13_run0 : Option (Grid 12) := box30251_2_gram13_run0Rows.map Grid.ofRows
private theorem box30251_2_gram13_run0_eq : (box30251_2_gram12_left.bind (run row30251Orientation.signs 11 0xa186a67376506120603232103180807387a375a3a853)) = box30251_2_gram13_run0 := by decide +kernel

private theorem box30251_2_gram13_run : box30251_2_gram12_left.bind (run row30251Orientation.signs 11 0xa186a67376506120603232103180807387a375a3a853) = box30251_2_gram13_run0 :=
  box30251_2_gram13_run0_eq

private def box30251_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram13_run0 0 0 3 5 (-86682027774671) false).map Grid.toRows)
private def box30251_2_gram13_left : Option (Grid 12) := box30251_2_gram13_leftRows.map Grid.ofRows
private theorem box30251_2_gram13_left_eq : splitChild? row30251Orientation.signs box30251_2_gram13_run0 0 0 3 5 (-86682027774671) false = box30251_2_gram13_left := by decide +kernel

private def box30251_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram13_run0 0 0 3 5 (-86682027774671) true).map Grid.toRows)
private def box30251_2_gram13_right : Option (Grid 12) := box30251_2_gram13_rightRows.map Grid.ofRows
private theorem box30251_2_gram13_right_eq : splitChild? row30251Orientation.signs box30251_2_gram13_run0 0 0 3 5 (-86682027774671) true = box30251_2_gram13_right := by decide +kernel

private def box30251_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram13_left.bind (run row30251Orientation.signs 24 0x70637053605360a2768175a065a071a0a6206120a18671a575a3a083a673a85387538053a06260327650325075306530))).map Grid.toRows)
private def box30251_2_gram14_run0 : Option (Grid 12) := box30251_2_gram14_run0Rows.map Grid.ofRows
private theorem box30251_2_gram14_run0_eq : (box30251_2_gram13_left.bind (run row30251Orientation.signs 24 0x70637053605360a2768175a065a071a0a6206120a18671a575a3a083a673a85387538053a06260327650325075306530)) = box30251_2_gram14_run0 := by decide +kernel

private theorem box30251_2_gram14_run : box30251_2_gram13_left.bind (run row30251Orientation.signs 24 0x70637053605360a2768175a065a071a0a6206120a18671a575a3a083a673a85387538053a06260327650325075306530) = box30251_2_gram14_run0 :=
  box30251_2_gram14_run0_eq

def box30251_2_gram14 : Tree 12 := .close 24 0x70637053605360a2768175a065a071a0a6206120a18671a575a3a083a673a85387538053a06260327650325075306530
private theorem box30251_2_gram14_checked : box30251_2_gram14.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box30251_2_gram14_run (by decide +kernel)

private def box30251_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram13_right.bind (run row30251Orientation.signs 28 0x7062605276816081863180317250315072306120321060877285618565738753768175a071a031808130a12071a575a3a083a85387538053))).map Grid.toRows)
private def box30251_2_gram15_run0 : Option (Grid 12) := box30251_2_gram15_run0Rows.map Grid.ofRows
private theorem box30251_2_gram15_run0_eq : (box30251_2_gram13_right.bind (run row30251Orientation.signs 28 0x7062605276816081863180317250315072306120321060877285618565738753768175a071a031808130a12071a575a3a083a85387538053)) = box30251_2_gram15_run0 := by decide +kernel

private theorem box30251_2_gram15_run : box30251_2_gram13_right.bind (run row30251Orientation.signs 28 0x7062605276816081863180317250315072306120321060877285618565738753768175a071a031808130a12071a575a3a083a85387538053) = box30251_2_gram15_run0 :=
  box30251_2_gram15_run0_eq

def box30251_2_gram15 : Tree 12 := .close 28 0x7062605276816081863180317250315072306120321060877285618565738753768175a071a031808130a12071a575a3a083a85387538053
private theorem box30251_2_gram15_checked : box30251_2_gram15.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box30251_2_gram15_run (by decide +kernel)

def box30251_2_gram13 : Tree 12 := .split 11 0xa186a67376506120603232103180807387a375a3a853 3 5 (-86682027774671) box30251_2_gram14 box30251_2_gram15
private theorem box30251_2_gram13_checked : box30251_2_gram13.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box30251_2_gram13_run box30251_2_gram13_left_eq box30251_2_gram13_right_eq box30251_2_gram14_checked box30251_2_gram15_checked

private def box30251_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram12_right.bind (run row30251Orientation.signs 32 0x503253a032a03270a350725072a5a083a06275a0a870a083a67380738753a062603275a076503210a0838073875375a03180a083a67380738753765075a3a853))).map Grid.toRows)
private def box30251_2_gram16_run0 : Option (Grid 12) := box30251_2_gram16_run0Rows.map Grid.ofRows
private theorem box30251_2_gram16_run0_eq : (box30251_2_gram12_right.bind (run row30251Orientation.signs 32 0x503253a032a03270a350725072a5a083a06275a0a870a083a67380738753a062603275a076503210a0838073875375a03180a083a67380738753765075a3a853)) = box30251_2_gram16_run0 := by decide +kernel

private theorem box30251_2_gram16_run : box30251_2_gram12_right.bind (run row30251Orientation.signs 32 0x503253a032a03270a350725072a5a083a06275a0a870a083a67380738753a062603275a076503210a0838073875375a03180a083a67380738753765075a3a853) = box30251_2_gram16_run0 :=
  box30251_2_gram16_run0_eq

def box30251_2_gram16 : Tree 12 := .close 32 0x503253a032a03270a350725072a5a083a06275a0a870a083a67380738753a062603275a076503210a0838073875375a03180a083a67380738753765075a3a853
private theorem box30251_2_gram16_checked : box30251_2_gram16.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box30251_2_gram16_run (by decide +kernel)

def box30251_2_gram12 : Tree 12 := .split 8 0xa0526032802150212150321050212150 3 10 (-157610525625456) box30251_2_gram13 box30251_2_gram16
private theorem box30251_2_gram12_checked : box30251_2_gram12.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box30251_2_gram12_run box30251_2_gram12_left_eq box30251_2_gram12_right_eq box30251_2_gram13_checked box30251_2_gram16_checked

private def box30251_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram11_right.bind (run row30251Orientation.signs 18 0x603250212150321050213180215080215021215050212150502121508753a05250212150))).map Grid.toRows)
private def box30251_2_gram17_run0 : Option (Grid 12) := box30251_2_gram17_run0Rows.map Grid.ofRows
private theorem box30251_2_gram17_run0_eq : (box30251_2_gram11_right.bind (run row30251Orientation.signs 18 0x603250212150321050213180215080215021215050212150502121508753a05250212150)) = box30251_2_gram17_run0 := by decide +kernel

private theorem box30251_2_gram17_run : box30251_2_gram11_right.bind (run row30251Orientation.signs 18 0x603250212150321050213180215080215021215050212150502121508753a05250212150) = box30251_2_gram17_run0 :=
  box30251_2_gram17_run0_eq

private def box30251_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram17_run0 0 0 3 10 (-157610525625456) false).map Grid.toRows)
private def box30251_2_gram17_left : Option (Grid 12) := box30251_2_gram17_leftRows.map Grid.ofRows
private theorem box30251_2_gram17_left_eq : splitChild? row30251Orientation.signs box30251_2_gram17_run0 0 0 3 10 (-157610525625456) false = box30251_2_gram17_left := by decide +kernel

private def box30251_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram17_run0 0 0 3 10 (-157610525625456) true).map Grid.toRows)
private def box30251_2_gram17_right : Option (Grid 12) := box30251_2_gram17_rightRows.map Grid.ofRows
private theorem box30251_2_gram17_right_eq : splitChild? row30251Orientation.signs box30251_2_gram17_run0 0 0 3 10 (-157610525625456) true = box30251_2_gram17_right := by decide +kernel

private def box30251_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram17_left.bind (run row30251Orientation.signs 8 0x53203210325131503180807387a3a853))).map Grid.toRows)
private def box30251_2_gram18_run0 : Option (Grid 12) := box30251_2_gram18_run0Rows.map Grid.ofRows
private theorem box30251_2_gram18_run0_eq : (box30251_2_gram17_left.bind (run row30251Orientation.signs 8 0x53203210325131503180807387a3a853)) = box30251_2_gram18_run0 := by decide +kernel

private theorem box30251_2_gram18_run : box30251_2_gram17_left.bind (run row30251Orientation.signs 8 0x53203210325131503180807387a3a853) = box30251_2_gram18_run0 :=
  box30251_2_gram18_run0_eq

def box30251_2_gram18 : Tree 12 := .close 8 0x53203210325131503180807387a3a853
private theorem box30251_2_gram18_checked : box30251_2_gram18.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box30251_2_gram18_run (by decide +kernel)

private def box30251_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram17_right.bind (run row30251Orientation.signs 32 0x5032325153a0a35053203120321032a7728587a3a08372638063a85360a2a062603275a0318032607650a350a083a062605280218265a67365737650a68575a3a853))).map Grid.toRows)
private def box30251_2_gram19_run0 : Option (Grid 12) := box30251_2_gram19_run0Rows.map Grid.ofRows
private theorem box30251_2_gram19_run0_eq : (box30251_2_gram17_right.bind (run row30251Orientation.signs 32 0x5032325153a0a35053203120321032a7728587a3a08372638063a85360a2a062603275a0318032607650a350a083a062605280218265a67365737650a68575a3a853)) = box30251_2_gram19_run0 := by decide +kernel

private def box30251_2_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram19_run0.bind (run row30251Orientation.signs 1 0x5032))).map Grid.toRows)
private def box30251_2_gram19_run32 : Option (Grid 12) := box30251_2_gram19_run32Rows.map Grid.ofRows
private theorem box30251_2_gram19_run32_eq : (box30251_2_gram19_run0.bind (run row30251Orientation.signs 1 0x5032)) = box30251_2_gram19_run32 := by decide +kernel

private theorem box30251_2_gram19_run : box30251_2_gram17_right.bind (run row30251Orientation.signs 33 0x5032325153a0a35053203120321032a7728587a3a08372638063a85360a2a062603275a0318032607650a350a083a062605280218265a67365737650a68575a3a853) = box30251_2_gram19_run32 :=
  run_from_eq row30251Orientation.signs 32 1 0x5032325153a0a35053203120321032a7728587a3a08372638063a85360a2a062603275a0318032607650a350a083a062605280218265a67365737650a68575a3a853 box30251_2_gram19_run0_eq (box30251_2_gram19_run32_eq)

def box30251_2_gram19 : Tree 12 := .close 33 0x5032325153a0a35053203120321032a7728587a3a08372638063a85360a2a062603275a0318032607650a350a083a062605280218265a67365737650a68575a3a853
private theorem box30251_2_gram19_checked : box30251_2_gram19.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box30251_2_gram19_run (by decide +kernel)

def box30251_2_gram17 : Tree 12 := .split 18 0x603250212150321050213180215080215021215050212150502121508753a05250212150 3 10 (-157610525625456) box30251_2_gram18 box30251_2_gram19
private theorem box30251_2_gram17_checked : box30251_2_gram17.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box30251_2_gram17_run box30251_2_gram17_left_eq box30251_2_gram17_right_eq box30251_2_gram18_checked box30251_2_gram19_checked

def box30251_2_gram11 : Tree 12 := .split 2 0x50212150 3 5 (-63039195157743) box30251_2_gram12 box30251_2_gram17
private theorem box30251_2_gram11_checked : box30251_2_gram11.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box30251_2_gram11_run box30251_2_gram11_left_eq box30251_2_gram11_right_eq box30251_2_gram12_checked box30251_2_gram17_checked

private theorem box30251_2_gram20_run : box30251_2_gram10_right.bind (run row30251Orientation.signs 0 0x0) = box30251_2_gram10_right :=
  run_from_zero row30251Orientation.signs 0 box30251_2_gram10_right

private def box30251_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram10_right 0 0 3 5 (-63039195157743) false).map Grid.toRows)
private def box30251_2_gram20_left : Option (Grid 12) := box30251_2_gram20_leftRows.map Grid.ofRows
private theorem box30251_2_gram20_left_eq : splitChild? row30251Orientation.signs box30251_2_gram10_right 0 0 3 5 (-63039195157743) false = box30251_2_gram20_left := by decide +kernel

private def box30251_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram10_right 0 0 3 5 (-63039195157743) true).map Grid.toRows)
private def box30251_2_gram20_right : Option (Grid 12) := box30251_2_gram20_rightRows.map Grid.ofRows
private theorem box30251_2_gram20_right_eq : splitChild? row30251Orientation.signs box30251_2_gram10_right 0 0 3 5 (-63039195157743) true = box30251_2_gram20_right := by decide +kernel

private def box30251_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram20_left.bind (run row30251Orientation.signs 4 0x6120615380536053))).map Grid.toRows)
private def box30251_2_gram21_run0 : Option (Grid 12) := box30251_2_gram21_run0Rows.map Grid.ofRows
private theorem box30251_2_gram21_run0_eq : (box30251_2_gram20_left.bind (run row30251Orientation.signs 4 0x6120615380536053)) = box30251_2_gram21_run0 := by decide +kernel

private theorem box30251_2_gram21_run : box30251_2_gram20_left.bind (run row30251Orientation.signs 4 0x6120615380536053) = box30251_2_gram21_run0 :=
  box30251_2_gram21_run0_eq

private def box30251_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram21_run0 0 0 3 10 (-157610525625456) false).map Grid.toRows)
private def box30251_2_gram21_left : Option (Grid 12) := box30251_2_gram21_leftRows.map Grid.ofRows
private theorem box30251_2_gram21_left_eq : splitChild? row30251Orientation.signs box30251_2_gram21_run0 0 0 3 10 (-157610525625456) false = box30251_2_gram21_left := by decide +kernel

private def box30251_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram21_run0 0 0 3 10 (-157610525625456) true).map Grid.toRows)
private def box30251_2_gram21_right : Option (Grid 12) := box30251_2_gram21_rightRows.map Grid.ofRows
private theorem box30251_2_gram21_right_eq : splitChild? row30251Orientation.signs box30251_2_gram21_run0 0 0 3 10 (-157610525625456) true = box30251_2_gram21_right := by decide +kernel

private def box30251_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram21_left.bind (run row30251Orientation.signs 8 0x7130a67331807683807387a375a3a853))).map Grid.toRows)
private def box30251_2_gram22_run0 : Option (Grid 12) := box30251_2_gram22_run0Rows.map Grid.ofRows
private theorem box30251_2_gram22_run0_eq : (box30251_2_gram21_left.bind (run row30251Orientation.signs 8 0x7130a67331807683807387a375a3a853)) = box30251_2_gram22_run0 := by decide +kernel

private theorem box30251_2_gram22_run : box30251_2_gram21_left.bind (run row30251Orientation.signs 8 0x7130a67331807683807387a375a3a853) = box30251_2_gram22_run0 :=
  box30251_2_gram22_run0_eq

private def box30251_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram22_run0 0 0 0 5 (86682027774670) false).map Grid.toRows)
private def box30251_2_gram22_left : Option (Grid 12) := box30251_2_gram22_leftRows.map Grid.ofRows
private theorem box30251_2_gram22_left_eq : splitChild? row30251Orientation.signs box30251_2_gram22_run0 0 0 0 5 (86682027774670) false = box30251_2_gram22_left := by decide +kernel

private def box30251_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram22_run0 0 0 0 5 (86682027774670) true).map Grid.toRows)
private def box30251_2_gram22_right : Option (Grid 12) := box30251_2_gram22_rightRows.map Grid.ofRows
private theorem box30251_2_gram22_right_eq : splitChild? row30251Orientation.signs box30251_2_gram22_run0 0 0 0 5 (86682027774670) true = box30251_2_gram22_right := by decide +kernel

private theorem box30251_2_gram23_run : box30251_2_gram22_left.bind (run row30251Orientation.signs 0 0x0) = box30251_2_gram22_left :=
  run_from_zero row30251Orientation.signs 0 box30251_2_gram22_left

private def box30251_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram22_left 0 0 3 5 (-86682027774671) false).map Grid.toRows)
private def box30251_2_gram23_left : Option (Grid 12) := box30251_2_gram23_leftRows.map Grid.ofRows
private theorem box30251_2_gram23_left_eq : splitChild? row30251Orientation.signs box30251_2_gram22_left 0 0 3 5 (-86682027774671) false = box30251_2_gram23_left := by decide +kernel

private def box30251_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram22_left 0 0 3 5 (-86682027774671) true).map Grid.toRows)
private def box30251_2_gram23_right : Option (Grid 12) := box30251_2_gram23_rightRows.map Grid.ofRows
private theorem box30251_2_gram23_right_eq : splitChild? row30251Orientation.signs box30251_2_gram22_left 0 0 3 5 (-86682027774671) true = box30251_2_gram23_right := by decide +kernel

private def box30251_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram23_left.bind (run row30251Orientation.signs 16 0xa08780a5a875a07575a3a083a8538753a051753053a7a18675a3a85361537530))).map Grid.toRows)
private def box30251_2_gram24_run0 : Option (Grid 12) := box30251_2_gram24_run0Rows.map Grid.ofRows
private theorem box30251_2_gram24_run0_eq : (box30251_2_gram23_left.bind (run row30251Orientation.signs 16 0xa08780a5a875a07575a3a083a8538753a051753053a7a18675a3a85361537530)) = box30251_2_gram24_run0 := by decide +kernel

private theorem box30251_2_gram24_run : box30251_2_gram23_left.bind (run row30251Orientation.signs 16 0xa08780a5a875a07575a3a083a8538753a051753053a7a18675a3a85361537530) = box30251_2_gram24_run0 :=
  box30251_2_gram24_run0_eq

def box30251_2_gram24 : Tree 12 := .close 16 0xa08780a5a875a07575a3a083a8538753a051753053a7a18675a3a85361537530
private theorem box30251_2_gram24_checked : box30251_2_gram24.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box30251_2_gram24_run (by decide +kernel)

private def box30251_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram23_right.bind (run row30251Orientation.signs 32 0x813080a6a086a6736053a06260527681a620a083a673657380536053615260527681a051713061206087a186a67365738073875376813180612071a575a38073a853875380536053))).map Grid.toRows)
private def box30251_2_gram25_run0 : Option (Grid 12) := box30251_2_gram25_run0Rows.map Grid.ofRows
private theorem box30251_2_gram25_run0_eq : (box30251_2_gram23_right.bind (run row30251Orientation.signs 32 0x813080a6a086a6736053a06260527681a620a083a673657380536053615260527681a051713061206087a186a67365738073875376813180612071a575a38073a853875380536053)) = box30251_2_gram25_run0 := by decide +kernel

private def box30251_2_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram25_run0.bind (run row30251Orientation.signs 4 0x813080a6a086a673))).map Grid.toRows)
private def box30251_2_gram25_run32 : Option (Grid 12) := box30251_2_gram25_run32Rows.map Grid.ofRows
private theorem box30251_2_gram25_run32_eq : (box30251_2_gram25_run0.bind (run row30251Orientation.signs 4 0x813080a6a086a673)) = box30251_2_gram25_run32 := by decide +kernel

private theorem box30251_2_gram25_run : box30251_2_gram23_right.bind (run row30251Orientation.signs 36 0x813080a6a086a6736053a06260527681a620a083a673657380536053615260527681a051713061206087a186a67365738073875376813180612071a575a38073a853875380536053) = box30251_2_gram25_run32 :=
  run_from_eq row30251Orientation.signs 32 4 0x813080a6a086a6736053a06260527681a620a083a673657380536053615260527681a051713061206087a186a67365738073875376813180612071a575a38073a853875380536053 box30251_2_gram25_run0_eq (box30251_2_gram25_run32_eq)

def box30251_2_gram25 : Tree 12 := .close 36 0x813080a6a086a6736053a06260527681a620a083a673657380536053615260527681a051713061206087a186a67365738073875376813180612071a575a38073a853875380536053
private theorem box30251_2_gram25_checked : box30251_2_gram25.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box30251_2_gram25_run (by decide +kernel)

def box30251_2_gram23 : Tree 12 := .split 0 0x0 3 5 (-86682027774671) box30251_2_gram24 box30251_2_gram25
private theorem box30251_2_gram23_checked : box30251_2_gram23.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box30251_2_gram23_run box30251_2_gram23_left_eq box30251_2_gram23_right_eq box30251_2_gram24_checked box30251_2_gram25_checked

private def box30251_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram22_right.bind (run row30251Orientation.signs 32 0xa875a8657583a873a67386737681876171a0765065206120a18671a5a673706361536053a062615260527681a0517130a186a6736573768131806520612071a58053605321507530))).map Grid.toRows)
private def box30251_2_gram26_run0 : Option (Grid 12) := box30251_2_gram26_run0Rows.map Grid.ofRows
private theorem box30251_2_gram26_run0_eq : (box30251_2_gram22_right.bind (run row30251Orientation.signs 32 0xa875a8657583a873a67386737681876171a0765065206120a18671a5a673706361536053a062615260527681a0517130a186a6736573768131806520612071a58053605321507530)) = box30251_2_gram26_run0 := by decide +kernel

private def box30251_2_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram26_run0.bind (run row30251Orientation.signs 4 0xa875a8657583a873))).map Grid.toRows)
private def box30251_2_gram26_run32 : Option (Grid 12) := box30251_2_gram26_run32Rows.map Grid.ofRows
private theorem box30251_2_gram26_run32_eq : (box30251_2_gram26_run0.bind (run row30251Orientation.signs 4 0xa875a8657583a873)) = box30251_2_gram26_run32 := by decide +kernel

private theorem box30251_2_gram26_run : box30251_2_gram22_right.bind (run row30251Orientation.signs 36 0xa875a8657583a873a67386737681876171a0765065206120a18671a5a673706361536053a062615260527681a0517130a186a6736573768131806520612071a58053605321507530) = box30251_2_gram26_run32 :=
  run_from_eq row30251Orientation.signs 32 4 0xa875a8657583a873a67386737681876171a0765065206120a18671a5a673706361536053a062615260527681a0517130a186a6736573768131806520612071a58053605321507530 box30251_2_gram26_run0_eq (box30251_2_gram26_run32_eq)

def box30251_2_gram26 : Tree 12 := .close 36 0xa875a8657583a873a67386737681876171a0765065206120a18671a5a673706361536053a062615260527681a0517130a186a6736573768131806520612071a58053605321507530
private theorem box30251_2_gram26_checked : box30251_2_gram26.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box30251_2_gram26_run (by decide +kernel)

def box30251_2_gram22 : Tree 12 := .split 8 0x7130a67331807683807387a375a3a853 0 5 (86682027774670) box30251_2_gram23 box30251_2_gram26
private theorem box30251_2_gram22_checked : box30251_2_gram22.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram21_left = true :=
  Tree.checkToFrom_split_eq box30251_2_gram22_run box30251_2_gram22_left_eq box30251_2_gram22_right_eq box30251_2_gram23_checked box30251_2_gram26_checked

private def box30251_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram21_right.bind (run row30251Orientation.signs 8 0xa67371307683a0838073875375a3a853))).map Grid.toRows)
private def box30251_2_gram27_run0 : Option (Grid 12) := box30251_2_gram27_run0Rows.map Grid.ofRows
private theorem box30251_2_gram27_run0_eq : (box30251_2_gram21_right.bind (run row30251Orientation.signs 8 0xa67371307683a0838073875375a3a853)) = box30251_2_gram27_run0 := by decide +kernel

private theorem box30251_2_gram27_run : box30251_2_gram21_right.bind (run row30251Orientation.signs 8 0xa67371307683a0838073875375a3a853) = box30251_2_gram27_run0 :=
  box30251_2_gram27_run0_eq

private def box30251_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram27_run0 0 0 0 5 (86682027774670) false).map Grid.toRows)
private def box30251_2_gram27_left : Option (Grid 12) := box30251_2_gram27_leftRows.map Grid.ofRows
private theorem box30251_2_gram27_left_eq : splitChild? row30251Orientation.signs box30251_2_gram27_run0 0 0 0 5 (86682027774670) false = box30251_2_gram27_left := by decide +kernel

private def box30251_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram27_run0 0 0 0 5 (86682027774670) true).map Grid.toRows)
private def box30251_2_gram27_right : Option (Grid 12) := box30251_2_gram27_rightRows.map Grid.ofRows
private theorem box30251_2_gram27_right_eq : splitChild? row30251Orientation.signs box30251_2_gram27_run0 0 0 0 5 (86682027774670) true = box30251_2_gram27_right := by decide +kernel

private def box30251_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram27_left.bind (run row30251Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30251_2_gram28_run0 : Option (Grid 12) := box30251_2_gram28_run0Rows.map Grid.ofRows
private theorem box30251_2_gram28_run0_eq : (box30251_2_gram27_left.bind (run row30251Orientation.signs 1 0xa052)) = box30251_2_gram28_run0 := by decide +kernel

private theorem box30251_2_gram28_run : box30251_2_gram27_left.bind (run row30251Orientation.signs 1 0xa052) = box30251_2_gram28_run0 :=
  box30251_2_gram28_run0_eq

private def box30251_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram28_run0 0 0 3 10 (-133967693008528) false).map Grid.toRows)
private def box30251_2_gram28_left : Option (Grid 12) := box30251_2_gram28_leftRows.map Grid.ofRows
private theorem box30251_2_gram28_left_eq : splitChild? row30251Orientation.signs box30251_2_gram28_run0 0 0 3 10 (-133967693008528) false = box30251_2_gram28_left := by decide +kernel

private def box30251_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram28_run0 0 0 3 10 (-133967693008528) true).map Grid.toRows)
private def box30251_2_gram28_right : Option (Grid 12) := box30251_2_gram28_rightRows.map Grid.ofRows
private theorem box30251_2_gram28_right_eq : splitChild? row30251Orientation.signs box30251_2_gram28_run0 0 0 3 10 (-133967693008528) true = box30251_2_gram28_right := by decide +kernel

private def box30251_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram28_left.bind (run row30251Orientation.signs 18 0x605360a265a0a620608780a5a083a6738073a0627681a051a18671a587a375a3a673a853))).map Grid.toRows)
private def box30251_2_gram29_run0 : Option (Grid 12) := box30251_2_gram29_run0Rows.map Grid.ofRows
private theorem box30251_2_gram29_run0_eq : (box30251_2_gram28_left.bind (run row30251Orientation.signs 18 0x605360a265a0a620608780a5a083a6738073a0627681a051a18671a587a375a3a673a853)) = box30251_2_gram29_run0 := by decide +kernel

private theorem box30251_2_gram29_run : box30251_2_gram28_left.bind (run row30251Orientation.signs 18 0x605360a265a0a620608780a5a083a6738073a0627681a051a18671a587a375a3a673a853) = box30251_2_gram29_run0 :=
  box30251_2_gram29_run0_eq

def box30251_2_gram29 : Tree 12 := .close 18 0x605360a265a0a620608780a5a083a6738073a0627681a051a18671a587a375a3a673a853
private theorem box30251_2_gram29_checked : box30251_2_gram29.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram28_left = true :=
  Tree.checkToFrom_close_eq box30251_2_gram29_run (by decide +kernel)

private def box30251_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram28_right.bind (run row30251Orientation.signs 16 0x708580a370a3a0838073a062a05175a0a870a120608780a587a3a083a673a853))).map Grid.toRows)
private def box30251_2_gram30_run0 : Option (Grid 12) := box30251_2_gram30_run0Rows.map Grid.ofRows
private theorem box30251_2_gram30_run0_eq : (box30251_2_gram28_right.bind (run row30251Orientation.signs 16 0x708580a370a3a0838073a062a05175a0a870a120608780a587a3a083a673a853)) = box30251_2_gram30_run0 := by decide +kernel

private theorem box30251_2_gram30_run : box30251_2_gram28_right.bind (run row30251Orientation.signs 16 0x708580a370a3a0838073a062a05175a0a870a120608780a587a3a083a673a853) = box30251_2_gram30_run0 :=
  box30251_2_gram30_run0_eq

def box30251_2_gram30 : Tree 12 := .close 16 0x708580a370a3a0838073a062a05175a0a870a120608780a587a3a083a673a853
private theorem box30251_2_gram30_checked : box30251_2_gram30.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram28_right = true :=
  Tree.checkToFrom_close_eq box30251_2_gram30_run (by decide +kernel)

def box30251_2_gram28 : Tree 12 := .split 1 0xa052 3 10 (-133967693008528) box30251_2_gram29 box30251_2_gram30
private theorem box30251_2_gram28_checked : box30251_2_gram28.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram27_left = true :=
  Tree.checkToFrom_split_eq box30251_2_gram28_run box30251_2_gram28_left_eq box30251_2_gram28_right_eq box30251_2_gram29_checked box30251_2_gram30_checked

private def box30251_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram27_right.bind (run row30251Orientation.signs 23 0xa083807370636053a0626052768171a0a870a850a186a6736573a0627681a051612071a580536053a18221507530))).map Grid.toRows)
private def box30251_2_gram31_run0 : Option (Grid 12) := box30251_2_gram31_run0Rows.map Grid.ofRows
private theorem box30251_2_gram31_run0_eq : (box30251_2_gram27_right.bind (run row30251Orientation.signs 23 0xa083807370636053a0626052768171a0a870a850a186a6736573a0627681a051612071a580536053a18221507530)) = box30251_2_gram31_run0 := by decide +kernel

private theorem box30251_2_gram31_run : box30251_2_gram27_right.bind (run row30251Orientation.signs 23 0xa083807370636053a0626052768171a0a870a850a186a6736573a0627681a051612071a580536053a18221507530) = box30251_2_gram31_run0 :=
  box30251_2_gram31_run0_eq

def box30251_2_gram31 : Tree 12 := .close 23 0xa083807370636053a0626052768171a0a870a850a186a6736573a0627681a051612071a580536053a18221507530
private theorem box30251_2_gram31_checked : box30251_2_gram31.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box30251_2_gram31_run (by decide +kernel)

def box30251_2_gram27 : Tree 12 := .split 8 0xa67371307683a0838073875375a3a853 0 5 (86682027774670) box30251_2_gram28 box30251_2_gram31
private theorem box30251_2_gram27_checked : box30251_2_gram27.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram21_right = true :=
  Tree.checkToFrom_split_eq box30251_2_gram27_run box30251_2_gram27_left_eq box30251_2_gram27_right_eq box30251_2_gram28_checked box30251_2_gram31_checked

def box30251_2_gram21 : Tree 12 := .split 4 0x6120615380536053 3 10 (-157610525625456) box30251_2_gram22 box30251_2_gram27
private theorem box30251_2_gram21_checked : box30251_2_gram21.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box30251_2_gram21_run box30251_2_gram21_left_eq box30251_2_gram21_right_eq box30251_2_gram22_checked box30251_2_gram27_checked

private theorem box30251_2_gram32_run : box30251_2_gram20_right.bind (run row30251Orientation.signs 0 0x0) = box30251_2_gram20_right :=
  run_from_zero row30251Orientation.signs 0 box30251_2_gram20_right

private def box30251_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram20_right 0 0 3 10 (-157610525625456) false).map Grid.toRows)
private def box30251_2_gram32_left : Option (Grid 12) := box30251_2_gram32_leftRows.map Grid.ofRows
private theorem box30251_2_gram32_left_eq : splitChild? row30251Orientation.signs box30251_2_gram20_right 0 0 3 10 (-157610525625456) false = box30251_2_gram32_left := by decide +kernel

private def box30251_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram20_right 0 0 3 10 (-157610525625456) true).map Grid.toRows)
private def box30251_2_gram32_right : Option (Grid 12) := box30251_2_gram32_rightRows.map Grid.ofRows
private theorem box30251_2_gram32_right_eq : splitChild? row30251Orientation.signs box30251_2_gram20_right 0 0 3 10 (-157610525625456) true = box30251_2_gram32_right := by decide +kernel

private def box30251_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram32_left.bind (run row30251Orientation.signs 13 0x7130318087536153805353a7a685768375837183807387a3a853))).map Grid.toRows)
private def box30251_2_gram33_run0 : Option (Grid 12) := box30251_2_gram33_run0Rows.map Grid.ofRows
private theorem box30251_2_gram33_run0_eq : (box30251_2_gram32_left.bind (run row30251Orientation.signs 13 0x7130318087536153805353a7a685768375837183807387a3a853)) = box30251_2_gram33_run0 := by decide +kernel

private theorem box30251_2_gram33_run : box30251_2_gram32_left.bind (run row30251Orientation.signs 13 0x7130318087536153805353a7a685768375837183807387a3a853) = box30251_2_gram33_run0 :=
  box30251_2_gram33_run0_eq

private def box30251_2_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram33_run0 0 0 0 5 (86682027774670) false).map Grid.toRows)
private def box30251_2_gram33_left : Option (Grid 12) := box30251_2_gram33_leftRows.map Grid.ofRows
private theorem box30251_2_gram33_left_eq : splitChild? row30251Orientation.signs box30251_2_gram33_run0 0 0 0 5 (86682027774670) false = box30251_2_gram33_left := by decide +kernel

private def box30251_2_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram33_run0 0 0 0 5 (86682027774670) true).map Grid.toRows)
private def box30251_2_gram33_right : Option (Grid 12) := box30251_2_gram33_rightRows.map Grid.ofRows
private theorem box30251_2_gram33_right_eq : splitChild? row30251Orientation.signs box30251_2_gram33_run0 0 0 0 5 (86682027774670) true = box30251_2_gram33_right := by decide +kernel

private def box30251_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram33_left.bind (run row30251Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30251_2_gram34_run0 : Option (Grid 12) := box30251_2_gram34_run0Rows.map Grid.ofRows
private theorem box30251_2_gram34_run0_eq : (box30251_2_gram33_left.bind (run row30251Orientation.signs 1 0x2150)) = box30251_2_gram34_run0 := by decide +kernel

private theorem box30251_2_gram34_run : box30251_2_gram33_left.bind (run row30251Orientation.signs 1 0x2150) = box30251_2_gram34_run0 :=
  box30251_2_gram34_run0_eq

private def box30251_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram34_run0 0 0 3 10 (-181253358242384) false).map Grid.toRows)
private def box30251_2_gram34_left : Option (Grid 12) := box30251_2_gram34_leftRows.map Grid.ofRows
private theorem box30251_2_gram34_left_eq : splitChild? row30251Orientation.signs box30251_2_gram34_run0 0 0 3 10 (-181253358242384) false = box30251_2_gram34_left := by decide +kernel

private def box30251_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram34_run0 0 0 3 10 (-181253358242384) true).map Grid.toRows)
private def box30251_2_gram34_right : Option (Grid 12) := box30251_2_gram34_rightRows.map Grid.ofRows
private theorem box30251_2_gram34_right_eq : splitChild? row30251Orientation.signs box30251_2_gram34_run0 0 0 3 10 (-181253358242384) true = box30251_2_gram34_right := by decide +kernel

private def box30251_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram34_left.bind (run row30251Orientation.signs 19 0x108580a38053a06253a76087a37575a3a083a6738073a853875380537681612053a7608787a3))).map Grid.toRows)
private def box30251_2_gram35_run0 : Option (Grid 12) := box30251_2_gram35_run0Rows.map Grid.ofRows
private theorem box30251_2_gram35_run0_eq : (box30251_2_gram34_left.bind (run row30251Orientation.signs 19 0x108580a38053a06253a76087a37575a3a083a6738073a853875380537681612053a7608787a3)) = box30251_2_gram35_run0 := by decide +kernel

private theorem box30251_2_gram35_run : box30251_2_gram34_left.bind (run row30251Orientation.signs 19 0x108580a38053a06253a76087a37575a3a083a6738073a853875380537681612053a7608787a3) = box30251_2_gram35_run0 :=
  box30251_2_gram35_run0_eq

def box30251_2_gram35 : Tree 12 := .close 19 0x108580a38053a06253a76087a37575a3a083a6738073a853875380537681612053a7608787a3
private theorem box30251_2_gram35_checked : box30251_2_gram35.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram34_left = true :=
  Tree.checkToFrom_close_eq box30251_2_gram35_run (by decide +kernel)

private def box30251_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram34_right.bind (run row30251Orientation.signs 11 0x30626052321065737681612053a7608771a587a375a3))).map Grid.toRows)
private def box30251_2_gram36_run0 : Option (Grid 12) := box30251_2_gram36_run0Rows.map Grid.ofRows
private theorem box30251_2_gram36_run0_eq : (box30251_2_gram34_right.bind (run row30251Orientation.signs 11 0x30626052321065737681612053a7608771a587a375a3)) = box30251_2_gram36_run0 := by decide +kernel

private theorem box30251_2_gram36_run : box30251_2_gram34_right.bind (run row30251Orientation.signs 11 0x30626052321065737681612053a7608771a587a375a3) = box30251_2_gram36_run0 :=
  box30251_2_gram36_run0_eq

def box30251_2_gram36 : Tree 12 := .close 11 0x30626052321065737681612053a7608771a587a375a3
private theorem box30251_2_gram36_checked : box30251_2_gram36.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram34_right = true :=
  Tree.checkToFrom_close_eq box30251_2_gram36_run (by decide +kernel)

def box30251_2_gram34 : Tree 12 := .split 1 0x2150 3 10 (-181253358242384) box30251_2_gram35 box30251_2_gram36
private theorem box30251_2_gram34_checked : box30251_2_gram34.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram33_left = true :=
  Tree.checkToFrom_split_eq box30251_2_gram34_run box30251_2_gram34_left_eq box30251_2_gram34_right_eq box30251_2_gram35_checked box30251_2_gram36_checked

private def box30251_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram33_right.bind (run row30251Orientation.signs 8 0xa051a186a67376816120608780532150))).map Grid.toRows)
private def box30251_2_gram37_run0 : Option (Grid 12) := box30251_2_gram37_run0Rows.map Grid.ofRows
private theorem box30251_2_gram37_run0_eq : (box30251_2_gram33_right.bind (run row30251Orientation.signs 8 0xa051a186a67376816120608780532150)) = box30251_2_gram37_run0 := by decide +kernel

private theorem box30251_2_gram37_run : box30251_2_gram33_right.bind (run row30251Orientation.signs 8 0xa051a186a67376816120608780532150) = box30251_2_gram37_run0 :=
  box30251_2_gram37_run0_eq

private def box30251_2_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram37_run0 0 0 3 10 (-181253358242384) false).map Grid.toRows)
private def box30251_2_gram37_left : Option (Grid 12) := box30251_2_gram37_leftRows.map Grid.ofRows
private theorem box30251_2_gram37_left_eq : splitChild? row30251Orientation.signs box30251_2_gram37_run0 0 0 3 10 (-181253358242384) false = box30251_2_gram37_left := by decide +kernel

private def box30251_2_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram37_run0 0 0 3 10 (-181253358242384) true).map Grid.toRows)
private def box30251_2_gram37_right : Option (Grid 12) := box30251_2_gram37_rightRows.map Grid.ofRows
private theorem box30251_2_gram37_right_eq : splitChild? row30251Orientation.signs box30251_2_gram37_run0 0 0 3 10 (-181253358242384) true = box30251_2_gram37_right := by decide +kernel

private def box30251_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram37_left.bind (run row30251Orientation.signs 9 0xa37575a3756376816520612053a7608787a3))).map Grid.toRows)
private def box30251_2_gram38_run0 : Option (Grid 12) := box30251_2_gram38_run0Rows.map Grid.ofRows
private theorem box30251_2_gram38_run0_eq : (box30251_2_gram37_left.bind (run row30251Orientation.signs 9 0xa37575a3756376816520612053a7608787a3)) = box30251_2_gram38_run0 := by decide +kernel

private theorem box30251_2_gram38_run : box30251_2_gram37_left.bind (run row30251Orientation.signs 9 0xa37575a3756376816520612053a7608787a3) = box30251_2_gram38_run0 :=
  box30251_2_gram38_run0_eq

def box30251_2_gram38 : Tree 12 := .close 9 0xa37575a3756376816520612053a7608787a3
private theorem box30251_2_gram38_checked : box30251_2_gram38.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram37_left = true :=
  Tree.checkToFrom_close_eq box30251_2_gram38_run (by decide +kernel)

private def box30251_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram37_right.bind (run row30251Orientation.signs 18 0x8120821082a680a6a086a67360a2a0627681a620608771a5a68587a375a3a083a673a853))).map Grid.toRows)
private def box30251_2_gram39_run0 : Option (Grid 12) := box30251_2_gram39_run0Rows.map Grid.ofRows
private theorem box30251_2_gram39_run0_eq : (box30251_2_gram37_right.bind (run row30251Orientation.signs 18 0x8120821082a680a6a086a67360a2a0627681a620608771a5a68587a375a3a083a673a853)) = box30251_2_gram39_run0 := by decide +kernel

private theorem box30251_2_gram39_run : box30251_2_gram37_right.bind (run row30251Orientation.signs 18 0x8120821082a680a6a086a67360a2a0627681a620608771a5a68587a375a3a083a673a853) = box30251_2_gram39_run0 :=
  box30251_2_gram39_run0_eq

def box30251_2_gram39 : Tree 12 := .close 18 0x8120821082a680a6a086a67360a2a0627681a620608771a5a68587a375a3a083a673a853
private theorem box30251_2_gram39_checked : box30251_2_gram39.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram37_right = true :=
  Tree.checkToFrom_close_eq box30251_2_gram39_run (by decide +kernel)

def box30251_2_gram37 : Tree 12 := .split 8 0xa051a186a67376816120608780532150 3 10 (-181253358242384) box30251_2_gram38 box30251_2_gram39
private theorem box30251_2_gram37_checked : box30251_2_gram37.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram33_right = true :=
  Tree.checkToFrom_split_eq box30251_2_gram37_run box30251_2_gram37_left_eq box30251_2_gram37_right_eq box30251_2_gram38_checked box30251_2_gram39_checked

def box30251_2_gram33 : Tree 12 := .split 13 0x7130318087536153805353a7a685768375837183807387a3a853 0 5 (86682027774670) box30251_2_gram34 box30251_2_gram37
private theorem box30251_2_gram33_checked : box30251_2_gram33.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram32_left = true :=
  Tree.checkToFrom_split_eq box30251_2_gram33_run box30251_2_gram33_left_eq box30251_2_gram33_right_eq box30251_2_gram34_checked box30251_2_gram37_checked

private def box30251_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram32_right.bind (run row30251Orientation.signs 3 0x87a375a3a853))).map Grid.toRows)
private def box30251_2_gram40_run0 : Option (Grid 12) := box30251_2_gram40_run0Rows.map Grid.ofRows
private theorem box30251_2_gram40_run0_eq : (box30251_2_gram32_right.bind (run row30251Orientation.signs 3 0x87a375a3a853)) = box30251_2_gram40_run0 := by decide +kernel

private theorem box30251_2_gram40_run : box30251_2_gram32_right.bind (run row30251Orientation.signs 3 0x87a375a3a853) = box30251_2_gram40_run0 :=
  box30251_2_gram40_run0_eq

private def box30251_2_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram40_run0 0 0 0 5 (86682027774670) false).map Grid.toRows)
private def box30251_2_gram40_left : Option (Grid 12) := box30251_2_gram40_leftRows.map Grid.ofRows
private theorem box30251_2_gram40_left_eq : splitChild? row30251Orientation.signs box30251_2_gram40_run0 0 0 0 5 (86682027774670) false = box30251_2_gram40_left := by decide +kernel

private def box30251_2_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram40_run0 0 0 0 5 (86682027774670) true).map Grid.toRows)
private def box30251_2_gram40_right : Option (Grid 12) := box30251_2_gram40_rightRows.map Grid.ofRows
private theorem box30251_2_gram40_right_eq : splitChild? row30251Orientation.signs box30251_2_gram40_run0 0 0 0 5 (86682027774670) true = box30251_2_gram40_right := by decide +kernel

private def box30251_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram40_left.bind (run row30251Orientation.signs 22 0xa320a0838063a05360a2a06260323260a083a6738063806260526573765060526573765060323210a0522150))).map Grid.toRows)
private def box30251_2_gram41_run0 : Option (Grid 12) := box30251_2_gram41_run0Rows.map Grid.ofRows
private theorem box30251_2_gram41_run0_eq : (box30251_2_gram40_left.bind (run row30251Orientation.signs 22 0xa320a0838063a05360a2a06260323260a083a6738063806260526573765060526573765060323210a0522150)) = box30251_2_gram41_run0 := by decide +kernel

private theorem box30251_2_gram41_run : box30251_2_gram40_left.bind (run row30251Orientation.signs 22 0xa320a0838063a05360a2a06260323260a083a6738063806260526573765060526573765060323210a0522150) = box30251_2_gram41_run0 :=
  box30251_2_gram41_run0_eq

def box30251_2_gram41 : Tree 12 := .close 22 0xa320a0838063a05360a2a06260323260a083a6738063806260526573765060526573765060323210a0522150
private theorem box30251_2_gram41_checked : box30251_2_gram41.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram40_left = true :=
  Tree.checkToFrom_close_eq box30251_2_gram41_run (by decide +kernel)

private def box30251_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram40_right.bind (run row30251Orientation.signs 3 0xa051a1822150))).map Grid.toRows)
private def box30251_2_gram42_run0 : Option (Grid 12) := box30251_2_gram42_run0Rows.map Grid.ofRows
private theorem box30251_2_gram42_run0_eq : (box30251_2_gram40_right.bind (run row30251Orientation.signs 3 0xa051a1822150)) = box30251_2_gram42_run0 := by decide +kernel

private theorem box30251_2_gram42_run : box30251_2_gram40_right.bind (run row30251Orientation.signs 3 0xa051a1822150) = box30251_2_gram42_run0 :=
  box30251_2_gram42_run0_eq

private def box30251_2_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram42_run0 0 0 3 5 (-39396362540815) false).map Grid.toRows)
private def box30251_2_gram42_left : Option (Grid 12) := box30251_2_gram42_leftRows.map Grid.ofRows
private theorem box30251_2_gram42_left_eq : splitChild? row30251Orientation.signs box30251_2_gram42_run0 0 0 3 5 (-39396362540815) false = box30251_2_gram42_left := by decide +kernel

private def box30251_2_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram42_run0 0 0 3 5 (-39396362540815) true).map Grid.toRows)
private def box30251_2_gram42_right : Option (Grid 12) := box30251_2_gram42_rightRows.map Grid.ofRows
private theorem box30251_2_gram42_right_eq : splitChild? row30251Orientation.signs box30251_2_gram42_run0 0 0 3 5 (-39396362540815) true = box30251_2_gram42_right := by decide +kernel

private def box30251_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram42_left.bind (run row30251Orientation.signs 14 0x30626052321031a565737650a12075a3a0838073a853875380536053))).map Grid.toRows)
private def box30251_2_gram43_run0 : Option (Grid 12) := box30251_2_gram43_run0Rows.map Grid.ofRows
private theorem box30251_2_gram43_run0_eq : (box30251_2_gram42_left.bind (run row30251Orientation.signs 14 0x30626052321031a565737650a12075a3a0838073a853875380536053)) = box30251_2_gram43_run0 := by decide +kernel

private theorem box30251_2_gram43_run : box30251_2_gram42_left.bind (run row30251Orientation.signs 14 0x30626052321031a565737650a12075a3a0838073a853875380536053) = box30251_2_gram43_run0 :=
  box30251_2_gram43_run0_eq

def box30251_2_gram43 : Tree 12 := .close 14 0x30626052321031a565737650a12075a3a0838073a853875380536053
private theorem box30251_2_gram43_checked : box30251_2_gram43.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram42_left = true :=
  Tree.checkToFrom_close_eq box30251_2_gram43_run (by decide +kernel)

private def box30251_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram42_right.bind (run row30251Orientation.signs 8 0x32707250325032107285318575a38753))).map Grid.toRows)
private def box30251_2_gram44_run0 : Option (Grid 12) := box30251_2_gram44_run0Rows.map Grid.ofRows
private theorem box30251_2_gram44_run0_eq : (box30251_2_gram42_right.bind (run row30251Orientation.signs 8 0x32707250325032107285318575a38753)) = box30251_2_gram44_run0 := by decide +kernel

private theorem box30251_2_gram44_run : box30251_2_gram42_right.bind (run row30251Orientation.signs 8 0x32707250325032107285318575a38753) = box30251_2_gram44_run0 :=
  box30251_2_gram44_run0_eq

def box30251_2_gram44 : Tree 12 := .close 8 0x32707250325032107285318575a38753
private theorem box30251_2_gram44_checked : box30251_2_gram44.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram42_right = true :=
  Tree.checkToFrom_close_eq box30251_2_gram44_run (by decide +kernel)

def box30251_2_gram42 : Tree 12 := .split 3 0xa051a1822150 3 5 (-39396362540815) box30251_2_gram43 box30251_2_gram44
private theorem box30251_2_gram42_checked : box30251_2_gram42.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram40_right = true :=
  Tree.checkToFrom_split_eq box30251_2_gram42_run box30251_2_gram42_left_eq box30251_2_gram42_right_eq box30251_2_gram43_checked box30251_2_gram44_checked

def box30251_2_gram40 : Tree 12 := .split 3 0x87a375a3a853 0 5 (86682027774670) box30251_2_gram41 box30251_2_gram42
private theorem box30251_2_gram40_checked : box30251_2_gram40.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram32_right = true :=
  Tree.checkToFrom_split_eq box30251_2_gram40_run box30251_2_gram40_left_eq box30251_2_gram40_right_eq box30251_2_gram41_checked box30251_2_gram42_checked

def box30251_2_gram32 : Tree 12 := .split 0 0x0 3 10 (-157610525625456) box30251_2_gram33 box30251_2_gram40
private theorem box30251_2_gram32_checked : box30251_2_gram32.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram20_right = true :=
  Tree.checkToFrom_split_eq box30251_2_gram32_run box30251_2_gram32_left_eq box30251_2_gram32_right_eq box30251_2_gram33_checked box30251_2_gram40_checked

def box30251_2_gram20 : Tree 12 := .split 0 0x0 3 5 (-63039195157743) box30251_2_gram21 box30251_2_gram32
private theorem box30251_2_gram20_checked : box30251_2_gram20.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box30251_2_gram20_run box30251_2_gram20_left_eq box30251_2_gram20_right_eq box30251_2_gram21_checked box30251_2_gram32_checked

def box30251_2_gram10 : Tree 12 := .split 0 0x0 0 5 (63039195157742) box30251_2_gram11 box30251_2_gram20
private theorem box30251_2_gram10_checked : box30251_2_gram10.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box30251_2_gram10_run box30251_2_gram10_left_eq box30251_2_gram10_right_eq box30251_2_gram11_checked box30251_2_gram20_checked

private def box30251_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram9_right.bind (run row30251Orientation.signs 2 0xa673a073))).map Grid.toRows)
private def box30251_2_gram45_run0 : Option (Grid 12) := box30251_2_gram45_run0Rows.map Grid.ofRows
private theorem box30251_2_gram45_run0_eq : (box30251_2_gram9_right.bind (run row30251Orientation.signs 2 0xa673a073)) = box30251_2_gram45_run0 := by decide +kernel

private theorem box30251_2_gram45_run : box30251_2_gram9_right.bind (run row30251Orientation.signs 2 0xa673a073) = box30251_2_gram45_run0 :=
  box30251_2_gram45_run0_eq

private def box30251_2_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram45_run0 0 0 0 5 (63039195157742) false).map Grid.toRows)
private def box30251_2_gram45_left : Option (Grid 12) := box30251_2_gram45_leftRows.map Grid.ofRows
private theorem box30251_2_gram45_left_eq : splitChild? row30251Orientation.signs box30251_2_gram45_run0 0 0 0 5 (63039195157742) false = box30251_2_gram45_left := by decide +kernel

private def box30251_2_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram45_run0 0 0 0 5 (63039195157742) true).map Grid.toRows)
private def box30251_2_gram45_right : Option (Grid 12) := box30251_2_gram45_rightRows.map Grid.ofRows
private theorem box30251_2_gram45_right_eq : splitChild? row30251Orientation.signs box30251_2_gram45_run0 0 0 0 5 (63039195157742) true = box30251_2_gram45_right := by decide +kernel

private def box30251_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram45_left.bind (run row30251Orientation.signs 13 0x5021215050212150502121505021215050212150a05250212150))).map Grid.toRows)
private def box30251_2_gram46_run0 : Option (Grid 12) := box30251_2_gram46_run0Rows.map Grid.ofRows
private theorem box30251_2_gram46_run0_eq : (box30251_2_gram45_left.bind (run row30251Orientation.signs 13 0x5021215050212150502121505021215050212150a05250212150)) = box30251_2_gram46_run0 := by decide +kernel

private theorem box30251_2_gram46_run : box30251_2_gram45_left.bind (run row30251Orientation.signs 13 0x5021215050212150502121505021215050212150a05250212150) = box30251_2_gram46_run0 :=
  box30251_2_gram46_run0_eq

private def box30251_2_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram46_run0 0 0 3 5 (-63039195157743) false).map Grid.toRows)
private def box30251_2_gram46_left : Option (Grid 12) := box30251_2_gram46_leftRows.map Grid.ofRows
private theorem box30251_2_gram46_left_eq : splitChild? row30251Orientation.signs box30251_2_gram46_run0 0 0 3 5 (-63039195157743) false = box30251_2_gram46_left := by decide +kernel

private def box30251_2_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram46_run0 0 0 3 5 (-63039195157743) true).map Grid.toRows)
private def box30251_2_gram46_right : Option (Grid 12) := box30251_2_gram46_rightRows.map Grid.ofRows
private theorem box30251_2_gram46_right_eq : splitChild? row30251Orientation.signs box30251_2_gram46_run0 0 0 3 5 (-63039195157743) true = box30251_2_gram46_right := by decide +kernel

private def box30251_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram46_left.bind (run row30251Orientation.signs 32 0x632032a77285a375875375a032a07230321031a5a083a852a18682658065a852a652603232a06520612031208265a0836582a85260328021502132a02150321082a5a083a853802150212150))).map Grid.toRows)
private def box30251_2_gram47_run0 : Option (Grid 12) := box30251_2_gram47_run0Rows.map Grid.ofRows
private theorem box30251_2_gram47_run0_eq : (box30251_2_gram46_left.bind (run row30251Orientation.signs 32 0x632032a77285a375875375a032a07230321031a5a083a852a18682658065a852a652603232a06520612031208265a0836582a85260328021502132a02150321082a5a083a853802150212150)) = box30251_2_gram47_run0 := by decide +kernel

private def box30251_2_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram47_run0.bind (run row30251Orientation.signs 6 0x632032a77285a375875375a0))).map Grid.toRows)
private def box30251_2_gram47_run32 : Option (Grid 12) := box30251_2_gram47_run32Rows.map Grid.ofRows
private theorem box30251_2_gram47_run32_eq : (box30251_2_gram47_run0.bind (run row30251Orientation.signs 6 0x632032a77285a375875375a0)) = box30251_2_gram47_run32 := by decide +kernel

private theorem box30251_2_gram47_run : box30251_2_gram46_left.bind (run row30251Orientation.signs 38 0x632032a77285a375875375a032a07230321031a5a083a852a18682658065a852a652603232a06520612031208265a0836582a85260328021502132a02150321082a5a083a853802150212150) = box30251_2_gram47_run32 :=
  run_from_eq row30251Orientation.signs 32 6 0x632032a77285a375875375a032a07230321031a5a083a852a18682658065a852a652603232a06520612031208265a0836582a85260328021502132a02150321082a5a083a853802150212150 box30251_2_gram47_run0_eq (box30251_2_gram47_run32_eq)

def box30251_2_gram47 : Tree 12 := .close 38 0x632032a77285a375875375a032a07230321031a5a083a852a18682658065a852a652603232a06520612031208265a0836582a85260328021502132a02150321082a5a083a853802150212150
private theorem box30251_2_gram47_checked : box30251_2_gram47.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram46_left = true :=
  Tree.checkToFrom_close_eq box30251_2_gram47_run (by decide +kernel)

private def box30251_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram46_right.bind (run row30251Orientation.signs 8 0x53203210315232a0a370a3503210a053))).map Grid.toRows)
private def box30251_2_gram48_run0 : Option (Grid 12) := box30251_2_gram48_run0Rows.map Grid.ofRows
private theorem box30251_2_gram48_run0_eq : (box30251_2_gram46_right.bind (run row30251Orientation.signs 8 0x53203210315232a0a370a3503210a053)) = box30251_2_gram48_run0 := by decide +kernel

private theorem box30251_2_gram48_run : box30251_2_gram46_right.bind (run row30251Orientation.signs 8 0x53203210315232a0a370a3503210a053) = box30251_2_gram48_run0 :=
  box30251_2_gram48_run0_eq

def box30251_2_gram48 : Tree 12 := .close 8 0x53203210315232a0a370a3503210a053
private theorem box30251_2_gram48_checked : box30251_2_gram48.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram46_right = true :=
  Tree.checkToFrom_close_eq box30251_2_gram48_run (by decide +kernel)

def box30251_2_gram46 : Tree 12 := .split 13 0x5021215050212150502121505021215050212150a05250212150 3 5 (-63039195157743) box30251_2_gram47 box30251_2_gram48
private theorem box30251_2_gram46_checked : box30251_2_gram46.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram45_left = true :=
  Tree.checkToFrom_split_eq box30251_2_gram46_run box30251_2_gram46_left_eq box30251_2_gram46_right_eq box30251_2_gram47_checked box30251_2_gram48_checked

private def box30251_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram45_right.bind (run row30251Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30251_2_gram49_run0 : Option (Grid 12) := box30251_2_gram49_run0Rows.map Grid.ofRows
private theorem box30251_2_gram49_run0_eq : (box30251_2_gram45_right.bind (run row30251Orientation.signs 1 0x2150)) = box30251_2_gram49_run0 := by decide +kernel

private theorem box30251_2_gram49_run : box30251_2_gram45_right.bind (run row30251Orientation.signs 1 0x2150) = box30251_2_gram49_run0 :=
  box30251_2_gram49_run0_eq

private def box30251_2_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram49_run0 0 0 3 5 (-63039195157743) false).map Grid.toRows)
private def box30251_2_gram49_left : Option (Grid 12) := box30251_2_gram49_leftRows.map Grid.ofRows
private theorem box30251_2_gram49_left_eq : splitChild? row30251Orientation.signs box30251_2_gram49_run0 0 0 3 5 (-63039195157743) false = box30251_2_gram49_left := by decide +kernel

private def box30251_2_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram49_run0 0 0 3 5 (-63039195157743) true).map Grid.toRows)
private def box30251_2_gram49_right : Option (Grid 12) := box30251_2_gram49_rightRows.map Grid.ofRows
private theorem box30251_2_gram49_right_eq : splitChild? row30251Orientation.signs box30251_2_gram49_run0 0 0 3 5 (-63039195157743) true = box30251_2_gram49_right := by decide +kernel

private def box30251_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram49_left.bind (run row30251Orientation.signs 12 0xa051a182a852a65282656582612082a5a853615380536053))).map Grid.toRows)
private def box30251_2_gram50_run0 : Option (Grid 12) := box30251_2_gram50_run0Rows.map Grid.ofRows
private theorem box30251_2_gram50_run0_eq : (box30251_2_gram49_left.bind (run row30251Orientation.signs 12 0xa051a182a852a65282656582612082a5a853615380536053)) = box30251_2_gram50_run0 := by decide +kernel

private theorem box30251_2_gram50_run : box30251_2_gram49_left.bind (run row30251Orientation.signs 12 0xa051a182a852a65282656582612082a5a853615380536053) = box30251_2_gram50_run0 :=
  box30251_2_gram50_run0_eq

private def box30251_2_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram50_run0 0 0 3 10 (-63039195157743) false).map Grid.toRows)
private def box30251_2_gram50_left : Option (Grid 12) := box30251_2_gram50_leftRows.map Grid.ofRows
private theorem box30251_2_gram50_left_eq : splitChild? row30251Orientation.signs box30251_2_gram50_run0 0 0 3 10 (-63039195157743) false = box30251_2_gram50_left := by decide +kernel

private def box30251_2_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram50_run0 0 0 3 10 (-63039195157743) true).map Grid.toRows)
private def box30251_2_gram50_right : Option (Grid 12) := box30251_2_gram50_rightRows.map Grid.ofRows
private theorem box30251_2_gram50_right_eq : splitChild? row30251Orientation.signs box30251_2_gram50_run0 0 0 3 10 (-63039195157743) true = box30251_2_gram50_right := by decide +kernel

private def box30251_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram50_left.bind (run row30251Orientation.signs 21 0x80a780a3a083a06260328730321080a731a5a6737680873080a3a852a051a18682a580a587a3a673a853))).map Grid.toRows)
private def box30251_2_gram51_run0 : Option (Grid 12) := box30251_2_gram51_run0Rows.map Grid.ofRows
private theorem box30251_2_gram51_run0_eq : (box30251_2_gram50_left.bind (run row30251Orientation.signs 21 0x80a780a3a083a06260328730321080a731a5a6737680873080a3a852a051a18682a580a587a3a673a853)) = box30251_2_gram51_run0 := by decide +kernel

private theorem box30251_2_gram51_run : box30251_2_gram50_left.bind (run row30251Orientation.signs 21 0x80a780a3a083a06260328730321080a731a5a6737680873080a3a852a051a18682a580a587a3a673a853) = box30251_2_gram51_run0 :=
  box30251_2_gram51_run0_eq

def box30251_2_gram51 : Tree 12 := .close 21 0x80a780a3a083a06260328730321080a731a5a6737680873080a3a852a051a18682a580a587a3a673a853
private theorem box30251_2_gram51_checked : box30251_2_gram51.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram50_left = true :=
  Tree.checkToFrom_close_eq box30251_2_gram51_run (by decide +kernel)

private def box30251_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram50_right.bind (run row30251Orientation.signs 12 0x70a57583a08380a2a05187a0a8708730a12080a3a073a853))).map Grid.toRows)
private def box30251_2_gram52_run0 : Option (Grid 12) := box30251_2_gram52_run0Rows.map Grid.ofRows
private theorem box30251_2_gram52_run0_eq : (box30251_2_gram50_right.bind (run row30251Orientation.signs 12 0x70a57583a08380a2a05187a0a8708730a12080a3a073a853)) = box30251_2_gram52_run0 := by decide +kernel

private theorem box30251_2_gram52_run : box30251_2_gram50_right.bind (run row30251Orientation.signs 12 0x70a57583a08380a2a05187a0a8708730a12080a3a073a853) = box30251_2_gram52_run0 :=
  box30251_2_gram52_run0_eq

def box30251_2_gram52 : Tree 12 := .close 12 0x70a57583a08380a2a05187a0a8708730a12080a3a073a853
private theorem box30251_2_gram52_checked : box30251_2_gram52.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram50_right = true :=
  Tree.checkToFrom_close_eq box30251_2_gram52_run (by decide +kernel)

def box30251_2_gram50 : Tree 12 := .split 12 0xa051a182a852a65282656582612082a5a853615380536053 3 10 (-63039195157743) box30251_2_gram51 box30251_2_gram52
private theorem box30251_2_gram50_checked : box30251_2_gram50.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram49_left = true :=
  Tree.checkToFrom_split_eq box30251_2_gram50_run box30251_2_gram50_left_eq box30251_2_gram50_right_eq box30251_2_gram51_checked box30251_2_gram52_checked

private theorem box30251_2_gram53_run : box30251_2_gram49_right.bind (run row30251Orientation.signs 0 0x0) = box30251_2_gram49_right :=
  run_from_zero row30251Orientation.signs 0 box30251_2_gram49_right

private def box30251_2_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram49_right 0 0 3 10 (-63039195157743) false).map Grid.toRows)
private def box30251_2_gram53_left : Option (Grid 12) := box30251_2_gram53_leftRows.map Grid.ofRows
private theorem box30251_2_gram53_left_eq : splitChild? row30251Orientation.signs box30251_2_gram49_right 0 0 3 10 (-63039195157743) false = box30251_2_gram53_left := by decide +kernel

private def box30251_2_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram49_right 0 0 3 10 (-63039195157743) true).map Grid.toRows)
private def box30251_2_gram53_right : Option (Grid 12) := box30251_2_gram53_rightRows.map Grid.ofRows
private theorem box30251_2_gram53_right_eq : splitChild? row30251Orientation.signs box30251_2_gram49_right 0 0 3 10 (-63039195157743) true = box30251_2_gram53_right := by decide +kernel

private def box30251_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram53_left.bind (run row30251Orientation.signs 1 0xa853))).map Grid.toRows)
private def box30251_2_gram54_run0 : Option (Grid 12) := box30251_2_gram54_run0Rows.map Grid.ofRows
private theorem box30251_2_gram54_run0_eq : (box30251_2_gram53_left.bind (run row30251Orientation.signs 1 0xa853)) = box30251_2_gram54_run0 := by decide +kernel

private theorem box30251_2_gram54_run : box30251_2_gram53_left.bind (run row30251Orientation.signs 1 0xa853) = box30251_2_gram54_run0 :=
  box30251_2_gram54_run0_eq

private def box30251_2_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram54_run0 0 0 0 5 (86682027774670) false).map Grid.toRows)
private def box30251_2_gram54_left : Option (Grid 12) := box30251_2_gram54_leftRows.map Grid.ofRows
private theorem box30251_2_gram54_left_eq : splitChild? row30251Orientation.signs box30251_2_gram54_run0 0 0 0 5 (86682027774670) false = box30251_2_gram54_left := by decide +kernel

private def box30251_2_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram54_run0 0 0 0 5 (86682027774670) true).map Grid.toRows)
private def box30251_2_gram54_right : Option (Grid 12) := box30251_2_gram54_rightRows.map Grid.ofRows
private theorem box30251_2_gram54_right_eq : splitChild? row30251Orientation.signs box30251_2_gram54_run0 0 0 0 5 (86682027774670) true = box30251_2_gram54_right := by decide +kernel

private def box30251_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram54_left.bind (run row30251Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30251_2_gram55_run0 : Option (Grid 12) := box30251_2_gram55_run0Rows.map Grid.ofRows
private theorem box30251_2_gram55_run0_eq : (box30251_2_gram54_left.bind (run row30251Orientation.signs 1 0xa052)) = box30251_2_gram55_run0 := by decide +kernel

private theorem box30251_2_gram55_run : box30251_2_gram54_left.bind (run row30251Orientation.signs 1 0xa052) = box30251_2_gram55_run0 :=
  box30251_2_gram55_run0_eq

private def box30251_2_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram55_run0 0 0 3 5 (-39396362540815) false).map Grid.toRows)
private def box30251_2_gram55_left : Option (Grid 12) := box30251_2_gram55_leftRows.map Grid.ofRows
private theorem box30251_2_gram55_left_eq : splitChild? row30251Orientation.signs box30251_2_gram55_run0 0 0 3 5 (-39396362540815) false = box30251_2_gram55_left := by decide +kernel

private def box30251_2_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram55_run0 0 0 3 5 (-39396362540815) true).map Grid.toRows)
private def box30251_2_gram55_right : Option (Grid 12) := box30251_2_gram55_rightRows.map Grid.ofRows
private theorem box30251_2_gram55_right_eq : splitChild? row30251Orientation.signs box30251_2_gram55_run0 0 0 3 5 (-39396362540815) true = box30251_2_gram55_right := by decide +kernel

private def box30251_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram55_left.bind (run row30251Orientation.signs 11 0xa08380738753a053a05175a0a12075a3a083a8538053))).map Grid.toRows)
private def box30251_2_gram56_run0 : Option (Grid 12) := box30251_2_gram56_run0Rows.map Grid.ofRows
private theorem box30251_2_gram56_run0_eq : (box30251_2_gram55_left.bind (run row30251Orientation.signs 11 0xa08380738753a053a05175a0a12075a3a083a8538053)) = box30251_2_gram56_run0 := by decide +kernel

private theorem box30251_2_gram56_run : box30251_2_gram55_left.bind (run row30251Orientation.signs 11 0xa08380738753a053a05175a0a12075a3a083a8538053) = box30251_2_gram56_run0 :=
  box30251_2_gram56_run0_eq

def box30251_2_gram56 : Tree 12 := .close 11 0xa08380738753a053a05175a0a12075a3a083a8538053
private theorem box30251_2_gram56_checked : box30251_2_gram56.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram55_left = true :=
  Tree.checkToFrom_close_eq box30251_2_gram56_run (by decide +kernel)

private def box30251_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram55_right.bind (run row30251Orientation.signs 5 0x60323250321031856053))).map Grid.toRows)
private def box30251_2_gram57_run0 : Option (Grid 12) := box30251_2_gram57_run0Rows.map Grid.ofRows
private theorem box30251_2_gram57_run0_eq : (box30251_2_gram55_right.bind (run row30251Orientation.signs 5 0x60323250321031856053)) = box30251_2_gram57_run0 := by decide +kernel

private theorem box30251_2_gram57_run : box30251_2_gram55_right.bind (run row30251Orientation.signs 5 0x60323250321031856053) = box30251_2_gram57_run0 :=
  box30251_2_gram57_run0_eq

def box30251_2_gram57 : Tree 12 := .close 5 0x60323250321031856053
private theorem box30251_2_gram57_checked : box30251_2_gram57.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram55_right = true :=
  Tree.checkToFrom_close_eq box30251_2_gram57_run (by decide +kernel)

def box30251_2_gram55 : Tree 12 := .split 1 0xa052 3 5 (-39396362540815) box30251_2_gram56 box30251_2_gram57
private theorem box30251_2_gram55_checked : box30251_2_gram55.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram54_left = true :=
  Tree.checkToFrom_split_eq box30251_2_gram55_run box30251_2_gram55_left_eq box30251_2_gram55_right_eq box30251_2_gram56_checked box30251_2_gram57_checked

private def box30251_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram54_right.bind (run row30251Orientation.signs 10 0x6530652060323250321031a5a120a08380532150))).map Grid.toRows)
private def box30251_2_gram58_run0 : Option (Grid 12) := box30251_2_gram58_run0Rows.map Grid.ofRows
private theorem box30251_2_gram58_run0_eq : (box30251_2_gram54_right.bind (run row30251Orientation.signs 10 0x6530652060323250321031a5a120a08380532150)) = box30251_2_gram58_run0 := by decide +kernel

private theorem box30251_2_gram58_run : box30251_2_gram54_right.bind (run row30251Orientation.signs 10 0x6530652060323250321031a5a120a08380532150) = box30251_2_gram58_run0 :=
  box30251_2_gram58_run0_eq

def box30251_2_gram58 : Tree 12 := .close 10 0x6530652060323250321031a5a120a08380532150
private theorem box30251_2_gram58_checked : box30251_2_gram58.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram54_right = true :=
  Tree.checkToFrom_close_eq box30251_2_gram58_run (by decide +kernel)

def box30251_2_gram54 : Tree 12 := .split 1 0xa853 0 5 (86682027774670) box30251_2_gram55 box30251_2_gram58
private theorem box30251_2_gram54_checked : box30251_2_gram54.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram53_left = true :=
  Tree.checkToFrom_split_eq box30251_2_gram54_run box30251_2_gram54_left_eq box30251_2_gram54_right_eq box30251_2_gram55_checked box30251_2_gram58_checked

private def box30251_2_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram53_right.bind (run row30251Orientation.signs 5 0x6320321031a5a120a073))).map Grid.toRows)
private def box30251_2_gram59_run0 : Option (Grid 12) := box30251_2_gram59_run0Rows.map Grid.ofRows
private theorem box30251_2_gram59_run0_eq : (box30251_2_gram53_right.bind (run row30251Orientation.signs 5 0x6320321031a5a120a073)) = box30251_2_gram59_run0 := by decide +kernel

private theorem box30251_2_gram59_run : box30251_2_gram53_right.bind (run row30251Orientation.signs 5 0x6320321031a5a120a073) = box30251_2_gram59_run0 :=
  box30251_2_gram59_run0_eq

def box30251_2_gram59 : Tree 12 := .close 5 0x6320321031a5a120a073
private theorem box30251_2_gram59_checked : box30251_2_gram59.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram53_right = true :=
  Tree.checkToFrom_close_eq box30251_2_gram59_run (by decide +kernel)

def box30251_2_gram53 : Tree 12 := .split 0 0x0 3 10 (-63039195157743) box30251_2_gram54 box30251_2_gram59
private theorem box30251_2_gram53_checked : box30251_2_gram53.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram49_right = true :=
  Tree.checkToFrom_split_eq box30251_2_gram53_run box30251_2_gram53_left_eq box30251_2_gram53_right_eq box30251_2_gram54_checked box30251_2_gram59_checked

def box30251_2_gram49 : Tree 12 := .split 1 0x2150 3 5 (-63039195157743) box30251_2_gram50 box30251_2_gram53
private theorem box30251_2_gram49_checked : box30251_2_gram49.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram45_right = true :=
  Tree.checkToFrom_split_eq box30251_2_gram49_run box30251_2_gram49_left_eq box30251_2_gram49_right_eq box30251_2_gram50_checked box30251_2_gram53_checked

def box30251_2_gram45 : Tree 12 := .split 2 0xa673a073 0 5 (63039195157742) box30251_2_gram46 box30251_2_gram49
private theorem box30251_2_gram45_checked : box30251_2_gram45.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box30251_2_gram45_run box30251_2_gram45_left_eq box30251_2_gram45_right_eq box30251_2_gram46_checked box30251_2_gram49_checked

def box30251_2_gram9 : Tree 12 := .split 0 0x0 3 10 (-110324860391599) box30251_2_gram10 box30251_2_gram45
private theorem box30251_2_gram9_checked : box30251_2_gram9.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box30251_2_gram9_run box30251_2_gram9_left_eq box30251_2_gram9_right_eq box30251_2_gram10_checked box30251_2_gram45_checked

def box30251_2_gram1 : Tree 12 := .split 2 0xa0512150 3 5 (-110324860391599) box30251_2_gram2 box30251_2_gram9
theorem box30251_2_gram1_checked : box30251_2_gram1.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30251_2_gram1_run box30251_2_gram1_left_eq box30251_2_gram1_right_eq box30251_2_gram2_checked box30251_2_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
