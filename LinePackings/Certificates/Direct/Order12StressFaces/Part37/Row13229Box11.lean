module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13229 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13229_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13229Pattern row13229Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box13229_11_start : Option (Grid 12) := box13229_11_startRows.map Grid.ofRows
private theorem box13229_11_start_eq : (some (angleStart row13229Pattern row13229Cuts (207851678114774, 208221114021707))) = box13229_11_start := by decide +kernel

private def box13229_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_start.bind (run row13229Orientation.signs 13 0x4296a296321092a6a2962130321092a6a29692a661a4b694a083))).map Grid.toRows)
private def box13229_11_gram0_run0 : Option (Grid 12) := box13229_11_gram0_run0Rows.map Grid.ofRows
private theorem box13229_11_gram0_run0_eq : (box13229_11_start.bind (run row13229Orientation.signs 13 0x4296a296321092a6a2962130321092a6a29692a661a4b694a083)) = box13229_11_gram0_run0 := by decide +kernel

private theorem box13229_11_gram0_run : box13229_11_start.bind (run row13229Orientation.signs 13 0x4296a296321092a6a2962130321092a6a29692a661a4b694a083) = box13229_11_gram0_run0 :=
  box13229_11_gram0_run0_eq

private def box13229_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram0_run0 0 0 3 10 (-113797495716557) false).map Grid.toRows)
private def box13229_11_gram0_left : Option (Grid 12) := box13229_11_gram0_leftRows.map Grid.ofRows
private theorem box13229_11_gram0_left_eq : splitChild? row13229Orientation.signs box13229_11_gram0_run0 0 0 3 10 (-113797495716557) false = box13229_11_gram0_left := by decide +kernel

private def box13229_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram0_run0 0 0 3 10 (-113797495716557) true).map Grid.toRows)
private def box13229_11_gram0_right : Option (Grid 12) := box13229_11_gram0_rightRows.map Grid.ofRows
private theorem box13229_11_gram0_right_eq : splitChild? row13229Orientation.signs box13229_11_gram0_run0 0 0 3 10 (-113797495716557) true = box13229_11_gram0_right := by decide +kernel

private def box13229_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram0_left.bind (run row13229Orientation.signs 5 0xb3a7a394a083ba4343a1))).map Grid.toRows)
private def box13229_11_gram1_run0 : Option (Grid 12) := box13229_11_gram1_run0Rows.map Grid.ofRows
private theorem box13229_11_gram1_run0_eq : (box13229_11_gram0_left.bind (run row13229Orientation.signs 5 0xb3a7a394a083ba4343a1)) = box13229_11_gram1_run0 := by decide +kernel

private theorem box13229_11_gram1_run : box13229_11_gram0_left.bind (run row13229Orientation.signs 5 0xb3a7a394a083ba4343a1) = box13229_11_gram1_run0 :=
  box13229_11_gram1_run0_eq

private def box13229_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram1_run0 0 0 3 4 (79570892434186) false).map Grid.toRows)
private def box13229_11_gram1_left : Option (Grid 12) := box13229_11_gram1_leftRows.map Grid.ofRows
private theorem box13229_11_gram1_left_eq : splitChild? row13229Orientation.signs box13229_11_gram1_run0 0 0 3 4 (79570892434186) false = box13229_11_gram1_left := by decide +kernel

private def box13229_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram1_run0 0 0 3 4 (79570892434186) true).map Grid.toRows)
private def box13229_11_gram1_right : Option (Grid 12) := box13229_11_gram1_rightRows.map Grid.ofRows
private theorem box13229_11_gram1_right_eq : splitChild? row13229Orientation.signs box13229_11_gram1_run0 0 0 3 4 (79570892434186) true = box13229_11_gram1_right := by decide +kernel

private theorem box13229_11_gram2_run : box13229_11_gram1_left.bind (run row13229Orientation.signs 0 0x0) = box13229_11_gram1_left :=
  run_from_zero row13229Orientation.signs 0 box13229_11_gram1_left

private def box13229_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram1_left 0 0 3 4 (52533431419642) false).map Grid.toRows)
private def box13229_11_gram2_left : Option (Grid 12) := box13229_11_gram2_leftRows.map Grid.ofRows
private theorem box13229_11_gram2_left_eq : splitChild? row13229Orientation.signs box13229_11_gram1_left 0 0 3 4 (52533431419642) false = box13229_11_gram2_left := by decide +kernel

private def box13229_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram1_left 0 0 3 4 (52533431419642) true).map Grid.toRows)
private def box13229_11_gram2_right : Option (Grid 12) := box13229_11_gram2_rightRows.map Grid.ofRows
private theorem box13229_11_gram2_right_eq : splitChild? row13229Orientation.signs box13229_11_gram1_left 0 0 3 4 (52533431419642) true = box13229_11_gram2_right := by decide +kernel

private def box13229_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram2_left.bind (run row13229Orientation.signs 6 0xba64b64363a4a39463944031))).map Grid.toRows)
private def box13229_11_gram3_run0 : Option (Grid 12) := box13229_11_gram3_run0Rows.map Grid.ofRows
private theorem box13229_11_gram3_run0_eq : (box13229_11_gram2_left.bind (run row13229Orientation.signs 6 0xba64b64363a4a39463944031)) = box13229_11_gram3_run0 := by decide +kernel

private theorem box13229_11_gram3_run : box13229_11_gram2_left.bind (run row13229Orientation.signs 6 0xba64b64363a4a39463944031) = box13229_11_gram3_run0 :=
  box13229_11_gram3_run0_eq

private def box13229_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram3_run0 0 0 3 10 (-136472877954034) false).map Grid.toRows)
private def box13229_11_gram3_left : Option (Grid 12) := box13229_11_gram3_leftRows.map Grid.ofRows
private theorem box13229_11_gram3_left_eq : splitChild? row13229Orientation.signs box13229_11_gram3_run0 0 0 3 10 (-136472877954034) false = box13229_11_gram3_left := by decide +kernel

private def box13229_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram3_run0 0 0 3 10 (-136472877954034) true).map Grid.toRows)
private def box13229_11_gram3_right : Option (Grid 12) := box13229_11_gram3_rightRows.map Grid.ofRows
private theorem box13229_11_gram3_right_eq : splitChild? row13229Orientation.signs box13229_11_gram3_run0 0 0 3 10 (-136472877954034) true = box13229_11_gram3_right := by decide +kernel

private def box13229_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram3_left.bind (run row13229Orientation.signs 29 0x32a092a6a2868243a03132a0a1949164a8b34263a031613086b942b586946194b263b943b643864391436043b3a793a463a484a391a3a083ba43))).map Grid.toRows)
private def box13229_11_gram4_run0 : Option (Grid 12) := box13229_11_gram4_run0Rows.map Grid.ofRows
private theorem box13229_11_gram4_run0_eq : (box13229_11_gram3_left.bind (run row13229Orientation.signs 29 0x32a092a6a2868243a03132a0a1949164a8b34263a031613086b942b586946194b263b943b643864391436043b3a793a463a484a391a3a083ba43)) = box13229_11_gram4_run0 := by decide +kernel

private theorem box13229_11_gram4_run : box13229_11_gram3_left.bind (run row13229Orientation.signs 29 0x32a092a6a2868243a03132a0a1949164a8b34263a031613086b942b586946194b263b943b643864391436043b3a793a463a484a391a3a083ba43) = box13229_11_gram4_run0 :=
  box13229_11_gram4_run0_eq

private def box13229_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram4_run0 0 0 3 4 (39014700912370) false).map Grid.toRows)
private def box13229_11_gram4_left : Option (Grid 12) := box13229_11_gram4_leftRows.map Grid.ofRows
private theorem box13229_11_gram4_left_eq : splitChild? row13229Orientation.signs box13229_11_gram4_run0 0 0 3 4 (39014700912370) false = box13229_11_gram4_left := by decide +kernel

private def box13229_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram4_run0 0 0 3 4 (39014700912370) true).map Grid.toRows)
private def box13229_11_gram4_right : Option (Grid 12) := box13229_11_gram4_rightRows.map Grid.ofRows
private theorem box13229_11_gram4_right_eq : splitChild? row13229Orientation.signs box13229_11_gram4_run0 0 0 3 4 (39014700912370) true = box13229_11_gram4_right := by decide +kernel

private def box13229_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram4_left.bind (run row13229Orientation.signs 19 0x32b632b4326442b34263b643b6326340324042a992a6a29663a492b3b2934263b943b6434031))).map Grid.toRows)
private def box13229_11_gram5_run0 : Option (Grid 12) := box13229_11_gram5_run0Rows.map Grid.ofRows
private theorem box13229_11_gram5_run0_eq : (box13229_11_gram4_left.bind (run row13229Orientation.signs 19 0x32b632b4326442b34263b643b6326340324042a992a6a29663a492b3b2934263b943b6434031)) = box13229_11_gram5_run0 := by decide +kernel

private theorem box13229_11_gram5_run : box13229_11_gram4_left.bind (run row13229Orientation.signs 19 0x32b632b4326442b34263b643b6326340324042a992a6a29663a492b3b2934263b943b6434031) = box13229_11_gram5_run0 :=
  box13229_11_gram5_run0_eq

def box13229_11_gram5 : Tree 12 := .close 19 0x32b632b4326442b34263b643b6326340324042a992a6a29663a492b3b2934263b943b6434031
private theorem box13229_11_gram5_checked : box13229_11_gram5.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box13229_11_gram5_run (by decide +kernel)

private def box13229_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram4_right.bind (run row13229Orientation.signs 2 0x94a39341))).map Grid.toRows)
private def box13229_11_gram6_run0 : Option (Grid 12) := box13229_11_gram6_run0Rows.map Grid.ofRows
private theorem box13229_11_gram6_run0_eq : (box13229_11_gram4_right.bind (run row13229Orientation.signs 2 0x94a39341)) = box13229_11_gram6_run0 := by decide +kernel

private theorem box13229_11_gram6_run : box13229_11_gram4_right.bind (run row13229Orientation.signs 2 0x94a39341) = box13229_11_gram6_run0 :=
  box13229_11_gram6_run0_eq

def box13229_11_gram6 : Tree 12 := .close 2 0x94a39341
private theorem box13229_11_gram6_checked : box13229_11_gram6.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box13229_11_gram6_run (by decide +kernel)

def box13229_11_gram4 : Tree 12 := .split 29 0x32a092a6a2868243a03132a0a1949164a8b34263a031613086b942b586946194b263b943b643864391436043b3a793a463a484a391a3a083ba43 3 4 (39014700912370) box13229_11_gram5 box13229_11_gram6
private theorem box13229_11_gram4_checked : box13229_11_gram4.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box13229_11_gram4_run box13229_11_gram4_left_eq box13229_11_gram4_right_eq box13229_11_gram5_checked box13229_11_gram6_checked

private theorem box13229_11_gram7_run : box13229_11_gram3_right.bind (run row13229Orientation.signs 0 0x0) = box13229_11_gram3_right :=
  run_from_zero row13229Orientation.signs 0 box13229_11_gram3_right

private def box13229_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram3_right 0 0 3 4 (39014700912370) false).map Grid.toRows)
private def box13229_11_gram7_left : Option (Grid 12) := box13229_11_gram7_leftRows.map Grid.ofRows
private theorem box13229_11_gram7_left_eq : splitChild? row13229Orientation.signs box13229_11_gram3_right 0 0 3 4 (39014700912370) false = box13229_11_gram7_left := by decide +kernel

private def box13229_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram3_right 0 0 3 4 (39014700912370) true).map Grid.toRows)
private def box13229_11_gram7_right : Option (Grid 12) := box13229_11_gram7_rightRows.map Grid.ofRows
private theorem box13229_11_gram7_right_eq : splitChild? row13229Orientation.signs box13229_11_gram3_right 0 0 3 4 (39014700912370) true = box13229_11_gram7_right := by decide +kernel

private def box13229_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram7_left.bind (run row13229Orientation.signs 32 0x32b4326442b3426363423240b3a7ba6442b3b632324042b3b243324042102130324042102130321042633240214021304263324042633240426342b5b263b64332a063a4a0434031))).map Grid.toRows)
private def box13229_11_gram8_run0 : Option (Grid 12) := box13229_11_gram8_run0Rows.map Grid.ofRows
private theorem box13229_11_gram8_run0_eq : (box13229_11_gram7_left.bind (run row13229Orientation.signs 32 0x32b4326442b3426363423240b3a7ba6442b3b632324042b3b243324042102130324042102130321042633240214021304263324042633240426342b5b263b64332a063a4a0434031)) = box13229_11_gram8_run0 := by decide +kernel

private def box13229_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram8_run0.bind (run row13229Orientation.signs 4 0x32b4326442b34263))).map Grid.toRows)
private def box13229_11_gram8_run32 : Option (Grid 12) := box13229_11_gram8_run32Rows.map Grid.ofRows
private theorem box13229_11_gram8_run32_eq : (box13229_11_gram8_run0.bind (run row13229Orientation.signs 4 0x32b4326442b34263)) = box13229_11_gram8_run32 := by decide +kernel

private theorem box13229_11_gram8_run : box13229_11_gram7_left.bind (run row13229Orientation.signs 36 0x32b4326442b3426363423240b3a7ba6442b3b632324042b3b243324042102130324042102130321042633240214021304263324042633240426342b5b263b64332a063a4a0434031) = box13229_11_gram8_run32 :=
  run_from_eq row13229Orientation.signs 32 4 0x32b4326442b3426363423240b3a7ba6442b3b632324042b3b243324042102130324042102130321042633240214021304263324042633240426342b5b263b64332a063a4a0434031 box13229_11_gram8_run0_eq (box13229_11_gram8_run32_eq)

def box13229_11_gram8 : Tree 12 := .close 36 0x32b4326442b3426363423240b3a7ba6442b3b632324042b3b243324042102130324042102130321042633240214021304263324042633240426342b5b263b64332a063a4a0434031
private theorem box13229_11_gram8_checked : box13229_11_gram8.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box13229_11_gram8_run (by decide +kernel)

private def box13229_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram7_right.bind (run row13229Orientation.signs 5 0x643063a4639460434031))).map Grid.toRows)
private def box13229_11_gram9_run0 : Option (Grid 12) := box13229_11_gram9_run0Rows.map Grid.ofRows
private theorem box13229_11_gram9_run0_eq : (box13229_11_gram7_right.bind (run row13229Orientation.signs 5 0x643063a4639460434031)) = box13229_11_gram9_run0 := by decide +kernel

private theorem box13229_11_gram9_run : box13229_11_gram7_right.bind (run row13229Orientation.signs 5 0x643063a4639460434031) = box13229_11_gram9_run0 :=
  box13229_11_gram9_run0_eq

def box13229_11_gram9 : Tree 12 := .close 5 0x643063a4639460434031
private theorem box13229_11_gram9_checked : box13229_11_gram9.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box13229_11_gram9_run (by decide +kernel)

def box13229_11_gram7 : Tree 12 := .split 0 0x0 3 4 (39014700912370) box13229_11_gram8 box13229_11_gram9
private theorem box13229_11_gram7_checked : box13229_11_gram7.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box13229_11_gram7_run box13229_11_gram7_left_eq box13229_11_gram7_right_eq box13229_11_gram8_checked box13229_11_gram9_checked

def box13229_11_gram3 : Tree 12 := .split 6 0xba64b64363a4a39463944031 3 10 (-136472877954034) box13229_11_gram4 box13229_11_gram7
private theorem box13229_11_gram3_checked : box13229_11_gram3.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box13229_11_gram3_run box13229_11_gram3_left_eq box13229_11_gram3_right_eq box13229_11_gram4_checked box13229_11_gram7_checked

private def box13229_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram2_right.bind (run row13229Orientation.signs 9 0x6043634060a3a031634063a4a39463944031))).map Grid.toRows)
private def box13229_11_gram10_run0 : Option (Grid 12) := box13229_11_gram10_run0Rows.map Grid.ofRows
private theorem box13229_11_gram10_run0_eq : (box13229_11_gram2_right.bind (run row13229Orientation.signs 9 0x6043634060a3a031634063a4a39463944031)) = box13229_11_gram10_run0 := by decide +kernel

private theorem box13229_11_gram10_run : box13229_11_gram2_right.bind (run row13229Orientation.signs 9 0x6043634060a3a031634063a4a39463944031) = box13229_11_gram10_run0 :=
  box13229_11_gram10_run0_eq

def box13229_11_gram10 : Tree 12 := .close 9 0x6043634060a3a031634063a4a39463944031
private theorem box13229_11_gram10_checked : box13229_11_gram10.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box13229_11_gram10_run (by decide +kernel)

def box13229_11_gram2 : Tree 12 := .split 0 0x0 3 4 (52533431419642) box13229_11_gram3 box13229_11_gram10
private theorem box13229_11_gram2_checked : box13229_11_gram2.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box13229_11_gram2_run box13229_11_gram2_left_eq box13229_11_gram2_right_eq box13229_11_gram3_checked box13229_11_gram10_checked

private def box13229_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram1_right.bind (run row13229Orientation.signs 6 0x8063864084b963a484a34031))).map Grid.toRows)
private def box13229_11_gram11_run0 : Option (Grid 12) := box13229_11_gram11_run0Rows.map Grid.ofRows
private theorem box13229_11_gram11_run0_eq : (box13229_11_gram1_right.bind (run row13229Orientation.signs 6 0x8063864084b963a484a34031)) = box13229_11_gram11_run0 := by decide +kernel

private theorem box13229_11_gram11_run : box13229_11_gram1_right.bind (run row13229Orientation.signs 6 0x8063864084b963a484a34031) = box13229_11_gram11_run0 :=
  box13229_11_gram11_run0_eq

def box13229_11_gram11 : Tree 12 := .close 6 0x8063864084b963a484a34031
private theorem box13229_11_gram11_checked : box13229_11_gram11.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box13229_11_gram11_run (by decide +kernel)

def box13229_11_gram1 : Tree 12 := .split 5 0xb3a7a394a083ba4343a1 3 4 (79570892434186) box13229_11_gram2 box13229_11_gram11
private theorem box13229_11_gram1_checked : box13229_11_gram1.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box13229_11_gram1_run box13229_11_gram1_left_eq box13229_11_gram1_right_eq box13229_11_gram2_checked box13229_11_gram11_checked

private theorem box13229_11_gram12_run : box13229_11_gram0_right.bind (run row13229Orientation.signs 0 0x0) = box13229_11_gram0_right :=
  run_from_zero row13229Orientation.signs 0 box13229_11_gram0_right

private def box13229_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram0_right 0 0 3 4 (106607909574686) false).map Grid.toRows)
private def box13229_11_gram12_left : Option (Grid 12) := box13229_11_gram12_leftRows.map Grid.ofRows
private theorem box13229_11_gram12_left_eq : splitChild? row13229Orientation.signs box13229_11_gram0_right 0 0 3 4 (106607909574686) false = box13229_11_gram12_left := by decide +kernel

private def box13229_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram0_right 0 0 3 4 (106607909574686) true).map Grid.toRows)
private def box13229_11_gram12_right : Option (Grid 12) := box13229_11_gram12_rightRows.map Grid.ofRows
private theorem box13229_11_gram12_right_eq : splitChild? row13229Orientation.signs box13229_11_gram0_right 0 0 3 4 (106607909574686) true = box13229_11_gram12_right := by decide +kernel

private def box13229_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram12_left.bind (run row13229Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13229_11_gram13_run0 : Option (Grid 12) := box13229_11_gram13_run0Rows.map Grid.ofRows
private theorem box13229_11_gram13_run0_eq : (box13229_11_gram12_left.bind (run row13229Orientation.signs 1 0x4031)) = box13229_11_gram13_run0 := by decide +kernel

private theorem box13229_11_gram13_run : box13229_11_gram12_left.bind (run row13229Orientation.signs 1 0x4031) = box13229_11_gram13_run0 :=
  box13229_11_gram13_run0_eq

private def box13229_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram13_run0 0 0 3 10 (-69646733060828) false).map Grid.toRows)
private def box13229_11_gram13_left : Option (Grid 12) := box13229_11_gram13_leftRows.map Grid.ofRows
private theorem box13229_11_gram13_left_eq : splitChild? row13229Orientation.signs box13229_11_gram13_run0 0 0 3 10 (-69646733060828) false = box13229_11_gram13_left := by decide +kernel

private def box13229_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram13_run0 0 0 3 10 (-69646733060828) true).map Grid.toRows)
private def box13229_11_gram13_right : Option (Grid 12) := box13229_11_gram13_rightRows.map Grid.ofRows
private theorem box13229_11_gram13_right_eq : splitChild? row13229Orientation.signs box13229_11_gram13_run0 0 0 3 10 (-69646733060828) true = box13229_11_gram13_right := by decide +kernel

private def box13229_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram13_left.bind (run row13229Orientation.signs 1 0xa083))).map Grid.toRows)
private def box13229_11_gram14_run0 : Option (Grid 12) := box13229_11_gram14_run0Rows.map Grid.ofRows
private theorem box13229_11_gram14_run0_eq : (box13229_11_gram13_left.bind (run row13229Orientation.signs 1 0xa083)) = box13229_11_gram14_run0 := by decide +kernel

private theorem box13229_11_gram14_run : box13229_11_gram13_left.bind (run row13229Orientation.signs 1 0xa083) = box13229_11_gram14_run0 :=
  box13229_11_gram14_run0_eq

private def box13229_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram14_run0 0 0 3 4 (66051939989892) false).map Grid.toRows)
private def box13229_11_gram14_left : Option (Grid 12) := box13229_11_gram14_leftRows.map Grid.ofRows
private theorem box13229_11_gram14_left_eq : splitChild? row13229Orientation.signs box13229_11_gram14_run0 0 0 3 4 (66051939989892) false = box13229_11_gram14_left := by decide +kernel

private def box13229_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram14_run0 0 0 3 4 (66051939989892) true).map Grid.toRows)
private def box13229_11_gram14_right : Option (Grid 12) := box13229_11_gram14_rightRows.map Grid.ofRows
private theorem box13229_11_gram14_right_eq : splitChild? row13229Orientation.signs box13229_11_gram14_run0 0 0 3 4 (66051939989892) true = box13229_11_gram14_right := by decide +kernel

private def box13229_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram14_left.bind (run row13229Orientation.signs 1 0x6394))).map Grid.toRows)
private def box13229_11_gram15_run0 : Option (Grid 12) := box13229_11_gram15_run0Rows.map Grid.ofRows
private theorem box13229_11_gram15_run0_eq : (box13229_11_gram14_left.bind (run row13229Orientation.signs 1 0x6394)) = box13229_11_gram15_run0 := by decide +kernel

private theorem box13229_11_gram15_run : box13229_11_gram14_left.bind (run row13229Orientation.signs 1 0x6394) = box13229_11_gram15_run0 :=
  box13229_11_gram15_run0_eq

private def box13229_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram15_run0 0 0 3 10 (-91722114388693) false).map Grid.toRows)
private def box13229_11_gram15_left : Option (Grid 12) := box13229_11_gram15_leftRows.map Grid.ofRows
private theorem box13229_11_gram15_left_eq : splitChild? row13229Orientation.signs box13229_11_gram15_run0 0 0 3 10 (-91722114388693) false = box13229_11_gram15_left := by decide +kernel

private def box13229_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram15_run0 0 0 3 10 (-91722114388693) true).map Grid.toRows)
private def box13229_11_gram15_right : Option (Grid 12) := box13229_11_gram15_rightRows.map Grid.ofRows
private theorem box13229_11_gram15_right_eq : splitChild? row13229Orientation.signs box13229_11_gram15_run0 0 0 3 10 (-91722114388693) true = box13229_11_gram15_right := by decide +kernel

private def box13229_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram15_left.bind (run row13229Orientation.signs 5 0xa031b3a763a4a083ba43))).map Grid.toRows)
private def box13229_11_gram16_run0 : Option (Grid 12) := box13229_11_gram16_run0Rows.map Grid.ofRows
private theorem box13229_11_gram16_run0_eq : (box13229_11_gram15_left.bind (run row13229Orientation.signs 5 0xa031b3a763a4a083ba43)) = box13229_11_gram16_run0 := by decide +kernel

private theorem box13229_11_gram16_run : box13229_11_gram15_left.bind (run row13229Orientation.signs 5 0xa031b3a763a4a083ba43) = box13229_11_gram16_run0 :=
  box13229_11_gram16_run0_eq

private def box13229_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram16_run0 0 0 3 4 (45773955197495) false).map Grid.toRows)
private def box13229_11_gram16_left : Option (Grid 12) := box13229_11_gram16_leftRows.map Grid.ofRows
private theorem box13229_11_gram16_left_eq : splitChild? row13229Orientation.signs box13229_11_gram16_run0 0 0 3 4 (45773955197495) false = box13229_11_gram16_left := by decide +kernel

private def box13229_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram16_run0 0 0 3 4 (45773955197495) true).map Grid.toRows)
private def box13229_11_gram16_right : Option (Grid 12) := box13229_11_gram16_rightRows.map Grid.ofRows
private theorem box13229_11_gram16_right_eq : splitChild? row13229Orientation.signs box13229_11_gram16_run0 0 0 3 4 (45773955197495) true = box13229_11_gram16_right := by decide +kernel

private def box13229_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram16_left.bind (run row13229Orientation.signs 4 0x6194914393a44031))).map Grid.toRows)
private def box13229_11_gram17_run0 : Option (Grid 12) := box13229_11_gram17_run0Rows.map Grid.ofRows
private theorem box13229_11_gram17_run0_eq : (box13229_11_gram16_left.bind (run row13229Orientation.signs 4 0x6194914393a44031)) = box13229_11_gram17_run0 := by decide +kernel

private theorem box13229_11_gram17_run : box13229_11_gram16_left.bind (run row13229Orientation.signs 4 0x6194914393a44031) = box13229_11_gram17_run0 :=
  box13229_11_gram17_run0_eq

private def box13229_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram17_run0 0 0 3 10 (-102759805052625) false).map Grid.toRows)
private def box13229_11_gram17_left : Option (Grid 12) := box13229_11_gram17_leftRows.map Grid.ofRows
private theorem box13229_11_gram17_left_eq : splitChild? row13229Orientation.signs box13229_11_gram17_run0 0 0 3 10 (-102759805052625) false = box13229_11_gram17_left := by decide +kernel

private def box13229_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram17_run0 0 0 3 10 (-102759805052625) true).map Grid.toRows)
private def box13229_11_gram17_right : Option (Grid 12) := box13229_11_gram17_rightRows.map Grid.ofRows
private theorem box13229_11_gram17_right_eq : splitChild? row13229Orientation.signs box13229_11_gram17_run0 0 0 3 10 (-102759805052625) true = box13229_11_gram17_right := by decide +kernel

private def box13229_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram17_left.bind (run row13229Orientation.signs 32 0x32b4326442b3b3a7ba644263b6323210b3a7ba64b632214021303210b3a7ba644263b6322140213032104263b643b243214021303210b3a74263ba43214021303210b3a74263ba43324021402130b3a74263ba433240426332a042b3b263a263b64332a0b3a763a4a043))).map Grid.toRows)
private def box13229_11_gram18_run0 : Option (Grid 12) := box13229_11_gram18_run0Rows.map Grid.ofRows
private theorem box13229_11_gram18_run0_eq : (box13229_11_gram17_left.bind (run row13229Orientation.signs 32 0x32b4326442b3b3a7ba644263b6323210b3a7ba64b632214021303210b3a7ba644263b6322140213032104263b643b243214021303210b3a74263ba43214021303210b3a74263ba43324021402130b3a74263ba433240426332a042b3b263a263b64332a0b3a763a4a043)) = box13229_11_gram18_run0 := by decide +kernel

private def box13229_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram18_run0.bind (run row13229Orientation.signs 21 0x32b4326442b3b3a7ba644263b6323210b3a7ba64b632214021303210b3a7ba644263b632214021303210))).map Grid.toRows)
private def box13229_11_gram18_run32 : Option (Grid 12) := box13229_11_gram18_run32Rows.map Grid.ofRows
private theorem box13229_11_gram18_run32_eq : (box13229_11_gram18_run0.bind (run row13229Orientation.signs 21 0x32b4326442b3b3a7ba644263b6323210b3a7ba64b632214021303210b3a7ba644263b632214021303210)) = box13229_11_gram18_run32 := by decide +kernel

private theorem box13229_11_gram18_run : box13229_11_gram17_left.bind (run row13229Orientation.signs 53 0x32b4326442b3b3a7ba644263b6323210b3a7ba64b632214021303210b3a7ba644263b6322140213032104263b643b243214021303210b3a74263ba43214021303210b3a74263ba43324021402130b3a74263ba433240426332a042b3b263a263b64332a0b3a763a4a043) = box13229_11_gram18_run32 :=
  run_from_eq row13229Orientation.signs 32 21 0x32b4326442b3b3a7ba644263b6323210b3a7ba64b632214021303210b3a7ba644263b6322140213032104263b643b243214021303210b3a74263ba43214021303210b3a74263ba43324021402130b3a74263ba433240426332a042b3b263a263b64332a0b3a763a4a043 box13229_11_gram18_run0_eq (box13229_11_gram18_run32_eq)

def box13229_11_gram18 : Tree 12 := .close 53 0x32b4326442b3b3a7ba644263b6323210b3a7ba64b632214021303210b3a7ba644263b6322140213032104263b643b243214021303210b3a74263ba43214021303210b3a74263ba43324021402130b3a74263ba433240426332a042b3b263a263b64332a0b3a763a4a043
private theorem box13229_11_gram18_checked : box13229_11_gram18.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box13229_11_gram18_run (by decide +kernel)

private def box13229_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram17_right.bind (run row13229Orientation.signs 32 0xb643b6323210b3a7b285b8a4ba64ba43b643b342b6328231632121303210b3a781a321a3a2634263ba43b243632121303210b3a7a194916421a3a2634263ba4321303210b3a72163ba43213061203210b3a72163ba43324021402130b3a784934263ba43b64361436043603232a0b3a793a463a4ba43a043a031))).map Grid.toRows)
private def box13229_11_gram19_run0 : Option (Grid 12) := box13229_11_gram19_run0Rows.map Grid.ofRows
private theorem box13229_11_gram19_run0_eq : (box13229_11_gram17_right.bind (run row13229Orientation.signs 32 0xb643b6323210b3a7b285b8a4ba64ba43b643b342b6328231632121303210b3a781a321a3a2634263ba43b243632121303210b3a7a194916421a3a2634263ba4321303210b3a72163ba43213061203210b3a72163ba43324021402130b3a784934263ba43b64361436043603232a0b3a793a463a4ba43a043a031)) = box13229_11_gram19_run0 := by decide +kernel

private def box13229_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram19_run0.bind (run row13229Orientation.signs 29 0xb643b6323210b3a7b285b8a4ba64ba43b643b342b6328231632121303210b3a781a321a3a2634263ba43b243632121303210b3a7a194916421a3))).map Grid.toRows)
private def box13229_11_gram19_run32 : Option (Grid 12) := box13229_11_gram19_run32Rows.map Grid.ofRows
private theorem box13229_11_gram19_run32_eq : (box13229_11_gram19_run0.bind (run row13229Orientation.signs 29 0xb643b6323210b3a7b285b8a4ba64ba43b643b342b6328231632121303210b3a781a321a3a2634263ba43b243632121303210b3a7a194916421a3)) = box13229_11_gram19_run32 := by decide +kernel

private theorem box13229_11_gram19_run : box13229_11_gram17_right.bind (run row13229Orientation.signs 61 0xb643b6323210b3a7b285b8a4ba64ba43b643b342b6328231632121303210b3a781a321a3a2634263ba43b243632121303210b3a7a194916421a3a2634263ba4321303210b3a72163ba43213061203210b3a72163ba43324021402130b3a784934263ba43b64361436043603232a0b3a793a463a4ba43a043a031) = box13229_11_gram19_run32 :=
  run_from_eq row13229Orientation.signs 32 29 0xb643b6323210b3a7b285b8a4ba64ba43b643b342b6328231632121303210b3a781a321a3a2634263ba43b243632121303210b3a7a194916421a3a2634263ba4321303210b3a72163ba43213061203210b3a72163ba43324021402130b3a784934263ba43b64361436043603232a0b3a793a463a4ba43a043a031 box13229_11_gram19_run0_eq (box13229_11_gram19_run32_eq)

def box13229_11_gram19 : Tree 12 := .close 61 0xb643b6323210b3a7b285b8a4ba64ba43b643b342b6328231632121303210b3a781a321a3a2634263ba43b243632121303210b3a7a194916421a3a2634263ba4321303210b3a72163ba43213061203210b3a72163ba43324021402130b3a784934263ba43b64361436043603232a0b3a793a463a4ba43a043a031
private theorem box13229_11_gram19_checked : box13229_11_gram19.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box13229_11_gram19_run (by decide +kernel)

def box13229_11_gram17 : Tree 12 := .split 4 0x6194914393a44031 3 10 (-102759805052625) box13229_11_gram18 box13229_11_gram19
private theorem box13229_11_gram17_checked : box13229_11_gram17.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box13229_11_gram17_run box13229_11_gram17_left_eq box13229_11_gram17_right_eq box13229_11_gram18_checked box13229_11_gram19_checked

private def box13229_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram16_right.bind (run row13229Orientation.signs 9 0x4320426332a06340a23063a4a04360434031))).map Grid.toRows)
private def box13229_11_gram20_run0 : Option (Grid 12) := box13229_11_gram20_run0Rows.map Grid.ofRows
private theorem box13229_11_gram20_run0_eq : (box13229_11_gram16_right.bind (run row13229Orientation.signs 9 0x4320426332a06340a23063a4a04360434031)) = box13229_11_gram20_run0 := by decide +kernel

private theorem box13229_11_gram20_run : box13229_11_gram16_right.bind (run row13229Orientation.signs 9 0x4320426332a06340a23063a4a04360434031) = box13229_11_gram20_run0 :=
  box13229_11_gram20_run0_eq

def box13229_11_gram20 : Tree 12 := .close 9 0x4320426332a06340a23063a4a04360434031
private theorem box13229_11_gram20_checked : box13229_11_gram20.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box13229_11_gram20_run (by decide +kernel)

def box13229_11_gram16 : Tree 12 := .split 5 0xa031b3a763a4a083ba43 3 4 (45773955197495) box13229_11_gram17 box13229_11_gram20
private theorem box13229_11_gram16_checked : box13229_11_gram16.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box13229_11_gram16_run box13229_11_gram16_left_eq box13229_11_gram16_right_eq box13229_11_gram17_checked box13229_11_gram20_checked

private def box13229_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram15_right.bind (run row13229Orientation.signs 8 0x42a9a296429692a6a29692a6a230a031))).map Grid.toRows)
private def box13229_11_gram21_run0 : Option (Grid 12) := box13229_11_gram21_run0Rows.map Grid.ofRows
private theorem box13229_11_gram21_run0_eq : (box13229_11_gram15_right.bind (run row13229Orientation.signs 8 0x42a9a296429692a6a29692a6a230a031)) = box13229_11_gram21_run0 := by decide +kernel

private theorem box13229_11_gram21_run : box13229_11_gram15_right.bind (run row13229Orientation.signs 8 0x42a9a296429692a6a29692a6a230a031) = box13229_11_gram21_run0 :=
  box13229_11_gram21_run0_eq

private def box13229_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram21_run0 0 0 3 4 (45773955197495) false).map Grid.toRows)
private def box13229_11_gram21_left : Option (Grid 12) := box13229_11_gram21_leftRows.map Grid.ofRows
private theorem box13229_11_gram21_left_eq : splitChild? row13229Orientation.signs box13229_11_gram21_run0 0 0 3 4 (45773955197495) false = box13229_11_gram21_left := by decide +kernel

private def box13229_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram21_run0 0 0 3 4 (45773955197495) true).map Grid.toRows)
private def box13229_11_gram21_right : Option (Grid 12) := box13229_11_gram21_rightRows.map Grid.ofRows
private theorem box13229_11_gram21_right_eq : splitChild? row13229Orientation.signs box13229_11_gram21_run0 0 0 3 4 (45773955197495) true = box13229_11_gram21_right := by decide +kernel

private def box13229_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram21_left.bind (run row13229Orientation.signs 32 0xa261a231213061203210a194916421a3a26360436132603232a1a261a2316321213061203210a194916421636132603221306120321021a36032a261a2302130321021a3a263a03132402130a19491644263914361436043324093a463a44031))).map Grid.toRows)
private def box13229_11_gram22_run0 : Option (Grid 12) := box13229_11_gram22_run0Rows.map Grid.ofRows
private theorem box13229_11_gram22_run0_eq : (box13229_11_gram21_left.bind (run row13229Orientation.signs 32 0xa261a231213061203210a194916421a3a26360436132603232a1a261a2316321213061203210a194916421636132603221306120321021a36032a261a2302130321021a3a263a03132402130a19491644263914361436043324093a463a44031)) = box13229_11_gram22_run0 := by decide +kernel

private def box13229_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram22_run0.bind (run row13229Orientation.signs 16 0xa261a231213061203210a194916421a3a26360436132603232a1a261a2316321))).map Grid.toRows)
private def box13229_11_gram22_run32 : Option (Grid 12) := box13229_11_gram22_run32Rows.map Grid.ofRows
private theorem box13229_11_gram22_run32_eq : (box13229_11_gram22_run0.bind (run row13229Orientation.signs 16 0xa261a231213061203210a194916421a3a26360436132603232a1a261a2316321)) = box13229_11_gram22_run32 := by decide +kernel

private theorem box13229_11_gram22_run : box13229_11_gram21_left.bind (run row13229Orientation.signs 48 0xa261a231213061203210a194916421a3a26360436132603232a1a261a2316321213061203210a194916421636132603221306120321021a36032a261a2302130321021a3a263a03132402130a19491644263914361436043324093a463a44031) = box13229_11_gram22_run32 :=
  run_from_eq row13229Orientation.signs 32 16 0xa261a231213061203210a194916421a3a26360436132603232a1a261a2316321213061203210a194916421636132603221306120321021a36032a261a2302130321021a3a263a03132402130a19491644263914361436043324093a463a44031 box13229_11_gram22_run0_eq (box13229_11_gram22_run32_eq)

def box13229_11_gram22 : Tree 12 := .close 48 0xa261a231213061203210a194916421a3a26360436132603232a1a261a2316321213061203210a194916421636132603221306120321021a36032a261a2302130321021a3a263a03132402130a19491644263914361436043324093a463a44031
private theorem box13229_11_gram22_checked : box13229_11_gram22.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box13229_11_gram22_run (by decide +kernel)

private def box13229_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram21_right.bind (run row13229Orientation.signs 7 0x312032a62140a23063a4a0434031))).map Grid.toRows)
private def box13229_11_gram23_run0 : Option (Grid 12) := box13229_11_gram23_run0Rows.map Grid.ofRows
private theorem box13229_11_gram23_run0_eq : (box13229_11_gram21_right.bind (run row13229Orientation.signs 7 0x312032a62140a23063a4a0434031)) = box13229_11_gram23_run0 := by decide +kernel

private theorem box13229_11_gram23_run : box13229_11_gram21_right.bind (run row13229Orientation.signs 7 0x312032a62140a23063a4a0434031) = box13229_11_gram23_run0 :=
  box13229_11_gram23_run0_eq

def box13229_11_gram23 : Tree 12 := .close 7 0x312032a62140a23063a4a0434031
private theorem box13229_11_gram23_checked : box13229_11_gram23.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box13229_11_gram23_run (by decide +kernel)

def box13229_11_gram21 : Tree 12 := .split 8 0x42a9a296429692a6a29692a6a230a031 3 4 (45773955197495) box13229_11_gram22 box13229_11_gram23
private theorem box13229_11_gram21_checked : box13229_11_gram21.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box13229_11_gram21_run box13229_11_gram21_left_eq box13229_11_gram21_right_eq box13229_11_gram22_checked box13229_11_gram23_checked

def box13229_11_gram15 : Tree 12 := .split 1 0x6394 3 10 (-91722114388693) box13229_11_gram16 box13229_11_gram21
private theorem box13229_11_gram15_checked : box13229_11_gram15.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box13229_11_gram15_run box13229_11_gram15_left_eq box13229_11_gram15_right_eq box13229_11_gram16_checked box13229_11_gram21_checked

private def box13229_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram14_right.bind (run row13229Orientation.signs 3 0x63a4a0414031))).map Grid.toRows)
private def box13229_11_gram24_run0 : Option (Grid 12) := box13229_11_gram24_run0Rows.map Grid.ofRows
private theorem box13229_11_gram24_run0_eq : (box13229_11_gram14_right.bind (run row13229Orientation.signs 3 0x63a4a0414031)) = box13229_11_gram24_run0 := by decide +kernel

private theorem box13229_11_gram24_run : box13229_11_gram14_right.bind (run row13229Orientation.signs 3 0x63a4a0414031) = box13229_11_gram24_run0 :=
  box13229_11_gram24_run0_eq

private def box13229_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram24_run0 0 0 3 10 (-91722114388693) false).map Grid.toRows)
private def box13229_11_gram24_left : Option (Grid 12) := box13229_11_gram24_leftRows.map Grid.ofRows
private theorem box13229_11_gram24_left_eq : splitChild? row13229Orientation.signs box13229_11_gram24_run0 0 0 3 10 (-91722114388693) false = box13229_11_gram24_left := by decide +kernel

private def box13229_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram24_run0 0 0 3 10 (-91722114388693) true).map Grid.toRows)
private def box13229_11_gram24_right : Option (Grid 12) := box13229_11_gram24_rightRows.map Grid.ofRows
private theorem box13229_11_gram24_right_eq : splitChild? row13229Orientation.signs box13229_11_gram24_run0 0 0 3 10 (-91722114388693) true = box13229_11_gram24_right := by decide +kernel

private def box13229_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram24_left.bind (run row13229Orientation.signs 10 0x60a3a06460a363b9b3a7b6a493a463a4ba43a031))).map Grid.toRows)
private def box13229_11_gram25_run0 : Option (Grid 12) := box13229_11_gram25_run0Rows.map Grid.ofRows
private theorem box13229_11_gram25_run0_eq : (box13229_11_gram24_left.bind (run row13229Orientation.signs 10 0x60a3a06460a363b9b3a7b6a493a463a4ba43a031)) = box13229_11_gram25_run0 := by decide +kernel

private theorem box13229_11_gram25_run : box13229_11_gram24_left.bind (run row13229Orientation.signs 10 0x60a3a06460a363b9b3a7b6a493a463a4ba43a031) = box13229_11_gram25_run0 :=
  box13229_11_gram25_run0_eq

private def box13229_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram25_run0 0 0 3 4 (86329924782289) false).map Grid.toRows)
private def box13229_11_gram25_left : Option (Grid 12) := box13229_11_gram25_leftRows.map Grid.ofRows
private theorem box13229_11_gram25_left_eq : splitChild? row13229Orientation.signs box13229_11_gram25_run0 0 0 3 4 (86329924782289) false = box13229_11_gram25_left := by decide +kernel

private def box13229_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_11_gram25_run0 0 0 3 4 (86329924782289) true).map Grid.toRows)
private def box13229_11_gram25_right : Option (Grid 12) := box13229_11_gram25_rightRows.map Grid.ofRows
private theorem box13229_11_gram25_right_eq : splitChild? row13229Orientation.signs box13229_11_gram25_run0 0 0 3 4 (86329924782289) true = box13229_11_gram25_right := by decide +kernel

private def box13229_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram25_left.bind (run row13229Orientation.signs 4 0x6340639460434031))).map Grid.toRows)
private def box13229_11_gram26_run0 : Option (Grid 12) := box13229_11_gram26_run0Rows.map Grid.ofRows
private theorem box13229_11_gram26_run0_eq : (box13229_11_gram25_left.bind (run row13229Orientation.signs 4 0x6340639460434031)) = box13229_11_gram26_run0 := by decide +kernel

private theorem box13229_11_gram26_run : box13229_11_gram25_left.bind (run row13229Orientation.signs 4 0x6340639460434031) = box13229_11_gram26_run0 :=
  box13229_11_gram26_run0_eq

def box13229_11_gram26 : Tree 12 := .close 4 0x6340639460434031
private theorem box13229_11_gram26_checked : box13229_11_gram26.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box13229_11_gram26_run (by decide +kernel)

private def box13229_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram25_right.bind (run row13229Orientation.signs 5 0xa3606340a06460434031))).map Grid.toRows)
private def box13229_11_gram27_run0 : Option (Grid 12) := box13229_11_gram27_run0Rows.map Grid.ofRows
private theorem box13229_11_gram27_run0_eq : (box13229_11_gram25_right.bind (run row13229Orientation.signs 5 0xa3606340a06460434031)) = box13229_11_gram27_run0 := by decide +kernel

private theorem box13229_11_gram27_run : box13229_11_gram25_right.bind (run row13229Orientation.signs 5 0xa3606340a06460434031) = box13229_11_gram27_run0 :=
  box13229_11_gram27_run0_eq

def box13229_11_gram27 : Tree 12 := .close 5 0xa3606340a06460434031
private theorem box13229_11_gram27_checked : box13229_11_gram27.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box13229_11_gram27_run (by decide +kernel)

def box13229_11_gram25 : Tree 12 := .split 10 0x60a3a06460a363b9b3a7b6a493a463a4ba43a031 3 4 (86329924782289) box13229_11_gram26 box13229_11_gram27
private theorem box13229_11_gram25_checked : box13229_11_gram25.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box13229_11_gram25_run box13229_11_gram25_left_eq box13229_11_gram25_right_eq box13229_11_gram26_checked box13229_11_gram27_checked

private def box13229_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram24_right.bind (run row13229Orientation.signs 17 0x6042423121304210321060a3a04321402130432042a9429692a6a29692a6a230a031))).map Grid.toRows)
private def box13229_11_gram28_run0 : Option (Grid 12) := box13229_11_gram28_run0Rows.map Grid.ofRows
private theorem box13229_11_gram28_run0_eq : (box13229_11_gram24_right.bind (run row13229Orientation.signs 17 0x6042423121304210321060a3a04321402130432042a9429692a6a29692a6a230a031)) = box13229_11_gram28_run0 := by decide +kernel

private theorem box13229_11_gram28_run : box13229_11_gram24_right.bind (run row13229Orientation.signs 17 0x6042423121304210321060a3a04321402130432042a9429692a6a29692a6a230a031) = box13229_11_gram28_run0 :=
  box13229_11_gram28_run0_eq

def box13229_11_gram28 : Tree 12 := .close 17 0x6042423121304210321060a3a04321402130432042a9429692a6a29692a6a230a031
private theorem box13229_11_gram28_checked : box13229_11_gram28.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box13229_11_gram28_run (by decide +kernel)

def box13229_11_gram24 : Tree 12 := .split 3 0x63a4a0414031 3 10 (-91722114388693) box13229_11_gram25 box13229_11_gram28
private theorem box13229_11_gram24_checked : box13229_11_gram24.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box13229_11_gram24_run box13229_11_gram24_left_eq box13229_11_gram24_right_eq box13229_11_gram25_checked box13229_11_gram28_checked

def box13229_11_gram14 : Tree 12 := .split 1 0xa083 3 4 (66051939989892) box13229_11_gram15 box13229_11_gram24
private theorem box13229_11_gram14_checked : box13229_11_gram14.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box13229_11_gram14_run box13229_11_gram14_left_eq box13229_11_gram14_right_eq box13229_11_gram15_checked box13229_11_gram24_checked

private def box13229_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram13_right.bind (run row13229Orientation.signs 24 0xa261a2312130321021a661a4619491a2a13232a1a23121303210a29621a3324042a992a6a29692a6a230a031a08181a3))).map Grid.toRows)
private def box13229_11_gram29_run0 : Option (Grid 12) := box13229_11_gram29_run0Rows.map Grid.ofRows
private theorem box13229_11_gram29_run0_eq : (box13229_11_gram13_right.bind (run row13229Orientation.signs 24 0xa261a2312130321021a661a4619491a2a13232a1a23121303210a29621a3324042a992a6a29692a6a230a031a08181a3)) = box13229_11_gram29_run0 := by decide +kernel

private theorem box13229_11_gram29_run : box13229_11_gram13_right.bind (run row13229Orientation.signs 24 0xa261a2312130321021a661a4619491a2a13232a1a23121303210a29621a3324042a992a6a29692a6a230a031a08181a3) = box13229_11_gram29_run0 :=
  box13229_11_gram29_run0_eq

def box13229_11_gram29 : Tree 12 := .close 24 0xa261a2312130321021a661a4619491a2a13232a1a23121303210a29621a3324042a992a6a29692a6a230a031a08181a3
private theorem box13229_11_gram29_checked : box13229_11_gram29.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box13229_11_gram29_run (by decide +kernel)

def box13229_11_gram13 : Tree 12 := .split 1 0x4031 3 10 (-69646733060828) box13229_11_gram14 box13229_11_gram29
private theorem box13229_11_gram13_checked : box13229_11_gram13.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box13229_11_gram13_run box13229_11_gram13_left_eq box13229_11_gram13_right_eq box13229_11_gram14_checked box13229_11_gram29_checked

private def box13229_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_11_gram12_right.bind (run row13229Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13229_11_gram30_run0 : Option (Grid 12) := box13229_11_gram30_run0Rows.map Grid.ofRows
private theorem box13229_11_gram30_run0_eq : (box13229_11_gram12_right.bind (run row13229Orientation.signs 1 0x3041)) = box13229_11_gram30_run0 := by decide +kernel

private theorem box13229_11_gram30_run : box13229_11_gram12_right.bind (run row13229Orientation.signs 1 0x3041) = box13229_11_gram30_run0 :=
  box13229_11_gram30_run0_eq

def box13229_11_gram30 : Tree 12 := .close 1 0x3041
private theorem box13229_11_gram30_checked : box13229_11_gram30.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box13229_11_gram30_run (by decide +kernel)

def box13229_11_gram12 : Tree 12 := .split 0 0x0 3 4 (106607909574686) box13229_11_gram13 box13229_11_gram30
private theorem box13229_11_gram12_checked : box13229_11_gram12.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box13229_11_gram12_run box13229_11_gram12_left_eq box13229_11_gram12_right_eq box13229_11_gram13_checked box13229_11_gram30_checked

def box13229_11_gram0 : Tree 12 := .split 13 0x4296a296321092a6a2962130321092a6a29692a661a4b694a083 3 10 (-113797495716557) box13229_11_gram1 box13229_11_gram12
private theorem box13229_11_gram0_checked : box13229_11_gram0.checkToFrom row13229Orientation.signs (fun _ => false) box13229_11_start = true :=
  Tree.checkToFrom_split_eq box13229_11_gram0_run box13229_11_gram0_left_eq box13229_11_gram0_right_eq box13229_11_gram1_checked box13229_11_gram12_checked

def box13229_11 : CoherenceTree 12 := .box box13229_11_gram0

theorem box13229_11_checked : box13229_11.withAngles row13229Pattern row13229Orientation.signs row13229Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13229Pattern) (s := row13229Orientation.signs) (cuts := row13229Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box13229_11_gram0)
    box13229_11_start_eq box13229_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
