module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box07.Bounds

/-! # Gram checks for row 10541 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10541_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram0_left.bind (run row10541Orientation.signs 5 0x40314310403143804031))).map Grid.toRows)
private def box10541_7_gram1_run0 : Option (Grid 12) := box10541_7_gram1_run0Rows.map Grid.ofRows
private theorem box10541_7_gram1_run0_eq : (box10541_7_gram0_left.bind (run row10541Orientation.signs 5 0x40314310403143804031)) = box10541_7_gram1_run0 := by decide +kernel

private theorem box10541_7_gram1_run : box10541_7_gram0_left.bind (run row10541Orientation.signs 5 0x40314310403143804031) = box10541_7_gram1_run0 :=
  box10541_7_gram1_run0_eq

private def box10541_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram1_run0 0 0 4 6 (-113944985933378) false).map Grid.toRows)
private def box10541_7_gram1_left : Option (Grid 12) := box10541_7_gram1_leftRows.map Grid.ofRows
private theorem box10541_7_gram1_left_eq : splitChild? row10541Orientation.signs box10541_7_gram1_run0 0 0 4 6 (-113944985933378) false = box10541_7_gram1_left := by decide +kernel

private def box10541_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram1_run0 0 0 4 6 (-113944985933378) true).map Grid.toRows)
private def box10541_7_gram1_right : Option (Grid 12) := box10541_7_gram1_rightRows.map Grid.ofRows
private theorem box10541_7_gram1_right_eq : splitChild? row10541Orientation.signs box10541_7_gram1_run0 0 0 4 6 (-113944985933378) true = box10541_7_gram1_right := by decide +kernel

private theorem box10541_7_gram2_run : box10541_7_gram1_left.bind (run row10541Orientation.signs 0 0x0) = box10541_7_gram1_left :=
  run_from_zero row10541Orientation.signs 0 box10541_7_gram1_left

private def box10541_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram1_left 0 0 3 4 (93671216558097) false).map Grid.toRows)
private def box10541_7_gram2_left : Option (Grid 12) := box10541_7_gram2_leftRows.map Grid.ofRows
private theorem box10541_7_gram2_left_eq : splitChild? row10541Orientation.signs box10541_7_gram1_left 0 0 3 4 (93671216558097) false = box10541_7_gram2_left := by decide +kernel

private def box10541_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram1_left 0 0 3 4 (93671216558097) true).map Grid.toRows)
private def box10541_7_gram2_right : Option (Grid 12) := box10541_7_gram2_rightRows.map Grid.ofRows
private theorem box10541_7_gram2_right_eq : splitChild? row10541Orientation.signs box10541_7_gram1_left 0 0 3 4 (93671216558097) true = box10541_7_gram2_right := by decide +kernel

private def box10541_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram2_left.bind (run row10541Orientation.signs 13 0x4031438080314031438081434031438040314380934190414031))).map Grid.toRows)
private def box10541_7_gram3_run0 : Option (Grid 12) := box10541_7_gram3_run0Rows.map Grid.ofRows
private theorem box10541_7_gram3_run0_eq : (box10541_7_gram2_left.bind (run row10541Orientation.signs 13 0x4031438080314031438081434031438040314380934190414031)) = box10541_7_gram3_run0 := by decide +kernel

private theorem box10541_7_gram3_run : box10541_7_gram2_left.bind (run row10541Orientation.signs 13 0x4031438080314031438081434031438040314380934190414031) = box10541_7_gram3_run0 :=
  box10541_7_gram3_run0_eq

private def box10541_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram3_run0 0 0 3 6 (67545793703079) false).map Grid.toRows)
private def box10541_7_gram3_left : Option (Grid 12) := box10541_7_gram3_leftRows.map Grid.ofRows
private theorem box10541_7_gram3_left_eq : splitChild? row10541Orientation.signs box10541_7_gram3_run0 0 0 3 6 (67545793703079) false = box10541_7_gram3_left := by decide +kernel

private def box10541_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram3_run0 0 0 3 6 (67545793703079) true).map Grid.toRows)
private def box10541_7_gram3_right : Option (Grid 12) := box10541_7_gram3_rightRows.map Grid.ofRows
private theorem box10541_7_gram3_right_eq : splitChild? row10541Orientation.signs box10541_7_gram3_run0 0 0 3 6 (67545793703079) true = box10541_7_gram3_right := by decide +kernel

private def box10541_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram3_left.bind (run row10541Orientation.signs 2 0x61736032))).map Grid.toRows)
private def box10541_7_gram4_run0 : Option (Grid 12) := box10541_7_gram4_run0Rows.map Grid.ofRows
private theorem box10541_7_gram4_run0_eq : (box10541_7_gram3_left.bind (run row10541Orientation.signs 2 0x61736032)) = box10541_7_gram4_run0 := by decide +kernel

private theorem box10541_7_gram4_run : box10541_7_gram3_left.bind (run row10541Orientation.signs 2 0x61736032) = box10541_7_gram4_run0 :=
  box10541_7_gram4_run0_eq

private def box10541_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram4_run0 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box10541_7_gram4_left : Option (Grid 12) := box10541_7_gram4_leftRows.map Grid.ofRows
private theorem box10541_7_gram4_left_eq : splitChild? row10541Orientation.signs box10541_7_gram4_run0 0 0 4 6 (-160344178163677) false = box10541_7_gram4_left := by decide +kernel

private def box10541_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram4_run0 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box10541_7_gram4_right : Option (Grid 12) := box10541_7_gram4_rightRows.map Grid.ofRows
private theorem box10541_7_gram4_right_eq : splitChild? row10541Orientation.signs box10541_7_gram4_run0 0 0 4 6 (-160344178163677) true = box10541_7_gram4_right := by decide +kernel

private def box10541_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram4_left.bind (run row10541Orientation.signs 4 0x869498a4a964a694))).map Grid.toRows)
private def box10541_7_gram5_run0 : Option (Grid 12) := box10541_7_gram5_run0Rows.map Grid.ofRows
private theorem box10541_7_gram5_run0_eq : (box10541_7_gram4_left.bind (run row10541Orientation.signs 4 0x869498a4a964a694)) = box10541_7_gram5_run0 := by decide +kernel

private theorem box10541_7_gram5_run : box10541_7_gram4_left.bind (run row10541Orientation.signs 4 0x869498a4a964a694) = box10541_7_gram5_run0 :=
  box10541_7_gram5_run0_eq

private def box10541_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram5_run0 0 0 3 6 (44346197587929) false).map Grid.toRows)
private def box10541_7_gram5_left : Option (Grid 12) := box10541_7_gram5_leftRows.map Grid.ofRows
private theorem box10541_7_gram5_left_eq : splitChild? row10541Orientation.signs box10541_7_gram5_run0 0 0 3 6 (44346197587929) false = box10541_7_gram5_left := by decide +kernel

private def box10541_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram5_run0 0 0 3 6 (44346197587929) true).map Grid.toRows)
private def box10541_7_gram5_right : Option (Grid 12) := box10541_7_gram5_rightRows.map Grid.ofRows
private theorem box10541_7_gram5_right_eq : splitChild? row10541Orientation.signs box10541_7_gram5_run0 0 0 3 6 (44346197587929) true = box10541_7_gram5_right := by decide +kernel

private def box10541_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram5_left.bind (run row10541Orientation.signs 28 0x9062923192632163324093769084976442633260743042767263604360314031326061304396937697646031743061306183867370636043))).map Grid.toRows)
private def box10541_7_gram6_run0 : Option (Grid 12) := box10541_7_gram6_run0Rows.map Grid.ofRows
private theorem box10541_7_gram6_run0_eq : (box10541_7_gram5_left.bind (run row10541Orientation.signs 28 0x9062923192632163324093769084976442633260743042767263604360314031326061304396937697646031743061306183867370636043)) = box10541_7_gram6_run0 := by decide +kernel

private theorem box10541_7_gram6_run : box10541_7_gram5_left.bind (run row10541Orientation.signs 28 0x9062923192632163324093769084976442633260743042767263604360314031326061304396937697646031743061306183867370636043) = box10541_7_gram6_run0 :=
  box10541_7_gram6_run0_eq

def box10541_7_gram6 : Tree 12 := .close 28 0x9062923192632163324093769084976442633260743042767263604360314031326061304396937697646031743061306183867370636043
private theorem box10541_7_gram6_checked : box10541_7_gram6.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box10541_7_gram6_run (by decide +kernel)

private def box10541_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram5_right.bind (run row10541Orientation.signs 3 0x743061838673))).map Grid.toRows)
private def box10541_7_gram7_run0 : Option (Grid 12) := box10541_7_gram7_run0Rows.map Grid.ofRows
private theorem box10541_7_gram7_run0_eq : (box10541_7_gram5_right.bind (run row10541Orientation.signs 3 0x743061838673)) = box10541_7_gram7_run0 := by decide +kernel

private theorem box10541_7_gram7_run : box10541_7_gram5_right.bind (run row10541Orientation.signs 3 0x743061838673) = box10541_7_gram7_run0 :=
  box10541_7_gram7_run0_eq

private def box10541_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram7_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box10541_7_gram7_left : Option (Grid 12) := box10541_7_gram7_leftRows.map Grid.ofRows
private theorem box10541_7_gram7_left_eq : splitChild? row10541Orientation.signs box10541_7_gram7_run0 0 0 4 6 (-183543774278827) false = box10541_7_gram7_left := by decide +kernel

private def box10541_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram7_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box10541_7_gram7_right : Option (Grid 12) := box10541_7_gram7_rightRows.map Grid.ofRows
private theorem box10541_7_gram7_right_eq : splitChild? row10541Orientation.signs box10541_7_gram7_run0 0 0 4 6 (-183543774278827) true = box10541_7_gram7_right := by decide +kernel

private def box10541_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram7_left.bind (run row10541Orientation.signs 12 0x93849364936198314396937661a4a194a96497647496a694))).map Grid.toRows)
private def box10541_7_gram8_run0 : Option (Grid 12) := box10541_7_gram8_run0Rows.map Grid.ofRows
private theorem box10541_7_gram8_run0_eq : (box10541_7_gram7_left.bind (run row10541Orientation.signs 12 0x93849364936198314396937661a4a194a96497647496a694)) = box10541_7_gram8_run0 := by decide +kernel

private theorem box10541_7_gram8_run : box10541_7_gram7_left.bind (run row10541Orientation.signs 12 0x93849364936198314396937661a4a194a96497647496a694) = box10541_7_gram8_run0 :=
  box10541_7_gram8_run0_eq

def box10541_7_gram8 : Tree 12 := .close 12 0x93849364936198314396937661a4a194a96497647496a694
private theorem box10541_7_gram8_checked : box10541_7_gram8.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box10541_7_gram8_run (by decide +kernel)

private def box10541_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram7_right.bind (run row10541Orientation.signs 7 0x81646183863161a48694a194a964))).map Grid.toRows)
private def box10541_7_gram9_run0 : Option (Grid 12) := box10541_7_gram9_run0Rows.map Grid.ofRows
private theorem box10541_7_gram9_run0_eq : (box10541_7_gram7_right.bind (run row10541Orientation.signs 7 0x81646183863161a48694a194a964)) = box10541_7_gram9_run0 := by decide +kernel

private theorem box10541_7_gram9_run : box10541_7_gram7_right.bind (run row10541Orientation.signs 7 0x81646183863161a48694a194a964) = box10541_7_gram9_run0 :=
  box10541_7_gram9_run0_eq

def box10541_7_gram9 : Tree 12 := .close 7 0x81646183863161a48694a194a964
private theorem box10541_7_gram9_checked : box10541_7_gram9.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box10541_7_gram9_run (by decide +kernel)

def box10541_7_gram7 : Tree 12 := .split 3 0x743061838673 4 6 (-183543774278827) box10541_7_gram8 box10541_7_gram9
private theorem box10541_7_gram7_checked : box10541_7_gram7.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box10541_7_gram7_run box10541_7_gram7_left_eq box10541_7_gram7_right_eq box10541_7_gram8_checked box10541_7_gram9_checked

def box10541_7_gram5 : Tree 12 := .split 4 0x869498a4a964a694 3 6 (44346197587929) box10541_7_gram6 box10541_7_gram7
private theorem box10541_7_gram5_checked : box10541_7_gram5.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box10541_7_gram5_run box10541_7_gram5_left_eq box10541_7_gram5_right_eq box10541_7_gram6_checked box10541_7_gram7_checked

private def box10541_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram4_right.bind (run row10541Orientation.signs 32 0x72a8726342638231324021404210213042633240421021308273324042633240421042767263324021304276726332404210427672633240213042104276726332602130976460323260743070636043))).map Grid.toRows)
private def box10541_7_gram10_run0 : Option (Grid 12) := box10541_7_gram10_run0Rows.map Grid.ofRows
private theorem box10541_7_gram10_run0_eq : (box10541_7_gram4_right.bind (run row10541Orientation.signs 32 0x72a8726342638231324021404210213042633240421021308273324042633240421042767263324021304276726332404210427672633240213042104276726332602130976460323260743070636043)) = box10541_7_gram10_run0 := by decide +kernel

private def box10541_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram10_run0.bind (run row10541Orientation.signs 8 0x72a87263426382313240214042102130))).map Grid.toRows)
private def box10541_7_gram10_run32 : Option (Grid 12) := box10541_7_gram10_run32Rows.map Grid.ofRows
private theorem box10541_7_gram10_run32_eq : (box10541_7_gram10_run0.bind (run row10541Orientation.signs 8 0x72a87263426382313240214042102130)) = box10541_7_gram10_run32 := by decide +kernel

private theorem box10541_7_gram10_run : box10541_7_gram4_right.bind (run row10541Orientation.signs 40 0x72a8726342638231324021404210213042633240421021308273324042633240421042767263324021304276726332404210427672633240213042104276726332602130976460323260743070636043) = box10541_7_gram10_run32 :=
  run_from_eq row10541Orientation.signs 32 8 0x72a8726342638231324021404210213042633240421021308273324042633240421042767263324021304276726332404210427672633240213042104276726332602130976460323260743070636043 box10541_7_gram10_run0_eq (box10541_7_gram10_run32_eq)

private def box10541_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram10_run32 0 0 3 6 (44346197587929) false).map Grid.toRows)
private def box10541_7_gram10_left : Option (Grid 12) := box10541_7_gram10_leftRows.map Grid.ofRows
private theorem box10541_7_gram10_left_eq : splitChild? row10541Orientation.signs box10541_7_gram10_run32 0 0 3 6 (44346197587929) false = box10541_7_gram10_left := by decide +kernel

private def box10541_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram10_run32 0 0 3 6 (44346197587929) true).map Grid.toRows)
private def box10541_7_gram10_right : Option (Grid 12) := box10541_7_gram10_rightRows.map Grid.ofRows
private theorem box10541_7_gram10_right_eq : splitChild? row10541Orientation.signs box10541_7_gram10_run32 0 0 3 6 (44346197587929) true = box10541_7_gram10_right := by decide +kernel

private def box10541_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram10_left.bind (run row10541Orientation.signs 9 0x906390436043936290626032927121402130))).map Grid.toRows)
private def box10541_7_gram11_run0 : Option (Grid 12) := box10541_7_gram11_run0Rows.map Grid.ofRows
private theorem box10541_7_gram11_run0_eq : (box10541_7_gram10_left.bind (run row10541Orientation.signs 9 0x906390436043936290626032927121402130)) = box10541_7_gram11_run0 := by decide +kernel

private theorem box10541_7_gram11_run : box10541_7_gram10_left.bind (run row10541Orientation.signs 9 0x906390436043936290626032927121402130) = box10541_7_gram11_run0 :=
  box10541_7_gram11_run0_eq

def box10541_7_gram11 : Tree 12 := .close 9 0x906390436043936290626032927121402130
private theorem box10541_7_gram11_checked : box10541_7_gram11.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box10541_7_gram11_run (by decide +kernel)

private def box10541_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram10_right.bind (run row10541Orientation.signs 5 0x92639362927121402130))).map Grid.toRows)
private def box10541_7_gram12_run0 : Option (Grid 12) := box10541_7_gram12_run0Rows.map Grid.ofRows
private theorem box10541_7_gram12_run0_eq : (box10541_7_gram10_right.bind (run row10541Orientation.signs 5 0x92639362927121402130)) = box10541_7_gram12_run0 := by decide +kernel

private theorem box10541_7_gram12_run : box10541_7_gram10_right.bind (run row10541Orientation.signs 5 0x92639362927121402130) = box10541_7_gram12_run0 :=
  box10541_7_gram12_run0_eq

def box10541_7_gram12 : Tree 12 := .close 5 0x92639362927121402130
private theorem box10541_7_gram12_checked : box10541_7_gram12.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box10541_7_gram12_run (by decide +kernel)

def box10541_7_gram10 : Tree 12 := .split 40 0x72a8726342638231324021404210213042633240421021308273324042633240421042767263324021304276726332404210427672633240213042104276726332602130976460323260743070636043 3 6 (44346197587929) box10541_7_gram11 box10541_7_gram12
private theorem box10541_7_gram10_checked : box10541_7_gram10.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box10541_7_gram10_run box10541_7_gram10_left_eq box10541_7_gram10_right_eq box10541_7_gram11_checked box10541_7_gram12_checked

def box10541_7_gram4 : Tree 12 := .split 2 0x61736032 4 6 (-160344178163677) box10541_7_gram5 box10541_7_gram10
private theorem box10541_7_gram4_checked : box10541_7_gram4.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box10541_7_gram4_run box10541_7_gram4_left_eq box10541_7_gram4_right_eq box10541_7_gram5_checked box10541_7_gram10_checked

private theorem box10541_7_gram13_run : box10541_7_gram3_right.bind (run row10541Orientation.signs 0 0x0) = box10541_7_gram3_right :=
  run_from_zero row10541Orientation.signs 0 box10541_7_gram3_right

private def box10541_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram3_right 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box10541_7_gram13_left : Option (Grid 12) := box10541_7_gram13_leftRows.map Grid.ofRows
private theorem box10541_7_gram13_left_eq : splitChild? row10541Orientation.signs box10541_7_gram3_right 0 0 4 6 (-160344178163677) false = box10541_7_gram13_left := by decide +kernel

private def box10541_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram3_right 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box10541_7_gram13_right : Option (Grid 12) := box10541_7_gram13_rightRows.map Grid.ofRows
private theorem box10541_7_gram13_right_eq : splitChild? row10541Orientation.signs box10541_7_gram3_right 0 0 4 6 (-160344178163677) true = box10541_7_gram13_right := by decide +kernel

private def box10541_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram13_left.bind (run row10541Orientation.signs 2 0x7496a694))).map Grid.toRows)
private def box10541_7_gram14_run0 : Option (Grid 12) := box10541_7_gram14_run0Rows.map Grid.ofRows
private theorem box10541_7_gram14_run0_eq : (box10541_7_gram13_left.bind (run row10541Orientation.signs 2 0x7496a694)) = box10541_7_gram14_run0 := by decide +kernel

private theorem box10541_7_gram14_run : box10541_7_gram13_left.bind (run row10541Orientation.signs 2 0x7496a694) = box10541_7_gram14_run0 :=
  box10541_7_gram14_run0_eq

private def box10541_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram14_run0 0 0 3 6 (90745389818228) false).map Grid.toRows)
private def box10541_7_gram14_left : Option (Grid 12) := box10541_7_gram14_leftRows.map Grid.ofRows
private theorem box10541_7_gram14_left_eq : splitChild? row10541Orientation.signs box10541_7_gram14_run0 0 0 3 6 (90745389818228) false = box10541_7_gram14_left := by decide +kernel

private def box10541_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram14_run0 0 0 3 6 (90745389818228) true).map Grid.toRows)
private def box10541_7_gram14_right : Option (Grid 12) := box10541_7_gram14_rightRows.map Grid.ofRows
private theorem box10541_7_gram14_right_eq : splitChild? row10541Orientation.signs box10541_7_gram14_run0 0 0 3 6 (90745389818228) true = box10541_7_gram14_right := by decide +kernel

private def box10541_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram14_left.bind (run row10541Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box10541_7_gram15_run0 : Option (Grid 12) := box10541_7_gram15_run0Rows.map Grid.ofRows
private theorem box10541_7_gram15_run0_eq : (box10541_7_gram14_left.bind (run row10541Orientation.signs 2 0x86737263)) = box10541_7_gram15_run0 := by decide +kernel

private theorem box10541_7_gram15_run : box10541_7_gram14_left.bind (run row10541Orientation.signs 2 0x86737263) = box10541_7_gram15_run0 :=
  box10541_7_gram15_run0_eq

private def box10541_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram15_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box10541_7_gram15_left : Option (Grid 12) := box10541_7_gram15_leftRows.map Grid.ofRows
private theorem box10541_7_gram15_left_eq : splitChild? row10541Orientation.signs box10541_7_gram15_run0 0 0 4 6 (-183543774278827) false = box10541_7_gram15_left := by decide +kernel

private def box10541_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram15_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box10541_7_gram15_right : Option (Grid 12) := box10541_7_gram15_rightRows.map Grid.ofRows
private theorem box10541_7_gram15_right_eq : splitChild? row10541Orientation.signs box10541_7_gram15_run0 0 0 4 6 (-183543774278827) true = box10541_7_gram15_right := by decide +kernel

private def box10541_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram15_left.bind (run row10541Orientation.signs 21 0x9062603292312130329690849243936298313240429693769271976161a4a194a96497647496a6946194))).map Grid.toRows)
private def box10541_7_gram16_run0 : Option (Grid 12) := box10541_7_gram16_run0Rows.map Grid.ofRows
private theorem box10541_7_gram16_run0_eq : (box10541_7_gram15_left.bind (run row10541Orientation.signs 21 0x9062603292312130329690849243936298313240429693769271976161a4a194a96497647496a6946194)) = box10541_7_gram16_run0 := by decide +kernel

private theorem box10541_7_gram16_run : box10541_7_gram15_left.bind (run row10541Orientation.signs 21 0x9062603292312130329690849243936298313240429693769271976161a4a194a96497647496a6946194) = box10541_7_gram16_run0 :=
  box10541_7_gram16_run0_eq

def box10541_7_gram16 : Tree 12 := .close 21 0x9062603292312130329690849243936298313240429693769271976161a4a194a96497647496a6946194
private theorem box10541_7_gram16_checked : box10541_7_gram16.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box10541_7_gram16_run (by decide +kernel)

private def box10541_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram15_right.bind (run row10541Orientation.signs 24 0x80949062927197617261603198a06183906292712130869497647263a04132607430613098a461a4a194a96470636043))).map Grid.toRows)
private def box10541_7_gram17_run0 : Option (Grid 12) := box10541_7_gram17_run0Rows.map Grid.ofRows
private theorem box10541_7_gram17_run0_eq : (box10541_7_gram15_right.bind (run row10541Orientation.signs 24 0x80949062927197617261603198a06183906292712130869497647263a04132607430613098a461a4a194a96470636043)) = box10541_7_gram17_run0 := by decide +kernel

private theorem box10541_7_gram17_run : box10541_7_gram15_right.bind (run row10541Orientation.signs 24 0x80949062927197617261603198a06183906292712130869497647263a04132607430613098a461a4a194a96470636043) = box10541_7_gram17_run0 :=
  box10541_7_gram17_run0_eq

def box10541_7_gram17 : Tree 12 := .close 24 0x80949062927197617261603198a06183906292712130869497647263a04132607430613098a461a4a194a96470636043
private theorem box10541_7_gram17_checked : box10541_7_gram17.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box10541_7_gram17_run (by decide +kernel)

def box10541_7_gram15 : Tree 12 := .split 2 0x86737263 4 6 (-183543774278827) box10541_7_gram16 box10541_7_gram17
private theorem box10541_7_gram15_checked : box10541_7_gram15.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box10541_7_gram15_run box10541_7_gram15_left_eq box10541_7_gram15_right_eq box10541_7_gram16_checked box10541_7_gram17_checked

private def box10541_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram14_right.bind (run row10541Orientation.signs 2 0x74307263))).map Grid.toRows)
private def box10541_7_gram18_run0 : Option (Grid 12) := box10541_7_gram18_run0Rows.map Grid.ofRows
private theorem box10541_7_gram18_run0_eq : (box10541_7_gram14_right.bind (run row10541Orientation.signs 2 0x74307263)) = box10541_7_gram18_run0 := by decide +kernel

private theorem box10541_7_gram18_run : box10541_7_gram14_right.bind (run row10541Orientation.signs 2 0x74307263) = box10541_7_gram18_run0 :=
  box10541_7_gram18_run0_eq

private def box10541_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram18_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box10541_7_gram18_left : Option (Grid 12) := box10541_7_gram18_leftRows.map Grid.ofRows
private theorem box10541_7_gram18_left_eq : splitChild? row10541Orientation.signs box10541_7_gram18_run0 0 0 4 6 (-183543774278827) false = box10541_7_gram18_left := by decide +kernel

private def box10541_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram18_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box10541_7_gram18_right : Option (Grid 12) := box10541_7_gram18_rightRows.map Grid.ofRows
private theorem box10541_7_gram18_right_eq : splitChild? row10541Orientation.signs box10541_7_gram18_run0 0 0 4 6 (-183543774278827) true = box10541_7_gram18_right := by decide +kernel

private def box10541_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram18_left.bind (run row10541Orientation.signs 22 0x3190931093629062603292713240213032104296219690849271976198a461a4a194a96497647496a6946194))).map Grid.toRows)
private def box10541_7_gram19_run0 : Option (Grid 12) := box10541_7_gram19_run0Rows.map Grid.ofRows
private theorem box10541_7_gram19_run0_eq : (box10541_7_gram18_left.bind (run row10541Orientation.signs 22 0x3190931093629062603292713240213032104296219690849271976198a461a4a194a96497647496a6946194)) = box10541_7_gram19_run0 := by decide +kernel

private theorem box10541_7_gram19_run : box10541_7_gram18_left.bind (run row10541Orientation.signs 22 0x3190931093629062603292713240213032104296219690849271976198a461a4a194a96497647496a6946194) = box10541_7_gram19_run0 :=
  box10541_7_gram19_run0_eq

def box10541_7_gram19 : Tree 12 := .close 22 0x3190931093629062603292713240213032104296219690849271976198a461a4a194a96497647496a6946194
private theorem box10541_7_gram19_checked : box10541_7_gram19.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box10541_7_gram19_run (by decide +kernel)

private def box10541_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram18_right.bind (run row10541Orientation.signs 16 0x319091309362906292712130726360436032324042969084927198a4a9649764))).map Grid.toRows)
private def box10541_7_gram20_run0 : Option (Grid 12) := box10541_7_gram20_run0Rows.map Grid.ofRows
private theorem box10541_7_gram20_run0_eq : (box10541_7_gram18_right.bind (run row10541Orientation.signs 16 0x319091309362906292712130726360436032324042969084927198a4a9649764)) = box10541_7_gram20_run0 := by decide +kernel

private theorem box10541_7_gram20_run : box10541_7_gram18_right.bind (run row10541Orientation.signs 16 0x319091309362906292712130726360436032324042969084927198a4a9649764) = box10541_7_gram20_run0 :=
  box10541_7_gram20_run0_eq

def box10541_7_gram20 : Tree 12 := .close 16 0x319091309362906292712130726360436032324042969084927198a4a9649764
private theorem box10541_7_gram20_checked : box10541_7_gram20.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box10541_7_gram20_run (by decide +kernel)

def box10541_7_gram18 : Tree 12 := .split 2 0x74307263 4 6 (-183543774278827) box10541_7_gram19 box10541_7_gram20
private theorem box10541_7_gram18_checked : box10541_7_gram18.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box10541_7_gram18_run box10541_7_gram18_left_eq box10541_7_gram18_right_eq box10541_7_gram19_checked box10541_7_gram20_checked

def box10541_7_gram14 : Tree 12 := .split 2 0x7496a694 3 6 (90745389818228) box10541_7_gram15 box10541_7_gram18
private theorem box10541_7_gram14_checked : box10541_7_gram14.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box10541_7_gram14_run box10541_7_gram14_left_eq box10541_7_gram14_right_eq box10541_7_gram15_checked box10541_7_gram18_checked

private theorem box10541_7_gram21_run : box10541_7_gram13_right.bind (run row10541Orientation.signs 0 0x0) = box10541_7_gram13_right :=
  run_from_zero row10541Orientation.signs 0 box10541_7_gram13_right

private def box10541_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram13_right 0 0 3 6 (90745389818228) false).map Grid.toRows)
private def box10541_7_gram21_left : Option (Grid 12) := box10541_7_gram21_leftRows.map Grid.ofRows
private theorem box10541_7_gram21_left_eq : splitChild? row10541Orientation.signs box10541_7_gram13_right 0 0 3 6 (90745389818228) false = box10541_7_gram21_left := by decide +kernel

private def box10541_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram13_right 0 0 3 6 (90745389818228) true).map Grid.toRows)
private def box10541_7_gram21_right : Option (Grid 12) := box10541_7_gram21_rightRows.map Grid.ofRows
private theorem box10541_7_gram21_right_eq : splitChild? row10541Orientation.signs box10541_7_gram13_right 0 0 3 6 (90745389818228) true = box10541_7_gram21_right := by decide +kernel

private def box10541_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram21_left.bind (run row10541Orientation.signs 14 0x64939362923132404296936292712130976472633260743070636043))).map Grid.toRows)
private def box10541_7_gram22_run0 : Option (Grid 12) := box10541_7_gram22_run0Rows.map Grid.ofRows
private theorem box10541_7_gram22_run0_eq : (box10541_7_gram21_left.bind (run row10541Orientation.signs 14 0x64939362923132404296936292712130976472633260743070636043)) = box10541_7_gram22_run0 := by decide +kernel

private theorem box10541_7_gram22_run : box10541_7_gram21_left.bind (run row10541Orientation.signs 14 0x64939362923132404296936292712130976472633260743070636043) = box10541_7_gram22_run0 :=
  box10541_7_gram22_run0_eq

def box10541_7_gram22 : Tree 12 := .close 14 0x64939362923132404296936292712130976472633260743070636043
private theorem box10541_7_gram22_checked : box10541_7_gram22.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box10541_7_gram22_run (by decide +kernel)

private def box10541_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram21_right.bind (run row10541Orientation.signs 27 0x908490629831923193109084936290629271983132402130726342639362324042104296927121309764726332607430706360436073))).map Grid.toRows)
private def box10541_7_gram23_run0 : Option (Grid 12) := box10541_7_gram23_run0Rows.map Grid.ofRows
private theorem box10541_7_gram23_run0_eq : (box10541_7_gram21_right.bind (run row10541Orientation.signs 27 0x908490629831923193109084936290629271983132402130726342639362324042104296927121309764726332607430706360436073)) = box10541_7_gram23_run0 := by decide +kernel

private theorem box10541_7_gram23_run : box10541_7_gram21_right.bind (run row10541Orientation.signs 27 0x908490629831923193109084936290629271983132402130726342639362324042104296927121309764726332607430706360436073) = box10541_7_gram23_run0 :=
  box10541_7_gram23_run0_eq

def box10541_7_gram23 : Tree 12 := .close 27 0x908490629831923193109084936290629271983132402130726342639362324042104296927121309764726332607430706360436073
private theorem box10541_7_gram23_checked : box10541_7_gram23.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box10541_7_gram23_run (by decide +kernel)

def box10541_7_gram21 : Tree 12 := .split 0 0x0 3 6 (90745389818228) box10541_7_gram22 box10541_7_gram23
private theorem box10541_7_gram21_checked : box10541_7_gram21.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box10541_7_gram21_run box10541_7_gram21_left_eq box10541_7_gram21_right_eq box10541_7_gram22_checked box10541_7_gram23_checked

def box10541_7_gram13 : Tree 12 := .split 0 0x0 4 6 (-160344178163677) box10541_7_gram14 box10541_7_gram21
private theorem box10541_7_gram13_checked : box10541_7_gram13.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box10541_7_gram13_run box10541_7_gram13_left_eq box10541_7_gram13_right_eq box10541_7_gram14_checked box10541_7_gram21_checked

def box10541_7_gram3 : Tree 12 := .split 13 0x4031438080314031438081434031438040314380934190414031 3 6 (67545793703079) box10541_7_gram4 box10541_7_gram13
private theorem box10541_7_gram3_checked : box10541_7_gram3.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box10541_7_gram3_run box10541_7_gram3_left_eq box10541_7_gram3_right_eq box10541_7_gram4_checked box10541_7_gram13_checked

private def box10541_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram2_right.bind (run row10541Orientation.signs 5 0x40314310403143104031))).map Grid.toRows)
private def box10541_7_gram24_run0 : Option (Grid 12) := box10541_7_gram24_run0Rows.map Grid.ofRows
private theorem box10541_7_gram24_run0_eq : (box10541_7_gram2_right.bind (run row10541Orientation.signs 5 0x40314310403143104031)) = box10541_7_gram24_run0 := by decide +kernel

private theorem box10541_7_gram24_run : box10541_7_gram2_right.bind (run row10541Orientation.signs 5 0x40314310403143104031) = box10541_7_gram24_run0 :=
  box10541_7_gram24_run0_eq

private def box10541_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram24_run0 0 0 3 6 (67545793703079) false).map Grid.toRows)
private def box10541_7_gram24_left : Option (Grid 12) := box10541_7_gram24_leftRows.map Grid.ofRows
private theorem box10541_7_gram24_left_eq : splitChild? row10541Orientation.signs box10541_7_gram24_run0 0 0 3 6 (67545793703079) false = box10541_7_gram24_left := by decide +kernel

private def box10541_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram24_run0 0 0 3 6 (67545793703079) true).map Grid.toRows)
private def box10541_7_gram24_right : Option (Grid 12) := box10541_7_gram24_rightRows.map Grid.ofRows
private theorem box10541_7_gram24_right_eq : splitChild? row10541Orientation.signs box10541_7_gram24_run0 0 0 3 6 (67545793703079) true = box10541_7_gram24_right := by decide +kernel

private def box10541_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram24_left.bind (run row10541Orientation.signs 9 0x867361738143a04380436032904140314310))).map Grid.toRows)
private def box10541_7_gram25_run0 : Option (Grid 12) := box10541_7_gram25_run0Rows.map Grid.ofRows
private theorem box10541_7_gram25_run0_eq : (box10541_7_gram24_left.bind (run row10541Orientation.signs 9 0x867361738143a04380436032904140314310)) = box10541_7_gram25_run0 := by decide +kernel

private theorem box10541_7_gram25_run : box10541_7_gram24_left.bind (run row10541Orientation.signs 9 0x867361738143a04380436032904140314310) = box10541_7_gram25_run0 :=
  box10541_7_gram25_run0_eq

private def box10541_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram25_run0 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box10541_7_gram25_left : Option (Grid 12) := box10541_7_gram25_leftRows.map Grid.ofRows
private theorem box10541_7_gram25_left_eq : splitChild? row10541Orientation.signs box10541_7_gram25_run0 0 0 4 6 (-160344178163677) false = box10541_7_gram25_left := by decide +kernel

private def box10541_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram25_run0 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box10541_7_gram25_right : Option (Grid 12) := box10541_7_gram25_rightRows.map Grid.ofRows
private theorem box10541_7_gram25_right_eq : splitChild? row10541Orientation.signs box10541_7_gram25_run0 0 0 4 6 (-160344178163677) true = box10541_7_gram25_right := by decide +kernel

private def box10541_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram25_left.bind (run row10541Orientation.signs 24 0x9062603292719761213091849084976472639861863132606140743061837063604360a88694a04198a4a194a964a694))).map Grid.toRows)
private def box10541_7_gram26_run0 : Option (Grid 12) := box10541_7_gram26_run0Rows.map Grid.ofRows
private theorem box10541_7_gram26_run0_eq : (box10541_7_gram25_left.bind (run row10541Orientation.signs 24 0x9062603292719761213091849084976472639861863132606140743061837063604360a88694a04198a4a194a964a694)) = box10541_7_gram26_run0 := by decide +kernel

private theorem box10541_7_gram26_run : box10541_7_gram25_left.bind (run row10541Orientation.signs 24 0x9062603292719761213091849084976472639861863132606140743061837063604360a88694a04198a4a194a964a694) = box10541_7_gram26_run0 :=
  box10541_7_gram26_run0_eq

def box10541_7_gram26 : Tree 12 := .close 24 0x9062603292719761213091849084976472639861863132606140743061837063604360a88694a04198a4a194a964a694
private theorem box10541_7_gram26_checked : box10541_7_gram26.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box10541_7_gram26_run (by decide +kernel)

private def box10541_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram25_right.bind (run row10541Orientation.signs 5 0x81636143614086946043))).map Grid.toRows)
private def box10541_7_gram27_run0 : Option (Grid 12) := box10541_7_gram27_run0Rows.map Grid.ofRows
private theorem box10541_7_gram27_run0_eq : (box10541_7_gram25_right.bind (run row10541Orientation.signs 5 0x81636143614086946043)) = box10541_7_gram27_run0 := by decide +kernel

private theorem box10541_7_gram27_run : box10541_7_gram25_right.bind (run row10541Orientation.signs 5 0x81636143614086946043) = box10541_7_gram27_run0 :=
  box10541_7_gram27_run0_eq

def box10541_7_gram27 : Tree 12 := .close 5 0x81636143614086946043
private theorem box10541_7_gram27_checked : box10541_7_gram27.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box10541_7_gram27_run (by decide +kernel)

def box10541_7_gram25 : Tree 12 := .split 9 0x867361738143a04380436032904140314310 4 6 (-160344178163677) box10541_7_gram26 box10541_7_gram27
private theorem box10541_7_gram25_checked : box10541_7_gram25.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box10541_7_gram25_run box10541_7_gram25_left_eq box10541_7_gram25_right_eq box10541_7_gram26_checked box10541_7_gram27_checked

private def box10541_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram24_right.bind (run row10541Orientation.signs 13 0x8043904140317430431070838143a04380434031431040314310))).map Grid.toRows)
private def box10541_7_gram28_run0 : Option (Grid 12) := box10541_7_gram28_run0Rows.map Grid.ofRows
private theorem box10541_7_gram28_run0_eq : (box10541_7_gram24_right.bind (run row10541Orientation.signs 13 0x8043904140317430431070838143a04380434031431040314310)) = box10541_7_gram28_run0 := by decide +kernel

private theorem box10541_7_gram28_run : box10541_7_gram24_right.bind (run row10541Orientation.signs 13 0x8043904140317430431070838143a04380434031431040314310) = box10541_7_gram28_run0 :=
  box10541_7_gram28_run0_eq

private def box10541_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram28_run0 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box10541_7_gram28_left : Option (Grid 12) := box10541_7_gram28_leftRows.map Grid.ofRows
private theorem box10541_7_gram28_left_eq : splitChild? row10541Orientation.signs box10541_7_gram28_run0 0 0 4 6 (-160344178163677) false = box10541_7_gram28_left := by decide +kernel

private def box10541_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram28_run0 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box10541_7_gram28_right : Option (Grid 12) := box10541_7_gram28_rightRows.map Grid.ofRows
private theorem box10541_7_gram28_right_eq : splitChild? row10541Orientation.signs box10541_7_gram28_run0 0 0 4 6 (-160344178163677) true = box10541_7_gram28_right := by decide +kernel

private def box10541_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram28_left.bind (run row10541Orientation.signs 5 0x938498a4a9647496a694))).map Grid.toRows)
private def box10541_7_gram29_run0 : Option (Grid 12) := box10541_7_gram29_run0Rows.map Grid.ofRows
private theorem box10541_7_gram29_run0_eq : (box10541_7_gram28_left.bind (run row10541Orientation.signs 5 0x938498a4a9647496a694)) = box10541_7_gram29_run0 := by decide +kernel

private theorem box10541_7_gram29_run : box10541_7_gram28_left.bind (run row10541Orientation.signs 5 0x938498a4a9647496a694) = box10541_7_gram29_run0 :=
  box10541_7_gram29_run0_eq

private def box10541_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram29_run0 0 0 3 6 (90745389818228) false).map Grid.toRows)
private def box10541_7_gram29_left : Option (Grid 12) := box10541_7_gram29_leftRows.map Grid.ofRows
private theorem box10541_7_gram29_left_eq : splitChild? row10541Orientation.signs box10541_7_gram29_run0 0 0 3 6 (90745389818228) false = box10541_7_gram29_left := by decide +kernel

private def box10541_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram29_run0 0 0 3 6 (90745389818228) true).map Grid.toRows)
private def box10541_7_gram29_right : Option (Grid 12) := box10541_7_gram29_rightRows.map Grid.ofRows
private theorem box10541_7_gram29_right_eq : splitChild? row10541Orientation.signs box10541_7_gram29_run0 0 0 3 6 (90745389818228) true = box10541_7_gram29_right := by decide +kernel

private def box10541_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram29_left.bind (run row10541Orientation.signs 1 0x7263))).map Grid.toRows)
private def box10541_7_gram30_run0 : Option (Grid 12) := box10541_7_gram30_run0Rows.map Grid.ofRows
private theorem box10541_7_gram30_run0_eq : (box10541_7_gram29_left.bind (run row10541Orientation.signs 1 0x7263)) = box10541_7_gram30_run0 := by decide +kernel

private theorem box10541_7_gram30_run : box10541_7_gram29_left.bind (run row10541Orientation.signs 1 0x7263) = box10541_7_gram30_run0 :=
  box10541_7_gram30_run0_eq

private def box10541_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram30_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box10541_7_gram30_left : Option (Grid 12) := box10541_7_gram30_leftRows.map Grid.ofRows
private theorem box10541_7_gram30_left_eq : splitChild? row10541Orientation.signs box10541_7_gram30_run0 0 0 4 6 (-183543774278827) false = box10541_7_gram30_left := by decide +kernel

private def box10541_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram30_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box10541_7_gram30_right : Option (Grid 12) := box10541_7_gram30_rightRows.map Grid.ofRows
private theorem box10541_7_gram30_right_eq : splitChild? row10541Orientation.signs box10541_7_gram30_run0 0 0 4 6 (-183543774278827) true = box10541_7_gram30_right := by decide +kernel

private def box10541_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram30_left.bind (run row10541Orientation.signs 14 0x90629271976161a460a4a194a094918490849764983193a4a964a643))).map Grid.toRows)
private def box10541_7_gram31_run0 : Option (Grid 12) := box10541_7_gram31_run0Rows.map Grid.ofRows
private theorem box10541_7_gram31_run0_eq : (box10541_7_gram30_left.bind (run row10541Orientation.signs 14 0x90629271976161a460a4a194a094918490849764983193a4a964a643)) = box10541_7_gram31_run0 := by decide +kernel

private theorem box10541_7_gram31_run : box10541_7_gram30_left.bind (run row10541Orientation.signs 14 0x90629271976161a460a4a194a094918490849764983193a4a964a643) = box10541_7_gram31_run0 :=
  box10541_7_gram31_run0_eq

def box10541_7_gram31 : Tree 12 := .close 14 0x90629271976161a460a4a194a094918490849764983193a4a964a643
private theorem box10541_7_gram31_checked : box10541_7_gram31.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box10541_7_gram31_run (by decide +kernel)

private def box10541_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram30_right.bind (run row10541Orientation.signs 4 0x9376976493647463))).map Grid.toRows)
private def box10541_7_gram32_run0 : Option (Grid 12) := box10541_7_gram32_run0Rows.map Grid.ofRows
private theorem box10541_7_gram32_run0_eq : (box10541_7_gram30_right.bind (run row10541Orientation.signs 4 0x9376976493647463)) = box10541_7_gram32_run0 := by decide +kernel

private theorem box10541_7_gram32_run : box10541_7_gram30_right.bind (run row10541Orientation.signs 4 0x9376976493647463) = box10541_7_gram32_run0 :=
  box10541_7_gram32_run0_eq

def box10541_7_gram32 : Tree 12 := .close 4 0x9376976493647463
private theorem box10541_7_gram32_checked : box10541_7_gram32.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box10541_7_gram32_run (by decide +kernel)

def box10541_7_gram30 : Tree 12 := .split 1 0x7263 4 6 (-183543774278827) box10541_7_gram31 box10541_7_gram32
private theorem box10541_7_gram30_checked : box10541_7_gram30.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box10541_7_gram30_run box10541_7_gram30_left_eq box10541_7_gram30_right_eq box10541_7_gram31_checked box10541_7_gram32_checked

private def box10541_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram29_right.bind (run row10541Orientation.signs 4 0x7430607372637063))).map Grid.toRows)
private def box10541_7_gram33_run0 : Option (Grid 12) := box10541_7_gram33_run0Rows.map Grid.ofRows
private theorem box10541_7_gram33_run0_eq : (box10541_7_gram29_right.bind (run row10541Orientation.signs 4 0x7430607372637063)) = box10541_7_gram33_run0 := by decide +kernel

private theorem box10541_7_gram33_run : box10541_7_gram29_right.bind (run row10541Orientation.signs 4 0x7430607372637063) = box10541_7_gram33_run0 :=
  box10541_7_gram33_run0_eq

private def box10541_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram33_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box10541_7_gram33_left : Option (Grid 12) := box10541_7_gram33_leftRows.map Grid.ofRows
private theorem box10541_7_gram33_left_eq : splitChild? row10541Orientation.signs box10541_7_gram33_run0 0 0 4 6 (-183543774278827) false = box10541_7_gram33_left := by decide +kernel

private def box10541_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram33_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box10541_7_gram33_right : Option (Grid 12) := box10541_7_gram33_rightRows.map Grid.ofRows
private theorem box10541_7_gram33_right_eq : splitChild? row10541Orientation.signs box10541_7_gram33_run0 0 0 4 6 (-183543774278827) true = box10541_7_gram33_right := by decide +kernel

private def box10541_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram33_left.bind (run row10541Orientation.signs 12 0x9084906292719761983193a461a4a194a9649764a6436143))).map Grid.toRows)
private def box10541_7_gram34_run0 : Option (Grid 12) := box10541_7_gram34_run0Rows.map Grid.ofRows
private theorem box10541_7_gram34_run0_eq : (box10541_7_gram33_left.bind (run row10541Orientation.signs 12 0x9084906292719761983193a461a4a194a9649764a6436143)) = box10541_7_gram34_run0 := by decide +kernel

private theorem box10541_7_gram34_run : box10541_7_gram33_left.bind (run row10541Orientation.signs 12 0x9084906292719761983193a461a4a194a9649764a6436143) = box10541_7_gram34_run0 :=
  box10541_7_gram34_run0_eq

def box10541_7_gram34 : Tree 12 := .close 12 0x9084906292719761983193a461a4a194a9649764a6436143
private theorem box10541_7_gram34_checked : box10541_7_gram34.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram33_left = true :=
  Tree.checkToFrom_close_eq box10541_7_gram34_run (by decide +kernel)

private def box10541_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram33_right.bind (run row10541Orientation.signs 8 0x90849062987192719761614097646043))).map Grid.toRows)
private def box10541_7_gram35_run0 : Option (Grid 12) := box10541_7_gram35_run0Rows.map Grid.ofRows
private theorem box10541_7_gram35_run0_eq : (box10541_7_gram33_right.bind (run row10541Orientation.signs 8 0x90849062987192719761614097646043)) = box10541_7_gram35_run0 := by decide +kernel

private theorem box10541_7_gram35_run : box10541_7_gram33_right.bind (run row10541Orientation.signs 8 0x90849062987192719761614097646043) = box10541_7_gram35_run0 :=
  box10541_7_gram35_run0_eq

def box10541_7_gram35 : Tree 12 := .close 8 0x90849062987192719761614097646043
private theorem box10541_7_gram35_checked : box10541_7_gram35.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box10541_7_gram35_run (by decide +kernel)

def box10541_7_gram33 : Tree 12 := .split 4 0x7430607372637063 4 6 (-183543774278827) box10541_7_gram34 box10541_7_gram35
private theorem box10541_7_gram33_checked : box10541_7_gram33.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box10541_7_gram33_run box10541_7_gram33_left_eq box10541_7_gram33_right_eq box10541_7_gram34_checked box10541_7_gram35_checked

def box10541_7_gram29 : Tree 12 := .split 5 0x938498a4a9647496a694 3 6 (90745389818228) box10541_7_gram30 box10541_7_gram33
private theorem box10541_7_gram29_checked : box10541_7_gram29.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box10541_7_gram29_run box10541_7_gram29_left_eq box10541_7_gram29_right_eq box10541_7_gram30_checked box10541_7_gram33_checked

private def box10541_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram28_right.bind (run row10541Orientation.signs 3 0x869498719764))).map Grid.toRows)
private def box10541_7_gram36_run0 : Option (Grid 12) := box10541_7_gram36_run0Rows.map Grid.ofRows
private theorem box10541_7_gram36_run0_eq : (box10541_7_gram28_right.bind (run row10541Orientation.signs 3 0x869498719764)) = box10541_7_gram36_run0 := by decide +kernel

private theorem box10541_7_gram36_run : box10541_7_gram28_right.bind (run row10541Orientation.signs 3 0x869498719764) = box10541_7_gram36_run0 :=
  box10541_7_gram36_run0_eq

private def box10541_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram36_run0 0 0 3 6 (90745389818228) false).map Grid.toRows)
private def box10541_7_gram36_left : Option (Grid 12) := box10541_7_gram36_leftRows.map Grid.ofRows
private theorem box10541_7_gram36_left_eq : splitChild? row10541Orientation.signs box10541_7_gram36_run0 0 0 3 6 (90745389818228) false = box10541_7_gram36_left := by decide +kernel

private def box10541_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram36_run0 0 0 3 6 (90745389818228) true).map Grid.toRows)
private def box10541_7_gram36_right : Option (Grid 12) := box10541_7_gram36_rightRows.map Grid.ofRows
private theorem box10541_7_gram36_right_eq : splitChild? row10541Orientation.signs box10541_7_gram36_run0 0 0 3 6 (90745389818228) true = box10541_7_gram36_right := by decide +kernel

private def box10541_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram36_left.bind (run row10541Orientation.signs 7 0x4360634064106183867361736043))).map Grid.toRows)
private def box10541_7_gram37_run0 : Option (Grid 12) := box10541_7_gram37_run0Rows.map Grid.ofRows
private theorem box10541_7_gram37_run0_eq : (box10541_7_gram36_left.bind (run row10541Orientation.signs 7 0x4360634064106183867361736043)) = box10541_7_gram37_run0 := by decide +kernel

private theorem box10541_7_gram37_run : box10541_7_gram36_left.bind (run row10541Orientation.signs 7 0x4360634064106183867361736043) = box10541_7_gram37_run0 :=
  box10541_7_gram37_run0_eq

def box10541_7_gram37 : Tree 12 := .close 7 0x4360634064106183867361736043
private theorem box10541_7_gram37_checked : box10541_7_gram37.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram36_left = true :=
  Tree.checkToFrom_close_eq box10541_7_gram37_run (by decide +kernel)

private def box10541_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram36_right.bind (run row10541Orientation.signs 23 0x90629261923193606340324091406140214064306130429693769384908460439062987192719764607374637263))).map Grid.toRows)
private def box10541_7_gram38_run0 : Option (Grid 12) := box10541_7_gram38_run0Rows.map Grid.ofRows
private theorem box10541_7_gram38_run0_eq : (box10541_7_gram36_right.bind (run row10541Orientation.signs 23 0x90629261923193606340324091406140214064306130429693769384908460439062987192719764607374637263)) = box10541_7_gram38_run0 := by decide +kernel

private theorem box10541_7_gram38_run : box10541_7_gram36_right.bind (run row10541Orientation.signs 23 0x90629261923193606340324091406140214064306130429693769384908460439062987192719764607374637263) = box10541_7_gram38_run0 :=
  box10541_7_gram38_run0_eq

def box10541_7_gram38 : Tree 12 := .close 23 0x90629261923193606340324091406140214064306130429693769384908460439062987192719764607374637263
private theorem box10541_7_gram38_checked : box10541_7_gram38.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram36_right = true :=
  Tree.checkToFrom_close_eq box10541_7_gram38_run (by decide +kernel)

def box10541_7_gram36 : Tree 12 := .split 3 0x869498719764 3 6 (90745389818228) box10541_7_gram37 box10541_7_gram38
private theorem box10541_7_gram36_checked : box10541_7_gram36.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram28_right = true :=
  Tree.checkToFrom_split_eq box10541_7_gram36_run box10541_7_gram36_left_eq box10541_7_gram36_right_eq box10541_7_gram37_checked box10541_7_gram38_checked

def box10541_7_gram28 : Tree 12 := .split 13 0x8043904140317430431070838143a04380434031431040314310 4 6 (-160344178163677) box10541_7_gram29 box10541_7_gram36
private theorem box10541_7_gram28_checked : box10541_7_gram28.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box10541_7_gram28_run box10541_7_gram28_left_eq box10541_7_gram28_right_eq box10541_7_gram29_checked box10541_7_gram36_checked

def box10541_7_gram24 : Tree 12 := .split 5 0x40314310403143104031 3 6 (67545793703079) box10541_7_gram25 box10541_7_gram28
private theorem box10541_7_gram24_checked : box10541_7_gram24.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box10541_7_gram24_run box10541_7_gram24_left_eq box10541_7_gram24_right_eq box10541_7_gram25_checked box10541_7_gram28_checked

def box10541_7_gram2 : Tree 12 := .split 0 0x0 3 4 (93671216558097) box10541_7_gram3 box10541_7_gram24
private theorem box10541_7_gram2_checked : box10541_7_gram2.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box10541_7_gram2_run box10541_7_gram2_left_eq box10541_7_gram2_right_eq box10541_7_gram3_checked box10541_7_gram24_checked

private def box10541_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram1_right.bind (run row10541Orientation.signs 3 0x431040314380))).map Grid.toRows)
private def box10541_7_gram39_run0 : Option (Grid 12) := box10541_7_gram39_run0Rows.map Grid.ofRows
private theorem box10541_7_gram39_run0_eq : (box10541_7_gram1_right.bind (run row10541Orientation.signs 3 0x431040314380)) = box10541_7_gram39_run0 := by decide +kernel

private theorem box10541_7_gram39_run : box10541_7_gram1_right.bind (run row10541Orientation.signs 3 0x431040314380) = box10541_7_gram39_run0 :=
  box10541_7_gram39_run0_eq

private def box10541_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram39_run0 0 0 3 4 (93671216558097) false).map Grid.toRows)
private def box10541_7_gram39_left : Option (Grid 12) := box10541_7_gram39_leftRows.map Grid.ofRows
private theorem box10541_7_gram39_left_eq : splitChild? row10541Orientation.signs box10541_7_gram39_run0 0 0 3 4 (93671216558097) false = box10541_7_gram39_left := by decide +kernel

private def box10541_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram39_run0 0 0 3 4 (93671216558097) true).map Grid.toRows)
private def box10541_7_gram39_right : Option (Grid 12) := box10541_7_gram39_rightRows.map Grid.ofRows
private theorem box10541_7_gram39_right_eq : splitChild? row10541Orientation.signs box10541_7_gram39_run0 0 0 3 4 (93671216558097) true = box10541_7_gram39_right := by decide +kernel

private def box10541_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram39_left.bind (run row10541Orientation.signs 6 0x421040314380403143804031))).map Grid.toRows)
private def box10541_7_gram40_run0 : Option (Grid 12) := box10541_7_gram40_run0Rows.map Grid.ofRows
private theorem box10541_7_gram40_run0_eq : (box10541_7_gram39_left.bind (run row10541Orientation.signs 6 0x421040314380403143804031)) = box10541_7_gram40_run0 := by decide +kernel

private theorem box10541_7_gram40_run : box10541_7_gram39_left.bind (run row10541Orientation.signs 6 0x421040314380403143804031) = box10541_7_gram40_run0 :=
  box10541_7_gram40_run0_eq

private def box10541_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram40_run0 0 0 3 6 (67545793703079) false).map Grid.toRows)
private def box10541_7_gram40_left : Option (Grid 12) := box10541_7_gram40_leftRows.map Grid.ofRows
private theorem box10541_7_gram40_left_eq : splitChild? row10541Orientation.signs box10541_7_gram40_run0 0 0 3 6 (67545793703079) false = box10541_7_gram40_left := by decide +kernel

private def box10541_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram40_run0 0 0 3 6 (67545793703079) true).map Grid.toRows)
private def box10541_7_gram40_right : Option (Grid 12) := box10541_7_gram40_rightRows.map Grid.ofRows
private theorem box10541_7_gram40_right_eq : splitChild? row10541Orientation.signs box10541_7_gram40_run0 0 0 3 6 (67545793703079) true = box10541_7_gram40_right := by decide +kernel

private def box10541_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram40_left.bind (run row10541Orientation.signs 14 0x84314320426363403240643042767263603232404276746372636043))).map Grid.toRows)
private def box10541_7_gram41_run0 : Option (Grid 12) := box10541_7_gram41_run0Rows.map Grid.ofRows
private theorem box10541_7_gram41_run0_eq : (box10541_7_gram40_left.bind (run row10541Orientation.signs 14 0x84314320426363403240643042767263603232404276746372636043)) = box10541_7_gram41_run0 := by decide +kernel

private theorem box10541_7_gram41_run : box10541_7_gram40_left.bind (run row10541Orientation.signs 14 0x84314320426363403240643042767263603232404276746372636043) = box10541_7_gram41_run0 :=
  box10541_7_gram41_run0_eq

def box10541_7_gram41 : Tree 12 := .close 14 0x84314320426363403240643042767263603232404276746372636043
private theorem box10541_7_gram41_checked : box10541_7_gram41.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram40_left = true :=
  Tree.checkToFrom_close_eq box10541_7_gram41_run (by decide +kernel)

private def box10541_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram40_right.bind (run row10541Orientation.signs 8 0x84314320426332606340643042766043))).map Grid.toRows)
private def box10541_7_gram42_run0 : Option (Grid 12) := box10541_7_gram42_run0Rows.map Grid.ofRows
private theorem box10541_7_gram42_run0_eq : (box10541_7_gram40_right.bind (run row10541Orientation.signs 8 0x84314320426332606340643042766043)) = box10541_7_gram42_run0 := by decide +kernel

private theorem box10541_7_gram42_run : box10541_7_gram40_right.bind (run row10541Orientation.signs 8 0x84314320426332606340643042766043) = box10541_7_gram42_run0 :=
  box10541_7_gram42_run0_eq

def box10541_7_gram42 : Tree 12 := .close 8 0x84314320426332606340643042766043
private theorem box10541_7_gram42_checked : box10541_7_gram42.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram40_right = true :=
  Tree.checkToFrom_close_eq box10541_7_gram42_run (by decide +kernel)

def box10541_7_gram40 : Tree 12 := .split 6 0x421040314380403143804031 3 6 (67545793703079) box10541_7_gram41 box10541_7_gram42
private theorem box10541_7_gram40_checked : box10541_7_gram40.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram39_left = true :=
  Tree.checkToFrom_split_eq box10541_7_gram40_run box10541_7_gram40_left_eq box10541_7_gram40_right_eq box10541_7_gram41_checked box10541_7_gram42_checked

private def box10541_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram39_right.bind (run row10541Orientation.signs 9 0x617361436340614043106043403143104031))).map Grid.toRows)
private def box10541_7_gram43_run0 : Option (Grid 12) := box10541_7_gram43_run0Rows.map Grid.ofRows
private theorem box10541_7_gram43_run0_eq : (box10541_7_gram39_right.bind (run row10541Orientation.signs 9 0x617361436340614043106043403143104031)) = box10541_7_gram43_run0 := by decide +kernel

private theorem box10541_7_gram43_run : box10541_7_gram39_right.bind (run row10541Orientation.signs 9 0x617361436340614043106043403143104031) = box10541_7_gram43_run0 :=
  box10541_7_gram43_run0_eq

def box10541_7_gram43 : Tree 12 := .close 9 0x617361436340614043106043403143104031
private theorem box10541_7_gram43_checked : box10541_7_gram43.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram39_right = true :=
  Tree.checkToFrom_close_eq box10541_7_gram43_run (by decide +kernel)

def box10541_7_gram39 : Tree 12 := .split 3 0x431040314380 3 4 (93671216558097) box10541_7_gram40 box10541_7_gram43
private theorem box10541_7_gram39_checked : box10541_7_gram39.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box10541_7_gram39_run box10541_7_gram39_left_eq box10541_7_gram39_right_eq box10541_7_gram40_checked box10541_7_gram43_checked

def box10541_7_gram1 : Tree 12 := .split 5 0x40314310403143804031 4 6 (-113944985933378) box10541_7_gram2 box10541_7_gram39
theorem box10541_7_gram1_checked : box10541_7_gram1.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box10541_7_gram1_run box10541_7_gram1_left_eq box10541_7_gram1_right_eq box10541_7_gram2_checked box10541_7_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
