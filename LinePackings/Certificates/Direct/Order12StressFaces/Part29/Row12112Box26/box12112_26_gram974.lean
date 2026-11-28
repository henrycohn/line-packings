module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_26_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram930_right.bind (run row12112Orientation.signs 4 0x5120506365326032))).map Grid.toRows)
private def box12112_26_gram974_run0 : Option (Grid 12) := box12112_26_gram974_run0Rows.map Grid.ofRows
private theorem box12112_26_gram974_run0_eq : (box12112_26_gram930_right.bind (run row12112Orientation.signs 4 0x5120506365326032)) = box12112_26_gram974_run0 := by decide +kernel

private theorem box12112_26_gram974_run : box12112_26_gram930_right.bind (run row12112Orientation.signs 4 0x5120506365326032) = box12112_26_gram974_run0 :=
  box12112_26_gram974_run0_eq

private def box12112_26_gram974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram974_run0 0 0 2 8 (-95592158019745) false).map Grid.toRows)
private def box12112_26_gram974_left : Option (Grid 12) := box12112_26_gram974_leftRows.map Grid.ofRows
private theorem box12112_26_gram974_left_eq : splitChild? row12112Orientation.signs box12112_26_gram974_run0 0 0 2 8 (-95592158019745) false = box12112_26_gram974_left := by decide +kernel

private def box12112_26_gram974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram974_run0 0 0 2 8 (-95592158019745) true).map Grid.toRows)
private def box12112_26_gram974_right : Option (Grid 12) := box12112_26_gram974_rightRows.map Grid.ofRows
private theorem box12112_26_gram974_right_eq : splitChild? row12112Orientation.signs box12112_26_gram974_run0 0 0 2 8 (-95592158019745) true = box12112_26_gram974_right := by decide +kernel

private theorem box12112_26_gram975_run : box12112_26_gram974_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram974_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram974_left

private def box12112_26_gram975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram974_left 0 0 2 3 (75447991247673) false).map Grid.toRows)
private def box12112_26_gram975_left : Option (Grid 12) := box12112_26_gram975_leftRows.map Grid.ofRows
private theorem box12112_26_gram975_left_eq : splitChild? row12112Orientation.signs box12112_26_gram974_left 0 0 2 3 (75447991247673) false = box12112_26_gram975_left := by decide +kernel

private def box12112_26_gram975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram974_left 0 0 2 3 (75447991247673) true).map Grid.toRows)
private def box12112_26_gram975_right : Option (Grid 12) := box12112_26_gram975_rightRows.map Grid.ofRows
private theorem box12112_26_gram975_right_eq : splitChild? row12112Orientation.signs box12112_26_gram974_left 0 0 2 3 (75447991247673) true = box12112_26_gram975_right := by decide +kernel

private def box12112_26_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram975_left.bind (run row12112Orientation.signs 5 0x7683b162613251322130))).map Grid.toRows)
private def box12112_26_gram976_run0 : Option (Grid 12) := box12112_26_gram976_run0Rows.map Grid.ofRows
private theorem box12112_26_gram976_run0_eq : (box12112_26_gram975_left.bind (run row12112Orientation.signs 5 0x7683b162613251322130)) = box12112_26_gram976_run0 := by decide +kernel

private theorem box12112_26_gram976_run : box12112_26_gram975_left.bind (run row12112Orientation.signs 5 0x7683b162613251322130) = box12112_26_gram976_run0 :=
  box12112_26_gram976_run0_eq

private def box12112_26_gram976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram976_run0 0 0 3 6 (55482367131839) false).map Grid.toRows)
private def box12112_26_gram976_left : Option (Grid 12) := box12112_26_gram976_leftRows.map Grid.ofRows
private theorem box12112_26_gram976_left_eq : splitChild? row12112Orientation.signs box12112_26_gram976_run0 0 0 3 6 (55482367131839) false = box12112_26_gram976_left := by decide +kernel

private def box12112_26_gram976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram976_run0 0 0 3 6 (55482367131839) true).map Grid.toRows)
private def box12112_26_gram976_right : Option (Grid 12) := box12112_26_gram976_rightRows.map Grid.ofRows
private theorem box12112_26_gram976_right_eq : splitChild? row12112Orientation.signs box12112_26_gram976_run0 0 0 3 6 (55482367131839) true = box12112_26_gram976_right := by decide +kernel

private def box12112_26_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram976_left.bind (run row12112Orientation.signs 30 0x54969586b263b37265325386b263b37265325386b2638063b372863286738173b263b3727632713272837285756372637683b2638163653261326032))).map Grid.toRows)
private def box12112_26_gram977_run0 : Option (Grid 12) := box12112_26_gram977_run0Rows.map Grid.ofRows
private theorem box12112_26_gram977_run0_eq : (box12112_26_gram976_left.bind (run row12112Orientation.signs 30 0x54969586b263b37265325386b263b37265325386b2638063b372863286738173b263b3727632713272837285756372637683b2638163653261326032)) = box12112_26_gram977_run0 := by decide +kernel

private theorem box12112_26_gram977_run : box12112_26_gram976_left.bind (run row12112Orientation.signs 30 0x54969586b263b37265325386b263b37265325386b2638063b372863286738173b263b3727632713272837285756372637683b2638163653261326032) = box12112_26_gram977_run0 :=
  box12112_26_gram977_run0_eq

private def box12112_26_gram977_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram977_run0 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram977_left : Option (Grid 12) := box12112_26_gram977_leftRows.map Grid.ofRows
private theorem box12112_26_gram977_left_eq : splitChild? row12112Orientation.signs box12112_26_gram977_run0 0 0 2 8 (-106910469005981) false = box12112_26_gram977_left := by decide +kernel

private def box12112_26_gram977_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram977_run0 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram977_right : Option (Grid 12) := box12112_26_gram977_rightRows.map Grid.ofRows
private theorem box12112_26_gram977_right_eq : splitChild? row12112Orientation.signs box12112_26_gram977_run0 0 0 2 8 (-106910469005981) true = box12112_26_gram977_right := by decide +kernel

private def box12112_26_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram977_left.bind (run row12112Orientation.signs 15 0x42b342634321431042966481645164804081403143b24251928651828132))).map Grid.toRows)
private def box12112_26_gram978_run0 : Option (Grid 12) := box12112_26_gram978_run0Rows.map Grid.ofRows
private theorem box12112_26_gram978_run0_eq : (box12112_26_gram977_left.bind (run row12112Orientation.signs 15 0x42b342634321431042966481645164804081403143b24251928651828132)) = box12112_26_gram978_run0 := by decide +kernel

private theorem box12112_26_gram978_run : box12112_26_gram977_left.bind (run row12112Orientation.signs 15 0x42b342634321431042966481645164804081403143b24251928651828132) = box12112_26_gram978_run0 :=
  box12112_26_gram978_run0_eq

def box12112_26_gram978 : Tree 12 := .close 15 0x42b342634321431042966481645164804081403143b24251928651828132
private theorem box12112_26_gram978_checked : box12112_26_gram978.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram977_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram978_run (by decide +kernel)

private def box12112_26_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram977_right.bind (run row12112Orientation.signs 24 0x43818461435151ba549695865386a1865186a8b5b1a5a685a194b863b5636582638253829182618251828632b1328132))).map Grid.toRows)
private def box12112_26_gram979_run0 : Option (Grid 12) := box12112_26_gram979_run0Rows.map Grid.ofRows
private theorem box12112_26_gram979_run0_eq : (box12112_26_gram977_right.bind (run row12112Orientation.signs 24 0x43818461435151ba549695865386a1865186a8b5b1a5a685a194b863b5636582638253829182618251828632b1328132)) = box12112_26_gram979_run0 := by decide +kernel

private theorem box12112_26_gram979_run : box12112_26_gram977_right.bind (run row12112Orientation.signs 24 0x43818461435151ba549695865386a1865186a8b5b1a5a685a194b863b5636582638253829182618251828632b1328132) = box12112_26_gram979_run0 :=
  box12112_26_gram979_run0_eq

def box12112_26_gram979 : Tree 12 := .close 24 0x43818461435151ba549695865386a1865186a8b5b1a5a685a194b863b5636582638253829182618251828632b1328132
private theorem box12112_26_gram979_checked : box12112_26_gram979.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram977_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram979_run (by decide +kernel)

def box12112_26_gram977 : Tree 12 := .split 30 0x54969586b263b37265325386b263b37265325386b2638063b372863286738173b263b3727632713272837285756372637683b2638163653261326032 2 8 (-106910469005981) box12112_26_gram978 box12112_26_gram979
private theorem box12112_26_gram977_checked : box12112_26_gram977.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram976_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram977_run box12112_26_gram977_left_eq box12112_26_gram977_right_eq box12112_26_gram978_checked box12112_26_gram979_checked

private def box12112_26_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram976_right.bind (run row12112Orientation.signs 32 0xb142b4324281843143214310429664814031846543b26532b132425154969586538692865186b263b3728632813286738173b263b3727632713272837263728576837563b263816365326132))).map Grid.toRows)
private def box12112_26_gram980_run0 : Option (Grid 12) := box12112_26_gram980_run0Rows.map Grid.ofRows
private theorem box12112_26_gram980_run0_eq : (box12112_26_gram976_right.bind (run row12112Orientation.signs 32 0xb142b4324281843143214310429664814031846543b26532b132425154969586538692865186b263b3728632813286738173b263b3727632713272837263728576837563b263816365326132)) = box12112_26_gram980_run0 := by decide +kernel

private def box12112_26_gram980_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram980_run0.bind (run row12112Orientation.signs 6 0xb142b4324281843143214310))).map Grid.toRows)
private def box12112_26_gram980_run32 : Option (Grid 12) := box12112_26_gram980_run32Rows.map Grid.ofRows
private theorem box12112_26_gram980_run32_eq : (box12112_26_gram980_run0.bind (run row12112Orientation.signs 6 0xb142b4324281843143214310)) = box12112_26_gram980_run32 := by decide +kernel

private theorem box12112_26_gram980_run : box12112_26_gram976_right.bind (run row12112Orientation.signs 38 0xb142b4324281843143214310429664814031846543b26532b132425154969586538692865186b263b3728632813286738173b263b3727632713272837263728576837563b263816365326132) = box12112_26_gram980_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb142b4324281843143214310429664814031846543b26532b132425154969586538692865186b263b3728632813286738173b263b3727632713272837263728576837563b263816365326132 box12112_26_gram980_run0_eq (box12112_26_gram980_run32_eq)

def box12112_26_gram980 : Tree 12 := .close 38 0xb142b4324281843143214310429664814031846543b26532b132425154969586538692865186b263b3728632813286738173b263b3727632713272837263728576837563b263816365326132
private theorem box12112_26_gram980_checked : box12112_26_gram980.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram976_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram980_run (by decide +kernel)

def box12112_26_gram976 : Tree 12 := .split 5 0x7683b162613251322130 3 6 (55482367131839) box12112_26_gram977 box12112_26_gram980
private theorem box12112_26_gram976_checked : box12112_26_gram976.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram975_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram976_run box12112_26_gram976_left_eq box12112_26_gram976_right_eq box12112_26_gram977_checked box12112_26_gram980_checked

private def box12112_26_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram975_right.bind (run row12112Orientation.signs 11 0x916393629271752172834253b1626132513272302130))).map Grid.toRows)
private def box12112_26_gram981_run0 : Option (Grid 12) := box12112_26_gram981_run0Rows.map Grid.ofRows
private theorem box12112_26_gram981_run0_eq : (box12112_26_gram975_right.bind (run row12112Orientation.signs 11 0x916393629271752172834253b1626132513272302130)) = box12112_26_gram981_run0 := by decide +kernel

private theorem box12112_26_gram981_run : box12112_26_gram975_right.bind (run row12112Orientation.signs 11 0x916393629271752172834253b1626132513272302130) = box12112_26_gram981_run0 :=
  box12112_26_gram981_run0_eq

private def box12112_26_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram981_run0 0 0 3 6 (55482367131839) false).map Grid.toRows)
private def box12112_26_gram981_left : Option (Grid 12) := box12112_26_gram981_leftRows.map Grid.ofRows
private theorem box12112_26_gram981_left_eq : splitChild? row12112Orientation.signs box12112_26_gram981_run0 0 0 3 6 (55482367131839) false = box12112_26_gram981_left := by decide +kernel

private def box12112_26_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram981_run0 0 0 3 6 (55482367131839) true).map Grid.toRows)
private def box12112_26_gram981_right : Option (Grid 12) := box12112_26_gram981_rightRows.map Grid.ofRows
private theorem box12112_26_gram981_right_eq : splitChild? row12112Orientation.signs box12112_26_gram981_run0 0 0 3 6 (55482367131839) true = box12112_26_gram981_right := by decide +kernel

private theorem box12112_26_gram982_run : box12112_26_gram981_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram981_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram981_left

private def box12112_26_gram982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram981_left 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram982_left : Option (Grid 12) := box12112_26_gram982_leftRows.map Grid.ofRows
private theorem box12112_26_gram982_left_eq : splitChild? row12112Orientation.signs box12112_26_gram981_left 0 0 2 8 (-106910469005981) false = box12112_26_gram982_left := by decide +kernel

private def box12112_26_gram982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram981_left 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram982_right : Option (Grid 12) := box12112_26_gram982_rightRows.map Grid.ofRows
private theorem box12112_26_gram982_right_eq : splitChild? row12112Orientation.signs box12112_26_gram981_left 0 0 2 8 (-106910469005981) true = box12112_26_gram982_right := by decide +kernel

private def box12112_26_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram982_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_26_gram983_run0 : Option (Grid 12) := box12112_26_gram983_run0Rows.map Grid.ofRows
private theorem box12112_26_gram983_run0_eq : (box12112_26_gram982_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_26_gram983_run0 := by decide +kernel

private theorem box12112_26_gram983_run : box12112_26_gram982_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_26_gram983_run0 :=
  box12112_26_gram983_run0_eq

private def box12112_26_gram983_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram983_run0 0 0 2 3 (83408941105231) false).map Grid.toRows)
private def box12112_26_gram983_left : Option (Grid 12) := box12112_26_gram983_leftRows.map Grid.ofRows
private theorem box12112_26_gram983_left_eq : splitChild? row12112Orientation.signs box12112_26_gram983_run0 0 0 2 3 (83408941105231) false = box12112_26_gram983_left := by decide +kernel

private def box12112_26_gram983_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram983_run0 0 0 2 3 (83408941105231) true).map Grid.toRows)
private def box12112_26_gram983_right : Option (Grid 12) := box12112_26_gram983_rightRows.map Grid.ofRows
private theorem box12112_26_gram983_right_eq : splitChild? row12112Orientation.signs box12112_26_gram983_run0 0 0 2 3 (83408941105231) true = box12112_26_gram983_right := by decide +kernel

private def box12112_26_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram983_left.bind (run row12112Orientation.signs 16 0x3061619464304063403143214391421091839362815281325132603292712130))).map Grid.toRows)
private def box12112_26_gram984_run0 : Option (Grid 12) := box12112_26_gram984_run0Rows.map Grid.ofRows
private theorem box12112_26_gram984_run0_eq : (box12112_26_gram983_left.bind (run row12112Orientation.signs 16 0x3061619464304063403143214391421091839362815281325132603292712130)) = box12112_26_gram984_run0 := by decide +kernel

private theorem box12112_26_gram984_run : box12112_26_gram983_left.bind (run row12112Orientation.signs 16 0x3061619464304063403143214391421091839362815281325132603292712130) = box12112_26_gram984_run0 :=
  box12112_26_gram984_run0_eq

def box12112_26_gram984 : Tree 12 := .close 16 0x3061619464304063403143214391421091839362815281325132603292712130
private theorem box12112_26_gram984_checked : box12112_26_gram984.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram983_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram984_run (by decide +kernel)

private def box12112_26_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram983_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918393628132613260322130))).map Grid.toRows)
private def box12112_26_gram985_run0 : Option (Grid 12) := box12112_26_gram985_run0Rows.map Grid.ofRows
private theorem box12112_26_gram985_run0_eq : (box12112_26_gram983_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918393628132613260322130)) = box12112_26_gram985_run0 := by decide +kernel

private theorem box12112_26_gram985_run : box12112_26_gram983_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918393628132613260322130) = box12112_26_gram985_run0 :=
  box12112_26_gram985_run0_eq

def box12112_26_gram985 : Tree 12 := .close 12 0x619464304031432143914210918393628132613260322130
private theorem box12112_26_gram985_checked : box12112_26_gram985.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram983_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram985_run (by decide +kernel)

def box12112_26_gram983 : Tree 12 := .split 1 0x7283 2 3 (83408941105231) box12112_26_gram984 box12112_26_gram985
private theorem box12112_26_gram983_checked : box12112_26_gram983.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram982_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram983_run box12112_26_gram983_left_eq box12112_26_gram983_right_eq box12112_26_gram984_checked box12112_26_gram985_checked

private def box12112_26_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram982_right.bind (run row12112Orientation.signs 2 0x72854285))).map Grid.toRows)
private def box12112_26_gram986_run0 : Option (Grid 12) := box12112_26_gram986_run0Rows.map Grid.ofRows
private theorem box12112_26_gram986_run0_eq : (box12112_26_gram982_right.bind (run row12112Orientation.signs 2 0x72854285)) = box12112_26_gram986_run0 := by decide +kernel

private theorem box12112_26_gram986_run : box12112_26_gram982_right.bind (run row12112Orientation.signs 2 0x72854285) = box12112_26_gram986_run0 :=
  box12112_26_gram986_run0_eq

private def box12112_26_gram986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram986_run0 0 0 2 3 (83408941105231) false).map Grid.toRows)
private def box12112_26_gram986_left : Option (Grid 12) := box12112_26_gram986_leftRows.map Grid.ofRows
private theorem box12112_26_gram986_left_eq : splitChild? row12112Orientation.signs box12112_26_gram986_run0 0 0 2 3 (83408941105231) false = box12112_26_gram986_left := by decide +kernel

private def box12112_26_gram986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram986_run0 0 0 2 3 (83408941105231) true).map Grid.toRows)
private def box12112_26_gram986_right : Option (Grid 12) := box12112_26_gram986_rightRows.map Grid.ofRows
private theorem box12112_26_gram986_right_eq : splitChild? row12112Orientation.signs box12112_26_gram986_run0 0 0 2 3 (83408941105231) true = box12112_26_gram986_right := by decide +kernel

private def box12112_26_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram986_left.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b2635182b37281327132a1947283b26353829162815265326132513292712130))).map Grid.toRows)
private def box12112_26_gram987_run0 : Option (Grid 12) := box12112_26_gram987_run0Rows.map Grid.ofRows
private theorem box12112_26_gram987_run0_eq : (box12112_26_gram986_left.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b2635182b37281327132a1947283b26353829162815265326132513292712130)) = box12112_26_gram987_run0 := by decide +kernel

private theorem box12112_26_gram987_run : box12112_26_gram986_left.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b2635182b37281327132a1947283b26353829162815265326132513292712130) = box12112_26_gram987_run0 :=
  box12112_26_gram987_run0_eq

def box12112_26_gram987 : Tree 12 := .close 19 0x21b7b1a5b563b2635182b37281327132a1947283b26353829162815265326132513292712130
private theorem box12112_26_gram987_checked : box12112_26_gram987.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram986_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram987_run (by decide +kernel)

private def box12112_26_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram986_right.bind (run row12112Orientation.signs 6 0x926142109162613292712130))).map Grid.toRows)
private def box12112_26_gram988_run0 : Option (Grid 12) := box12112_26_gram988_run0Rows.map Grid.ofRows
private theorem box12112_26_gram988_run0_eq : (box12112_26_gram986_right.bind (run row12112Orientation.signs 6 0x926142109162613292712130)) = box12112_26_gram988_run0 := by decide +kernel

private theorem box12112_26_gram988_run : box12112_26_gram986_right.bind (run row12112Orientation.signs 6 0x926142109162613292712130) = box12112_26_gram988_run0 :=
  box12112_26_gram988_run0_eq

private def box12112_26_gram988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram988_run0 0 0 3 6 (49586486333752) false).map Grid.toRows)
private def box12112_26_gram988_left : Option (Grid 12) := box12112_26_gram988_leftRows.map Grid.ofRows
private theorem box12112_26_gram988_left_eq : splitChild? row12112Orientation.signs box12112_26_gram988_run0 0 0 3 6 (49586486333752) false = box12112_26_gram988_left := by decide +kernel

private def box12112_26_gram988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram988_run0 0 0 3 6 (49586486333752) true).map Grid.toRows)
private def box12112_26_gram988_right : Option (Grid 12) := box12112_26_gram988_rightRows.map Grid.ofRows
private theorem box12112_26_gram988_right_eq : splitChild? row12112Orientation.signs box12112_26_gram988_run0 0 0 3 6 (49586486333752) true = box12112_26_gram988_right := by decide +kernel

private def box12112_26_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram988_left.bind (run row12112Orientation.signs 9 0x619464304031432143919362916261326032))).map Grid.toRows)
private def box12112_26_gram989_run0 : Option (Grid 12) := box12112_26_gram989_run0Rows.map Grid.ofRows
private theorem box12112_26_gram989_run0_eq : (box12112_26_gram988_left.bind (run row12112Orientation.signs 9 0x619464304031432143919362916261326032)) = box12112_26_gram989_run0 := by decide +kernel

private theorem box12112_26_gram989_run : box12112_26_gram988_left.bind (run row12112Orientation.signs 9 0x619464304031432143919362916261326032) = box12112_26_gram989_run0 :=
  box12112_26_gram989_run0_eq

def box12112_26_gram989 : Tree 12 := .close 9 0x619464304031432143919362916261326032
private theorem box12112_26_gram989_checked : box12112_26_gram989.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram988_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram989_run (by decide +kernel)

private def box12112_26_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram988_right.bind (run row12112Orientation.signs 7 0x6194643040314321439193626032))).map Grid.toRows)
private def box12112_26_gram990_run0 : Option (Grid 12) := box12112_26_gram990_run0Rows.map Grid.ofRows
private theorem box12112_26_gram990_run0_eq : (box12112_26_gram988_right.bind (run row12112Orientation.signs 7 0x6194643040314321439193626032)) = box12112_26_gram990_run0 := by decide +kernel

private theorem box12112_26_gram990_run : box12112_26_gram988_right.bind (run row12112Orientation.signs 7 0x6194643040314321439193626032) = box12112_26_gram990_run0 :=
  box12112_26_gram990_run0_eq

def box12112_26_gram990 : Tree 12 := .close 7 0x6194643040314321439193626032
private theorem box12112_26_gram990_checked : box12112_26_gram990.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram988_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram990_run (by decide +kernel)

def box12112_26_gram988 : Tree 12 := .split 6 0x926142109162613292712130 3 6 (49586486333752) box12112_26_gram989 box12112_26_gram990
private theorem box12112_26_gram988_checked : box12112_26_gram988.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram986_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram988_run box12112_26_gram988_left_eq box12112_26_gram988_right_eq box12112_26_gram989_checked box12112_26_gram990_checked

def box12112_26_gram986 : Tree 12 := .split 2 0x72854285 2 3 (83408941105231) box12112_26_gram987 box12112_26_gram988
private theorem box12112_26_gram986_checked : box12112_26_gram986.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram982_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram986_run box12112_26_gram986_left_eq box12112_26_gram986_right_eq box12112_26_gram987_checked box12112_26_gram988_checked

def box12112_26_gram982 : Tree 12 := .split 0 0x0 2 8 (-106910469005981) box12112_26_gram983 box12112_26_gram986
private theorem box12112_26_gram982_checked : box12112_26_gram982.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram981_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram982_run box12112_26_gram982_left_eq box12112_26_gram982_right_eq box12112_26_gram983_checked box12112_26_gram986_checked

private theorem box12112_26_gram991_run : box12112_26_gram981_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram981_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram981_right

private def box12112_26_gram991_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram981_right 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram991_left : Option (Grid 12) := box12112_26_gram991_leftRows.map Grid.ofRows
private theorem box12112_26_gram991_left_eq : splitChild? row12112Orientation.signs box12112_26_gram981_right 0 0 2 8 (-106910469005981) false = box12112_26_gram991_left := by decide +kernel

private def box12112_26_gram991_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram981_right 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram991_right : Option (Grid 12) := box12112_26_gram991_rightRows.map Grid.ofRows
private theorem box12112_26_gram991_right_eq : splitChild? row12112Orientation.signs box12112_26_gram981_right 0 0 2 8 (-106910469005981) true = box12112_26_gram991_right := by decide +kernel

private theorem box12112_26_gram992_run : box12112_26_gram991_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram991_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram991_left

private def box12112_26_gram992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram991_left 0 0 2 3 (83408941105231) false).map Grid.toRows)
private def box12112_26_gram992_left : Option (Grid 12) := box12112_26_gram992_leftRows.map Grid.ofRows
private theorem box12112_26_gram992_left_eq : splitChild? row12112Orientation.signs box12112_26_gram991_left 0 0 2 3 (83408941105231) false = box12112_26_gram992_left := by decide +kernel

private def box12112_26_gram992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram991_left 0 0 2 3 (83408941105231) true).map Grid.toRows)
private def box12112_26_gram992_right : Option (Grid 12) := box12112_26_gram992_rightRows.map Grid.ofRows
private theorem box12112_26_gram992_right_eq : splitChild? row12112Orientation.signs box12112_26_gram991_left 0 0 2 3 (83408941105231) true = box12112_26_gram992_right := by decide +kernel

private def box12112_26_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram992_left.bind (run row12112Orientation.signs 29 0xb241b42142304263b172b432403143214296b263b37264304210b263b372403143217285b2634391926175214210728572839362916261322130))).map Grid.toRows)
private def box12112_26_gram993_run0 : Option (Grid 12) := box12112_26_gram993_run0Rows.map Grid.ofRows
private theorem box12112_26_gram993_run0_eq : (box12112_26_gram992_left.bind (run row12112Orientation.signs 29 0xb241b42142304263b172b432403143214296b263b37264304210b263b372403143217285b2634391926175214210728572839362916261322130)) = box12112_26_gram993_run0 := by decide +kernel

private theorem box12112_26_gram993_run : box12112_26_gram992_left.bind (run row12112Orientation.signs 29 0xb241b42142304263b172b432403143214296b263b37264304210b263b372403143217285b2634391926175214210728572839362916261322130) = box12112_26_gram993_run0 :=
  box12112_26_gram993_run0_eq

def box12112_26_gram993 : Tree 12 := .close 29 0xb241b42142304263b172b432403143214296b263b37264304210b263b372403143217285b2634391926175214210728572839362916261322130
private theorem box12112_26_gram993_checked : box12112_26_gram993.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram992_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram993_run (by decide +kernel)

private def box12112_26_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram992_right.bind (run row12112Orientation.signs 16 0x6031632161946430406340314321439142514210936291626132513260322130))).map Grid.toRows)
private def box12112_26_gram994_run0 : Option (Grid 12) := box12112_26_gram994_run0Rows.map Grid.ofRows
private theorem box12112_26_gram994_run0_eq : (box12112_26_gram992_right.bind (run row12112Orientation.signs 16 0x6031632161946430406340314321439142514210936291626132513260322130)) = box12112_26_gram994_run0 := by decide +kernel

private theorem box12112_26_gram994_run : box12112_26_gram992_right.bind (run row12112Orientation.signs 16 0x6031632161946430406340314321439142514210936291626132513260322130) = box12112_26_gram994_run0 :=
  box12112_26_gram994_run0_eq

def box12112_26_gram994 : Tree 12 := .close 16 0x6031632161946430406340314321439142514210936291626132513260322130
private theorem box12112_26_gram994_checked : box12112_26_gram994.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram992_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram994_run (by decide +kernel)

def box12112_26_gram992 : Tree 12 := .split 0 0x0 2 3 (83408941105231) box12112_26_gram993 box12112_26_gram994
private theorem box12112_26_gram992_checked : box12112_26_gram992.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram991_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram992_run box12112_26_gram992_left_eq box12112_26_gram992_right_eq box12112_26_gram993_checked box12112_26_gram994_checked

private def box12112_26_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram991_right.bind (run row12112Orientation.signs 2 0x72854285))).map Grid.toRows)
private def box12112_26_gram995_run0 : Option (Grid 12) := box12112_26_gram995_run0Rows.map Grid.ofRows
private theorem box12112_26_gram995_run0_eq : (box12112_26_gram991_right.bind (run row12112Orientation.signs 2 0x72854285)) = box12112_26_gram995_run0 := by decide +kernel

private theorem box12112_26_gram995_run : box12112_26_gram991_right.bind (run row12112Orientation.signs 2 0x72854285) = box12112_26_gram995_run0 :=
  box12112_26_gram995_run0_eq

private def box12112_26_gram995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram995_run0 0 0 2 3 (83408941105231) false).map Grid.toRows)
private def box12112_26_gram995_left : Option (Grid 12) := box12112_26_gram995_leftRows.map Grid.ofRows
private theorem box12112_26_gram995_left_eq : splitChild? row12112Orientation.signs box12112_26_gram995_run0 0 0 2 3 (83408941105231) false = box12112_26_gram995_left := by decide +kernel

private def box12112_26_gram995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram995_run0 0 0 2 3 (83408941105231) true).map Grid.toRows)
private def box12112_26_gram995_right : Option (Grid 12) := box12112_26_gram995_rightRows.map Grid.ofRows
private theorem box12112_26_gram995_right_eq : splitChild? row12112Orientation.signs box12112_26_gram995_run0 0 0 2 3 (83408941105231) true = box12112_26_gram995_right := by decide +kernel

private def box12112_26_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram995_left.bind (run row12112Orientation.signs 18 0xb1a5b5635182b372b172653281327132a1947283b2635382916281526132513292712130))).map Grid.toRows)
private def box12112_26_gram996_run0 : Option (Grid 12) := box12112_26_gram996_run0Rows.map Grid.ofRows
private theorem box12112_26_gram996_run0_eq : (box12112_26_gram995_left.bind (run row12112Orientation.signs 18 0xb1a5b5635182b372b172653281327132a1947283b2635382916281526132513292712130)) = box12112_26_gram996_run0 := by decide +kernel

private theorem box12112_26_gram996_run : box12112_26_gram995_left.bind (run row12112Orientation.signs 18 0xb1a5b5635182b372b172653281327132a1947283b2635382916281526132513292712130) = box12112_26_gram996_run0 :=
  box12112_26_gram996_run0_eq

def box12112_26_gram996 : Tree 12 := .close 18 0xb1a5b5635182b372b172653281327132a1947283b2635382916281526132513292712130
private theorem box12112_26_gram996_checked : box12112_26_gram996.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram995_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram996_run (by decide +kernel)

private def box12112_26_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram995_right.bind (run row12112Orientation.signs 14 0x60316321619464304063403143214391421093629162613260322130))).map Grid.toRows)
private def box12112_26_gram997_run0 : Option (Grid 12) := box12112_26_gram997_run0Rows.map Grid.ofRows
private theorem box12112_26_gram997_run0_eq : (box12112_26_gram995_right.bind (run row12112Orientation.signs 14 0x60316321619464304063403143214391421093629162613260322130)) = box12112_26_gram997_run0 := by decide +kernel

private theorem box12112_26_gram997_run : box12112_26_gram995_right.bind (run row12112Orientation.signs 14 0x60316321619464304063403143214391421093629162613260322130) = box12112_26_gram997_run0 :=
  box12112_26_gram997_run0_eq

def box12112_26_gram997 : Tree 12 := .close 14 0x60316321619464304063403143214391421093629162613260322130
private theorem box12112_26_gram997_checked : box12112_26_gram997.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram995_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram997_run (by decide +kernel)

def box12112_26_gram995 : Tree 12 := .split 2 0x72854285 2 3 (83408941105231) box12112_26_gram996 box12112_26_gram997
private theorem box12112_26_gram995_checked : box12112_26_gram995.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram991_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram995_run box12112_26_gram995_left_eq box12112_26_gram995_right_eq box12112_26_gram996_checked box12112_26_gram997_checked

def box12112_26_gram991 : Tree 12 := .split 0 0x0 2 8 (-106910469005981) box12112_26_gram992 box12112_26_gram995
private theorem box12112_26_gram991_checked : box12112_26_gram991.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram981_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram991_run box12112_26_gram991_left_eq box12112_26_gram991_right_eq box12112_26_gram992_checked box12112_26_gram995_checked

def box12112_26_gram981 : Tree 12 := .split 11 0x916393629271752172834253b1626132513272302130 3 6 (55482367131839) box12112_26_gram982 box12112_26_gram991
private theorem box12112_26_gram981_checked : box12112_26_gram981.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram975_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram981_run box12112_26_gram981_left_eq box12112_26_gram981_right_eq box12112_26_gram982_checked box12112_26_gram991_checked

def box12112_26_gram975 : Tree 12 := .split 0 0x0 2 3 (75447991247673) box12112_26_gram976 box12112_26_gram981
private theorem box12112_26_gram975_checked : box12112_26_gram975.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram974_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram975_run box12112_26_gram975_left_eq box12112_26_gram975_right_eq box12112_26_gram976_checked box12112_26_gram981_checked

private def box12112_26_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram974_right.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_26_gram998_run0 : Option (Grid 12) := box12112_26_gram998_run0Rows.map Grid.ofRows
private theorem box12112_26_gram998_run0_eq : (box12112_26_gram974_right.bind (run row12112Orientation.signs 1 0x7683)) = box12112_26_gram998_run0 := by decide +kernel

private theorem box12112_26_gram998_run : box12112_26_gram974_right.bind (run row12112Orientation.signs 1 0x7683) = box12112_26_gram998_run0 :=
  box12112_26_gram998_run0_eq

private def box12112_26_gram998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram998_run0 0 0 2 3 (75447991247673) false).map Grid.toRows)
private def box12112_26_gram998_left : Option (Grid 12) := box12112_26_gram998_leftRows.map Grid.ofRows
private theorem box12112_26_gram998_left_eq : splitChild? row12112Orientation.signs box12112_26_gram998_run0 0 0 2 3 (75447991247673) false = box12112_26_gram998_left := by decide +kernel

private def box12112_26_gram998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram998_run0 0 0 2 3 (75447991247673) true).map Grid.toRows)
private def box12112_26_gram998_right : Option (Grid 12) := box12112_26_gram998_rightRows.map Grid.ofRows
private theorem box12112_26_gram998_right_eq : splitChild? row12112Orientation.signs box12112_26_gram998_run0 0 0 2 3 (75447991247673) true = box12112_26_gram998_right := by decide +kernel

private def box12112_26_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram998_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_26_gram999_run0 : Option (Grid 12) := box12112_26_gram999_run0Rows.map Grid.ofRows
private theorem box12112_26_gram999_run0_eq : (box12112_26_gram998_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_26_gram999_run0 := by decide +kernel

private theorem box12112_26_gram999_run : box12112_26_gram998_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_26_gram999_run0 :=
  box12112_26_gram999_run0_eq

def box12112_26_gram999 : Tree 12 := .close 3 0x865286326532
private theorem box12112_26_gram999_checked : box12112_26_gram999.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram998_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram999_run (by decide +kernel)

private def box12112_26_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram998_right.bind (run row12112Orientation.signs 26 0x31202186619481326481846582638163658263829162863292718621918261828132865281526532513292717263538261322130))).map Grid.toRows)
private def box12112_26_gram1000_run0 : Option (Grid 12) := box12112_26_gram1000_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1000_run0_eq : (box12112_26_gram998_right.bind (run row12112Orientation.signs 26 0x31202186619481326481846582638163658263829162863292718621918261828132865281526532513292717263538261322130)) = box12112_26_gram1000_run0 := by decide +kernel

private theorem box12112_26_gram1000_run : box12112_26_gram998_right.bind (run row12112Orientation.signs 26 0x31202186619481326481846582638163658263829162863292718621918261828132865281526532513292717263538261322130) = box12112_26_gram1000_run0 :=
  box12112_26_gram1000_run0_eq

def box12112_26_gram1000 : Tree 12 := .close 26 0x31202186619481326481846582638163658263829162863292718621918261828132865281526532513292717263538261322130
private theorem box12112_26_gram1000_checked : box12112_26_gram1000.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram998_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1000_run (by decide +kernel)

def box12112_26_gram998 : Tree 12 := .split 1 0x7683 2 3 (75447991247673) box12112_26_gram999 box12112_26_gram1000
private theorem box12112_26_gram998_checked : box12112_26_gram998.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram974_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram998_run box12112_26_gram998_left_eq box12112_26_gram998_right_eq box12112_26_gram999_checked box12112_26_gram1000_checked

def box12112_26_gram974 : Tree 12 := .split 4 0x5120506365326032 2 8 (-95592158019745) box12112_26_gram975 box12112_26_gram998
theorem box12112_26_gram974_checked : box12112_26_gram974.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram930_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram974_run box12112_26_gram974_left_eq box12112_26_gram974_right_eq box12112_26_gram975_checked box12112_26_gram998_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
