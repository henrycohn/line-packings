module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_27_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram930_right.bind (run row12112Orientation.signs 4 0x5120506365326032))).map Grid.toRows)
private def box12112_27_gram976_run0 : Option (Grid 12) := box12112_27_gram976_run0Rows.map Grid.ofRows
private theorem box12112_27_gram976_run0_eq : (box12112_27_gram930_right.bind (run row12112Orientation.signs 4 0x5120506365326032)) = box12112_27_gram976_run0 := by decide +kernel

private theorem box12112_27_gram976_run : box12112_27_gram930_right.bind (run row12112Orientation.signs 4 0x5120506365326032) = box12112_27_gram976_run0 :=
  box12112_27_gram976_run0_eq

private def box12112_27_gram976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram976_run0 0 0 2 8 (-96003797649718) false).map Grid.toRows)
private def box12112_27_gram976_left : Option (Grid 12) := box12112_27_gram976_leftRows.map Grid.ofRows
private theorem box12112_27_gram976_left_eq : splitChild? row12112Orientation.signs box12112_27_gram976_run0 0 0 2 8 (-96003797649718) false = box12112_27_gram976_left := by decide +kernel

private def box12112_27_gram976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram976_run0 0 0 2 8 (-96003797649718) true).map Grid.toRows)
private def box12112_27_gram976_right : Option (Grid 12) := box12112_27_gram976_rightRows.map Grid.ofRows
private theorem box12112_27_gram976_right_eq : splitChild? row12112Orientation.signs box12112_27_gram976_run0 0 0 2 8 (-96003797649718) true = box12112_27_gram976_right := by decide +kernel

private theorem box12112_27_gram977_run : box12112_27_gram976_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram976_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram976_left

private def box12112_27_gram977_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram976_left 0 0 2 3 (75893301770879) false).map Grid.toRows)
private def box12112_27_gram977_left : Option (Grid 12) := box12112_27_gram977_leftRows.map Grid.ofRows
private theorem box12112_27_gram977_left_eq : splitChild? row12112Orientation.signs box12112_27_gram976_left 0 0 2 3 (75893301770879) false = box12112_27_gram977_left := by decide +kernel

private def box12112_27_gram977_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram976_left 0 0 2 3 (75893301770879) true).map Grid.toRows)
private def box12112_27_gram977_right : Option (Grid 12) := box12112_27_gram977_rightRows.map Grid.ofRows
private theorem box12112_27_gram977_right_eq : splitChild? row12112Orientation.signs box12112_27_gram976_left 0 0 2 3 (75893301770879) true = box12112_27_gram977_right := by decide +kernel

private def box12112_27_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram977_left.bind (run row12112Orientation.signs 3 0xb16261322130))).map Grid.toRows)
private def box12112_27_gram978_run0 : Option (Grid 12) := box12112_27_gram978_run0Rows.map Grid.ofRows
private theorem box12112_27_gram978_run0_eq : (box12112_27_gram977_left.bind (run row12112Orientation.signs 3 0xb16261322130)) = box12112_27_gram978_run0 := by decide +kernel

private theorem box12112_27_gram978_run : box12112_27_gram977_left.bind (run row12112Orientation.signs 3 0xb16261322130) = box12112_27_gram978_run0 :=
  box12112_27_gram978_run0_eq

private def box12112_27_gram978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram978_run0 0 0 3 6 (55861298599161) false).map Grid.toRows)
private def box12112_27_gram978_left : Option (Grid 12) := box12112_27_gram978_leftRows.map Grid.ofRows
private theorem box12112_27_gram978_left_eq : splitChild? row12112Orientation.signs box12112_27_gram978_run0 0 0 3 6 (55861298599161) false = box12112_27_gram978_left := by decide +kernel

private def box12112_27_gram978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram978_run0 0 0 3 6 (55861298599161) true).map Grid.toRows)
private def box12112_27_gram978_right : Option (Grid 12) := box12112_27_gram978_rightRows.map Grid.ofRows
private theorem box12112_27_gram978_right_eq : splitChild? row12112Orientation.signs box12112_27_gram978_run0 0 0 3 6 (55861298599161) true = box12112_27_gram978_right := by decide +kernel

private def box12112_27_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram978_left.bind (run row12112Orientation.signs 6 0x728575637263768386526532))).map Grid.toRows)
private def box12112_27_gram979_run0 : Option (Grid 12) := box12112_27_gram979_run0Rows.map Grid.ofRows
private theorem box12112_27_gram979_run0_eq : (box12112_27_gram978_left.bind (run row12112Orientation.signs 6 0x728575637263768386526532)) = box12112_27_gram979_run0 := by decide +kernel

private theorem box12112_27_gram979_run : box12112_27_gram978_left.bind (run row12112Orientation.signs 6 0x728575637263768386526532) = box12112_27_gram979_run0 :=
  box12112_27_gram979_run0_eq

private def box12112_27_gram979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram979_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram979_left : Option (Grid 12) := box12112_27_gram979_leftRows.map Grid.ofRows
private theorem box12112_27_gram979_left_eq : splitChild? row12112Orientation.signs box12112_27_gram979_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram979_left := by decide +kernel

private def box12112_27_gram979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram979_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram979_right : Option (Grid 12) := box12112_27_gram979_rightRows.map Grid.ofRows
private theorem box12112_27_gram979_right_eq : splitChild? row12112Orientation.signs box12112_27_gram979_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram979_right := by decide +kernel

private def box12112_27_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram979_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b3729286b2638632865281526532513272835382))).map Grid.toRows)
private def box12112_27_gram980_run0 : Option (Grid 12) := box12112_27_gram980_run0Rows.map Grid.ofRows
private theorem box12112_27_gram980_run0_eq : (box12112_27_gram979_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b3729286b2638632865281526532513272835382)) = box12112_27_gram980_run0 := by decide +kernel

private theorem box12112_27_gram980_run : box12112_27_gram979_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b3729286b2638632865281526532513272835382) = box12112_27_gram980_run0 :=
  box12112_27_gram980_run0_eq

private def box12112_27_gram980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram980_run0 0 0 2 3 (67949432265433) false).map Grid.toRows)
private def box12112_27_gram980_left : Option (Grid 12) := box12112_27_gram980_leftRows.map Grid.ofRows
private theorem box12112_27_gram980_left_eq : splitChild? row12112Orientation.signs box12112_27_gram980_run0 0 0 2 3 (67949432265433) false = box12112_27_gram980_left := by decide +kernel

private def box12112_27_gram980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram980_run0 0 0 2 3 (67949432265433) true).map Grid.toRows)
private def box12112_27_gram980_right : Option (Grid 12) := box12112_27_gram980_rightRows.map Grid.ofRows
private theorem box12112_27_gram980_right_eq : splitChild? row12112Orientation.signs box12112_27_gram980_run0 0 0 2 3 (67949432265433) true = box12112_27_gram980_right := by decide +kernel

private def box12112_27_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram980_left.bind (run row12112Orientation.signs 10 0xb1a5a194b563538251829162b132813261322130))).map Grid.toRows)
private def box12112_27_gram981_run0 : Option (Grid 12) := box12112_27_gram981_run0Rows.map Grid.ofRows
private theorem box12112_27_gram981_run0_eq : (box12112_27_gram980_left.bind (run row12112Orientation.signs 10 0xb1a5a194b563538251829162b132813261322130)) = box12112_27_gram981_run0 := by decide +kernel

private theorem box12112_27_gram981_run : box12112_27_gram980_left.bind (run row12112Orientation.signs 10 0xb1a5a194b563538251829162b132813261322130) = box12112_27_gram981_run0 :=
  box12112_27_gram981_run0_eq

def box12112_27_gram981 : Tree 12 := .close 10 0xb1a5a194b563538251829162b132813261322130
private theorem box12112_27_gram981_checked : box12112_27_gram981.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram980_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram981_run (by decide +kernel)

private def box12112_27_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram980_right.bind (run row12112Orientation.signs 17 0x321021b7b1a5a1947283b563b26353825182b3729162653281327132613251322130))).map Grid.toRows)
private def box12112_27_gram982_run0 : Option (Grid 12) := box12112_27_gram982_run0Rows.map Grid.ofRows
private theorem box12112_27_gram982_run0_eq : (box12112_27_gram980_right.bind (run row12112Orientation.signs 17 0x321021b7b1a5a1947283b563b26353825182b3729162653281327132613251322130)) = box12112_27_gram982_run0 := by decide +kernel

private theorem box12112_27_gram982_run : box12112_27_gram980_right.bind (run row12112Orientation.signs 17 0x321021b7b1a5a1947283b563b26353825182b3729162653281327132613251322130) = box12112_27_gram982_run0 :=
  box12112_27_gram982_run0_eq

def box12112_27_gram982 : Tree 12 := .close 17 0x321021b7b1a5a1947283b563b26353825182b3729162653281327132613251322130
private theorem box12112_27_gram982_checked : box12112_27_gram982.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram980_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram982_run (by decide +kernel)

def box12112_27_gram980 : Tree 12 := .split 15 0xb263b372b263b372b263b3729286b2638632865281526532513272835382 2 3 (67949432265433) box12112_27_gram981 box12112_27_gram982
private theorem box12112_27_gram980_checked : box12112_27_gram980.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram979_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram980_run box12112_27_gram980_left_eq box12112_27_gram980_right_eq box12112_27_gram981_checked box12112_27_gram982_checked

private def box12112_27_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram979_right.bind (run row12112Orientation.signs 20 0xb1a5a194b5636582b372b172916271326132513221305386928632867283b2638263658263828632))).map Grid.toRows)
private def box12112_27_gram983_run0 : Option (Grid 12) := box12112_27_gram983_run0Rows.map Grid.ofRows
private theorem box12112_27_gram983_run0_eq : (box12112_27_gram979_right.bind (run row12112Orientation.signs 20 0xb1a5a194b5636582b372b172916271326132513221305386928632867283b2638263658263828632)) = box12112_27_gram983_run0 := by decide +kernel

private theorem box12112_27_gram983_run : box12112_27_gram979_right.bind (run row12112Orientation.signs 20 0xb1a5a194b5636582b372b172916271326132513221305386928632867283b2638263658263828632) = box12112_27_gram983_run0 :=
  box12112_27_gram983_run0_eq

def box12112_27_gram983 : Tree 12 := .close 20 0xb1a5a194b5636582b372b172916271326132513221305386928632867283b2638263658263828632
private theorem box12112_27_gram983_checked : box12112_27_gram983.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram979_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram983_run (by decide +kernel)

def box12112_27_gram979 : Tree 12 := .split 6 0x728575637263768386526532 2 8 (-107299416468304) box12112_27_gram980 box12112_27_gram983
private theorem box12112_27_gram979_checked : box12112_27_gram979.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram978_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram979_run box12112_27_gram979_left_eq box12112_27_gram979_right_eq box12112_27_gram980_checked box12112_27_gram983_checked

private def box12112_27_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram978_right.bind (run row12112Orientation.signs 32 0x423143214310429643b2b3726481403142968465b26343b2b3726481645142515496958665325132538692868632813286738173b263b372763271327283b263b3727285756372637683b263816365326132))).map Grid.toRows)
private def box12112_27_gram984_run0 : Option (Grid 12) := box12112_27_gram984_run0Rows.map Grid.ofRows
private theorem box12112_27_gram984_run0_eq : (box12112_27_gram978_right.bind (run row12112Orientation.signs 32 0x423143214310429643b2b3726481403142968465b26343b2b3726481645142515496958665325132538692868632813286738173b263b372763271327283b263b3727285756372637683b263816365326132)) = box12112_27_gram984_run0 := by decide +kernel

private def box12112_27_gram984_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram984_run0.bind (run row12112Orientation.signs 9 0x423143214310429643b2b372648140314296))).map Grid.toRows)
private def box12112_27_gram984_run32 : Option (Grid 12) := box12112_27_gram984_run32Rows.map Grid.ofRows
private theorem box12112_27_gram984_run32_eq : (box12112_27_gram984_run0.bind (run row12112Orientation.signs 9 0x423143214310429643b2b372648140314296)) = box12112_27_gram984_run32 := by decide +kernel

private theorem box12112_27_gram984_run : box12112_27_gram978_right.bind (run row12112Orientation.signs 41 0x423143214310429643b2b3726481403142968465b26343b2b3726481645142515496958665325132538692868632813286738173b263b372763271327283b263b3727285756372637683b263816365326132) = box12112_27_gram984_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x423143214310429643b2b3726481403142968465b26343b2b3726481645142515496958665325132538692868632813286738173b263b372763271327283b263b3727285756372637683b263816365326132 box12112_27_gram984_run0_eq (box12112_27_gram984_run32_eq)

def box12112_27_gram984 : Tree 12 := .close 41 0x423143214310429643b2b3726481403142968465b26343b2b3726481645142515496958665325132538692868632813286738173b263b372763271327283b263b3727285756372637683b263816365326132
private theorem box12112_27_gram984_checked : box12112_27_gram984.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram978_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram984_run (by decide +kernel)

def box12112_27_gram978 : Tree 12 := .split 3 0xb16261322130 3 6 (55861298599161) box12112_27_gram979 box12112_27_gram984
private theorem box12112_27_gram978_checked : box12112_27_gram978.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram977_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram978_run box12112_27_gram978_left_eq box12112_27_gram978_right_eq box12112_27_gram979_checked box12112_27_gram984_checked

private def box12112_27_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram977_right.bind (run row12112Orientation.signs 9 0x9172752172834253b1626132513272302130))).map Grid.toRows)
private def box12112_27_gram985_run0 : Option (Grid 12) := box12112_27_gram985_run0Rows.map Grid.ofRows
private theorem box12112_27_gram985_run0_eq : (box12112_27_gram977_right.bind (run row12112Orientation.signs 9 0x9172752172834253b1626132513272302130)) = box12112_27_gram985_run0 := by decide +kernel

private theorem box12112_27_gram985_run : box12112_27_gram977_right.bind (run row12112Orientation.signs 9 0x9172752172834253b1626132513272302130) = box12112_27_gram985_run0 :=
  box12112_27_gram985_run0_eq

private def box12112_27_gram985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram985_run0 0 0 3 6 (55861298599161) false).map Grid.toRows)
private def box12112_27_gram985_left : Option (Grid 12) := box12112_27_gram985_leftRows.map Grid.ofRows
private theorem box12112_27_gram985_left_eq : splitChild? row12112Orientation.signs box12112_27_gram985_run0 0 0 3 6 (55861298599161) false = box12112_27_gram985_left := by decide +kernel

private def box12112_27_gram985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram985_run0 0 0 3 6 (55861298599161) true).map Grid.toRows)
private def box12112_27_gram985_right : Option (Grid 12) := box12112_27_gram985_rightRows.map Grid.ofRows
private theorem box12112_27_gram985_right_eq : splitChild? row12112Orientation.signs box12112_27_gram985_run0 0 0 3 6 (55861298599161) true = box12112_27_gram985_right := by decide +kernel

private theorem box12112_27_gram986_run : box12112_27_gram985_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram985_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram985_left

private def box12112_27_gram986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram985_left 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram986_left : Option (Grid 12) := box12112_27_gram986_leftRows.map Grid.ofRows
private theorem box12112_27_gram986_left_eq : splitChild? row12112Orientation.signs box12112_27_gram985_left 0 0 2 8 (-107299416468304) false = box12112_27_gram986_left := by decide +kernel

private def box12112_27_gram986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram985_left 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram986_right : Option (Grid 12) := box12112_27_gram986_rightRows.map Grid.ofRows
private theorem box12112_27_gram986_right_eq : splitChild? row12112Orientation.signs box12112_27_gram985_left 0 0 2 8 (-107299416468304) true = box12112_27_gram986_right := by decide +kernel

private def box12112_27_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram986_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_27_gram987_run0 : Option (Grid 12) := box12112_27_gram987_run0Rows.map Grid.ofRows
private theorem box12112_27_gram987_run0_eq : (box12112_27_gram986_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_27_gram987_run0 := by decide +kernel

private theorem box12112_27_gram987_run : box12112_27_gram986_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_27_gram987_run0 :=
  box12112_27_gram987_run0_eq

private def box12112_27_gram987_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram987_run0 0 0 2 3 (83837171276325) false).map Grid.toRows)
private def box12112_27_gram987_left : Option (Grid 12) := box12112_27_gram987_leftRows.map Grid.ofRows
private theorem box12112_27_gram987_left_eq : splitChild? row12112Orientation.signs box12112_27_gram987_run0 0 0 2 3 (83837171276325) false = box12112_27_gram987_left := by decide +kernel

private def box12112_27_gram987_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram987_run0 0 0 2 3 (83837171276325) true).map Grid.toRows)
private def box12112_27_gram987_right : Option (Grid 12) := box12112_27_gram987_rightRows.map Grid.ofRows
private theorem box12112_27_gram987_right_eq : splitChild? row12112Orientation.signs box12112_27_gram987_run0 0 0 2 3 (83837171276325) true = box12112_27_gram987_right := by decide +kernel

private def box12112_27_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram987_left.bind (run row12112Orientation.signs 32 0xb263b243b372b3424261326163214321643042306194b26342634063b3724031432164304210b2634063b372403143217285b263b372439175214210728572839183b263936281528132613251326032927175212130))).map Grid.toRows)
private def box12112_27_gram988_run0 : Option (Grid 12) := box12112_27_gram988_run0Rows.map Grid.ofRows
private theorem box12112_27_gram988_run0_eq : (box12112_27_gram987_left.bind (run row12112Orientation.signs 32 0xb263b243b372b3424261326163214321643042306194b26342634063b3724031432164304210b2634063b372403143217285b263b372439175214210728572839183b263936281528132613251326032927175212130)) = box12112_27_gram988_run0 := by decide +kernel

private def box12112_27_gram988_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram988_run0.bind (run row12112Orientation.signs 11 0xb263b243b372b3424261326163214321643042306194))).map Grid.toRows)
private def box12112_27_gram988_run32 : Option (Grid 12) := box12112_27_gram988_run32Rows.map Grid.ofRows
private theorem box12112_27_gram988_run32_eq : (box12112_27_gram988_run0.bind (run row12112Orientation.signs 11 0xb263b243b372b3424261326163214321643042306194)) = box12112_27_gram988_run32 := by decide +kernel

private theorem box12112_27_gram988_run : box12112_27_gram987_left.bind (run row12112Orientation.signs 43 0xb263b243b372b3424261326163214321643042306194b26342634063b3724031432164304210b2634063b372403143217285b263b372439175214210728572839183b263936281528132613251326032927175212130) = box12112_27_gram988_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb263b243b372b3424261326163214321643042306194b26342634063b3724031432164304210b2634063b372403143217285b263b372439175214210728572839183b263936281528132613251326032927175212130 box12112_27_gram988_run0_eq (box12112_27_gram988_run32_eq)

def box12112_27_gram988 : Tree 12 := .close 43 0xb263b243b372b3424261326163214321643042306194b26342634063b3724031432164304210b2634063b372403143217285b263b372439175214210728572839183b263936281528132613251326032927175212130
private theorem box12112_27_gram988_checked : box12112_27_gram988.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram987_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram988_run (by decide +kernel)

private def box12112_27_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram987_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183936281326132603292712130))).map Grid.toRows)
private def box12112_27_gram989_run0 : Option (Grid 12) := box12112_27_gram989_run0Rows.map Grid.ofRows
private theorem box12112_27_gram989_run0_eq : (box12112_27_gram987_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183936281326132603292712130)) = box12112_27_gram989_run0 := by decide +kernel

private theorem box12112_27_gram989_run : box12112_27_gram987_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183936281326132603292712130) = box12112_27_gram989_run0 :=
  box12112_27_gram989_run0_eq

def box12112_27_gram989 : Tree 12 := .close 13 0x6194643040314321439142109183936281326132603292712130
private theorem box12112_27_gram989_checked : box12112_27_gram989.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram987_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram989_run (by decide +kernel)

def box12112_27_gram987 : Tree 12 := .split 1 0x7283 2 3 (83837171276325) box12112_27_gram988 box12112_27_gram989
private theorem box12112_27_gram987_checked : box12112_27_gram987.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram986_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram987_run box12112_27_gram987_left_eq box12112_27_gram987_right_eq box12112_27_gram988_checked box12112_27_gram989_checked

private def box12112_27_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram986_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_27_gram990_run0 : Option (Grid 12) := box12112_27_gram990_run0Rows.map Grid.ofRows
private theorem box12112_27_gram990_run0_eq : (box12112_27_gram986_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_27_gram990_run0 := by decide +kernel

private theorem box12112_27_gram990_run : box12112_27_gram986_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_27_gram990_run0 :=
  box12112_27_gram990_run0_eq

private def box12112_27_gram990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram990_run0 0 0 2 3 (83837171276325) false).map Grid.toRows)
private def box12112_27_gram990_left : Option (Grid 12) := box12112_27_gram990_leftRows.map Grid.ofRows
private theorem box12112_27_gram990_left_eq : splitChild? row12112Orientation.signs box12112_27_gram990_run0 0 0 2 3 (83837171276325) false = box12112_27_gram990_left := by decide +kernel

private def box12112_27_gram990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram990_run0 0 0 2 3 (83837171276325) true).map Grid.toRows)
private def box12112_27_gram990_right : Option (Grid 12) := box12112_27_gram990_rightRows.map Grid.ofRows
private theorem box12112_27_gram990_right_eq : splitChild? row12112Orientation.signs box12112_27_gram990_run0 0 0 2 3 (83837171276325) true = box12112_27_gram990_right := by decide +kernel

private def box12112_27_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram990_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372653271325132a1947283b26353829162613292712130))).map Grid.toRows)
private def box12112_27_gram991_run0 : Option (Grid 12) := box12112_27_gram991_run0Rows.map Grid.ofRows
private theorem box12112_27_gram991_run0_eq : (box12112_27_gram990_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372653271325132a1947283b26353829162613292712130)) = box12112_27_gram991_run0 := by decide +kernel

private theorem box12112_27_gram991_run : box12112_27_gram990_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372653271325132a1947283b26353829162613292712130) = box12112_27_gram991_run0 :=
  box12112_27_gram991_run0_eq

def box12112_27_gram991 : Tree 12 := .close 16 0x21b7b1a5b563b263b372653271325132a1947283b26353829162613292712130
private theorem box12112_27_gram991_checked : box12112_27_gram991.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram990_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram991_run (by decide +kernel)

private def box12112_27_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram990_right.bind (run row12112Orientation.signs 8 0x92614251421091626132513292712130))).map Grid.toRows)
private def box12112_27_gram992_run0 : Option (Grid 12) := box12112_27_gram992_run0Rows.map Grid.ofRows
private theorem box12112_27_gram992_run0_eq : (box12112_27_gram990_right.bind (run row12112Orientation.signs 8 0x92614251421091626132513292712130)) = box12112_27_gram992_run0 := by decide +kernel

private theorem box12112_27_gram992_run : box12112_27_gram990_right.bind (run row12112Orientation.signs 8 0x92614251421091626132513292712130) = box12112_27_gram992_run0 :=
  box12112_27_gram992_run0_eq

private def box12112_27_gram992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram992_run0 0 0 3 6 (49972887551607) false).map Grid.toRows)
private def box12112_27_gram992_left : Option (Grid 12) := box12112_27_gram992_leftRows.map Grid.ofRows
private theorem box12112_27_gram992_left_eq : splitChild? row12112Orientation.signs box12112_27_gram992_run0 0 0 3 6 (49972887551607) false = box12112_27_gram992_left := by decide +kernel

private def box12112_27_gram992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram992_run0 0 0 3 6 (49972887551607) true).map Grid.toRows)
private def box12112_27_gram992_right : Option (Grid 12) := box12112_27_gram992_rightRows.map Grid.ofRows
private theorem box12112_27_gram992_right_eq : splitChild? row12112Orientation.signs box12112_27_gram992_run0 0 0 3 6 (49972887551607) true = box12112_27_gram992_right := by decide +kernel

private def box12112_27_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram992_left.bind (run row12112Orientation.signs 9 0x619464304031432143919362916261326032))).map Grid.toRows)
private def box12112_27_gram993_run0 : Option (Grid 12) := box12112_27_gram993_run0Rows.map Grid.ofRows
private theorem box12112_27_gram993_run0_eq : (box12112_27_gram992_left.bind (run row12112Orientation.signs 9 0x619464304031432143919362916261326032)) = box12112_27_gram993_run0 := by decide +kernel

private theorem box12112_27_gram993_run : box12112_27_gram992_left.bind (run row12112Orientation.signs 9 0x619464304031432143919362916261326032) = box12112_27_gram993_run0 :=
  box12112_27_gram993_run0_eq

def box12112_27_gram993 : Tree 12 := .close 9 0x619464304031432143919362916261326032
private theorem box12112_27_gram993_checked : box12112_27_gram993.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram992_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram993_run (by decide +kernel)

private def box12112_27_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram992_right.bind (run row12112Orientation.signs 7 0x6194643040314321439193626032))).map Grid.toRows)
private def box12112_27_gram994_run0 : Option (Grid 12) := box12112_27_gram994_run0Rows.map Grid.ofRows
private theorem box12112_27_gram994_run0_eq : (box12112_27_gram992_right.bind (run row12112Orientation.signs 7 0x6194643040314321439193626032)) = box12112_27_gram994_run0 := by decide +kernel

private theorem box12112_27_gram994_run : box12112_27_gram992_right.bind (run row12112Orientation.signs 7 0x6194643040314321439193626032) = box12112_27_gram994_run0 :=
  box12112_27_gram994_run0_eq

def box12112_27_gram994 : Tree 12 := .close 7 0x6194643040314321439193626032
private theorem box12112_27_gram994_checked : box12112_27_gram994.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram992_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram994_run (by decide +kernel)

def box12112_27_gram992 : Tree 12 := .split 8 0x92614251421091626132513292712130 3 6 (49972887551607) box12112_27_gram993 box12112_27_gram994
private theorem box12112_27_gram992_checked : box12112_27_gram992.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram990_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram992_run box12112_27_gram992_left_eq box12112_27_gram992_right_eq box12112_27_gram993_checked box12112_27_gram994_checked

def box12112_27_gram990 : Tree 12 := .split 1 0x7285 2 3 (83837171276325) box12112_27_gram991 box12112_27_gram992
private theorem box12112_27_gram990_checked : box12112_27_gram990.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram986_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram990_run box12112_27_gram990_left_eq box12112_27_gram990_right_eq box12112_27_gram991_checked box12112_27_gram992_checked

def box12112_27_gram986 : Tree 12 := .split 0 0x0 2 8 (-107299416468304) box12112_27_gram987 box12112_27_gram990
private theorem box12112_27_gram986_checked : box12112_27_gram986.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram985_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram986_run box12112_27_gram986_left_eq box12112_27_gram986_right_eq box12112_27_gram987_checked box12112_27_gram990_checked

private theorem box12112_27_gram995_run : box12112_27_gram985_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram985_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram985_right

private def box12112_27_gram995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram985_right 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram995_left : Option (Grid 12) := box12112_27_gram995_leftRows.map Grid.ofRows
private theorem box12112_27_gram995_left_eq : splitChild? row12112Orientation.signs box12112_27_gram985_right 0 0 2 8 (-107299416468304) false = box12112_27_gram995_left := by decide +kernel

private def box12112_27_gram995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram985_right 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram995_right : Option (Grid 12) := box12112_27_gram995_rightRows.map Grid.ofRows
private theorem box12112_27_gram995_right_eq : splitChild? row12112Orientation.signs box12112_27_gram985_right 0 0 2 8 (-107299416468304) true = box12112_27_gram995_right := by decide +kernel

private theorem box12112_27_gram996_run : box12112_27_gram995_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram995_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram995_left

private def box12112_27_gram996_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram995_left 0 0 2 3 (83837171276325) false).map Grid.toRows)
private def box12112_27_gram996_left : Option (Grid 12) := box12112_27_gram996_leftRows.map Grid.ofRows
private theorem box12112_27_gram996_left_eq : splitChild? row12112Orientation.signs box12112_27_gram995_left 0 0 2 3 (83837171276325) false = box12112_27_gram996_left := by decide +kernel

private def box12112_27_gram996_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram995_left 0 0 2 3 (83837171276325) true).map Grid.toRows)
private def box12112_27_gram996_right : Option (Grid 12) := box12112_27_gram996_rightRows.map Grid.ofRows
private theorem box12112_27_gram996_right_eq : splitChild? row12112Orientation.signs box12112_27_gram995_left 0 0 2 3 (83837171276325) true = box12112_27_gram996_right := by decide +kernel

private def box12112_27_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram996_left.bind (run row12112Orientation.signs 30 0xb241b42142304263b172b432403143214296b263b37264304210b263b372403143217285b26343917521421072857283936291626132513292712130))).map Grid.toRows)
private def box12112_27_gram997_run0 : Option (Grid 12) := box12112_27_gram997_run0Rows.map Grid.ofRows
private theorem box12112_27_gram997_run0_eq : (box12112_27_gram996_left.bind (run row12112Orientation.signs 30 0xb241b42142304263b172b432403143214296b263b37264304210b263b372403143217285b26343917521421072857283936291626132513292712130)) = box12112_27_gram997_run0 := by decide +kernel

private theorem box12112_27_gram997_run : box12112_27_gram996_left.bind (run row12112Orientation.signs 30 0xb241b42142304263b172b432403143214296b263b37264304210b263b372403143217285b26343917521421072857283936291626132513292712130) = box12112_27_gram997_run0 :=
  box12112_27_gram997_run0_eq

def box12112_27_gram997 : Tree 12 := .close 30 0xb241b42142304263b172b432403143214296b263b37264304210b263b372403143217285b26343917521421072857283936291626132513292712130
private theorem box12112_27_gram997_checked : box12112_27_gram997.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram996_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram997_run (by decide +kernel)

private def box12112_27_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram996_right.bind (run row12112Orientation.signs 17 0x60316321619464304063403143214391425142109362916261325132603292712130))).map Grid.toRows)
private def box12112_27_gram998_run0 : Option (Grid 12) := box12112_27_gram998_run0Rows.map Grid.ofRows
private theorem box12112_27_gram998_run0_eq : (box12112_27_gram996_right.bind (run row12112Orientation.signs 17 0x60316321619464304063403143214391425142109362916261325132603292712130)) = box12112_27_gram998_run0 := by decide +kernel

private theorem box12112_27_gram998_run : box12112_27_gram996_right.bind (run row12112Orientation.signs 17 0x60316321619464304063403143214391425142109362916261325132603292712130) = box12112_27_gram998_run0 :=
  box12112_27_gram998_run0_eq

def box12112_27_gram998 : Tree 12 := .close 17 0x60316321619464304063403143214391425142109362916261325132603292712130
private theorem box12112_27_gram998_checked : box12112_27_gram998.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram996_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram998_run (by decide +kernel)

def box12112_27_gram996 : Tree 12 := .split 0 0x0 2 3 (83837171276325) box12112_27_gram997 box12112_27_gram998
private theorem box12112_27_gram996_checked : box12112_27_gram996.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram995_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram996_run box12112_27_gram996_left_eq box12112_27_gram996_right_eq box12112_27_gram997_checked box12112_27_gram998_checked

private def box12112_27_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram995_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_27_gram999_run0 : Option (Grid 12) := box12112_27_gram999_run0Rows.map Grid.ofRows
private theorem box12112_27_gram999_run0_eq : (box12112_27_gram995_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_27_gram999_run0 := by decide +kernel

private theorem box12112_27_gram999_run : box12112_27_gram995_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_27_gram999_run0 :=
  box12112_27_gram999_run0_eq

private def box12112_27_gram999_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram999_run0 0 0 2 3 (83837171276325) false).map Grid.toRows)
private def box12112_27_gram999_left : Option (Grid 12) := box12112_27_gram999_leftRows.map Grid.ofRows
private theorem box12112_27_gram999_left_eq : splitChild? row12112Orientation.signs box12112_27_gram999_run0 0 0 2 3 (83837171276325) false = box12112_27_gram999_left := by decide +kernel

private def box12112_27_gram999_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram999_run0 0 0 2 3 (83837171276325) true).map Grid.toRows)
private def box12112_27_gram999_right : Option (Grid 12) := box12112_27_gram999_rightRows.map Grid.ofRows
private theorem box12112_27_gram999_right_eq : splitChild? row12112Orientation.signs box12112_27_gram999_run0 0 0 2 3 (83837171276325) true = box12112_27_gram999_right := by decide +kernel

private def box12112_27_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram999_left.bind (run row12112Orientation.signs 18 0x71b6b1a5b563b372b1727632653271325132a19476837283b26353829162613292712130))).map Grid.toRows)
private def box12112_27_gram1000_run0 : Option (Grid 12) := box12112_27_gram1000_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1000_run0_eq : (box12112_27_gram999_left.bind (run row12112Orientation.signs 18 0x71b6b1a5b563b372b1727632653271325132a19476837283b26353829162613292712130)) = box12112_27_gram1000_run0 := by decide +kernel

private theorem box12112_27_gram1000_run : box12112_27_gram999_left.bind (run row12112Orientation.signs 18 0x71b6b1a5b563b372b1727632653271325132a19476837283b26353829162613292712130) = box12112_27_gram1000_run0 :=
  box12112_27_gram1000_run0_eq

def box12112_27_gram1000 : Tree 12 := .close 18 0x71b6b1a5b563b372b1727632653271325132a19476837283b26353829162613292712130
private theorem box12112_27_gram1000_checked : box12112_27_gram1000.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram999_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1000_run (by decide +kernel)

private def box12112_27_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram999_right.bind (run row12112Orientation.signs 17 0x60316321619464304063403143214391425142109362916261325132603292712130))).map Grid.toRows)
private def box12112_27_gram1001_run0 : Option (Grid 12) := box12112_27_gram1001_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1001_run0_eq : (box12112_27_gram999_right.bind (run row12112Orientation.signs 17 0x60316321619464304063403143214391425142109362916261325132603292712130)) = box12112_27_gram1001_run0 := by decide +kernel

private theorem box12112_27_gram1001_run : box12112_27_gram999_right.bind (run row12112Orientation.signs 17 0x60316321619464304063403143214391425142109362916261325132603292712130) = box12112_27_gram1001_run0 :=
  box12112_27_gram1001_run0_eq

def box12112_27_gram1001 : Tree 12 := .close 17 0x60316321619464304063403143214391425142109362916261325132603292712130
private theorem box12112_27_gram1001_checked : box12112_27_gram1001.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram999_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1001_run (by decide +kernel)

def box12112_27_gram999 : Tree 12 := .split 1 0x7285 2 3 (83837171276325) box12112_27_gram1000 box12112_27_gram1001
private theorem box12112_27_gram999_checked : box12112_27_gram999.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram995_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram999_run box12112_27_gram999_left_eq box12112_27_gram999_right_eq box12112_27_gram1000_checked box12112_27_gram1001_checked

def box12112_27_gram995 : Tree 12 := .split 0 0x0 2 8 (-107299416468304) box12112_27_gram996 box12112_27_gram999
private theorem box12112_27_gram995_checked : box12112_27_gram995.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram985_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram995_run box12112_27_gram995_left_eq box12112_27_gram995_right_eq box12112_27_gram996_checked box12112_27_gram999_checked

def box12112_27_gram985 : Tree 12 := .split 9 0x9172752172834253b1626132513272302130 3 6 (55861298599161) box12112_27_gram986 box12112_27_gram995
private theorem box12112_27_gram985_checked : box12112_27_gram985.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram977_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram985_run box12112_27_gram985_left_eq box12112_27_gram985_right_eq box12112_27_gram986_checked box12112_27_gram995_checked

def box12112_27_gram977 : Tree 12 := .split 0 0x0 2 3 (75893301770879) box12112_27_gram978 box12112_27_gram985
private theorem box12112_27_gram977_checked : box12112_27_gram977.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram976_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram977_run box12112_27_gram977_left_eq box12112_27_gram977_right_eq box12112_27_gram978_checked box12112_27_gram985_checked

private def box12112_27_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram976_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_27_gram1002_run0 : Option (Grid 12) := box12112_27_gram1002_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1002_run0_eq : (box12112_27_gram976_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_27_gram1002_run0 := by decide +kernel

private theorem box12112_27_gram1002_run : box12112_27_gram976_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_27_gram1002_run0 :=
  box12112_27_gram1002_run0_eq

private def box12112_27_gram1002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1002_run0 0 0 2 3 (75893301770879) false).map Grid.toRows)
private def box12112_27_gram1002_left : Option (Grid 12) := box12112_27_gram1002_leftRows.map Grid.ofRows
private theorem box12112_27_gram1002_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1002_run0 0 0 2 3 (75893301770879) false = box12112_27_gram1002_left := by decide +kernel

private def box12112_27_gram1002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1002_run0 0 0 2 3 (75893301770879) true).map Grid.toRows)
private def box12112_27_gram1002_right : Option (Grid 12) := box12112_27_gram1002_rightRows.map Grid.ofRows
private theorem box12112_27_gram1002_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1002_run0 0 0 2 3 (75893301770879) true = box12112_27_gram1002_right := by decide +kernel

private def box12112_27_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1002_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_27_gram1003_run0 : Option (Grid 12) := box12112_27_gram1003_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1003_run0_eq : (box12112_27_gram1002_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_27_gram1003_run0 := by decide +kernel

private theorem box12112_27_gram1003_run : box12112_27_gram1002_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_27_gram1003_run0 :=
  box12112_27_gram1003_run0_eq

def box12112_27_gram1003 : Tree 12 := .close 3 0x865286326532
private theorem box12112_27_gram1003_checked : box12112_27_gram1003.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1002_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1003_run (by decide +kernel)

private def box12112_27_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1002_right.bind (run row12112Orientation.signs 6 0x865265329271726353822130))).map Grid.toRows)
private def box12112_27_gram1004_run0 : Option (Grid 12) := box12112_27_gram1004_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1004_run0_eq : (box12112_27_gram1002_right.bind (run row12112Orientation.signs 6 0x865265329271726353822130)) = box12112_27_gram1004_run0 := by decide +kernel

private theorem box12112_27_gram1004_run : box12112_27_gram1002_right.bind (run row12112Orientation.signs 6 0x865265329271726353822130) = box12112_27_gram1004_run0 :=
  box12112_27_gram1004_run0_eq

private def box12112_27_gram1004_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1004_run0 0 0 3 6 (55861298599161) false).map Grid.toRows)
private def box12112_27_gram1004_left : Option (Grid 12) := box12112_27_gram1004_leftRows.map Grid.ofRows
private theorem box12112_27_gram1004_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1004_run0 0 0 3 6 (55861298599161) false = box12112_27_gram1004_left := by decide +kernel

private def box12112_27_gram1004_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1004_run0 0 0 3 6 (55861298599161) true).map Grid.toRows)
private def box12112_27_gram1004_right : Option (Grid 12) := box12112_27_gram1004_rightRows.map Grid.ofRows
private theorem box12112_27_gram1004_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1004_run0 0 0 3 6 (55861298599161) true = box12112_27_gram1004_right := by decide +kernel

private def box12112_27_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1004_left.bind (run row12112Orientation.signs 19 0x3120218661949162648184656582653281325486538692868263916381636582936286326132))).map Grid.toRows)
private def box12112_27_gram1005_run0 : Option (Grid 12) := box12112_27_gram1005_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1005_run0_eq : (box12112_27_gram1004_left.bind (run row12112Orientation.signs 19 0x3120218661949162648184656582653281325486538692868263916381636582936286326132)) = box12112_27_gram1005_run0 := by decide +kernel

private theorem box12112_27_gram1005_run : box12112_27_gram1004_left.bind (run row12112Orientation.signs 19 0x3120218661949162648184656582653281325486538692868263916381636582936286326132) = box12112_27_gram1005_run0 :=
  box12112_27_gram1005_run0_eq

def box12112_27_gram1005 : Tree 12 := .close 19 0x3120218661949162648184656582653281325486538692868263916381636582936286326132
private theorem box12112_27_gram1005_checked : box12112_27_gram1005.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1004_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1005_run (by decide +kernel)

private def box12112_27_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1004_right.bind (run row12112Orientation.signs 30 0x714274814281846142512130742054984298849695869286328651868465728371837263816370638632813261326032768381636382865265326132))).map Grid.toRows)
private def box12112_27_gram1006_run0 : Option (Grid 12) := box12112_27_gram1006_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1006_run0_eq : (box12112_27_gram1004_right.bind (run row12112Orientation.signs 30 0x714274814281846142512130742054984298849695869286328651868465728371837263816370638632813261326032768381636382865265326132)) = box12112_27_gram1006_run0 := by decide +kernel

private theorem box12112_27_gram1006_run : box12112_27_gram1004_right.bind (run row12112Orientation.signs 30 0x714274814281846142512130742054984298849695869286328651868465728371837263816370638632813261326032768381636382865265326132) = box12112_27_gram1006_run0 :=
  box12112_27_gram1006_run0_eq

def box12112_27_gram1006 : Tree 12 := .close 30 0x714274814281846142512130742054984298849695869286328651868465728371837263816370638632813261326032768381636382865265326132
private theorem box12112_27_gram1006_checked : box12112_27_gram1006.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1004_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1006_run (by decide +kernel)

def box12112_27_gram1004 : Tree 12 := .split 6 0x865265329271726353822130 3 6 (55861298599161) box12112_27_gram1005 box12112_27_gram1006
private theorem box12112_27_gram1004_checked : box12112_27_gram1004.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1002_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1004_run box12112_27_gram1004_left_eq box12112_27_gram1004_right_eq box12112_27_gram1005_checked box12112_27_gram1006_checked

def box12112_27_gram1002 : Tree 12 := .split 1 0x4285 2 3 (75893301770879) box12112_27_gram1003 box12112_27_gram1004
private theorem box12112_27_gram1002_checked : box12112_27_gram1002.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram976_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1002_run box12112_27_gram1002_left_eq box12112_27_gram1002_right_eq box12112_27_gram1003_checked box12112_27_gram1004_checked

def box12112_27_gram976 : Tree 12 := .split 4 0x5120506365326032 2 8 (-96003797649718) box12112_27_gram977 box12112_27_gram1002
theorem box12112_27_gram976_checked : box12112_27_gram976.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram930_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram976_run box12112_27_gram976_left_eq box12112_27_gram976_right_eq box12112_27_gram977_checked box12112_27_gram1002_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
