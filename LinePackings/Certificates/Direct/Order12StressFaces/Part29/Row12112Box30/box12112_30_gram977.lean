module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_30_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram976_left.bind (run row12112Orientation.signs 4 0x5120506365326032))).map Grid.toRows)
private def box12112_30_gram977_run0 : Option (Grid 12) := box12112_30_gram977_run0Rows.map Grid.ofRows
private theorem box12112_30_gram977_run0_eq : (box12112_30_gram976_left.bind (run row12112Orientation.signs 4 0x5120506365326032)) = box12112_30_gram977_run0 := by decide +kernel

private theorem box12112_30_gram977_run : box12112_30_gram976_left.bind (run row12112Orientation.signs 4 0x5120506365326032) = box12112_30_gram977_run0 :=
  box12112_30_gram977_run0_eq

private def box12112_30_gram977_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram977_run0 0 0 2 8 (-97240534856991) false).map Grid.toRows)
private def box12112_30_gram977_left : Option (Grid 12) := box12112_30_gram977_leftRows.map Grid.ofRows
private theorem box12112_30_gram977_left_eq : splitChild? row12112Orientation.signs box12112_30_gram977_run0 0 0 2 8 (-97240534856991) false = box12112_30_gram977_left := by decide +kernel

private def box12112_30_gram977_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram977_run0 0 0 2 8 (-97240534856991) true).map Grid.toRows)
private def box12112_30_gram977_right : Option (Grid 12) := box12112_30_gram977_rightRows.map Grid.ofRows
private theorem box12112_30_gram977_right_eq : splitChild? row12112Orientation.signs box12112_30_gram977_run0 0 0 2 8 (-97240534856991) true = box12112_30_gram977_right := by decide +kernel

private theorem box12112_30_gram978_run : box12112_30_gram977_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram977_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram977_left

private def box12112_30_gram978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram977_left 0 0 2 3 (77231597979824) false).map Grid.toRows)
private def box12112_30_gram978_left : Option (Grid 12) := box12112_30_gram978_leftRows.map Grid.ofRows
private theorem box12112_30_gram978_left_eq : splitChild? row12112Orientation.signs box12112_30_gram977_left 0 0 2 3 (77231597979824) false = box12112_30_gram978_left := by decide +kernel

private def box12112_30_gram978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram977_left 0 0 2 3 (77231597979824) true).map Grid.toRows)
private def box12112_30_gram978_right : Option (Grid 12) := box12112_30_gram978_rightRows.map Grid.ofRows
private theorem box12112_30_gram978_right_eq : splitChild? row12112Orientation.signs box12112_30_gram977_left 0 0 2 3 (77231597979824) true = box12112_30_gram978_right := by decide +kernel

private def box12112_30_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram978_left.bind (run row12112Orientation.signs 3 0xb16261322130))).map Grid.toRows)
private def box12112_30_gram979_run0 : Option (Grid 12) := box12112_30_gram979_run0Rows.map Grid.ofRows
private theorem box12112_30_gram979_run0_eq : (box12112_30_gram978_left.bind (run row12112Orientation.signs 3 0xb16261322130)) = box12112_30_gram979_run0 := by decide +kernel

private theorem box12112_30_gram979_run : box12112_30_gram978_left.bind (run row12112Orientation.signs 3 0xb16261322130) = box12112_30_gram979_run0 :=
  box12112_30_gram979_run0_eq

private def box12112_30_gram979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram979_run0 0 0 3 6 (33540154705774) false).map Grid.toRows)
private def box12112_30_gram979_left : Option (Grid 12) := box12112_30_gram979_leftRows.map Grid.ofRows
private theorem box12112_30_gram979_left_eq : splitChild? row12112Orientation.signs box12112_30_gram979_run0 0 0 3 6 (33540154705774) false = box12112_30_gram979_left := by decide +kernel

private def box12112_30_gram979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram979_run0 0 0 3 6 (33540154705774) true).map Grid.toRows)
private def box12112_30_gram979_right : Option (Grid 12) := box12112_30_gram979_rightRows.map Grid.ofRows
private theorem box12112_30_gram979_right_eq : splitChild? row12112Orientation.signs box12112_30_gram979_run0 0 0 3 6 (33540154705774) true = box12112_30_gram979_right := by decide +kernel

private def box12112_30_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram979_left.bind (run row12112Orientation.signs 4 0x7563768365326132))).map Grid.toRows)
private def box12112_30_gram980_run0 : Option (Grid 12) := box12112_30_gram980_run0Rows.map Grid.ofRows
private theorem box12112_30_gram980_run0_eq : (box12112_30_gram979_left.bind (run row12112Orientation.signs 4 0x7563768365326132)) = box12112_30_gram980_run0 := by decide +kernel

private theorem box12112_30_gram980_run : box12112_30_gram979_left.bind (run row12112Orientation.signs 4 0x7563768365326132) = box12112_30_gram980_run0 :=
  box12112_30_gram980_run0_eq

private def box12112_30_gram980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram980_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram980_left : Option (Grid 12) := box12112_30_gram980_leftRows.map Grid.ofRows
private theorem box12112_30_gram980_left_eq : splitChild? row12112Orientation.signs box12112_30_gram980_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram980_left := by decide +kernel

private def box12112_30_gram980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram980_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram980_right : Option (Grid 12) := box12112_30_gram980_rightRows.map Grid.ofRows
private theorem box12112_30_gram980_right_eq : splitChild? row12112Orientation.signs box12112_30_gram980_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram980_right := by decide +kernel

private def box12112_30_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram980_left.bind (run row12112Orientation.signs 5 0x91639362927172857283))).map Grid.toRows)
private def box12112_30_gram981_run0 : Option (Grid 12) := box12112_30_gram981_run0Rows.map Grid.ofRows
private theorem box12112_30_gram981_run0_eq : (box12112_30_gram980_left.bind (run row12112Orientation.signs 5 0x91639362927172857283)) = box12112_30_gram981_run0 := by decide +kernel

private theorem box12112_30_gram981_run : box12112_30_gram980_left.bind (run row12112Orientation.signs 5 0x91639362927172857283) = box12112_30_gram981_run0 :=
  box12112_30_gram981_run0_eq

private def box12112_30_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram981_run0 0 0 2 3 (69339060308787) false).map Grid.toRows)
private def box12112_30_gram981_left : Option (Grid 12) := box12112_30_gram981_leftRows.map Grid.ofRows
private theorem box12112_30_gram981_left_eq : splitChild? row12112Orientation.signs box12112_30_gram981_run0 0 0 2 3 (69339060308787) false = box12112_30_gram981_left := by decide +kernel

private def box12112_30_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram981_run0 0 0 2 3 (69339060308787) true).map Grid.toRows)
private def box12112_30_gram981_right : Option (Grid 12) := box12112_30_gram981_rightRows.map Grid.ofRows
private theorem box12112_30_gram981_right_eq : splitChild? row12112Orientation.signs box12112_30_gram981_run0 0 0 2 3 (69339060308787) true = box12112_30_gram981_right := by decide +kernel

private def box12112_30_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram981_left.bind (run row12112Orientation.signs 23 0x825151bab1a5b563b372b172b263b3726532813271325132a19472839183b2635382936281528132513292712130))).map Grid.toRows)
private def box12112_30_gram982_run0 : Option (Grid 12) := box12112_30_gram982_run0Rows.map Grid.ofRows
private theorem box12112_30_gram982_run0_eq : (box12112_30_gram981_left.bind (run row12112Orientation.signs 23 0x825151bab1a5b563b372b172b263b3726532813271325132a19472839183b2635382936281528132513292712130)) = box12112_30_gram982_run0 := by decide +kernel

private theorem box12112_30_gram982_run : box12112_30_gram981_left.bind (run row12112Orientation.signs 23 0x825151bab1a5b563b372b172b263b3726532813271325132a19472839183b2635382936281528132513292712130) = box12112_30_gram982_run0 :=
  box12112_30_gram982_run0_eq

def box12112_30_gram982 : Tree 12 := .close 23 0x825151bab1a5b563b372b172b263b3726532813271325132a19472839183b2635382936281528132513292712130
private theorem box12112_30_gram982_checked : box12112_30_gram982.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram981_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram982_run (by decide +kernel)

private def box12112_30_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram981_right.bind (run row12112Orientation.signs 32 0xb1a5a154546151baa152a2b1b1a5b563b263b372b172b263b372b263b372b263b37271327283b2635182813272858152653251327521a194728391835382936281326132513292712130))).map Grid.toRows)
private def box12112_30_gram983_run0 : Option (Grid 12) := box12112_30_gram983_run0Rows.map Grid.ofRows
private theorem box12112_30_gram983_run0_eq : (box12112_30_gram981_right.bind (run row12112Orientation.signs 32 0xb1a5a154546151baa152a2b1b1a5b563b263b372b172b263b372b263b372b263b37271327283b2635182813272858152653251327521a194728391835382936281326132513292712130)) = box12112_30_gram983_run0 := by decide +kernel

private def box12112_30_gram983_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram983_run0.bind (run row12112Orientation.signs 5 0xb1a5a154546151baa152))).map Grid.toRows)
private def box12112_30_gram983_run32 : Option (Grid 12) := box12112_30_gram983_run32Rows.map Grid.ofRows
private theorem box12112_30_gram983_run32_eq : (box12112_30_gram983_run0.bind (run row12112Orientation.signs 5 0xb1a5a154546151baa152)) = box12112_30_gram983_run32 := by decide +kernel

private theorem box12112_30_gram983_run : box12112_30_gram981_right.bind (run row12112Orientation.signs 37 0xb1a5a154546151baa152a2b1b1a5b563b263b372b172b263b372b263b372b263b37271327283b2635182813272858152653251327521a194728391835382936281326132513292712130) = box12112_30_gram983_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a5a154546151baa152a2b1b1a5b563b263b372b172b263b372b263b372b263b37271327283b2635182813272858152653251327521a194728391835382936281326132513292712130 box12112_30_gram983_run0_eq (box12112_30_gram983_run32_eq)

def box12112_30_gram983 : Tree 12 := .close 37 0xb1a5a154546151baa152a2b1b1a5b563b263b372b172b263b372b263b372b263b37271327283b2635182813272858152653251327521a194728391835382936281326132513292712130
private theorem box12112_30_gram983_checked : box12112_30_gram983.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram981_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram983_run (by decide +kernel)

def box12112_30_gram981 : Tree 12 := .split 5 0x91639362927172857283 2 3 (69339060308787) box12112_30_gram982 box12112_30_gram983
private theorem box12112_30_gram981_checked : box12112_30_gram981.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram980_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram981_run box12112_30_gram981_left_eq box12112_30_gram981_right_eq box12112_30_gram982_checked box12112_30_gram983_checked

private def box12112_30_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram980_right.bind (run row12112Orientation.signs 32 0x619464b3b463b432648184314321431042104081403143b2b372425154969586b263b372b263b3726532b263b376768372839182518286328132513272854285816353828652))).map Grid.toRows)
private def box12112_30_gram984_run0 : Option (Grid 12) := box12112_30_gram984_run0Rows.map Grid.ofRows
private theorem box12112_30_gram984_run0_eq : (box12112_30_gram980_right.bind (run row12112Orientation.signs 32 0x619464b3b463b432648184314321431042104081403143b2b372425154969586b263b372b263b3726532b263b376768372839182518286328132513272854285816353828652)) = box12112_30_gram984_run0 := by decide +kernel

private def box12112_30_gram984_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram984_run0.bind (run row12112Orientation.signs 3 0x619464b3b463))).map Grid.toRows)
private def box12112_30_gram984_run32 : Option (Grid 12) := box12112_30_gram984_run32Rows.map Grid.ofRows
private theorem box12112_30_gram984_run32_eq : (box12112_30_gram984_run0.bind (run row12112Orientation.signs 3 0x619464b3b463)) = box12112_30_gram984_run32 := by decide +kernel

private theorem box12112_30_gram984_run : box12112_30_gram980_right.bind (run row12112Orientation.signs 35 0x619464b3b463b432648184314321431042104081403143b2b372425154969586b263b372b263b3726532b263b376768372839182518286328132513272854285816353828652) = box12112_30_gram984_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x619464b3b463b432648184314321431042104081403143b2b372425154969586b263b372b263b3726532b263b376768372839182518286328132513272854285816353828652 box12112_30_gram984_run0_eq (box12112_30_gram984_run32_eq)

def box12112_30_gram984 : Tree 12 := .close 35 0x619464b3b463b432648184314321431042104081403143b2b372425154969586b263b372b263b3726532b263b376768372839182518286328132513272854285816353828652
private theorem box12112_30_gram984_checked : box12112_30_gram984.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram980_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram984_run (by decide +kernel)

def box12112_30_gram980 : Tree 12 := .split 4 0x7563768365326132 2 8 (-108467895340889) box12112_30_gram981 box12112_30_gram984
private theorem box12112_30_gram980_checked : box12112_30_gram980.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram979_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram980_run box12112_30_gram980_left_eq box12112_30_gram980_right_eq box12112_30_gram981_checked box12112_30_gram984_checked

private def box12112_30_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram979_right.bind (run row12112Orientation.signs 4 0x7563768365326132))).map Grid.toRows)
private def box12112_30_gram985_run0 : Option (Grid 12) := box12112_30_gram985_run0Rows.map Grid.ofRows
private theorem box12112_30_gram985_run0_eq : (box12112_30_gram979_right.bind (run row12112Orientation.signs 4 0x7563768365326132)) = box12112_30_gram985_run0 := by decide +kernel

private theorem box12112_30_gram985_run : box12112_30_gram979_right.bind (run row12112Orientation.signs 4 0x7563768365326132) = box12112_30_gram985_run0 :=
  box12112_30_gram985_run0_eq

private def box12112_30_gram985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram985_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram985_left : Option (Grid 12) := box12112_30_gram985_leftRows.map Grid.ofRows
private theorem box12112_30_gram985_left_eq : splitChild? row12112Orientation.signs box12112_30_gram985_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram985_left := by decide +kernel

private def box12112_30_gram985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram985_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram985_right : Option (Grid 12) := box12112_30_gram985_rightRows.map Grid.ofRows
private theorem box12112_30_gram985_right_eq : splitChild? row12112Orientation.signs box12112_30_gram985_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram985_right := by decide +kernel

private def box12112_30_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram985_left.bind (run row12112Orientation.signs 5 0x91639362927172857283))).map Grid.toRows)
private def box12112_30_gram986_run0 : Option (Grid 12) := box12112_30_gram986_run0Rows.map Grid.ofRows
private theorem box12112_30_gram986_run0_eq : (box12112_30_gram985_left.bind (run row12112Orientation.signs 5 0x91639362927172857283)) = box12112_30_gram986_run0 := by decide +kernel

private theorem box12112_30_gram986_run : box12112_30_gram985_left.bind (run row12112Orientation.signs 5 0x91639362927172857283) = box12112_30_gram986_run0 :=
  box12112_30_gram986_run0_eq

private def box12112_30_gram986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram986_run0 0 0 2 3 (69339060308787) false).map Grid.toRows)
private def box12112_30_gram986_left : Option (Grid 12) := box12112_30_gram986_leftRows.map Grid.ofRows
private theorem box12112_30_gram986_left_eq : splitChild? row12112Orientation.signs box12112_30_gram986_run0 0 0 2 3 (69339060308787) false = box12112_30_gram986_left := by decide +kernel

private def box12112_30_gram986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram986_run0 0 0 2 3 (69339060308787) true).map Grid.toRows)
private def box12112_30_gram986_right : Option (Grid 12) := box12112_30_gram986_rightRows.map Grid.ofRows
private theorem box12112_30_gram986_right_eq : splitChild? row12112Orientation.signs box12112_30_gram986_run0 0 0 2 3 (69339060308787) true = box12112_30_gram986_right := by decide +kernel

private def box12112_30_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram986_left.bind (run row12112Orientation.signs 32 0x5431432154ba51bab1a54285b465b56343b2b372b172648154614251549695868465b263b37286326532813271325132a1947283b263538291628652815265326132513292712130))).map Grid.toRows)
private def box12112_30_gram987_run0 : Option (Grid 12) := box12112_30_gram987_run0Rows.map Grid.ofRows
private theorem box12112_30_gram987_run0_eq : (box12112_30_gram986_left.bind (run row12112Orientation.signs 32 0x5431432154ba51bab1a54285b465b56343b2b372b172648154614251549695868465b263b37286326532813271325132a1947283b263538291628652815265326132513292712130)) = box12112_30_gram987_run0 := by decide +kernel

private def box12112_30_gram987_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram987_run0.bind (run row12112Orientation.signs 4 0x5431432154ba51ba))).map Grid.toRows)
private def box12112_30_gram987_run32 : Option (Grid 12) := box12112_30_gram987_run32Rows.map Grid.ofRows
private theorem box12112_30_gram987_run32_eq : (box12112_30_gram987_run0.bind (run row12112Orientation.signs 4 0x5431432154ba51ba)) = box12112_30_gram987_run32 := by decide +kernel

private theorem box12112_30_gram987_run : box12112_30_gram986_left.bind (run row12112Orientation.signs 36 0x5431432154ba51bab1a54285b465b56343b2b372b172648154614251549695868465b263b37286326532813271325132a1947283b263538291628652815265326132513292712130) = box12112_30_gram987_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x5431432154ba51bab1a54285b465b56343b2b372b172648154614251549695868465b263b37286326532813271325132a1947283b263538291628652815265326132513292712130 box12112_30_gram987_run0_eq (box12112_30_gram987_run32_eq)

def box12112_30_gram987 : Tree 12 := .close 36 0x5431432154ba51bab1a54285b465b56343b2b372b172648154614251549695868465b263b37286326532813271325132a1947283b263538291628652815265326132513292712130
private theorem box12112_30_gram987_checked : box12112_30_gram987.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram986_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram987_run (by decide +kernel)

private def box12112_30_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram986_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183b563a9828152532151baa152a2b1a251a152b132a2b1b563b263b372a152b132a285b263b372a8b5b873b563b263b372b263b372b263b372728351828132927172858152653251327521a19472839183b263538293628132513292712130))).map Grid.toRows)
private def box12112_30_gram988_run0 : Option (Grid 12) := box12112_30_gram988_run0Rows.map Grid.ofRows
private theorem box12112_30_gram988_run0_eq : (box12112_30_gram986_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183b563a9828152532151baa152a2b1a251a152b132a2b1b563b263b372a152b132a285b263b372a8b5b873b563b263b372b263b372b263b372728351828132927172858152653251327521a19472839183b263538293628132513292712130)) = box12112_30_gram988_run0 := by decide +kernel

private def box12112_30_gram988_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram988_run0.bind (run row12112Orientation.signs 18 0xb1a5a1949183b563a9828152532151baa152a2b1a251a152b132a2b1b563b263b372a152))).map Grid.toRows)
private def box12112_30_gram988_run32 : Option (Grid 12) := box12112_30_gram988_run32Rows.map Grid.ofRows
private theorem box12112_30_gram988_run32_eq : (box12112_30_gram988_run0.bind (run row12112Orientation.signs 18 0xb1a5a1949183b563a9828152532151baa152a2b1a251a152b132a2b1b563b263b372a152)) = box12112_30_gram988_run32 := by decide +kernel

private theorem box12112_30_gram988_run : box12112_30_gram986_right.bind (run row12112Orientation.signs 50 0xb1a5a1949183b563a9828152532151baa152a2b1a251a152b132a2b1b563b263b372a152b132a285b263b372a8b5b873b563b263b372b263b372b263b372728351828132927172858152653251327521a19472839183b263538293628132513292712130) = box12112_30_gram988_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xb1a5a1949183b563a9828152532151baa152a2b1a251a152b132a2b1b563b263b372a152b132a285b263b372a8b5b873b563b263b372b263b372b263b372728351828132927172858152653251327521a19472839183b263538293628132513292712130 box12112_30_gram988_run0_eq (box12112_30_gram988_run32_eq)

def box12112_30_gram988 : Tree 12 := .close 50 0xb1a5a1949183b563a9828152532151baa152a2b1a251a152b132a2b1b563b263b372a152b132a285b263b372a8b5b873b563b263b372b263b372b263b372728351828132927172858152653251327521a19472839183b263538293628132513292712130
private theorem box12112_30_gram988_checked : box12112_30_gram988.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram986_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram988_run (by decide +kernel)

def box12112_30_gram986 : Tree 12 := .split 5 0x91639362927172857283 2 3 (69339060308787) box12112_30_gram987 box12112_30_gram988
private theorem box12112_30_gram986_checked : box12112_30_gram986.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram985_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram986_run box12112_30_gram986_left_eq box12112_30_gram986_right_eq box12112_30_gram987_checked box12112_30_gram988_checked

private def box12112_30_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram985_right.bind (run row12112Orientation.signs 20 0x81424281846142968465619464816451549695869286846565829182518286328132513281638652))).map Grid.toRows)
private def box12112_30_gram989_run0 : Option (Grid 12) := box12112_30_gram989_run0Rows.map Grid.ofRows
private theorem box12112_30_gram989_run0_eq : (box12112_30_gram985_right.bind (run row12112Orientation.signs 20 0x81424281846142968465619464816451549695869286846565829182518286328132513281638652)) = box12112_30_gram989_run0 := by decide +kernel

private theorem box12112_30_gram989_run : box12112_30_gram985_right.bind (run row12112Orientation.signs 20 0x81424281846142968465619464816451549695869286846565829182518286328132513281638652) = box12112_30_gram989_run0 :=
  box12112_30_gram989_run0_eq

def box12112_30_gram989 : Tree 12 := .close 20 0x81424281846142968465619464816451549695869286846565829182518286328132513281638652
private theorem box12112_30_gram989_checked : box12112_30_gram989.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram985_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram989_run (by decide +kernel)

def box12112_30_gram985 : Tree 12 := .split 4 0x7563768365326132 2 8 (-108467895340889) box12112_30_gram986 box12112_30_gram989
private theorem box12112_30_gram985_checked : box12112_30_gram985.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram979_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram985_run box12112_30_gram985_left_eq box12112_30_gram985_right_eq box12112_30_gram986_checked box12112_30_gram989_checked

def box12112_30_gram979 : Tree 12 := .split 3 0xb16261322130 3 6 (33540154705774) box12112_30_gram980 box12112_30_gram985
private theorem box12112_30_gram979_checked : box12112_30_gram979.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram978_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram979_run box12112_30_gram979_left_eq box12112_30_gram979_right_eq box12112_30_gram980_checked box12112_30_gram985_checked

private def box12112_30_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram978_right.bind (run row12112Orientation.signs 11 0x92719183936292717283b16281326132513272302130))).map Grid.toRows)
private def box12112_30_gram990_run0 : Option (Grid 12) := box12112_30_gram990_run0Rows.map Grid.ofRows
private theorem box12112_30_gram990_run0_eq : (box12112_30_gram978_right.bind (run row12112Orientation.signs 11 0x92719183936292717283b16281326132513272302130)) = box12112_30_gram990_run0 := by decide +kernel

private theorem box12112_30_gram990_run : box12112_30_gram978_right.bind (run row12112Orientation.signs 11 0x92719183936292717283b16281326132513272302130) = box12112_30_gram990_run0 :=
  box12112_30_gram990_run0_eq

private def box12112_30_gram990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram990_run0 0 0 3 6 (33540154705774) false).map Grid.toRows)
private def box12112_30_gram990_left : Option (Grid 12) := box12112_30_gram990_leftRows.map Grid.ofRows
private theorem box12112_30_gram990_left_eq : splitChild? row12112Orientation.signs box12112_30_gram990_run0 0 0 3 6 (33540154705774) false = box12112_30_gram990_left := by decide +kernel

private def box12112_30_gram990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram990_run0 0 0 3 6 (33540154705774) true).map Grid.toRows)
private def box12112_30_gram990_right : Option (Grid 12) := box12112_30_gram990_rightRows.map Grid.ofRows
private theorem box12112_30_gram990_right_eq : splitChild? row12112Orientation.signs box12112_30_gram990_run0 0 0 3 6 (33540154705774) true = box12112_30_gram990_right := by decide +kernel

private def box12112_30_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram990_left.bind (run row12112Orientation.signs 4 0x9362867390626032))).map Grid.toRows)
private def box12112_30_gram991_run0 : Option (Grid 12) := box12112_30_gram991_run0Rows.map Grid.ofRows
private theorem box12112_30_gram991_run0_eq : (box12112_30_gram990_left.bind (run row12112Orientation.signs 4 0x9362867390626032)) = box12112_30_gram991_run0 := by decide +kernel

private theorem box12112_30_gram991_run : box12112_30_gram990_left.bind (run row12112Orientation.signs 4 0x9362867390626032) = box12112_30_gram991_run0 :=
  box12112_30_gram991_run0_eq

private def box12112_30_gram991_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram991_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram991_left : Option (Grid 12) := box12112_30_gram991_leftRows.map Grid.ofRows
private theorem box12112_30_gram991_left_eq : splitChild? row12112Orientation.signs box12112_30_gram991_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram991_left := by decide +kernel

private def box12112_30_gram991_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram991_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram991_right : Option (Grid 12) := box12112_30_gram991_rightRows.map Grid.ofRows
private theorem box12112_30_gram991_right_eq : splitChild? row12112Orientation.signs box12112_30_gram991_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram991_right := by decide +kernel

private def box12112_30_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram991_left.bind (run row12112Orientation.signs 10 0x8690728590717521706376837283918386328132))).map Grid.toRows)
private def box12112_30_gram992_run0 : Option (Grid 12) := box12112_30_gram992_run0Rows.map Grid.ofRows
private theorem box12112_30_gram992_run0_eq : (box12112_30_gram991_left.bind (run row12112Orientation.signs 10 0x8690728590717521706376837283918386328132)) = box12112_30_gram992_run0 := by decide +kernel

private theorem box12112_30_gram992_run : box12112_30_gram991_left.bind (run row12112Orientation.signs 10 0x8690728590717521706376837283918386328132) = box12112_30_gram992_run0 :=
  box12112_30_gram992_run0_eq

private def box12112_30_gram992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram992_run0 0 0 2 3 (85124135650861) false).map Grid.toRows)
private def box12112_30_gram992_left : Option (Grid 12) := box12112_30_gram992_leftRows.map Grid.ofRows
private theorem box12112_30_gram992_left_eq : splitChild? row12112Orientation.signs box12112_30_gram992_run0 0 0 2 3 (85124135650861) false = box12112_30_gram992_left := by decide +kernel

private def box12112_30_gram992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram992_run0 0 0 2 3 (85124135650861) true).map Grid.toRows)
private def box12112_30_gram992_right : Option (Grid 12) := box12112_30_gram992_rightRows.map Grid.ofRows
private theorem box12112_30_gram992_right_eq : splitChild? row12112Orientation.signs box12112_30_gram992_run0 0 0 2 3 (85124135650861) true = box12112_30_gram992_right := by decide +kernel

private def box12112_30_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram992_left.bind (run row12112Orientation.signs 15 0x619464304031432143914251421091839362815281326132513292712130))).map Grid.toRows)
private def box12112_30_gram993_run0 : Option (Grid 12) := box12112_30_gram993_run0Rows.map Grid.ofRows
private theorem box12112_30_gram993_run0_eq : (box12112_30_gram992_left.bind (run row12112Orientation.signs 15 0x619464304031432143914251421091839362815281326132513292712130)) = box12112_30_gram993_run0 := by decide +kernel

private theorem box12112_30_gram993_run : box12112_30_gram992_left.bind (run row12112Orientation.signs 15 0x619464304031432143914251421091839362815281326132513292712130) = box12112_30_gram993_run0 :=
  box12112_30_gram993_run0_eq

def box12112_30_gram993 : Tree 12 := .close 15 0x619464304031432143914251421091839362815281326132513292712130
private theorem box12112_30_gram993_checked : box12112_30_gram993.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram992_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram993_run (by decide +kernel)

private def box12112_30_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram992_right.bind (run row12112Orientation.signs 14 0x81968193918386929382936292719286728391838632813261322130))).map Grid.toRows)
private def box12112_30_gram994_run0 : Option (Grid 12) := box12112_30_gram994_run0Rows.map Grid.ofRows
private theorem box12112_30_gram994_run0_eq : (box12112_30_gram992_right.bind (run row12112Orientation.signs 14 0x81968193918386929382936292719286728391838632813261322130)) = box12112_30_gram994_run0 := by decide +kernel

private theorem box12112_30_gram994_run : box12112_30_gram992_right.bind (run row12112Orientation.signs 14 0x81968193918386929382936292719286728391838632813261322130) = box12112_30_gram994_run0 :=
  box12112_30_gram994_run0_eq

def box12112_30_gram994 : Tree 12 := .close 14 0x81968193918386929382936292719286728391838632813261322130
private theorem box12112_30_gram994_checked : box12112_30_gram994.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram992_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram994_run (by decide +kernel)

def box12112_30_gram992 : Tree 12 := .split 10 0x8690728590717521706376837283918386328132 2 3 (85124135650861) box12112_30_gram993 box12112_30_gram994
private theorem box12112_30_gram992_checked : box12112_30_gram992.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram991_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram992_run box12112_30_gram992_left_eq box12112_30_gram992_right_eq box12112_30_gram993_checked box12112_30_gram994_checked

private theorem box12112_30_gram995_run : box12112_30_gram991_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram991_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram991_right

private def box12112_30_gram995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram991_right 0 0 2 3 (85124135650861) false).map Grid.toRows)
private def box12112_30_gram995_left : Option (Grid 12) := box12112_30_gram995_leftRows.map Grid.ofRows
private theorem box12112_30_gram995_left_eq : splitChild? row12112Orientation.signs box12112_30_gram991_right 0 0 2 3 (85124135650861) false = box12112_30_gram995_left := by decide +kernel

private def box12112_30_gram995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram991_right 0 0 2 3 (85124135650861) true).map Grid.toRows)
private def box12112_30_gram995_right : Option (Grid 12) := box12112_30_gram995_rightRows.map Grid.ofRows
private theorem box12112_30_gram995_right_eq : splitChild? row12112Orientation.signs box12112_30_gram991_right 0 0 2 3 (85124135650861) true = box12112_30_gram995_right := by decide +kernel

private def box12112_30_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram995_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183a9828152a25151bab172a152b132a285b563b263b372a8b5b863b563b263b372b263b372b2635182b3728132713272838152653251327285a19475839183b26353829362813275212130))).map Grid.toRows)
private def box12112_30_gram996_run0 : Option (Grid 12) := box12112_30_gram996_run0Rows.map Grid.ofRows
private theorem box12112_30_gram996_run0_eq : (box12112_30_gram995_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183a9828152a25151bab172a152b132a285b563b263b372a8b5b863b563b263b372b263b372b2635182b3728132713272838152653251327285a19475839183b26353829362813275212130)) = box12112_30_gram996_run0 := by decide +kernel

private def box12112_30_gram996_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram996_run0.bind (run row12112Orientation.signs 8 0xb1a5a1949183a9828152a25151bab172))).map Grid.toRows)
private def box12112_30_gram996_run32 : Option (Grid 12) := box12112_30_gram996_run32Rows.map Grid.ofRows
private theorem box12112_30_gram996_run32_eq : (box12112_30_gram996_run0.bind (run row12112Orientation.signs 8 0xb1a5a1949183a9828152a25151bab172)) = box12112_30_gram996_run32 := by decide +kernel

private theorem box12112_30_gram996_run : box12112_30_gram995_left.bind (run row12112Orientation.signs 40 0xb1a5a1949183a9828152a25151bab172a152b132a285b563b263b372a8b5b863b563b263b372b263b372b2635182b3728132713272838152653251327285a19475839183b26353829362813275212130) = box12112_30_gram996_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb1a5a1949183a9828152a25151bab172a152b132a285b563b263b372a8b5b863b563b263b372b263b372b2635182b3728132713272838152653251327285a19475839183b26353829362813275212130 box12112_30_gram996_run0_eq (box12112_30_gram996_run32_eq)

def box12112_30_gram996 : Tree 12 := .close 40 0xb1a5a1949183a9828152a25151bab172a152b132a285b563b263b372a8b5b863b563b263b372b263b372b2635182b3728132713272838152653251327285a19475839183b26353829362813275212130
private theorem box12112_30_gram996_checked : box12112_30_gram996.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram995_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram996_run (by decide +kernel)

private def box12112_30_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram995_right.bind (run row12112Orientation.signs 12 0x907172857063763242517521728391838132513260322130))).map Grid.toRows)
private def box12112_30_gram997_run0 : Option (Grid 12) := box12112_30_gram997_run0Rows.map Grid.ofRows
private theorem box12112_30_gram997_run0_eq : (box12112_30_gram995_right.bind (run row12112Orientation.signs 12 0x907172857063763242517521728391838132513260322130)) = box12112_30_gram997_run0 := by decide +kernel

private theorem box12112_30_gram997_run : box12112_30_gram995_right.bind (run row12112Orientation.signs 12 0x907172857063763242517521728391838132513260322130) = box12112_30_gram997_run0 :=
  box12112_30_gram997_run0_eq

private def box12112_30_gram997_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram997_run0 0 0 3 6 (27674355206101) false).map Grid.toRows)
private def box12112_30_gram997_left : Option (Grid 12) := box12112_30_gram997_leftRows.map Grid.ofRows
private theorem box12112_30_gram997_left_eq : splitChild? row12112Orientation.signs box12112_30_gram997_run0 0 0 3 6 (27674355206101) false = box12112_30_gram997_left := by decide +kernel

private def box12112_30_gram997_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram997_run0 0 0 3 6 (27674355206101) true).map Grid.toRows)
private def box12112_30_gram997_right : Option (Grid 12) := box12112_30_gram997_rightRows.map Grid.ofRows
private theorem box12112_30_gram997_right_eq : splitChild? row12112Orientation.signs box12112_30_gram997_run0 0 0 3 6 (27674355206101) true = box12112_30_gram997_right := by decide +kernel

private def box12112_30_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram997_left.bind (run row12112Orientation.signs 17 0x61946430403143214391421091838163936286909271907170639062763261326032))).map Grid.toRows)
private def box12112_30_gram998_run0 : Option (Grid 12) := box12112_30_gram998_run0Rows.map Grid.ofRows
private theorem box12112_30_gram998_run0_eq : (box12112_30_gram997_left.bind (run row12112Orientation.signs 17 0x61946430403143214391421091838163936286909271907170639062763261326032)) = box12112_30_gram998_run0 := by decide +kernel

private theorem box12112_30_gram998_run : box12112_30_gram997_left.bind (run row12112Orientation.signs 17 0x61946430403143214391421091838163936286909271907170639062763261326032) = box12112_30_gram998_run0 :=
  box12112_30_gram998_run0_eq

def box12112_30_gram998 : Tree 12 := .close 17 0x61946430403143214391421091838163936286909271907170639062763261326032
private theorem box12112_30_gram998_checked : box12112_30_gram998.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram997_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram998_run (by decide +kernel)

private def box12112_30_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram997_right.bind (run row12112Orientation.signs 21 0x619464304031432142104391918381639362927186907183816390718690918370639362906261326032))).map Grid.toRows)
private def box12112_30_gram999_run0 : Option (Grid 12) := box12112_30_gram999_run0Rows.map Grid.ofRows
private theorem box12112_30_gram999_run0_eq : (box12112_30_gram997_right.bind (run row12112Orientation.signs 21 0x619464304031432142104391918381639362927186907183816390718690918370639362906261326032)) = box12112_30_gram999_run0 := by decide +kernel

private theorem box12112_30_gram999_run : box12112_30_gram997_right.bind (run row12112Orientation.signs 21 0x619464304031432142104391918381639362927186907183816390718690918370639362906261326032) = box12112_30_gram999_run0 :=
  box12112_30_gram999_run0_eq

def box12112_30_gram999 : Tree 12 := .close 21 0x619464304031432142104391918381639362927186907183816390718690918370639362906261326032
private theorem box12112_30_gram999_checked : box12112_30_gram999.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram997_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram999_run (by decide +kernel)

def box12112_30_gram997 : Tree 12 := .split 12 0x907172857063763242517521728391838132513260322130 3 6 (27674355206101) box12112_30_gram998 box12112_30_gram999
private theorem box12112_30_gram997_checked : box12112_30_gram997.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram995_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram997_run box12112_30_gram997_left_eq box12112_30_gram997_right_eq box12112_30_gram998_checked box12112_30_gram999_checked

def box12112_30_gram995 : Tree 12 := .split 0 0x0 2 3 (85124135650861) box12112_30_gram996 box12112_30_gram997
private theorem box12112_30_gram995_checked : box12112_30_gram995.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram991_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram995_run box12112_30_gram995_left_eq box12112_30_gram995_right_eq box12112_30_gram996_checked box12112_30_gram997_checked

def box12112_30_gram991 : Tree 12 := .split 4 0x9362867390626032 2 8 (-108467895340889) box12112_30_gram992 box12112_30_gram995
private theorem box12112_30_gram991_checked : box12112_30_gram991.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram990_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram991_run box12112_30_gram991_left_eq box12112_30_gram991_right_eq box12112_30_gram992_checked box12112_30_gram995_checked

private theorem box12112_30_gram1000_run : box12112_30_gram990_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram990_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram990_right

private def box12112_30_gram1000_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram990_right 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram1000_left : Option (Grid 12) := box12112_30_gram1000_leftRows.map Grid.ofRows
private theorem box12112_30_gram1000_left_eq : splitChild? row12112Orientation.signs box12112_30_gram990_right 0 0 2 8 (-108467895340889) false = box12112_30_gram1000_left := by decide +kernel

private def box12112_30_gram1000_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram990_right 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram1000_right : Option (Grid 12) := box12112_30_gram1000_rightRows.map Grid.ofRows
private theorem box12112_30_gram1000_right_eq : splitChild? row12112Orientation.signs box12112_30_gram990_right 0 0 2 8 (-108467895340889) true = box12112_30_gram1000_right := by decide +kernel

private def box12112_30_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1000_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_30_gram1001_run0 : Option (Grid 12) := box12112_30_gram1001_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1001_run0_eq : (box12112_30_gram1000_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_30_gram1001_run0 := by decide +kernel

private theorem box12112_30_gram1001_run : box12112_30_gram1000_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_30_gram1001_run0 :=
  box12112_30_gram1001_run0_eq

private def box12112_30_gram1001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1001_run0 0 0 2 3 (85124135650861) false).map Grid.toRows)
private def box12112_30_gram1001_left : Option (Grid 12) := box12112_30_gram1001_leftRows.map Grid.ofRows
private theorem box12112_30_gram1001_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1001_run0 0 0 2 3 (85124135650861) false = box12112_30_gram1001_left := by decide +kernel

private def box12112_30_gram1001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1001_run0 0 0 2 3 (85124135650861) true).map Grid.toRows)
private def box12112_30_gram1001_right : Option (Grid 12) := box12112_30_gram1001_rightRows.map Grid.ofRows
private theorem box12112_30_gram1001_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1001_run0 0 0 2 3 (85124135650861) true = box12112_30_gram1001_right := by decide +kernel

private def box12112_30_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1001_left.bind (run row12112Orientation.signs 16 0x6194643040634031432143914251421091839362813261325132603292712130))).map Grid.toRows)
private def box12112_30_gram1002_run0 : Option (Grid 12) := box12112_30_gram1002_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1002_run0_eq : (box12112_30_gram1001_left.bind (run row12112Orientation.signs 16 0x6194643040634031432143914251421091839362813261325132603292712130)) = box12112_30_gram1002_run0 := by decide +kernel

private theorem box12112_30_gram1002_run : box12112_30_gram1001_left.bind (run row12112Orientation.signs 16 0x6194643040634031432143914251421091839362813261325132603292712130) = box12112_30_gram1002_run0 :=
  box12112_30_gram1002_run0_eq

def box12112_30_gram1002 : Tree 12 := .close 16 0x6194643040634031432143914251421091839362813261325132603292712130
private theorem box12112_30_gram1002_checked : box12112_30_gram1002.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1001_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1002_run (by decide +kernel)

private def box12112_30_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1001_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918342539362813261326032))).map Grid.toRows)
private def box12112_30_gram1003_run0 : Option (Grid 12) := box12112_30_gram1003_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1003_run0_eq : (box12112_30_gram1001_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918342539362813261326032)) = box12112_30_gram1003_run0 := by decide +kernel

private theorem box12112_30_gram1003_run : box12112_30_gram1001_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918342539362813261326032) = box12112_30_gram1003_run0 :=
  box12112_30_gram1003_run0_eq

def box12112_30_gram1003 : Tree 12 := .close 12 0x619464304031432143914210918342539362813261326032
private theorem box12112_30_gram1003_checked : box12112_30_gram1003.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1001_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1003_run (by decide +kernel)

def box12112_30_gram1001 : Tree 12 := .split 1 0x7283 2 3 (85124135650861) box12112_30_gram1002 box12112_30_gram1003
private theorem box12112_30_gram1001_checked : box12112_30_gram1001.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1000_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1001_run box12112_30_gram1001_left_eq box12112_30_gram1001_right_eq box12112_30_gram1002_checked box12112_30_gram1003_checked

private theorem box12112_30_gram1004_run : box12112_30_gram1000_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram1000_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram1000_right

private def box12112_30_gram1004_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1000_right 0 0 2 3 (85124135650861) false).map Grid.toRows)
private def box12112_30_gram1004_left : Option (Grid 12) := box12112_30_gram1004_leftRows.map Grid.ofRows
private theorem box12112_30_gram1004_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1000_right 0 0 2 3 (85124135650861) false = box12112_30_gram1004_left := by decide +kernel

private def box12112_30_gram1004_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1000_right 0 0 2 3 (85124135650861) true).map Grid.toRows)
private def box12112_30_gram1004_right : Option (Grid 12) := box12112_30_gram1004_rightRows.map Grid.ofRows
private theorem box12112_30_gram1004_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1000_right 0 0 2 3 (85124135650861) true = box12112_30_gram1004_right := by decide +kernel

private def box12112_30_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1004_left.bind (run row12112Orientation.signs 32 0x8641843143216430431042104081403143b2b372425142858465b263b372546154969586b2635182b372863281327283865281526532513272857583b26353826132603275212130))).map Grid.toRows)
private def box12112_30_gram1005_run0 : Option (Grid 12) := box12112_30_gram1005_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1005_run0_eq : (box12112_30_gram1004_left.bind (run row12112Orientation.signs 32 0x8641843143216430431042104081403143b2b372425142858465b263b372546154969586b2635182b372863281327283865281526532513272857583b26353826132603275212130)) = box12112_30_gram1005_run0 := by decide +kernel

private def box12112_30_gram1005_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1005_run0.bind (run row12112Orientation.signs 4 0x8641843143216430))).map Grid.toRows)
private def box12112_30_gram1005_run32 : Option (Grid 12) := box12112_30_gram1005_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1005_run32_eq : (box12112_30_gram1005_run0.bind (run row12112Orientation.signs 4 0x8641843143216430)) = box12112_30_gram1005_run32 := by decide +kernel

private theorem box12112_30_gram1005_run : box12112_30_gram1004_left.bind (run row12112Orientation.signs 36 0x8641843143216430431042104081403143b2b372425142858465b263b372546154969586b2635182b372863281327283865281526532513272857583b26353826132603275212130) = box12112_30_gram1005_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x8641843143216430431042104081403143b2b372425142858465b263b372546154969586b2635182b372863281327283865281526532513272857583b26353826132603275212130 box12112_30_gram1005_run0_eq (box12112_30_gram1005_run32_eq)

def box12112_30_gram1005 : Tree 12 := .close 36 0x8641843143216430431042104081403143b2b372425142858465b263b372546154969586b2635182b372863281327283865281526532513272857583b26353826132603275212130
private theorem box12112_30_gram1005_checked : box12112_30_gram1005.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1004_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1005_run (by decide +kernel)

private def box12112_30_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1004_right.bind (run row12112Orientation.signs 5 0x86328132927175212130))).map Grid.toRows)
private def box12112_30_gram1006_run0 : Option (Grid 12) := box12112_30_gram1006_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1006_run0_eq : (box12112_30_gram1004_right.bind (run row12112Orientation.signs 5 0x86328132927175212130)) = box12112_30_gram1006_run0 := by decide +kernel

private theorem box12112_30_gram1006_run : box12112_30_gram1004_right.bind (run row12112Orientation.signs 5 0x86328132927175212130) = box12112_30_gram1006_run0 :=
  box12112_30_gram1006_run0_eq

private def box12112_30_gram1006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1006_run0 0 0 3 6 (39405954205447) false).map Grid.toRows)
private def box12112_30_gram1006_left : Option (Grid 12) := box12112_30_gram1006_leftRows.map Grid.ofRows
private theorem box12112_30_gram1006_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1006_run0 0 0 3 6 (39405954205447) false = box12112_30_gram1006_left := by decide +kernel

private def box12112_30_gram1006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1006_run0 0 0 3 6 (39405954205447) true).map Grid.toRows)
private def box12112_30_gram1006_right : Option (Grid 12) := box12112_30_gram1006_rightRows.map Grid.ofRows
private theorem box12112_30_gram1006_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1006_run0 0 0 3 6 (39405954205447) true = box12112_30_gram1006_right := by decide +kernel

private def box12112_30_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1006_left.bind (run row12112Orientation.signs 15 0x918381638690439190717063936292617683918393629062863261326032))).map Grid.toRows)
private def box12112_30_gram1007_run0 : Option (Grid 12) := box12112_30_gram1007_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1007_run0_eq : (box12112_30_gram1006_left.bind (run row12112Orientation.signs 15 0x918381638690439190717063936292617683918393629062863261326032)) = box12112_30_gram1007_run0 := by decide +kernel

private theorem box12112_30_gram1007_run : box12112_30_gram1006_left.bind (run row12112Orientation.signs 15 0x918381638690439190717063936292617683918393629062863261326032) = box12112_30_gram1007_run0 :=
  box12112_30_gram1007_run0_eq

private def box12112_30_gram1007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1007_run0 0 0 2 8 (-102854215098940) false).map Grid.toRows)
private def box12112_30_gram1007_left : Option (Grid 12) := box12112_30_gram1007_leftRows.map Grid.ofRows
private theorem box12112_30_gram1007_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1007_run0 0 0 2 8 (-102854215098940) false = box12112_30_gram1007_left := by decide +kernel

private def box12112_30_gram1007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1007_run0 0 0 2 8 (-102854215098940) true).map Grid.toRows)
private def box12112_30_gram1007_right : Option (Grid 12) := box12112_30_gram1007_rightRows.map Grid.ofRows
private theorem box12112_30_gram1007_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1007_run0 0 0 2 8 (-102854215098940) true = box12112_30_gram1007_right := by decide +kernel

private def box12112_30_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1007_left.bind (run row12112Orientation.signs 8 0x61946430403143214210439191838132))).map Grid.toRows)
private def box12112_30_gram1008_run0 : Option (Grid 12) := box12112_30_gram1008_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1008_run0_eq : (box12112_30_gram1007_left.bind (run row12112Orientation.signs 8 0x61946430403143214210439191838132)) = box12112_30_gram1008_run0 := by decide +kernel

private theorem box12112_30_gram1008_run : box12112_30_gram1007_left.bind (run row12112Orientation.signs 8 0x61946430403143214210439191838132) = box12112_30_gram1008_run0 :=
  box12112_30_gram1008_run0_eq

def box12112_30_gram1008 : Tree 12 := .close 8 0x61946430403143214210439191838132
private theorem box12112_30_gram1008_checked : box12112_30_gram1008.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1007_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1008_run (by decide +kernel)

private def box12112_30_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1007_right.bind (run row12112Orientation.signs 11 0x61946481648081638063845353828632813243914031))).map Grid.toRows)
private def box12112_30_gram1009_run0 : Option (Grid 12) := box12112_30_gram1009_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1009_run0_eq : (box12112_30_gram1007_right.bind (run row12112Orientation.signs 11 0x61946481648081638063845353828632813243914031)) = box12112_30_gram1009_run0 := by decide +kernel

private theorem box12112_30_gram1009_run : box12112_30_gram1007_right.bind (run row12112Orientation.signs 11 0x61946481648081638063845353828632813243914031) = box12112_30_gram1009_run0 :=
  box12112_30_gram1009_run0_eq

def box12112_30_gram1009 : Tree 12 := .close 11 0x61946481648081638063845353828632813243914031
private theorem box12112_30_gram1009_checked : box12112_30_gram1009.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1007_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1009_run (by decide +kernel)

def box12112_30_gram1007 : Tree 12 := .split 15 0x918381638690439190717063936292617683918393629062863261326032 2 8 (-102854215098940) box12112_30_gram1008 box12112_30_gram1009
private theorem box12112_30_gram1007_checked : box12112_30_gram1007.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1006_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1007_run box12112_30_gram1007_left_eq box12112_30_gram1007_right_eq box12112_30_gram1008_checked box12112_30_gram1009_checked

private def box12112_30_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1006_right.bind (run row12112Orientation.signs 15 0xb387b860b0634210b3874031439193629261b8609183b063936261326032))).map Grid.toRows)
private def box12112_30_gram1010_run0 : Option (Grid 12) := box12112_30_gram1010_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1010_run0_eq : (box12112_30_gram1006_right.bind (run row12112Orientation.signs 15 0xb387b860b0634210b3874031439193629261b8609183b063936261326032)) = box12112_30_gram1010_run0 := by decide +kernel

private theorem box12112_30_gram1010_run : box12112_30_gram1006_right.bind (run row12112Orientation.signs 15 0xb387b860b0634210b3874031439193629261b8609183b063936261326032) = box12112_30_gram1010_run0 :=
  box12112_30_gram1010_run0_eq

private def box12112_30_gram1010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1010_run0 0 0 2 8 (-102854215098940) false).map Grid.toRows)
private def box12112_30_gram1010_left : Option (Grid 12) := box12112_30_gram1010_leftRows.map Grid.ofRows
private theorem box12112_30_gram1010_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1010_run0 0 0 2 8 (-102854215098940) false = box12112_30_gram1010_left := by decide +kernel

private def box12112_30_gram1010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1010_run0 0 0 2 8 (-102854215098940) true).map Grid.toRows)
private def box12112_30_gram1010_right : Option (Grid 12) := box12112_30_gram1010_rightRows.map Grid.ofRows
private theorem box12112_30_gram1010_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1010_run0 0 0 2 8 (-102854215098940) true = box12112_30_gram1010_right := by decide +kernel

private def box12112_30_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1010_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132))).map Grid.toRows)
private def box12112_30_gram1011_run0 : Option (Grid 12) := box12112_30_gram1011_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1011_run0_eq : (box12112_30_gram1010_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132)) = box12112_30_gram1011_run0 := by decide +kernel

private theorem box12112_30_gram1011_run : box12112_30_gram1010_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132) = box12112_30_gram1011_run0 :=
  box12112_30_gram1011_run0_eq

def box12112_30_gram1011 : Tree 12 := .close 7 0x6194643040314321439191838132
private theorem box12112_30_gram1011_checked : box12112_30_gram1011.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1010_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1011_run (by decide +kernel)

private def box12112_30_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1010_right.bind (run row12112Orientation.signs 21 0x42b3b2634263b372436164304230619464837283b2634063845386526532403143217285428575835382))).map Grid.toRows)
private def box12112_30_gram1012_run0 : Option (Grid 12) := box12112_30_gram1012_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1012_run0_eq : (box12112_30_gram1010_right.bind (run row12112Orientation.signs 21 0x42b3b2634263b372436164304230619464837283b2634063845386526532403143217285428575835382)) = box12112_30_gram1012_run0 := by decide +kernel

private theorem box12112_30_gram1012_run : box12112_30_gram1010_right.bind (run row12112Orientation.signs 21 0x42b3b2634263b372436164304230619464837283b2634063845386526532403143217285428575835382) = box12112_30_gram1012_run0 :=
  box12112_30_gram1012_run0_eq

def box12112_30_gram1012 : Tree 12 := .close 21 0x42b3b2634263b372436164304230619464837283b2634063845386526532403143217285428575835382
private theorem box12112_30_gram1012_checked : box12112_30_gram1012.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1010_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1012_run (by decide +kernel)

def box12112_30_gram1010 : Tree 12 := .split 15 0xb387b860b0634210b3874031439193629261b8609183b063936261326032 2 8 (-102854215098940) box12112_30_gram1011 box12112_30_gram1012
private theorem box12112_30_gram1010_checked : box12112_30_gram1010.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1006_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1010_run box12112_30_gram1010_left_eq box12112_30_gram1010_right_eq box12112_30_gram1011_checked box12112_30_gram1012_checked

def box12112_30_gram1006 : Tree 12 := .split 5 0x86328132927175212130 3 6 (39405954205447) box12112_30_gram1007 box12112_30_gram1010
private theorem box12112_30_gram1006_checked : box12112_30_gram1006.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1004_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1006_run box12112_30_gram1006_left_eq box12112_30_gram1006_right_eq box12112_30_gram1007_checked box12112_30_gram1010_checked

def box12112_30_gram1004 : Tree 12 := .split 0 0x0 2 3 (85124135650861) box12112_30_gram1005 box12112_30_gram1006
private theorem box12112_30_gram1004_checked : box12112_30_gram1004.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1000_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1004_run box12112_30_gram1004_left_eq box12112_30_gram1004_right_eq box12112_30_gram1005_checked box12112_30_gram1006_checked

def box12112_30_gram1000 : Tree 12 := .split 0 0x0 2 8 (-108467895340889) box12112_30_gram1001 box12112_30_gram1004
private theorem box12112_30_gram1000_checked : box12112_30_gram1000.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram990_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1000_run box12112_30_gram1000_left_eq box12112_30_gram1000_right_eq box12112_30_gram1001_checked box12112_30_gram1004_checked

def box12112_30_gram990 : Tree 12 := .split 11 0x92719183936292717283b16281326132513272302130 3 6 (33540154705774) box12112_30_gram991 box12112_30_gram1000
private theorem box12112_30_gram990_checked : box12112_30_gram990.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram978_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram990_run box12112_30_gram990_left_eq box12112_30_gram990_right_eq box12112_30_gram991_checked box12112_30_gram1000_checked

def box12112_30_gram978 : Tree 12 := .split 0 0x0 2 3 (77231597979824) box12112_30_gram979 box12112_30_gram990
private theorem box12112_30_gram978_checked : box12112_30_gram978.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram977_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram978_run box12112_30_gram978_left_eq box12112_30_gram978_right_eq box12112_30_gram979_checked box12112_30_gram990_checked

private def box12112_30_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram977_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_30_gram1013_run0 : Option (Grid 12) := box12112_30_gram1013_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1013_run0_eq : (box12112_30_gram977_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_30_gram1013_run0 := by decide +kernel

private theorem box12112_30_gram1013_run : box12112_30_gram977_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_30_gram1013_run0 :=
  box12112_30_gram1013_run0_eq

private def box12112_30_gram1013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1013_run0 0 0 2 3 (77231597979824) false).map Grid.toRows)
private def box12112_30_gram1013_left : Option (Grid 12) := box12112_30_gram1013_leftRows.map Grid.ofRows
private theorem box12112_30_gram1013_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1013_run0 0 0 2 3 (77231597979824) false = box12112_30_gram1013_left := by decide +kernel

private def box12112_30_gram1013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1013_run0 0 0 2 3 (77231597979824) true).map Grid.toRows)
private def box12112_30_gram1013_right : Option (Grid 12) := box12112_30_gram1013_rightRows.map Grid.ofRows
private theorem box12112_30_gram1013_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1013_run0 0 0 2 3 (77231597979824) true = box12112_30_gram1013_right := by decide +kernel

private def box12112_30_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1013_left.bind (run row12112Orientation.signs 15 0x619491846481846184658163658291826182863286526532813261322130))).map Grid.toRows)
private def box12112_30_gram1014_run0 : Option (Grid 12) := box12112_30_gram1014_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1014_run0_eq : (box12112_30_gram1013_left.bind (run row12112Orientation.signs 15 0x619491846481846184658163658291826182863286526532813261322130)) = box12112_30_gram1014_run0 := by decide +kernel

private theorem box12112_30_gram1014_run : box12112_30_gram1013_left.bind (run row12112Orientation.signs 15 0x619491846481846184658163658291826182863286526532813261322130) = box12112_30_gram1014_run0 :=
  box12112_30_gram1014_run0_eq

def box12112_30_gram1014 : Tree 12 := .close 15 0x619491846481846184658163658291826182863286526532813261322130
private theorem box12112_30_gram1014_checked : box12112_30_gram1014.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1013_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1014_run (by decide +kernel)

private def box12112_30_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1013_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_30_gram1015_run0 : Option (Grid 12) := box12112_30_gram1015_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1015_run0_eq : (box12112_30_gram1013_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_30_gram1015_run0 := by decide +kernel

private theorem box12112_30_gram1015_run : box12112_30_gram1013_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_30_gram1015_run0 :=
  box12112_30_gram1015_run0_eq

private def box12112_30_gram1015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1015_run0 0 0 3 6 (33540154705774) false).map Grid.toRows)
private def box12112_30_gram1015_left : Option (Grid 12) := box12112_30_gram1015_leftRows.map Grid.ofRows
private theorem box12112_30_gram1015_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1015_run0 0 0 3 6 (33540154705774) false = box12112_30_gram1015_left := by decide +kernel

private def box12112_30_gram1015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1015_run0 0 0 3 6 (33540154705774) true).map Grid.toRows)
private def box12112_30_gram1015_right : Option (Grid 12) := box12112_30_gram1015_rightRows.map Grid.ofRows
private theorem box12112_30_gram1015_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1015_run0 0 0 3 6 (33540154705774) true = box12112_30_gram1015_right := by decide +kernel

private def box12112_30_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1015_left.bind (run row12112Orientation.signs 2 0x81636132))).map Grid.toRows)
private def box12112_30_gram1016_run0 : Option (Grid 12) := box12112_30_gram1016_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1016_run0_eq : (box12112_30_gram1015_left.bind (run row12112Orientation.signs 2 0x81636132)) = box12112_30_gram1016_run0 := by decide +kernel

private theorem box12112_30_gram1016_run : box12112_30_gram1015_left.bind (run row12112Orientation.signs 2 0x81636132) = box12112_30_gram1016_run0 :=
  box12112_30_gram1016_run0_eq

private def box12112_30_gram1016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1016_run0 0 0 2 8 (-86013174373093) false).map Grid.toRows)
private def box12112_30_gram1016_left : Option (Grid 12) := box12112_30_gram1016_leftRows.map Grid.ofRows
private theorem box12112_30_gram1016_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1016_run0 0 0 2 8 (-86013174373093) false = box12112_30_gram1016_left := by decide +kernel

private def box12112_30_gram1016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1016_run0 0 0 2 8 (-86013174373093) true).map Grid.toRows)
private def box12112_30_gram1016_right : Option (Grid 12) := box12112_30_gram1016_rightRows.map Grid.ofRows
private theorem box12112_30_gram1016_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1016_run0 0 0 2 8 (-86013174373093) true = box12112_30_gram1016_right := by decide +kernel

private def box12112_30_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1016_left.bind (run row12112Orientation.signs 12 0xb263b372b263b37676837283726386327683865265325382))).map Grid.toRows)
private def box12112_30_gram1017_run0 : Option (Grid 12) := box12112_30_gram1017_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1017_run0_eq : (box12112_30_gram1016_left.bind (run row12112Orientation.signs 12 0xb263b372b263b37676837283726386327683865265325382)) = box12112_30_gram1017_run0 := by decide +kernel

private theorem box12112_30_gram1017_run : box12112_30_gram1016_left.bind (run row12112Orientation.signs 12 0xb263b372b263b37676837283726386327683865265325382) = box12112_30_gram1017_run0 :=
  box12112_30_gram1017_run0_eq

private def box12112_30_gram1017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1017_run0 0 0 2 3 (85124135650861) false).map Grid.toRows)
private def box12112_30_gram1017_left : Option (Grid 12) := box12112_30_gram1017_leftRows.map Grid.ofRows
private theorem box12112_30_gram1017_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1017_run0 0 0 2 3 (85124135650861) false = box12112_30_gram1017_left := by decide +kernel

private def box12112_30_gram1017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1017_run0 0 0 2 3 (85124135650861) true).map Grid.toRows)
private def box12112_30_gram1017_right : Option (Grid 12) := box12112_30_gram1017_rightRows.map Grid.ofRows
private theorem box12112_30_gram1017_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1017_run0 0 0 2 3 (85124135650861) true = box12112_30_gram1017_right := by decide +kernel

private def box12112_30_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1017_left.bind (run row12112Orientation.signs 13 0x8142428184614251549695868465658251828632653281325132))).map Grid.toRows)
private def box12112_30_gram1018_run0 : Option (Grid 12) := box12112_30_gram1018_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1018_run0_eq : (box12112_30_gram1017_left.bind (run row12112Orientation.signs 13 0x8142428184614251549695868465658251828632653281325132)) = box12112_30_gram1018_run0 := by decide +kernel

private theorem box12112_30_gram1018_run : box12112_30_gram1017_left.bind (run row12112Orientation.signs 13 0x8142428184614251549695868465658251828632653281325132) = box12112_30_gram1018_run0 :=
  box12112_30_gram1018_run0_eq

def box12112_30_gram1018 : Tree 12 := .close 13 0x8142428184614251549695868465658251828632653281325132
private theorem box12112_30_gram1018_checked : box12112_30_gram1018.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1017_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1018_run (by decide +kernel)

private def box12112_30_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1017_right.bind (run row12112Orientation.signs 17 0x42b3b463b2634263b372b432648184314321431042107283b263b372813240212130))).map Grid.toRows)
private def box12112_30_gram1019_run0 : Option (Grid 12) := box12112_30_gram1019_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1019_run0_eq : (box12112_30_gram1017_right.bind (run row12112Orientation.signs 17 0x42b3b463b2634263b372b432648184314321431042107283b263b372813240212130)) = box12112_30_gram1019_run0 := by decide +kernel

private theorem box12112_30_gram1019_run : box12112_30_gram1017_right.bind (run row12112Orientation.signs 17 0x42b3b463b2634263b372b432648184314321431042107283b263b372813240212130) = box12112_30_gram1019_run0 :=
  box12112_30_gram1019_run0_eq

def box12112_30_gram1019 : Tree 12 := .close 17 0x42b3b463b2634263b372b432648184314321431042107283b263b372813240212130
private theorem box12112_30_gram1019_checked : box12112_30_gram1019.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1017_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1019_run (by decide +kernel)

def box12112_30_gram1017 : Tree 12 := .split 12 0xb263b372b263b37676837283726386327683865265325382 2 3 (85124135650861) box12112_30_gram1018 box12112_30_gram1019
private theorem box12112_30_gram1017_checked : box12112_30_gram1017.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1016_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1017_run box12112_30_gram1017_left_eq box12112_30_gram1017_right_eq box12112_30_gram1018_checked box12112_30_gram1019_checked

private def box12112_30_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1016_right.bind (run row12112Orientation.signs 12 0x814242818461425154969586846565828632518286528132))).map Grid.toRows)
private def box12112_30_gram1020_run0 : Option (Grid 12) := box12112_30_gram1020_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1020_run0_eq : (box12112_30_gram1016_right.bind (run row12112Orientation.signs 12 0x814242818461425154969586846565828632518286528132)) = box12112_30_gram1020_run0 := by decide +kernel

private theorem box12112_30_gram1020_run : box12112_30_gram1016_right.bind (run row12112Orientation.signs 12 0x814242818461425154969586846565828632518286528132) = box12112_30_gram1020_run0 :=
  box12112_30_gram1020_run0_eq

def box12112_30_gram1020 : Tree 12 := .close 12 0x814242818461425154969586846565828632518286528132
private theorem box12112_30_gram1020_checked : box12112_30_gram1020.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1016_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1020_run (by decide +kernel)

def box12112_30_gram1016 : Tree 12 := .split 2 0x81636132 2 8 (-86013174373093) box12112_30_gram1017 box12112_30_gram1020
private theorem box12112_30_gram1016_checked : box12112_30_gram1016.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1015_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1016_run box12112_30_gram1016_left_eq box12112_30_gram1016_right_eq box12112_30_gram1017_checked box12112_30_gram1020_checked

private def box12112_30_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1015_right.bind (run row12112Orientation.signs 3 0xb16365326132))).map Grid.toRows)
private def box12112_30_gram1021_run0 : Option (Grid 12) := box12112_30_gram1021_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1021_run0_eq : (box12112_30_gram1015_right.bind (run row12112Orientation.signs 3 0xb16365326132)) = box12112_30_gram1021_run0 := by decide +kernel

private theorem box12112_30_gram1021_run : box12112_30_gram1015_right.bind (run row12112Orientation.signs 3 0xb16365326132) = box12112_30_gram1021_run0 :=
  box12112_30_gram1021_run0_eq

private def box12112_30_gram1021_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1021_run0 0 0 2 8 (-86013174373093) false).map Grid.toRows)
private def box12112_30_gram1021_left : Option (Grid 12) := box12112_30_gram1021_leftRows.map Grid.ofRows
private theorem box12112_30_gram1021_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1021_run0 0 0 2 8 (-86013174373093) false = box12112_30_gram1021_left := by decide +kernel

private def box12112_30_gram1021_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1021_run0 0 0 2 8 (-86013174373093) true).map Grid.toRows)
private def box12112_30_gram1021_right : Option (Grid 12) := box12112_30_gram1021_rightRows.map Grid.ofRows
private theorem box12112_30_gram1021_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1021_run0 0 0 2 8 (-86013174373093) true = box12112_30_gram1021_right := by decide +kernel

private def box12112_30_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1021_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b26354969586b3767683728372636582518286328132768386528152653251325382))).map Grid.toRows)
private def box12112_30_gram1022_run0 : Option (Grid 12) := box12112_30_gram1022_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1022_run0_eq : (box12112_30_gram1021_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b26354969586b3767683728372636582518286328132768386528152653251325382)) = box12112_30_gram1022_run0 := by decide +kernel

private theorem box12112_30_gram1022_run : box12112_30_gram1021_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b26354969586b3767683728372636582518286328132768386528152653251325382) = box12112_30_gram1022_run0 :=
  box12112_30_gram1022_run0_eq

private def box12112_30_gram1022_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1022_run0 0 0 2 3 (85124135650861) false).map Grid.toRows)
private def box12112_30_gram1022_left : Option (Grid 12) := box12112_30_gram1022_leftRows.map Grid.ofRows
private theorem box12112_30_gram1022_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1022_run0 0 0 2 3 (85124135650861) false = box12112_30_gram1022_left := by decide +kernel

private def box12112_30_gram1022_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1022_run0 0 0 2 3 (85124135650861) true).map Grid.toRows)
private def box12112_30_gram1022_right : Option (Grid 12) := box12112_30_gram1022_rightRows.map Grid.ofRows
private theorem box12112_30_gram1022_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1022_run0 0 0 2 3 (85124135650861) true = box12112_30_gram1022_right := by decide +kernel

private def box12112_30_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1022_left.bind (run row12112Orientation.signs 15 0x543243814281846154614251549695868465816365828632813261322130))).map Grid.toRows)
private def box12112_30_gram1023_run0 : Option (Grid 12) := box12112_30_gram1023_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1023_run0_eq : (box12112_30_gram1022_left.bind (run row12112Orientation.signs 15 0x543243814281846154614251549695868465816365828632813261322130)) = box12112_30_gram1023_run0 := by decide +kernel

private theorem box12112_30_gram1023_run : box12112_30_gram1022_left.bind (run row12112Orientation.signs 15 0x543243814281846154614251549695868465816365828632813261322130) = box12112_30_gram1023_run0 :=
  box12112_30_gram1023_run0_eq

def box12112_30_gram1023 : Tree 12 := .close 15 0x543243814281846154614251549695868465816365828632813261322130
private theorem box12112_30_gram1023_checked : box12112_30_gram1023.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1022_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1023_run (by decide +kernel)

private def box12112_30_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1022_right.bind (run row12112Orientation.signs 15 0xb142b432b13242814251843143214310b2635182b3728132425140212130))).map Grid.toRows)
private def box12112_30_gram1024_run0 : Option (Grid 12) := box12112_30_gram1024_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1024_run0_eq : (box12112_30_gram1022_right.bind (run row12112Orientation.signs 15 0xb142b432b13242814251843143214310b2635182b3728132425140212130)) = box12112_30_gram1024_run0 := by decide +kernel

private theorem box12112_30_gram1024_run : box12112_30_gram1022_right.bind (run row12112Orientation.signs 15 0xb142b432b13242814251843143214310b2635182b3728132425140212130) = box12112_30_gram1024_run0 :=
  box12112_30_gram1024_run0_eq

def box12112_30_gram1024 : Tree 12 := .close 15 0xb142b432b13242814251843143214310b2635182b3728132425140212130
private theorem box12112_30_gram1024_checked : box12112_30_gram1024.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1022_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1024_run (by decide +kernel)

def box12112_30_gram1022 : Tree 12 := .split 21 0xb263b372b263b372b26354969586b3767683728372636582518286328132768386528152653251325382 2 3 (85124135650861) box12112_30_gram1023 box12112_30_gram1024
private theorem box12112_30_gram1022_checked : box12112_30_gram1022.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1021_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1022_run box12112_30_gram1022_left_eq box12112_30_gram1022_right_eq box12112_30_gram1023_checked box12112_30_gram1024_checked

private def box12112_30_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1021_right.bind (run row12112Orientation.signs 15 0x843184214321213042989286328663828632438142858163618286528132))).map Grid.toRows)
private def box12112_30_gram1025_run0 : Option (Grid 12) := box12112_30_gram1025_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1025_run0_eq : (box12112_30_gram1021_right.bind (run row12112Orientation.signs 15 0x843184214321213042989286328663828632438142858163618286528132)) = box12112_30_gram1025_run0 := by decide +kernel

private theorem box12112_30_gram1025_run : box12112_30_gram1021_right.bind (run row12112Orientation.signs 15 0x843184214321213042989286328663828632438142858163618286528132) = box12112_30_gram1025_run0 :=
  box12112_30_gram1025_run0_eq

def box12112_30_gram1025 : Tree 12 := .close 15 0x843184214321213042989286328663828632438142858163618286528132
private theorem box12112_30_gram1025_checked : box12112_30_gram1025.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1021_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1025_run (by decide +kernel)

def box12112_30_gram1021 : Tree 12 := .split 3 0xb16365326132 2 8 (-86013174373093) box12112_30_gram1022 box12112_30_gram1025
private theorem box12112_30_gram1021_checked : box12112_30_gram1021.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1015_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1021_run box12112_30_gram1021_left_eq box12112_30_gram1021_right_eq box12112_30_gram1022_checked box12112_30_gram1025_checked

def box12112_30_gram1015 : Tree 12 := .split 1 0x2130 3 6 (33540154705774) box12112_30_gram1016 box12112_30_gram1021
private theorem box12112_30_gram1015_checked : box12112_30_gram1015.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1013_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1015_run box12112_30_gram1015_left_eq box12112_30_gram1015_right_eq box12112_30_gram1016_checked box12112_30_gram1021_checked

def box12112_30_gram1013 : Tree 12 := .split 1 0x4285 2 3 (77231597979824) box12112_30_gram1014 box12112_30_gram1015
private theorem box12112_30_gram1013_checked : box12112_30_gram1013.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram977_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1013_run box12112_30_gram1013_left_eq box12112_30_gram1013_right_eq box12112_30_gram1014_checked box12112_30_gram1015_checked

def box12112_30_gram977 : Tree 12 := .split 4 0x5120506365326032 2 8 (-97240534856991) box12112_30_gram978 box12112_30_gram1013
theorem box12112_30_gram977_checked : box12112_30_gram977.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram976_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram977_run box12112_30_gram977_left_eq box12112_30_gram977_right_eq box12112_30_gram978_checked box12112_30_gram1013_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
