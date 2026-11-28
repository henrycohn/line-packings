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
private def box12112_30_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram686_right.bind (run row12112Orientation.signs 8 0x81322130612032107283425360322130))).map Grid.toRows)
private def box12112_30_gram926_run0 : Option (Grid 12) := box12112_30_gram926_run0Rows.map Grid.ofRows
private theorem box12112_30_gram926_run0_eq : (box12112_30_gram686_right.bind (run row12112Orientation.signs 8 0x81322130612032107283425360322130)) = box12112_30_gram926_run0 := by decide +kernel

private theorem box12112_30_gram926_run : box12112_30_gram686_right.bind (run row12112Orientation.signs 8 0x81322130612032107283425360322130) = box12112_30_gram926_run0 :=
  box12112_30_gram926_run0_eq

private def box12112_30_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram926_run0 0 0 3 6 (68734951703814) false).map Grid.toRows)
private def box12112_30_gram926_left : Option (Grid 12) := box12112_30_gram926_leftRows.map Grid.ofRows
private theorem box12112_30_gram926_left_eq : splitChild? row12112Orientation.signs box12112_30_gram926_run0 0 0 3 6 (68734951703814) false = box12112_30_gram926_left := by decide +kernel

private def box12112_30_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram926_run0 0 0 3 6 (68734951703814) true).map Grid.toRows)
private def box12112_30_gram926_right : Option (Grid 12) := box12112_30_gram926_rightRows.map Grid.ofRows
private theorem box12112_30_gram926_right_eq : splitChild? row12112Orientation.signs box12112_30_gram926_run0 0 0 3 6 (68734951703814) true = box12112_30_gram926_right := by decide +kernel

private theorem box12112_30_gram927_run : box12112_30_gram926_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram926_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram926_left

private def box12112_30_gram927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram926_left 0 0 3 6 (45271753705121) false).map Grid.toRows)
private def box12112_30_gram927_left : Option (Grid 12) := box12112_30_gram927_leftRows.map Grid.ofRows
private theorem box12112_30_gram927_left_eq : splitChild? row12112Orientation.signs box12112_30_gram926_left 0 0 3 6 (45271753705121) false = box12112_30_gram927_left := by decide +kernel

private def box12112_30_gram927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram926_left 0 0 3 6 (45271753705121) true).map Grid.toRows)
private def box12112_30_gram927_right : Option (Grid 12) := box12112_30_gram927_rightRows.map Grid.ofRows
private theorem box12112_30_gram927_right_eq : splitChild? row12112Orientation.signs box12112_30_gram926_left 0 0 3 6 (45271753705121) true = box12112_30_gram927_right := by decide +kernel

private def box12112_30_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram927_left.bind (run row12112Orientation.signs 3 0x768386738632))).map Grid.toRows)
private def box12112_30_gram928_run0 : Option (Grid 12) := box12112_30_gram928_run0Rows.map Grid.ofRows
private theorem box12112_30_gram928_run0_eq : (box12112_30_gram927_left.bind (run row12112Orientation.signs 3 0x768386738632)) = box12112_30_gram928_run0 := by decide +kernel

private theorem box12112_30_gram928_run : box12112_30_gram927_left.bind (run row12112Orientation.signs 3 0x768386738632) = box12112_30_gram928_run0 :=
  box12112_30_gram928_run0_eq

private def box12112_30_gram928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram928_run0 0 0 2 3 (94034668054352) false).map Grid.toRows)
private def box12112_30_gram928_left : Option (Grid 12) := box12112_30_gram928_leftRows.map Grid.ofRows
private theorem box12112_30_gram928_left_eq : splitChild? row12112Orientation.signs box12112_30_gram928_run0 0 0 2 3 (94034668054352) false = box12112_30_gram928_left := by decide +kernel

private def box12112_30_gram928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram928_run0 0 0 2 3 (94034668054352) true).map Grid.toRows)
private def box12112_30_gram928_right : Option (Grid 12) := box12112_30_gram928_rightRows.map Grid.ofRows
private theorem box12112_30_gram928_right_eq : splitChild? row12112Orientation.signs box12112_30_gram928_run0 0 0 2 3 (94034668054352) true = box12112_30_gram928_right := by decide +kernel

private def box12112_30_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram928_left.bind (run row12112Orientation.signs 32 0x6194613264916321643061949183936243216430421092864031432186904210439190719031403191837063936276328132439192718231928672857283918371837563936286326532813261326032927182312130))).map Grid.toRows)
private def box12112_30_gram929_run0 : Option (Grid 12) := box12112_30_gram929_run0Rows.map Grid.ofRows
private theorem box12112_30_gram929_run0_eq : (box12112_30_gram928_left.bind (run row12112Orientation.signs 32 0x6194613264916321643061949183936243216430421092864031432186904210439190719031403191837063936276328132439192718231928672857283918371837563936286326532813261326032927182312130)) = box12112_30_gram929_run0 := by decide +kernel

private def box12112_30_gram929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram929_run0.bind (run row12112Orientation.signs 11 0x61946132649163216430619491839362432164304210))).map Grid.toRows)
private def box12112_30_gram929_run32 : Option (Grid 12) := box12112_30_gram929_run32Rows.map Grid.ofRows
private theorem box12112_30_gram929_run32_eq : (box12112_30_gram929_run0.bind (run row12112Orientation.signs 11 0x61946132649163216430619491839362432164304210)) = box12112_30_gram929_run32 := by decide +kernel

private theorem box12112_30_gram929_run : box12112_30_gram928_left.bind (run row12112Orientation.signs 43 0x6194613264916321643061949183936243216430421092864031432186904210439190719031403191837063936276328132439192718231928672857283918371837563936286326532813261326032927182312130) = box12112_30_gram929_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x6194613264916321643061949183936243216430421092864031432186904210439190719031403191837063936276328132439192718231928672857283918371837563936286326532813261326032927182312130 box12112_30_gram929_run0_eq (box12112_30_gram929_run32_eq)

def box12112_30_gram929 : Tree 12 := .close 43 0x6194613264916321643061949183936243216430421092864031432186904210439190719031403191837063936276328132439192718231928672857283918371837563936286326532813261326032927182312130
private theorem box12112_30_gram929_checked : box12112_30_gram929.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram928_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram929_run (by decide +kernel)

private def box12112_30_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram928_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram930_run0 : Option (Grid 12) := box12112_30_gram930_run0Rows.map Grid.ofRows
private theorem box12112_30_gram930_run0_eq : (box12112_30_gram928_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram930_run0 := by decide +kernel

private theorem box12112_30_gram930_run : box12112_30_gram928_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram930_run0 :=
  box12112_30_gram930_run0_eq

def box12112_30_gram930 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram930_checked : box12112_30_gram930.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram928_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram930_run (by decide +kernel)

def box12112_30_gram928 : Tree 12 := .split 3 0x768386738632 2 3 (94034668054352) box12112_30_gram929 box12112_30_gram930
private theorem box12112_30_gram928_checked : box12112_30_gram928.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram927_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram928_run box12112_30_gram928_left_eq box12112_30_gram928_right_eq box12112_30_gram929_checked box12112_30_gram930_checked

private theorem box12112_30_gram931_run : box12112_30_gram927_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram927_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram927_right

private def box12112_30_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram927_right 0 0 2 3 (94034668054352) false).map Grid.toRows)
private def box12112_30_gram931_left : Option (Grid 12) := box12112_30_gram931_leftRows.map Grid.ofRows
private theorem box12112_30_gram931_left_eq : splitChild? row12112Orientation.signs box12112_30_gram927_right 0 0 2 3 (94034668054352) false = box12112_30_gram931_left := by decide +kernel

private def box12112_30_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram927_right 0 0 2 3 (94034668054352) true).map Grid.toRows)
private def box12112_30_gram931_right : Option (Grid 12) := box12112_30_gram931_rightRows.map Grid.ofRows
private theorem box12112_30_gram931_right_eq : splitChild? row12112Orientation.signs box12112_30_gram927_right 0 0 2 3 (94034668054352) true = box12112_30_gram931_right := by decide +kernel

private def box12112_30_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram931_left.bind (run row12112Orientation.signs 11 0x7521728575217283b162516265326132513282312130))).map Grid.toRows)
private def box12112_30_gram932_run0 : Option (Grid 12) := box12112_30_gram932_run0Rows.map Grid.ofRows
private theorem box12112_30_gram932_run0_eq : (box12112_30_gram931_left.bind (run row12112Orientation.signs 11 0x7521728575217283b162516265326132513282312130)) = box12112_30_gram932_run0 := by decide +kernel

private theorem box12112_30_gram932_run : box12112_30_gram931_left.bind (run row12112Orientation.signs 11 0x7521728575217283b162516265326132513282312130) = box12112_30_gram932_run0 :=
  box12112_30_gram932_run0_eq

private def box12112_30_gram932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram932_run0 0 0 2 8 (-132868341409671) false).map Grid.toRows)
private def box12112_30_gram932_left : Option (Grid 12) := box12112_30_gram932_leftRows.map Grid.ofRows
private theorem box12112_30_gram932_left_eq : splitChild? row12112Orientation.signs box12112_30_gram932_run0 0 0 2 8 (-132868341409671) false = box12112_30_gram932_left := by decide +kernel

private def box12112_30_gram932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram932_run0 0 0 2 8 (-132868341409671) true).map Grid.toRows)
private def box12112_30_gram932_right : Option (Grid 12) := box12112_30_gram932_rightRows.map Grid.ofRows
private theorem box12112_30_gram932_right_eq : splitChild? row12112Orientation.signs box12112_30_gram932_run0 0 0 2 8 (-132868341409671) true = box12112_30_gram932_right := by decide +kernel

private def box12112_30_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram932_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram933_run0 : Option (Grid 12) := box12112_30_gram933_run0Rows.map Grid.ofRows
private theorem box12112_30_gram933_run0_eq : (box12112_30_gram932_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram933_run0 := by decide +kernel

private theorem box12112_30_gram933_run : box12112_30_gram932_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram933_run0 :=
  box12112_30_gram933_run0_eq

def box12112_30_gram933 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram933_checked : box12112_30_gram933.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram932_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram933_run (by decide +kernel)

private def box12112_30_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram932_right.bind (run row12112Orientation.signs 3 0x927172858132))).map Grid.toRows)
private def box12112_30_gram934_run0 : Option (Grid 12) := box12112_30_gram934_run0Rows.map Grid.ofRows
private theorem box12112_30_gram934_run0_eq : (box12112_30_gram932_right.bind (run row12112Orientation.signs 3 0x927172858132)) = box12112_30_gram934_run0 := by decide +kernel

private theorem box12112_30_gram934_run : box12112_30_gram932_right.bind (run row12112Orientation.signs 3 0x927172858132) = box12112_30_gram934_run0 :=
  box12112_30_gram934_run0_eq

private def box12112_30_gram934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram934_run0 0 0 3 6 (57003352704467) false).map Grid.toRows)
private def box12112_30_gram934_left : Option (Grid 12) := box12112_30_gram934_leftRows.map Grid.ofRows
private theorem box12112_30_gram934_left_eq : splitChild? row12112Orientation.signs box12112_30_gram934_run0 0 0 3 6 (57003352704467) false = box12112_30_gram934_left := by decide +kernel

private def box12112_30_gram934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram934_run0 0 0 3 6 (57003352704467) true).map Grid.toRows)
private def box12112_30_gram934_right : Option (Grid 12) := box12112_30_gram934_rightRows.map Grid.ofRows
private theorem box12112_30_gram934_right_eq : splitChild? row12112Orientation.signs box12112_30_gram934_run0 0 0 3 6 (57003352704467) true = box12112_30_gram934_right := by decide +kernel

private def box12112_30_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram934_left.bind (run row12112Orientation.signs 28 0x3061619464916430918393624031432142109286927140318690918393629062439190719286918386737063936290628632763261326032))).map Grid.toRows)
private def box12112_30_gram935_run0 : Option (Grid 12) := box12112_30_gram935_run0Rows.map Grid.ofRows
private theorem box12112_30_gram935_run0_eq : (box12112_30_gram934_left.bind (run row12112Orientation.signs 28 0x3061619464916430918393624031432142109286927140318690918393629062439190719286918386737063936290628632763261326032)) = box12112_30_gram935_run0 := by decide +kernel

private theorem box12112_30_gram935_run : box12112_30_gram934_left.bind (run row12112Orientation.signs 28 0x3061619464916430918393624031432142109286927140318690918393629062439190719286918386737063936290628632763261326032) = box12112_30_gram935_run0 :=
  box12112_30_gram935_run0_eq

def box12112_30_gram935 : Tree 12 := .close 28 0x3061619464916430918393624031432142109286927140318690918393629062439190719286918386737063936290628632763261326032
private theorem box12112_30_gram935_checked : box12112_30_gram935.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram934_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram935_run (by decide +kernel)

private def box12112_30_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram934_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b372403143919183b2639362))).map Grid.toRows)
private def box12112_30_gram936_run0 : Option (Grid 12) := box12112_30_gram936_run0Rows.map Grid.ofRows
private theorem box12112_30_gram936_run0_eq : (box12112_30_gram934_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b372403143919183b2639362)) = box12112_30_gram936_run0 := by decide +kernel

private theorem box12112_30_gram936_run : box12112_30_gram934_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b372403143919183b2639362) = box12112_30_gram936_run0 :=
  box12112_30_gram936_run0_eq

private def box12112_30_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram936_run0 0 0 2 3 (85865737398480) false).map Grid.toRows)
private def box12112_30_gram936_left : Option (Grid 12) := box12112_30_gram936_leftRows.map Grid.ofRows
private theorem box12112_30_gram936_left_eq : splitChild? row12112Orientation.signs box12112_30_gram936_run0 0 0 2 3 (85865737398480) false = box12112_30_gram936_left := by decide +kernel

private def box12112_30_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram936_run0 0 0 2 3 (85865737398480) true).map Grid.toRows)
private def box12112_30_gram936_right : Option (Grid 12) := box12112_30_gram936_rightRows.map Grid.ofRows
private theorem box12112_30_gram936_right_eq : splitChild? row12112Orientation.signs box12112_30_gram936_run0 0 0 2 3 (85865737398480) true = box12112_30_gram936_right := by decide +kernel

private def box12112_30_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram936_left.bind (run row12112Orientation.signs 28 0xb1424261b241b421643042306194b26342634063b372b172b432403143216430423042107283b26342535382b37261326032403143212130))).map Grid.toRows)
private def box12112_30_gram937_run0 : Option (Grid 12) := box12112_30_gram937_run0Rows.map Grid.ofRows
private theorem box12112_30_gram937_run0_eq : (box12112_30_gram936_left.bind (run row12112Orientation.signs 28 0xb1424261b241b421643042306194b26342634063b372b172b432403143216430423042107283b26342535382b37261326032403143212130)) = box12112_30_gram937_run0 := by decide +kernel

private theorem box12112_30_gram937_run : box12112_30_gram936_left.bind (run row12112Orientation.signs 28 0xb1424261b241b421643042306194b26342634063b372b172b432403143216430423042107283b26342535382b37261326032403143212130) = box12112_30_gram937_run0 :=
  box12112_30_gram937_run0_eq

def box12112_30_gram937 : Tree 12 := .close 28 0xb1424261b241b421643042306194b26342634063b372b172b432403143216430423042107283b26342535382b37261326032403143212130
private theorem box12112_30_gram937_checked : box12112_30_gram937.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram936_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram937_run (by decide +kernel)

private def box12112_30_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram936_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram938_run0 : Option (Grid 12) := box12112_30_gram938_run0Rows.map Grid.ofRows
private theorem box12112_30_gram938_run0_eq : (box12112_30_gram936_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram938_run0 := by decide +kernel

private theorem box12112_30_gram938_run : box12112_30_gram936_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram938_run0 :=
  box12112_30_gram938_run0_eq

def box12112_30_gram938 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram938_checked : box12112_30_gram938.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram936_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram938_run (by decide +kernel)

def box12112_30_gram936 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b372403143919183b2639362 2 3 (85865737398480) box12112_30_gram937 box12112_30_gram938
private theorem box12112_30_gram936_checked : box12112_30_gram936.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram934_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram936_run box12112_30_gram936_left_eq box12112_30_gram936_right_eq box12112_30_gram937_checked box12112_30_gram938_checked

def box12112_30_gram934 : Tree 12 := .split 3 0x927172858132 3 6 (57003352704467) box12112_30_gram935 box12112_30_gram936
private theorem box12112_30_gram934_checked : box12112_30_gram934.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram932_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram934_run box12112_30_gram934_left_eq box12112_30_gram934_right_eq box12112_30_gram935_checked box12112_30_gram936_checked

def box12112_30_gram932 : Tree 12 := .split 11 0x7521728575217283b162516265326132513282312130 2 8 (-132868341409671) box12112_30_gram933 box12112_30_gram934
private theorem box12112_30_gram932_checked : box12112_30_gram932.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram931_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram932_run box12112_30_gram932_left_eq box12112_30_gram932_right_eq box12112_30_gram933_checked box12112_30_gram934_checked

private def box12112_30_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram931_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram939_run0 : Option (Grid 12) := box12112_30_gram939_run0Rows.map Grid.ofRows
private theorem box12112_30_gram939_run0_eq : (box12112_30_gram931_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram939_run0 := by decide +kernel

private theorem box12112_30_gram939_run : box12112_30_gram931_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram939_run0 :=
  box12112_30_gram939_run0_eq

def box12112_30_gram939 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram939_checked : box12112_30_gram939.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram931_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram939_run (by decide +kernel)

def box12112_30_gram931 : Tree 12 := .split 0 0x0 2 3 (94034668054352) box12112_30_gram932 box12112_30_gram939
private theorem box12112_30_gram931_checked : box12112_30_gram931.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram927_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram931_run box12112_30_gram931_left_eq box12112_30_gram931_right_eq box12112_30_gram932_checked box12112_30_gram939_checked

def box12112_30_gram927 : Tree 12 := .split 0 0x0 3 6 (45271753705121) box12112_30_gram928 box12112_30_gram931
private theorem box12112_30_gram927_checked : box12112_30_gram927.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram926_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram927_run box12112_30_gram927_left_eq box12112_30_gram927_right_eq box12112_30_gram928_checked box12112_30_gram931_checked

private theorem box12112_30_gram940_run : box12112_30_gram926_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram926_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram926_right

private def box12112_30_gram940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram926_right 0 0 3 6 (92198149702507) false).map Grid.toRows)
private def box12112_30_gram940_left : Option (Grid 12) := box12112_30_gram940_leftRows.map Grid.ofRows
private theorem box12112_30_gram940_left_eq : splitChild? row12112Orientation.signs box12112_30_gram926_right 0 0 3 6 (92198149702507) false = box12112_30_gram940_left := by decide +kernel

private def box12112_30_gram940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram926_right 0 0 3 6 (92198149702507) true).map Grid.toRows)
private def box12112_30_gram940_right : Option (Grid 12) := box12112_30_gram940_rightRows.map Grid.ofRows
private theorem box12112_30_gram940_right_eq : splitChild? row12112Orientation.signs box12112_30_gram926_right 0 0 3 6 (92198149702507) true = box12112_30_gram940_right := by decide +kernel

private def box12112_30_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram940_left.bind (run row12112Orientation.signs 2 0x65828673))).map Grid.toRows)
private def box12112_30_gram941_run0 : Option (Grid 12) := box12112_30_gram941_run0Rows.map Grid.ofRows
private theorem box12112_30_gram941_run0_eq : (box12112_30_gram940_left.bind (run row12112Orientation.signs 2 0x65828673)) = box12112_30_gram941_run0 := by decide +kernel

private theorem box12112_30_gram941_run : box12112_30_gram940_left.bind (run row12112Orientation.signs 2 0x65828673) = box12112_30_gram941_run0 :=
  box12112_30_gram941_run0_eq

private def box12112_30_gram941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram941_run0 0 0 2 3 (94034668054352) false).map Grid.toRows)
private def box12112_30_gram941_left : Option (Grid 12) := box12112_30_gram941_leftRows.map Grid.ofRows
private theorem box12112_30_gram941_left_eq : splitChild? row12112Orientation.signs box12112_30_gram941_run0 0 0 2 3 (94034668054352) false = box12112_30_gram941_left := by decide +kernel

private def box12112_30_gram941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram941_run0 0 0 2 3 (94034668054352) true).map Grid.toRows)
private def box12112_30_gram941_right : Option (Grid 12) := box12112_30_gram941_rightRows.map Grid.ofRows
private theorem box12112_30_gram941_right_eq : splitChild? row12112Orientation.signs box12112_30_gram941_run0 0 0 2 3 (94034668054352) true = box12112_30_gram941_right := by decide +kernel

private def box12112_30_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram941_left.bind (run row12112Orientation.signs 8 0x752151327283b1625162653261322130))).map Grid.toRows)
private def box12112_30_gram942_run0 : Option (Grid 12) := box12112_30_gram942_run0Rows.map Grid.ofRows
private theorem box12112_30_gram942_run0_eq : (box12112_30_gram941_left.bind (run row12112Orientation.signs 8 0x752151327283b1625162653261322130)) = box12112_30_gram942_run0 := by decide +kernel

private theorem box12112_30_gram942_run : box12112_30_gram941_left.bind (run row12112Orientation.signs 8 0x752151327283b1625162653261322130) = box12112_30_gram942_run0 :=
  box12112_30_gram942_run0_eq

private def box12112_30_gram942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram942_run0 0 0 2 8 (-132868341409671) false).map Grid.toRows)
private def box12112_30_gram942_left : Option (Grid 12) := box12112_30_gram942_leftRows.map Grid.ofRows
private theorem box12112_30_gram942_left_eq : splitChild? row12112Orientation.signs box12112_30_gram942_run0 0 0 2 8 (-132868341409671) false = box12112_30_gram942_left := by decide +kernel

private def box12112_30_gram942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram942_run0 0 0 2 8 (-132868341409671) true).map Grid.toRows)
private def box12112_30_gram942_right : Option (Grid 12) := box12112_30_gram942_rightRows.map Grid.ofRows
private theorem box12112_30_gram942_right_eq : splitChild? row12112Orientation.signs box12112_30_gram942_run0 0 0 2 8 (-132868341409671) true = box12112_30_gram942_right := by decide +kernel

private def box12112_30_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram942_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram943_run0 : Option (Grid 12) := box12112_30_gram943_run0Rows.map Grid.ofRows
private theorem box12112_30_gram943_run0_eq : (box12112_30_gram942_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram943_run0 := by decide +kernel

private theorem box12112_30_gram943_run : box12112_30_gram942_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram943_run0 :=
  box12112_30_gram943_run0_eq

def box12112_30_gram943 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram943_checked : box12112_30_gram943.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram942_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram943_run (by decide +kernel)

private def box12112_30_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram942_right.bind (run row12112Orientation.signs 3 0x917292717285))).map Grid.toRows)
private def box12112_30_gram944_run0 : Option (Grid 12) := box12112_30_gram944_run0Rows.map Grid.ofRows
private theorem box12112_30_gram944_run0_eq : (box12112_30_gram942_right.bind (run row12112Orientation.signs 3 0x917292717285)) = box12112_30_gram944_run0 := by decide +kernel

private theorem box12112_30_gram944_run : box12112_30_gram942_right.bind (run row12112Orientation.signs 3 0x917292717285) = box12112_30_gram944_run0 :=
  box12112_30_gram944_run0_eq

private def box12112_30_gram944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram944_run0 0 0 3 6 (80466550703160) false).map Grid.toRows)
private def box12112_30_gram944_left : Option (Grid 12) := box12112_30_gram944_leftRows.map Grid.ofRows
private theorem box12112_30_gram944_left_eq : splitChild? row12112Orientation.signs box12112_30_gram944_run0 0 0 3 6 (80466550703160) false = box12112_30_gram944_left := by decide +kernel

private def box12112_30_gram944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram944_run0 0 0 3 6 (80466550703160) true).map Grid.toRows)
private def box12112_30_gram944_right : Option (Grid 12) := box12112_30_gram944_rightRows.map Grid.ofRows
private theorem box12112_30_gram944_right_eq : splitChild? row12112Orientation.signs box12112_30_gram944_run0 0 0 3 6 (80466550703160) true = box12112_30_gram944_right := by decide +kernel

private def box12112_30_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram944_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b26343919362))).map Grid.toRows)
private def box12112_30_gram945_run0 : Option (Grid 12) := box12112_30_gram945_run0Rows.map Grid.ofRows
private theorem box12112_30_gram945_run0_eq : (box12112_30_gram944_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b26343919362)) = box12112_30_gram945_run0 := by decide +kernel

private theorem box12112_30_gram945_run : box12112_30_gram944_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b26343919362) = box12112_30_gram945_run0 :=
  box12112_30_gram945_run0_eq

private def box12112_30_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram945_run0 0 0 2 3 (85865737398480) false).map Grid.toRows)
private def box12112_30_gram945_left : Option (Grid 12) := box12112_30_gram945_leftRows.map Grid.ofRows
private theorem box12112_30_gram945_left_eq : splitChild? row12112Orientation.signs box12112_30_gram945_run0 0 0 2 3 (85865737398480) false = box12112_30_gram945_left := by decide +kernel

private def box12112_30_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram945_run0 0 0 2 3 (85865737398480) true).map Grid.toRows)
private def box12112_30_gram945_right : Option (Grid 12) := box12112_30_gram945_rightRows.map Grid.ofRows
private theorem box12112_30_gram945_right_eq : splitChild? row12112Orientation.signs box12112_30_gram945_run0 0 0 2 3 (85865737398480) true = box12112_30_gram945_right := by decide +kernel

private def box12112_30_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram945_left.bind (run row12112Orientation.signs 32 0x71b2b14242b14251b241b421423054ba4296b563b372b172b43240314321643042304210b263b37240314321b263b372713243914251421072837183b2635182b372916281326132513260322130))).map Grid.toRows)
private def box12112_30_gram946_run0 : Option (Grid 12) := box12112_30_gram946_run0Rows.map Grid.ofRows
private theorem box12112_30_gram946_run0_eq : (box12112_30_gram945_left.bind (run row12112Orientation.signs 32 0x71b2b14242b14251b241b421423054ba4296b563b372b172b43240314321643042304210b263b37240314321b263b372713243914251421072837183b2635182b372916281326132513260322130)) = box12112_30_gram946_run0 := by decide +kernel

private def box12112_30_gram946_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram946_run0.bind (run row12112Orientation.signs 7 0x71b2b14242b14251b241b4214230))).map Grid.toRows)
private def box12112_30_gram946_run32 : Option (Grid 12) := box12112_30_gram946_run32Rows.map Grid.ofRows
private theorem box12112_30_gram946_run32_eq : (box12112_30_gram946_run0.bind (run row12112Orientation.signs 7 0x71b2b14242b14251b241b4214230)) = box12112_30_gram946_run32 := by decide +kernel

private theorem box12112_30_gram946_run : box12112_30_gram945_left.bind (run row12112Orientation.signs 39 0x71b2b14242b14251b241b421423054ba4296b563b372b172b43240314321643042304210b263b37240314321b263b372713243914251421072837183b2635182b372916281326132513260322130) = box12112_30_gram946_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x71b2b14242b14251b241b421423054ba4296b563b372b172b43240314321643042304210b263b37240314321b263b372713243914251421072837183b2635182b372916281326132513260322130 box12112_30_gram946_run0_eq (box12112_30_gram946_run32_eq)

def box12112_30_gram946 : Tree 12 := .close 39 0x71b2b14242b14251b241b421423054ba4296b563b372b172b43240314321643042304210b263b37240314321b263b372713243914251421072837183b2635182b372916281326132513260322130
private theorem box12112_30_gram946_checked : box12112_30_gram946.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram945_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram946_run (by decide +kernel)

private def box12112_30_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram945_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram947_run0 : Option (Grid 12) := box12112_30_gram947_run0Rows.map Grid.ofRows
private theorem box12112_30_gram947_run0_eq : (box12112_30_gram945_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram947_run0 := by decide +kernel

private theorem box12112_30_gram947_run : box12112_30_gram945_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram947_run0 :=
  box12112_30_gram947_run0_eq

def box12112_30_gram947 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram947_checked : box12112_30_gram947.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram945_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram947_run (by decide +kernel)

def box12112_30_gram945 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b26343919362 2 3 (85865737398480) box12112_30_gram946 box12112_30_gram947
private theorem box12112_30_gram945_checked : box12112_30_gram945.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram944_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram945_run box12112_30_gram945_left_eq box12112_30_gram945_right_eq box12112_30_gram946_checked box12112_30_gram947_checked

private def box12112_30_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram944_right.bind (run row12112Orientation.signs 16 0xb263b372b263b3724210b263b37243914031b263936243919271936291626132))).map Grid.toRows)
private def box12112_30_gram948_run0 : Option (Grid 12) := box12112_30_gram948_run0Rows.map Grid.ofRows
private theorem box12112_30_gram948_run0_eq : (box12112_30_gram944_right.bind (run row12112Orientation.signs 16 0xb263b372b263b3724210b263b37243914031b263936243919271936291626132)) = box12112_30_gram948_run0 := by decide +kernel

private theorem box12112_30_gram948_run : box12112_30_gram944_right.bind (run row12112Orientation.signs 16 0xb263b372b263b3724210b263b37243914031b263936243919271936291626132) = box12112_30_gram948_run0 :=
  box12112_30_gram948_run0_eq

private def box12112_30_gram948_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram948_run0 0 0 2 3 (85865737398480) false).map Grid.toRows)
private def box12112_30_gram948_left : Option (Grid 12) := box12112_30_gram948_leftRows.map Grid.ofRows
private theorem box12112_30_gram948_left_eq : splitChild? row12112Orientation.signs box12112_30_gram948_run0 0 0 2 3 (85865737398480) false = box12112_30_gram948_left := by decide +kernel

private def box12112_30_gram948_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram948_run0 0 0 2 3 (85865737398480) true).map Grid.toRows)
private def box12112_30_gram948_right : Option (Grid 12) := box12112_30_gram948_rightRows.map Grid.ofRows
private theorem box12112_30_gram948_right_eq : splitChild? row12112Orientation.signs box12112_30_gram948_run0 0 0 2 3 (85865737398480) true = box12112_30_gram948_right := by decide +kernel

private def box12112_30_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram948_left.bind (run row12112Orientation.signs 32 0x619491749183817374b271b2b142b4324251b241b421742143216430423054ba42967483b5638453b372b17293626532b432713242514031432164304230421072837183b2635182b3728132613251326032403143212130))).map Grid.toRows)
private def box12112_30_gram949_run0 : Option (Grid 12) := box12112_30_gram949_run0Rows.map Grid.ofRows
private theorem box12112_30_gram949_run0_eq : (box12112_30_gram948_left.bind (run row12112Orientation.signs 32 0x619491749183817374b271b2b142b4324251b241b421742143216430423054ba42967483b5638453b372b17293626532b432713242514031432164304230421072837183b2635182b3728132613251326032403143212130)) = box12112_30_gram949_run0 := by decide +kernel

private def box12112_30_gram949_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram949_run0.bind (run row12112Orientation.signs 12 0x619491749183817374b271b2b142b4324251b241b4217421))).map Grid.toRows)
private def box12112_30_gram949_run32 : Option (Grid 12) := box12112_30_gram949_run32Rows.map Grid.ofRows
private theorem box12112_30_gram949_run32_eq : (box12112_30_gram949_run0.bind (run row12112Orientation.signs 12 0x619491749183817374b271b2b142b4324251b241b4217421)) = box12112_30_gram949_run32 := by decide +kernel

private theorem box12112_30_gram949_run : box12112_30_gram948_left.bind (run row12112Orientation.signs 44 0x619491749183817374b271b2b142b4324251b241b421742143216430423054ba42967483b5638453b372b17293626532b432713242514031432164304230421072837183b2635182b3728132613251326032403143212130) = box12112_30_gram949_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x619491749183817374b271b2b142b4324251b241b421742143216430423054ba42967483b5638453b372b17293626532b432713242514031432164304230421072837183b2635182b3728132613251326032403143212130 box12112_30_gram949_run0_eq (box12112_30_gram949_run32_eq)

def box12112_30_gram949 : Tree 12 := .close 44 0x619491749183817374b271b2b142b4324251b241b421742143216430423054ba42967483b5638453b372b17293626532b432713242514031432164304230421072837183b2635182b3728132613251326032403143212130
private theorem box12112_30_gram949_checked : box12112_30_gram949.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram948_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram949_run (by decide +kernel)

private def box12112_30_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram948_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram950_run0 : Option (Grid 12) := box12112_30_gram950_run0Rows.map Grid.ofRows
private theorem box12112_30_gram950_run0_eq : (box12112_30_gram948_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram950_run0 := by decide +kernel

private theorem box12112_30_gram950_run : box12112_30_gram948_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram950_run0 :=
  box12112_30_gram950_run0_eq

def box12112_30_gram950 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram950_checked : box12112_30_gram950.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram948_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram950_run (by decide +kernel)

def box12112_30_gram948 : Tree 12 := .split 16 0xb263b372b263b3724210b263b37243914031b263936243919271936291626132 2 3 (85865737398480) box12112_30_gram949 box12112_30_gram950
private theorem box12112_30_gram948_checked : box12112_30_gram948.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram944_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram948_run box12112_30_gram948_left_eq box12112_30_gram948_right_eq box12112_30_gram949_checked box12112_30_gram950_checked

def box12112_30_gram944 : Tree 12 := .split 3 0x917292717285 3 6 (80466550703160) box12112_30_gram945 box12112_30_gram948
private theorem box12112_30_gram944_checked : box12112_30_gram944.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram942_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram944_run box12112_30_gram944_left_eq box12112_30_gram944_right_eq box12112_30_gram945_checked box12112_30_gram948_checked

def box12112_30_gram942 : Tree 12 := .split 8 0x752151327283b1625162653261322130 2 8 (-132868341409671) box12112_30_gram943 box12112_30_gram944
private theorem box12112_30_gram942_checked : box12112_30_gram942.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram941_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram942_run box12112_30_gram942_left_eq box12112_30_gram942_right_eq box12112_30_gram943_checked box12112_30_gram944_checked

private def box12112_30_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram941_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram951_run0 : Option (Grid 12) := box12112_30_gram951_run0Rows.map Grid.ofRows
private theorem box12112_30_gram951_run0_eq : (box12112_30_gram941_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram951_run0 := by decide +kernel

private theorem box12112_30_gram951_run : box12112_30_gram941_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram951_run0 :=
  box12112_30_gram951_run0_eq

def box12112_30_gram951 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram951_checked : box12112_30_gram951.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram941_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram951_run (by decide +kernel)

def box12112_30_gram941 : Tree 12 := .split 2 0x65828673 2 3 (94034668054352) box12112_30_gram942 box12112_30_gram951
private theorem box12112_30_gram941_checked : box12112_30_gram941.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram940_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram941_run box12112_30_gram941_left_eq box12112_30_gram941_right_eq box12112_30_gram942_checked box12112_30_gram951_checked

private def box12112_30_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram940_right.bind (run row12112Orientation.signs 4 0x6582b1208673b063))).map Grid.toRows)
private def box12112_30_gram952_run0 : Option (Grid 12) := box12112_30_gram952_run0Rows.map Grid.ofRows
private theorem box12112_30_gram952_run0_eq : (box12112_30_gram940_right.bind (run row12112Orientation.signs 4 0x6582b1208673b063)) = box12112_30_gram952_run0 := by decide +kernel

private theorem box12112_30_gram952_run : box12112_30_gram940_right.bind (run row12112Orientation.signs 4 0x6582b1208673b063) = box12112_30_gram952_run0 :=
  box12112_30_gram952_run0_eq

private def box12112_30_gram952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram952_run0 0 0 2 3 (94034668054352) false).map Grid.toRows)
private def box12112_30_gram952_left : Option (Grid 12) := box12112_30_gram952_leftRows.map Grid.ofRows
private theorem box12112_30_gram952_left_eq : splitChild? row12112Orientation.signs box12112_30_gram952_run0 0 0 2 3 (94034668054352) false = box12112_30_gram952_left := by decide +kernel

private def box12112_30_gram952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram952_run0 0 0 2 3 (94034668054352) true).map Grid.toRows)
private def box12112_30_gram952_right : Option (Grid 12) := box12112_30_gram952_rightRows.map Grid.ofRows
private theorem box12112_30_gram952_right_eq : splitChild? row12112Orientation.signs box12112_30_gram952_run0 0 0 2 3 (94034668054352) true = box12112_30_gram952_right := by decide +kernel

private def box12112_30_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram952_left.bind (run row12112Orientation.signs 8 0x75215132512072835063653260322130))).map Grid.toRows)
private def box12112_30_gram953_run0 : Option (Grid 12) := box12112_30_gram953_run0Rows.map Grid.ofRows
private theorem box12112_30_gram953_run0_eq : (box12112_30_gram952_left.bind (run row12112Orientation.signs 8 0x75215132512072835063653260322130)) = box12112_30_gram953_run0 := by decide +kernel

private theorem box12112_30_gram953_run : box12112_30_gram952_left.bind (run row12112Orientation.signs 8 0x75215132512072835063653260322130) = box12112_30_gram953_run0 :=
  box12112_30_gram953_run0_eq

private def box12112_30_gram953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram953_run0 0 0 2 8 (-132868341409671) false).map Grid.toRows)
private def box12112_30_gram953_left : Option (Grid 12) := box12112_30_gram953_leftRows.map Grid.ofRows
private theorem box12112_30_gram953_left_eq : splitChild? row12112Orientation.signs box12112_30_gram953_run0 0 0 2 8 (-132868341409671) false = box12112_30_gram953_left := by decide +kernel

private def box12112_30_gram953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram953_run0 0 0 2 8 (-132868341409671) true).map Grid.toRows)
private def box12112_30_gram953_right : Option (Grid 12) := box12112_30_gram953_rightRows.map Grid.ofRows
private theorem box12112_30_gram953_right_eq : splitChild? row12112Orientation.signs box12112_30_gram953_run0 0 0 2 8 (-132868341409671) true = box12112_30_gram953_right := by decide +kernel

private def box12112_30_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram953_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram954_run0 : Option (Grid 12) := box12112_30_gram954_run0Rows.map Grid.ofRows
private theorem box12112_30_gram954_run0_eq : (box12112_30_gram953_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram954_run0 := by decide +kernel

private theorem box12112_30_gram954_run : box12112_30_gram953_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram954_run0 :=
  box12112_30_gram954_run0_eq

def box12112_30_gram954 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram954_checked : box12112_30_gram954.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram953_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram954_run (by decide +kernel)

private def box12112_30_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram953_right.bind (run row12112Orientation.signs 4 0x9271728571838132))).map Grid.toRows)
private def box12112_30_gram955_run0 : Option (Grid 12) := box12112_30_gram955_run0Rows.map Grid.ofRows
private theorem box12112_30_gram955_run0_eq : (box12112_30_gram953_right.bind (run row12112Orientation.signs 4 0x9271728571838132)) = box12112_30_gram955_run0 := by decide +kernel

private theorem box12112_30_gram955_run : box12112_30_gram953_right.bind (run row12112Orientation.signs 4 0x9271728571838132) = box12112_30_gram955_run0 :=
  box12112_30_gram955_run0_eq

private def box12112_30_gram955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram955_run0 0 0 3 6 (103929748701853) false).map Grid.toRows)
private def box12112_30_gram955_left : Option (Grid 12) := box12112_30_gram955_leftRows.map Grid.ofRows
private theorem box12112_30_gram955_left_eq : splitChild? row12112Orientation.signs box12112_30_gram955_run0 0 0 3 6 (103929748701853) false = box12112_30_gram955_left := by decide +kernel

private def box12112_30_gram955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram955_run0 0 0 3 6 (103929748701853) true).map Grid.toRows)
private def box12112_30_gram955_right : Option (Grid 12) := box12112_30_gram955_rightRows.map Grid.ofRows
private theorem box12112_30_gram955_right_eq : splitChild? row12112Orientation.signs box12112_30_gram955_run0 0 0 3 6 (103929748701853) true = box12112_30_gram955_right := by decide +kernel

private def box12112_30_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram955_left.bind (run row12112Orientation.signs 30 0xb263b372b362b263b372b362b263b372b263b372b362b263b372b362b263b3724210b263b3724031b263b3724391b263b37293629271b26391626132))).map Grid.toRows)
private def box12112_30_gram956_run0 : Option (Grid 12) := box12112_30_gram956_run0Rows.map Grid.ofRows
private theorem box12112_30_gram956_run0_eq : (box12112_30_gram955_left.bind (run row12112Orientation.signs 30 0xb263b372b362b263b372b362b263b372b263b372b362b263b372b362b263b3724210b263b3724031b263b3724391b263b37293629271b26391626132)) = box12112_30_gram956_run0 := by decide +kernel

private theorem box12112_30_gram956_run : box12112_30_gram955_left.bind (run row12112Orientation.signs 30 0xb263b372b362b263b372b362b263b372b263b372b362b263b372b362b263b3724210b263b3724031b263b3724391b263b37293629271b26391626132) = box12112_30_gram956_run0 :=
  box12112_30_gram956_run0_eq

private def box12112_30_gram956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram956_run0 0 0 2 3 (85865737398480) false).map Grid.toRows)
private def box12112_30_gram956_left : Option (Grid 12) := box12112_30_gram956_leftRows.map Grid.ofRows
private theorem box12112_30_gram956_left_eq : splitChild? row12112Orientation.signs box12112_30_gram956_run0 0 0 2 3 (85865737398480) false = box12112_30_gram956_left := by decide +kernel

private def box12112_30_gram956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram956_run0 0 0 2 3 (85865737398480) true).map Grid.toRows)
private def box12112_30_gram956_right : Option (Grid 12) := box12112_30_gram956_rightRows.map Grid.ofRows
private theorem box12112_30_gram956_right_eq : splitChild? row12112Orientation.signs box12112_30_gram956_run0 0 0 2 3 (85865737398480) true = box12112_30_gram956_right := by decide +kernel

private def box12112_30_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram956_left.bind (run row12112Orientation.signs 32 0x6194917474b2b43242b164514251b241b42174214321423054ba42967483b5638453b372b172b3626532b432713264514251403143214230421054ba72837183b563b263425353825182b372b36291626532b432813261325132403143212130))).map Grid.toRows)
private def box12112_30_gram957_run0 : Option (Grid 12) := box12112_30_gram957_run0Rows.map Grid.ofRows
private theorem box12112_30_gram957_run0_eq : (box12112_30_gram956_left.bind (run row12112Orientation.signs 32 0x6194917474b2b43242b164514251b241b42174214321423054ba42967483b5638453b372b172b3626532b432713264514251403143214230421054ba72837183b563b263425353825182b372b36291626532b432813261325132403143212130)) = box12112_30_gram957_run0 := by decide +kernel

private def box12112_30_gram957_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram957_run0.bind (run row12112Orientation.signs 16 0x6194917474b2b43242b164514251b241b42174214321423054ba42967483b563))).map Grid.toRows)
private def box12112_30_gram957_run32 : Option (Grid 12) := box12112_30_gram957_run32Rows.map Grid.ofRows
private theorem box12112_30_gram957_run32_eq : (box12112_30_gram957_run0.bind (run row12112Orientation.signs 16 0x6194917474b2b43242b164514251b241b42174214321423054ba42967483b563)) = box12112_30_gram957_run32 := by decide +kernel

private theorem box12112_30_gram957_run : box12112_30_gram956_left.bind (run row12112Orientation.signs 48 0x6194917474b2b43242b164514251b241b42174214321423054ba42967483b5638453b372b172b3626532b432713264514251403143214230421054ba72837183b563b263425353825182b372b36291626532b432813261325132403143212130) = box12112_30_gram957_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x6194917474b2b43242b164514251b241b42174214321423054ba42967483b5638453b372b172b3626532b432713264514251403143214230421054ba72837183b563b263425353825182b372b36291626532b432813261325132403143212130 box12112_30_gram957_run0_eq (box12112_30_gram957_run32_eq)

def box12112_30_gram957 : Tree 12 := .close 48 0x6194917474b2b43242b164514251b241b42174214321423054ba42967483b5638453b372b172b3626532b432713264514251403143214230421054ba72837183b563b263425353825182b372b36291626532b432813261325132403143212130
private theorem box12112_30_gram957_checked : box12112_30_gram957.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram956_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram957_run (by decide +kernel)

private def box12112_30_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram956_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram958_run0 : Option (Grid 12) := box12112_30_gram958_run0Rows.map Grid.ofRows
private theorem box12112_30_gram958_run0_eq : (box12112_30_gram956_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram958_run0 := by decide +kernel

private theorem box12112_30_gram958_run : box12112_30_gram956_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram958_run0 :=
  box12112_30_gram958_run0_eq

def box12112_30_gram958 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram958_checked : box12112_30_gram958.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram956_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram958_run (by decide +kernel)

def box12112_30_gram956 : Tree 12 := .split 30 0xb263b372b362b263b372b362b263b372b263b372b362b263b372b362b263b3724210b263b3724031b263b3724391b263b37293629271b26391626132 2 3 (85865737398480) box12112_30_gram957 box12112_30_gram958
private theorem box12112_30_gram956_checked : box12112_30_gram956.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram955_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram956_run box12112_30_gram956_left_eq box12112_30_gram956_right_eq box12112_30_gram957_checked box12112_30_gram958_checked

private def box12112_30_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram955_right.bind (run row12112Orientation.signs 25 0xb263b372b362b263b372b263b372b362b263b372b3624210b263b372b3624031b263b372b263b3724391b263936291626132))).map Grid.toRows)
private def box12112_30_gram959_run0 : Option (Grid 12) := box12112_30_gram959_run0Rows.map Grid.ofRows
private theorem box12112_30_gram959_run0_eq : (box12112_30_gram955_right.bind (run row12112Orientation.signs 25 0xb263b372b362b263b372b263b372b362b263b372b3624210b263b372b3624031b263b372b263b3724391b263936291626132)) = box12112_30_gram959_run0 := by decide +kernel

private theorem box12112_30_gram959_run : box12112_30_gram955_right.bind (run row12112Orientation.signs 25 0xb263b372b362b263b372b263b372b362b263b372b3624210b263b372b3624031b263b372b263b3724391b263936291626132) = box12112_30_gram959_run0 :=
  box12112_30_gram959_run0_eq

private def box12112_30_gram959_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram959_run0 0 0 2 3 (85865737398480) false).map Grid.toRows)
private def box12112_30_gram959_left : Option (Grid 12) := box12112_30_gram959_leftRows.map Grid.ofRows
private theorem box12112_30_gram959_left_eq : splitChild? row12112Orientation.signs box12112_30_gram959_run0 0 0 2 3 (85865737398480) false = box12112_30_gram959_left := by decide +kernel

private def box12112_30_gram959_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram959_run0 0 0 2 3 (85865737398480) true).map Grid.toRows)
private def box12112_30_gram959_right : Option (Grid 12) := box12112_30_gram959_rightRows.map Grid.ofRows
private theorem box12112_30_gram959_right_eq : splitChild? row12112Orientation.signs box12112_30_gram959_run0 0 0 2 3 (85865737398480) true = box12112_30_gram959_right := by decide +kernel

private def box12112_30_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram959_left.bind (run row12112Orientation.signs 32 0xb172b14242b1b241b4214296b194b17264516521b421b9804230421054bab873b563b263b063425353825182b372b172b362b06290626532b432b1328132613251326032403143212130))).map Grid.toRows)
private def box12112_30_gram960_run0 : Option (Grid 12) := box12112_30_gram960_run0Rows.map Grid.ofRows
private theorem box12112_30_gram960_run0_eq : (box12112_30_gram959_left.bind (run row12112Orientation.signs 32 0xb172b14242b1b241b4214296b194b17264516521b421b9804230421054bab873b563b263b063425353825182b372b172b362b06290626532b432b1328132613251326032403143212130)) = box12112_30_gram960_run0 := by decide +kernel

private def box12112_30_gram960_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram960_run0.bind (run row12112Orientation.signs 5 0xb172b14242b1b241b421))).map Grid.toRows)
private def box12112_30_gram960_run32 : Option (Grid 12) := box12112_30_gram960_run32Rows.map Grid.ofRows
private theorem box12112_30_gram960_run32_eq : (box12112_30_gram960_run0.bind (run row12112Orientation.signs 5 0xb172b14242b1b241b421)) = box12112_30_gram960_run32 := by decide +kernel

private theorem box12112_30_gram960_run : box12112_30_gram959_left.bind (run row12112Orientation.signs 37 0xb172b14242b1b241b4214296b194b17264516521b421b9804230421054bab873b563b263b063425353825182b372b172b362b06290626532b432b1328132613251326032403143212130) = box12112_30_gram960_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb172b14242b1b241b4214296b194b17264516521b421b9804230421054bab873b563b263b063425353825182b372b172b362b06290626532b432b1328132613251326032403143212130 box12112_30_gram960_run0_eq (box12112_30_gram960_run32_eq)

def box12112_30_gram960 : Tree 12 := .close 37 0xb172b14242b1b241b4214296b194b17264516521b421b9804230421054bab873b563b263b063425353825182b372b172b362b06290626532b432b1328132613251326032403143212130
private theorem box12112_30_gram960_checked : box12112_30_gram960.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram959_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram960_run (by decide +kernel)

private def box12112_30_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram959_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram961_run0 : Option (Grid 12) := box12112_30_gram961_run0Rows.map Grid.ofRows
private theorem box12112_30_gram961_run0_eq : (box12112_30_gram959_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram961_run0 := by decide +kernel

private theorem box12112_30_gram961_run : box12112_30_gram959_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram961_run0 :=
  box12112_30_gram961_run0_eq

def box12112_30_gram961 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram961_checked : box12112_30_gram961.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram959_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram961_run (by decide +kernel)

def box12112_30_gram959 : Tree 12 := .split 25 0xb263b372b362b263b372b263b372b362b263b372b3624210b263b372b3624031b263b372b263b3724391b263936291626132 2 3 (85865737398480) box12112_30_gram960 box12112_30_gram961
private theorem box12112_30_gram959_checked : box12112_30_gram959.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram955_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram959_run box12112_30_gram959_left_eq box12112_30_gram959_right_eq box12112_30_gram960_checked box12112_30_gram961_checked

def box12112_30_gram955 : Tree 12 := .split 4 0x9271728571838132 3 6 (103929748701853) box12112_30_gram956 box12112_30_gram959
private theorem box12112_30_gram955_checked : box12112_30_gram955.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram953_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram955_run box12112_30_gram955_left_eq box12112_30_gram955_right_eq box12112_30_gram956_checked box12112_30_gram959_checked

def box12112_30_gram953 : Tree 12 := .split 8 0x75215132512072835063653260322130 2 8 (-132868341409671) box12112_30_gram954 box12112_30_gram955
private theorem box12112_30_gram953_checked : box12112_30_gram953.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram952_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram953_run box12112_30_gram953_left_eq box12112_30_gram953_right_eq box12112_30_gram954_checked box12112_30_gram955_checked

private def box12112_30_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram952_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram962_run0 : Option (Grid 12) := box12112_30_gram962_run0Rows.map Grid.ofRows
private theorem box12112_30_gram962_run0_eq : (box12112_30_gram952_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram962_run0 := by decide +kernel

private theorem box12112_30_gram962_run : box12112_30_gram952_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram962_run0 :=
  box12112_30_gram962_run0_eq

def box12112_30_gram962 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram962_checked : box12112_30_gram962.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram952_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram962_run (by decide +kernel)

def box12112_30_gram952 : Tree 12 := .split 4 0x6582b1208673b063 2 3 (94034668054352) box12112_30_gram953 box12112_30_gram962
private theorem box12112_30_gram952_checked : box12112_30_gram952.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram940_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram952_run box12112_30_gram952_left_eq box12112_30_gram952_right_eq box12112_30_gram953_checked box12112_30_gram962_checked

def box12112_30_gram940 : Tree 12 := .split 0 0x0 3 6 (92198149702507) box12112_30_gram941 box12112_30_gram952
private theorem box12112_30_gram940_checked : box12112_30_gram940.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram926_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram940_run box12112_30_gram940_left_eq box12112_30_gram940_right_eq box12112_30_gram941_checked box12112_30_gram952_checked

def box12112_30_gram926 : Tree 12 := .split 8 0x81322130612032107283425360322130 3 6 (68734951703814) box12112_30_gram927 box12112_30_gram940
theorem box12112_30_gram926_checked : box12112_30_gram926.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram686_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram926_run box12112_30_gram926_left_eq box12112_30_gram926_right_eq box12112_30_gram927_checked box12112_30_gram940_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
