module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_29_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram682_right.bind (run row12112Orientation.signs 8 0x61303210728342536582603282312130))).map Grid.toRows)
private def box12112_29_gram924_run0 : Option (Grid 12) := box12112_29_gram924_run0Rows.map Grid.ofRows
private theorem box12112_29_gram924_run0_eq : (box12112_29_gram682_right.bind (run row12112Orientation.signs 8 0x61303210728342536582603282312130)) = box12112_29_gram924_run0 := by decide +kernel

private theorem box12112_29_gram924_run : box12112_29_gram682_right.bind (run row12112Orientation.signs 8 0x61303210728342536582603282312130) = box12112_29_gram924_run0 :=
  box12112_29_gram924_run0_eq

private def box12112_29_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram924_run0 0 0 3 6 (68368531466384) false).map Grid.toRows)
private def box12112_29_gram924_left : Option (Grid 12) := box12112_29_gram924_leftRows.map Grid.ofRows
private theorem box12112_29_gram924_left_eq : splitChild? row12112Orientation.signs box12112_29_gram924_run0 0 0 3 6 (68368531466384) false = box12112_29_gram924_left := by decide +kernel

private def box12112_29_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram924_run0 0 0 3 6 (68368531466384) true).map Grid.toRows)
private def box12112_29_gram924_right : Option (Grid 12) := box12112_29_gram924_rightRows.map Grid.ofRows
private theorem box12112_29_gram924_right_eq : splitChild? row12112Orientation.signs box12112_29_gram924_run0 0 0 3 6 (68368531466384) true = box12112_29_gram924_right := by decide +kernel

private theorem box12112_29_gram925_run : box12112_29_gram924_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram924_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram924_left

private def box12112_29_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram924_left 0 0 3 6 (44875049753697) false).map Grid.toRows)
private def box12112_29_gram925_left : Option (Grid 12) := box12112_29_gram925_leftRows.map Grid.ofRows
private theorem box12112_29_gram925_left_eq : splitChild? row12112Orientation.signs box12112_29_gram924_left 0 0 3 6 (44875049753697) false = box12112_29_gram925_left := by decide +kernel

private def box12112_29_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram924_left 0 0 3 6 (44875049753697) true).map Grid.toRows)
private def box12112_29_gram925_right : Option (Grid 12) := box12112_29_gram925_rightRows.map Grid.ofRows
private theorem box12112_29_gram925_right_eq : splitChild? row12112Orientation.signs box12112_29_gram924_left 0 0 3 6 (44875049753697) true = box12112_29_gram925_right := by decide +kernel

private def box12112_29_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram925_left.bind (run row12112Orientation.signs 5 0x51205063658286736032))).map Grid.toRows)
private def box12112_29_gram926_run0 : Option (Grid 12) := box12112_29_gram926_run0Rows.map Grid.ofRows
private theorem box12112_29_gram926_run0_eq : (box12112_29_gram925_left.bind (run row12112Orientation.signs 5 0x51205063658286736032)) = box12112_29_gram926_run0 := by decide +kernel

private theorem box12112_29_gram926_run : box12112_29_gram925_left.bind (run row12112Orientation.signs 5 0x51205063658286736032) = box12112_29_gram926_run0 :=
  box12112_29_gram926_run0_eq

private def box12112_29_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram926_run0 0 0 2 3 (93785122201050) false).map Grid.toRows)
private def box12112_29_gram926_left : Option (Grid 12) := box12112_29_gram926_leftRows.map Grid.ofRows
private theorem box12112_29_gram926_left_eq : splitChild? row12112Orientation.signs box12112_29_gram926_run0 0 0 2 3 (93785122201050) false = box12112_29_gram926_left := by decide +kernel

private def box12112_29_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram926_run0 0 0 2 3 (93785122201050) true).map Grid.toRows)
private def box12112_29_gram926_right : Option (Grid 12) := box12112_29_gram926_rightRows.map Grid.ofRows
private theorem box12112_29_gram926_right_eq : splitChild? row12112Orientation.signs box12112_29_gram926_run0 0 0 2 3 (93785122201050) true = box12112_29_gram926_right := by decide +kernel

private def box12112_29_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram926_left.bind (run row12112Orientation.signs 23 0x42104031439175219183706393627632813292718231728391837183936286328132613251326032927182312130))).map Grid.toRows)
private def box12112_29_gram927_run0 : Option (Grid 12) := box12112_29_gram927_run0Rows.map Grid.ofRows
private theorem box12112_29_gram927_run0_eq : (box12112_29_gram926_left.bind (run row12112Orientation.signs 23 0x42104031439175219183706393627632813292718231728391837183936286328132613251326032927182312130)) = box12112_29_gram927_run0 := by decide +kernel

private theorem box12112_29_gram927_run : box12112_29_gram926_left.bind (run row12112Orientation.signs 23 0x42104031439175219183706393627632813292718231728391837183936286328132613251326032927182312130) = box12112_29_gram927_run0 :=
  box12112_29_gram927_run0_eq

private def box12112_29_gram927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram927_run0 0 0 2 8 (-132840422114006) false).map Grid.toRows)
private def box12112_29_gram927_left : Option (Grid 12) := box12112_29_gram927_leftRows.map Grid.ofRows
private theorem box12112_29_gram927_left_eq : splitChild? row12112Orientation.signs box12112_29_gram927_run0 0 0 2 8 (-132840422114006) false = box12112_29_gram927_left := by decide +kernel

private def box12112_29_gram927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram927_run0 0 0 2 8 (-132840422114006) true).map Grid.toRows)
private def box12112_29_gram927_right : Option (Grid 12) := box12112_29_gram927_rightRows.map Grid.ofRows
private theorem box12112_29_gram927_right_eq : splitChild? row12112Orientation.signs box12112_29_gram927_run0 0 0 2 8 (-132840422114006) true = box12112_29_gram927_right := by decide +kernel

private def box12112_29_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram927_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram928_run0 : Option (Grid 12) := box12112_29_gram928_run0Rows.map Grid.ofRows
private theorem box12112_29_gram928_run0_eq : (box12112_29_gram927_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram928_run0 := by decide +kernel

private theorem box12112_29_gram928_run : box12112_29_gram927_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram928_run0 :=
  box12112_29_gram928_run0_eq

def box12112_29_gram928 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram928_checked : box12112_29_gram928.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram927_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram928_run (by decide +kernel)

private def box12112_29_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram927_right.bind (run row12112Orientation.signs 24 0x319881966194869291729362643092869271403143218690918393629062439190719031928672859183718393828132))).map Grid.toRows)
private def box12112_29_gram929_run0 : Option (Grid 12) := box12112_29_gram929_run0Rows.map Grid.ofRows
private theorem box12112_29_gram929_run0_eq : (box12112_29_gram927_right.bind (run row12112Orientation.signs 24 0x319881966194869291729362643092869271403143218690918393629062439190719031928672859183718393828132)) = box12112_29_gram929_run0 := by decide +kernel

private theorem box12112_29_gram929_run : box12112_29_gram927_right.bind (run row12112Orientation.signs 24 0x319881966194869291729362643092869271403143218690918393629062439190719031928672859183718393828132) = box12112_29_gram929_run0 :=
  box12112_29_gram929_run0_eq

def box12112_29_gram929 : Tree 12 := .close 24 0x319881966194869291729362643092869271403143218690918393629062439190719031928672859183718393828132
private theorem box12112_29_gram929_checked : box12112_29_gram929.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram927_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram929_run (by decide +kernel)

def box12112_29_gram927 : Tree 12 := .split 23 0x42104031439175219183706393627632813292718231728391837183936286328132613251326032927182312130 2 8 (-132840422114006) box12112_29_gram928 box12112_29_gram929
private theorem box12112_29_gram927_checked : box12112_29_gram927.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram926_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram927_run box12112_29_gram927_left_eq box12112_29_gram927_right_eq box12112_29_gram928_checked box12112_29_gram929_checked

private def box12112_29_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram926_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram930_run0 : Option (Grid 12) := box12112_29_gram930_run0Rows.map Grid.ofRows
private theorem box12112_29_gram930_run0_eq : (box12112_29_gram926_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram930_run0 := by decide +kernel

private theorem box12112_29_gram930_run : box12112_29_gram926_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram930_run0 :=
  box12112_29_gram930_run0_eq

def box12112_29_gram930 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram930_checked : box12112_29_gram930.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram926_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram930_run (by decide +kernel)

def box12112_29_gram926 : Tree 12 := .split 5 0x51205063658286736032 2 3 (93785122201050) box12112_29_gram927 box12112_29_gram930
private theorem box12112_29_gram926_checked : box12112_29_gram926.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram925_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram926_run box12112_29_gram926_left_eq box12112_29_gram926_right_eq box12112_29_gram927_checked box12112_29_gram930_checked

private theorem box12112_29_gram931_run : box12112_29_gram925_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram925_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram925_right

private def box12112_29_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram925_right 0 0 2 3 (93785122201050) false).map Grid.toRows)
private def box12112_29_gram931_left : Option (Grid 12) := box12112_29_gram931_leftRows.map Grid.ofRows
private theorem box12112_29_gram931_left_eq : splitChild? row12112Orientation.signs box12112_29_gram925_right 0 0 2 3 (93785122201050) false = box12112_29_gram931_left := by decide +kernel

private def box12112_29_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram925_right 0 0 2 3 (93785122201050) true).map Grid.toRows)
private def box12112_29_gram931_right : Option (Grid 12) := box12112_29_gram931_rightRows.map Grid.ofRows
private theorem box12112_29_gram931_right_eq : splitChild? row12112Orientation.signs box12112_29_gram925_right 0 0 2 3 (93785122201050) true = box12112_29_gram931_right := by decide +kernel

private def box12112_29_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram931_left.bind (run row12112Orientation.signs 13 0x752172857521b16051207283b063506365326132513260322130))).map Grid.toRows)
private def box12112_29_gram932_run0 : Option (Grid 12) := box12112_29_gram932_run0Rows.map Grid.ofRows
private theorem box12112_29_gram932_run0_eq : (box12112_29_gram931_left.bind (run row12112Orientation.signs 13 0x752172857521b16051207283b063506365326132513260322130)) = box12112_29_gram932_run0 := by decide +kernel

private theorem box12112_29_gram932_run : box12112_29_gram931_left.bind (run row12112Orientation.signs 13 0x752172857521b16051207283b063506365326132513260322130) = box12112_29_gram932_run0 :=
  box12112_29_gram932_run0_eq

private def box12112_29_gram932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram932_run0 0 0 2 8 (-132840422114006) false).map Grid.toRows)
private def box12112_29_gram932_left : Option (Grid 12) := box12112_29_gram932_leftRows.map Grid.ofRows
private theorem box12112_29_gram932_left_eq : splitChild? row12112Orientation.signs box12112_29_gram932_run0 0 0 2 8 (-132840422114006) false = box12112_29_gram932_left := by decide +kernel

private def box12112_29_gram932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram932_run0 0 0 2 8 (-132840422114006) true).map Grid.toRows)
private def box12112_29_gram932_right : Option (Grid 12) := box12112_29_gram932_rightRows.map Grid.ofRows
private theorem box12112_29_gram932_right_eq : splitChild? row12112Orientation.signs box12112_29_gram932_run0 0 0 2 8 (-132840422114006) true = box12112_29_gram932_right := by decide +kernel

private def box12112_29_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram932_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram933_run0 : Option (Grid 12) := box12112_29_gram933_run0Rows.map Grid.ofRows
private theorem box12112_29_gram933_run0_eq : (box12112_29_gram932_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram933_run0 := by decide +kernel

private theorem box12112_29_gram933_run : box12112_29_gram932_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram933_run0 :=
  box12112_29_gram933_run0_eq

def box12112_29_gram933 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram933_checked : box12112_29_gram933.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram932_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram933_run (by decide +kernel)

private def box12112_29_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram932_right.bind (run row12112Orientation.signs 5 0x92714210728571838132))).map Grid.toRows)
private def box12112_29_gram934_run0 : Option (Grid 12) := box12112_29_gram934_run0Rows.map Grid.ofRows
private theorem box12112_29_gram934_run0_eq : (box12112_29_gram932_right.bind (run row12112Orientation.signs 5 0x92714210728571838132)) = box12112_29_gram934_run0 := by decide +kernel

private theorem box12112_29_gram934_run : box12112_29_gram932_right.bind (run row12112Orientation.signs 5 0x92714210728571838132) = box12112_29_gram934_run0 :=
  box12112_29_gram934_run0_eq

private def box12112_29_gram934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram934_run0 0 0 3 6 (56621790610040) false).map Grid.toRows)
private def box12112_29_gram934_left : Option (Grid 12) := box12112_29_gram934_leftRows.map Grid.ofRows
private theorem box12112_29_gram934_left_eq : splitChild? row12112Orientation.signs box12112_29_gram934_run0 0 0 3 6 (56621790610040) false = box12112_29_gram934_left := by decide +kernel

private def box12112_29_gram934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram934_run0 0 0 3 6 (56621790610040) true).map Grid.toRows)
private def box12112_29_gram934_right : Option (Grid 12) := box12112_29_gram934_rightRows.map Grid.ofRows
private theorem box12112_29_gram934_right_eq : splitChild? row12112Orientation.signs box12112_29_gram934_run0 0 0 3 6 (56621790610040) true = box12112_29_gram934_right := by decide +kernel

private def box12112_29_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram934_left.bind (run row12112Orientation.signs 26 0x60316321619464916194918393626430928692714031432186909062439190719286918386737063936290628632763261326032))).map Grid.toRows)
private def box12112_29_gram935_run0 : Option (Grid 12) := box12112_29_gram935_run0Rows.map Grid.ofRows
private theorem box12112_29_gram935_run0_eq : (box12112_29_gram934_left.bind (run row12112Orientation.signs 26 0x60316321619464916194918393626430928692714031432186909062439190719286918386737063936290628632763261326032)) = box12112_29_gram935_run0 := by decide +kernel

private theorem box12112_29_gram935_run : box12112_29_gram934_left.bind (run row12112Orientation.signs 26 0x60316321619464916194918393626430928692714031432186909062439190719286918386737063936290628632763261326032) = box12112_29_gram935_run0 :=
  box12112_29_gram935_run0_eq

def box12112_29_gram935 : Tree 12 := .close 26 0x60316321619464916194918393626430928692714031432186909062439190719286918386737063936290628632763261326032
private theorem box12112_29_gram935_checked : box12112_29_gram935.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram934_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram935_run (by decide +kernel)

private def box12112_29_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram934_right.bind (run row12112Orientation.signs 14 0xb263b372b263b3724210b263b3724031b263b37243919183b2639362))).map Grid.toRows)
private def box12112_29_gram936_run0 : Option (Grid 12) := box12112_29_gram936_run0Rows.map Grid.ofRows
private theorem box12112_29_gram936_run0_eq : (box12112_29_gram934_right.bind (run row12112Orientation.signs 14 0xb263b372b263b3724210b263b3724031b263b37243919183b2639362)) = box12112_29_gram936_run0 := by decide +kernel

private theorem box12112_29_gram936_run : box12112_29_gram934_right.bind (run row12112Orientation.signs 14 0xb263b372b263b3724210b263b3724031b263b37243919183b2639362) = box12112_29_gram936_run0 :=
  box12112_29_gram936_run0_eq

private def box12112_29_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram936_run0 0 0 2 3 (85752499928470) false).map Grid.toRows)
private def box12112_29_gram936_left : Option (Grid 12) := box12112_29_gram936_leftRows.map Grid.ofRows
private theorem box12112_29_gram936_left_eq : splitChild? row12112Orientation.signs box12112_29_gram936_run0 0 0 2 3 (85752499928470) false = box12112_29_gram936_left := by decide +kernel

private def box12112_29_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram936_run0 0 0 2 3 (85752499928470) true).map Grid.toRows)
private def box12112_29_gram936_right : Option (Grid 12) := box12112_29_gram936_rightRows.map Grid.ofRows
private theorem box12112_29_gram936_right_eq : splitChild? row12112Orientation.signs box12112_29_gram936_run0 0 0 2 3 (85752499928470) true = box12112_29_gram936_right := by decide +kernel

private def box12112_29_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram936_left.bind (run row12112Orientation.signs 26 0xb1424261b241b421643042306194b26342634063b372b172b432403143216430423042107283b263b37261326032403143212130))).map Grid.toRows)
private def box12112_29_gram937_run0 : Option (Grid 12) := box12112_29_gram937_run0Rows.map Grid.ofRows
private theorem box12112_29_gram937_run0_eq : (box12112_29_gram936_left.bind (run row12112Orientation.signs 26 0xb1424261b241b421643042306194b26342634063b372b172b432403143216430423042107283b263b37261326032403143212130)) = box12112_29_gram937_run0 := by decide +kernel

private theorem box12112_29_gram937_run : box12112_29_gram936_left.bind (run row12112Orientation.signs 26 0xb1424261b241b421643042306194b26342634063b372b172b432403143216430423042107283b263b37261326032403143212130) = box12112_29_gram937_run0 :=
  box12112_29_gram937_run0_eq

def box12112_29_gram937 : Tree 12 := .close 26 0xb1424261b241b421643042306194b26342634063b372b172b432403143216430423042107283b263b37261326032403143212130
private theorem box12112_29_gram937_checked : box12112_29_gram937.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram936_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram937_run (by decide +kernel)

private def box12112_29_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram936_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram938_run0 : Option (Grid 12) := box12112_29_gram938_run0Rows.map Grid.ofRows
private theorem box12112_29_gram938_run0_eq : (box12112_29_gram936_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram938_run0 := by decide +kernel

private theorem box12112_29_gram938_run : box12112_29_gram936_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram938_run0 :=
  box12112_29_gram938_run0_eq

def box12112_29_gram938 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram938_checked : box12112_29_gram938.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram936_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram938_run (by decide +kernel)

def box12112_29_gram936 : Tree 12 := .split 14 0xb263b372b263b3724210b263b3724031b263b37243919183b2639362 2 3 (85752499928470) box12112_29_gram937 box12112_29_gram938
private theorem box12112_29_gram936_checked : box12112_29_gram936.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram934_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram936_run box12112_29_gram936_left_eq box12112_29_gram936_right_eq box12112_29_gram937_checked box12112_29_gram938_checked

def box12112_29_gram934 : Tree 12 := .split 5 0x92714210728571838132 3 6 (56621790610040) box12112_29_gram935 box12112_29_gram936
private theorem box12112_29_gram934_checked : box12112_29_gram934.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram932_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram934_run box12112_29_gram934_left_eq box12112_29_gram934_right_eq box12112_29_gram935_checked box12112_29_gram936_checked

def box12112_29_gram932 : Tree 12 := .split 13 0x752172857521b16051207283b063506365326132513260322130 2 8 (-132840422114006) box12112_29_gram933 box12112_29_gram934
private theorem box12112_29_gram932_checked : box12112_29_gram932.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram931_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram932_run box12112_29_gram932_left_eq box12112_29_gram932_right_eq box12112_29_gram933_checked box12112_29_gram934_checked

private def box12112_29_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram931_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram939_run0 : Option (Grid 12) := box12112_29_gram939_run0Rows.map Grid.ofRows
private theorem box12112_29_gram939_run0_eq : (box12112_29_gram931_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram939_run0 := by decide +kernel

private theorem box12112_29_gram939_run : box12112_29_gram931_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram939_run0 :=
  box12112_29_gram939_run0_eq

def box12112_29_gram939 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram939_checked : box12112_29_gram939.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram931_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram939_run (by decide +kernel)

def box12112_29_gram931 : Tree 12 := .split 0 0x0 2 3 (93785122201050) box12112_29_gram932 box12112_29_gram939
private theorem box12112_29_gram931_checked : box12112_29_gram931.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram925_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram931_run box12112_29_gram931_left_eq box12112_29_gram931_right_eq box12112_29_gram932_checked box12112_29_gram939_checked

def box12112_29_gram925 : Tree 12 := .split 0 0x0 3 6 (44875049753697) box12112_29_gram926 box12112_29_gram931
private theorem box12112_29_gram925_checked : box12112_29_gram925.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram924_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram925_run box12112_29_gram925_left_eq box12112_29_gram925_right_eq box12112_29_gram926_checked box12112_29_gram931_checked

private theorem box12112_29_gram940_run : box12112_29_gram924_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram924_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram924_right

private def box12112_29_gram940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram924_right 0 0 3 6 (91862013179071) false).map Grid.toRows)
private def box12112_29_gram940_left : Option (Grid 12) := box12112_29_gram940_leftRows.map Grid.ofRows
private theorem box12112_29_gram940_left_eq : splitChild? row12112Orientation.signs box12112_29_gram924_right 0 0 3 6 (91862013179071) false = box12112_29_gram940_left := by decide +kernel

private def box12112_29_gram940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram924_right 0 0 3 6 (91862013179071) true).map Grid.toRows)
private def box12112_29_gram940_right : Option (Grid 12) := box12112_29_gram940_rightRows.map Grid.ofRows
private theorem box12112_29_gram940_right_eq : splitChild? row12112Orientation.signs box12112_29_gram924_right 0 0 3 6 (91862013179071) true = box12112_29_gram940_right := by decide +kernel

private theorem box12112_29_gram941_run : box12112_29_gram940_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram940_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram940_left

private def box12112_29_gram941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram940_left 0 0 2 3 (93785122201050) false).map Grid.toRows)
private def box12112_29_gram941_left : Option (Grid 12) := box12112_29_gram941_leftRows.map Grid.ofRows
private theorem box12112_29_gram941_left_eq : splitChild? row12112Orientation.signs box12112_29_gram940_left 0 0 2 3 (93785122201050) false = box12112_29_gram941_left := by decide +kernel

private def box12112_29_gram941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram940_left 0 0 2 3 (93785122201050) true).map Grid.toRows)
private def box12112_29_gram941_right : Option (Grid 12) := box12112_29_gram941_rightRows.map Grid.ofRows
private theorem box12112_29_gram941_right_eq : splitChild? row12112Orientation.signs box12112_29_gram940_left 0 0 2 3 (93785122201050) true = box12112_29_gram941_right := by decide +kernel

private def box12112_29_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram941_left.bind (run row12112Orientation.signs 15 0x75217285718382317521b12051207283b063506365328132513260322130))).map Grid.toRows)
private def box12112_29_gram942_run0 : Option (Grid 12) := box12112_29_gram942_run0Rows.map Grid.ofRows
private theorem box12112_29_gram942_run0_eq : (box12112_29_gram941_left.bind (run row12112Orientation.signs 15 0x75217285718382317521b12051207283b063506365328132513260322130)) = box12112_29_gram942_run0 := by decide +kernel

private theorem box12112_29_gram942_run : box12112_29_gram941_left.bind (run row12112Orientation.signs 15 0x75217285718382317521b12051207283b063506365328132513260322130) = box12112_29_gram942_run0 :=
  box12112_29_gram942_run0_eq

private def box12112_29_gram942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram942_run0 0 0 2 8 (-132840422114006) false).map Grid.toRows)
private def box12112_29_gram942_left : Option (Grid 12) := box12112_29_gram942_leftRows.map Grid.ofRows
private theorem box12112_29_gram942_left_eq : splitChild? row12112Orientation.signs box12112_29_gram942_run0 0 0 2 8 (-132840422114006) false = box12112_29_gram942_left := by decide +kernel

private def box12112_29_gram942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram942_run0 0 0 2 8 (-132840422114006) true).map Grid.toRows)
private def box12112_29_gram942_right : Option (Grid 12) := box12112_29_gram942_rightRows.map Grid.ofRows
private theorem box12112_29_gram942_right_eq : splitChild? row12112Orientation.signs box12112_29_gram942_run0 0 0 2 8 (-132840422114006) true = box12112_29_gram942_right := by decide +kernel

private def box12112_29_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram942_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram943_run0 : Option (Grid 12) := box12112_29_gram943_run0Rows.map Grid.ofRows
private theorem box12112_29_gram943_run0_eq : (box12112_29_gram942_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram943_run0 := by decide +kernel

private theorem box12112_29_gram943_run : box12112_29_gram942_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram943_run0 :=
  box12112_29_gram943_run0_eq

def box12112_29_gram943 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram943_checked : box12112_29_gram943.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram942_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram943_run (by decide +kernel)

private def box12112_29_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram942_right.bind (run row12112Orientation.signs 2 0x92717285))).map Grid.toRows)
private def box12112_29_gram944_run0 : Option (Grid 12) := box12112_29_gram944_run0Rows.map Grid.ofRows
private theorem box12112_29_gram944_run0_eq : (box12112_29_gram942_right.bind (run row12112Orientation.signs 2 0x92717285)) = box12112_29_gram944_run0 := by decide +kernel

private theorem box12112_29_gram944_run : box12112_29_gram942_right.bind (run row12112Orientation.signs 2 0x92717285) = box12112_29_gram944_run0 :=
  box12112_29_gram944_run0_eq

private def box12112_29_gram944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram944_run0 0 0 3 6 (80115272322727) false).map Grid.toRows)
private def box12112_29_gram944_left : Option (Grid 12) := box12112_29_gram944_leftRows.map Grid.ofRows
private theorem box12112_29_gram944_left_eq : splitChild? row12112Orientation.signs box12112_29_gram944_run0 0 0 3 6 (80115272322727) false = box12112_29_gram944_left := by decide +kernel

private def box12112_29_gram944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram944_run0 0 0 3 6 (80115272322727) true).map Grid.toRows)
private def box12112_29_gram944_right : Option (Grid 12) := box12112_29_gram944_rightRows.map Grid.ofRows
private theorem box12112_29_gram944_right_eq : splitChild? row12112Orientation.signs box12112_29_gram944_run0 0 0 3 6 (80115272322727) true = box12112_29_gram944_right := by decide +kernel

private def box12112_29_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram944_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b3724031b2634391936291626132))).map Grid.toRows)
private def box12112_29_gram945_run0 : Option (Grid 12) := box12112_29_gram945_run0Rows.map Grid.ofRows
private theorem box12112_29_gram945_run0_eq : (box12112_29_gram944_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b3724031b2634391936291626132)) = box12112_29_gram945_run0 := by decide +kernel

private theorem box12112_29_gram945_run : box12112_29_gram944_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b3724031b2634391936291626132) = box12112_29_gram945_run0 :=
  box12112_29_gram945_run0_eq

private def box12112_29_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram945_run0 0 0 2 3 (85752499928470) false).map Grid.toRows)
private def box12112_29_gram945_left : Option (Grid 12) := box12112_29_gram945_leftRows.map Grid.ofRows
private theorem box12112_29_gram945_left_eq : splitChild? row12112Orientation.signs box12112_29_gram945_run0 0 0 2 3 (85752499928470) false = box12112_29_gram945_left := by decide +kernel

private def box12112_29_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram945_run0 0 0 2 3 (85752499928470) true).map Grid.toRows)
private def box12112_29_gram945_right : Option (Grid 12) := box12112_29_gram945_rightRows.map Grid.ofRows
private theorem box12112_29_gram945_right_eq : splitChild? row12112Orientation.signs box12112_29_gram945_run0 0 0 2 3 (85752499928470) true = box12112_29_gram945_right := by decide +kernel

private def box12112_29_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram945_left.bind (run row12112Orientation.signs 32 0xb162b14242b14251b241b42154ba4296b172b4326451425154bab563b263b372b43242514321b263b3726532713251324391425142107283b26353825182b3729162813261322130))).map Grid.toRows)
private def box12112_29_gram946_run0 : Option (Grid 12) := box12112_29_gram946_run0Rows.map Grid.ofRows
private theorem box12112_29_gram946_run0_eq : (box12112_29_gram945_left.bind (run row12112Orientation.signs 32 0xb162b14242b14251b241b42154ba4296b172b4326451425154bab563b263b372b43242514321b263b3726532713251324391425142107283b26353825182b3729162813261322130)) = box12112_29_gram946_run0 := by decide +kernel

private def box12112_29_gram946_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram946_run0.bind (run row12112Orientation.signs 4 0xb162b14242b14251))).map Grid.toRows)
private def box12112_29_gram946_run32 : Option (Grid 12) := box12112_29_gram946_run32Rows.map Grid.ofRows
private theorem box12112_29_gram946_run32_eq : (box12112_29_gram946_run0.bind (run row12112Orientation.signs 4 0xb162b14242b14251)) = box12112_29_gram946_run32 := by decide +kernel

private theorem box12112_29_gram946_run : box12112_29_gram945_left.bind (run row12112Orientation.signs 36 0xb162b14242b14251b241b42154ba4296b172b4326451425154bab563b263b372b43242514321b263b3726532713251324391425142107283b26353825182b3729162813261322130) = box12112_29_gram946_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb162b14242b14251b241b42154ba4296b172b4326451425154bab563b263b372b43242514321b263b3726532713251324391425142107283b26353825182b3729162813261322130 box12112_29_gram946_run0_eq (box12112_29_gram946_run32_eq)

def box12112_29_gram946 : Tree 12 := .close 36 0xb162b14242b14251b241b42154ba4296b172b4326451425154bab563b263b372b43242514321b263b3726532713251324391425142107283b26353825182b3729162813261322130
private theorem box12112_29_gram946_checked : box12112_29_gram946.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram945_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram946_run (by decide +kernel)

private def box12112_29_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram945_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram947_run0 : Option (Grid 12) := box12112_29_gram947_run0Rows.map Grid.ofRows
private theorem box12112_29_gram947_run0_eq : (box12112_29_gram945_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram947_run0 := by decide +kernel

private theorem box12112_29_gram947_run : box12112_29_gram945_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram947_run0 :=
  box12112_29_gram947_run0_eq

def box12112_29_gram947 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram947_checked : box12112_29_gram947.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram945_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram947_run (by decide +kernel)

def box12112_29_gram945 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b3724031b2634391936291626132 2 3 (85752499928470) box12112_29_gram946 box12112_29_gram947
private theorem box12112_29_gram945_checked : box12112_29_gram945.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram944_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram945_run box12112_29_gram945_left_eq box12112_29_gram945_right_eq box12112_29_gram946_checked box12112_29_gram947_checked

private def box12112_29_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram944_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b3724391b2639362927191626132))).map Grid.toRows)
private def box12112_29_gram948_run0 : Option (Grid 12) := box12112_29_gram948_run0Rows.map Grid.ofRows
private theorem box12112_29_gram948_run0_eq : (box12112_29_gram944_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b3724391b2639362927191626132)) = box12112_29_gram948_run0 := by decide +kernel

private theorem box12112_29_gram948_run : box12112_29_gram944_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b3724391b2639362927191626132) = box12112_29_gram948_run0 :=
  box12112_29_gram948_run0_eq

private def box12112_29_gram948_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram948_run0 0 0 2 3 (85752499928470) false).map Grid.toRows)
private def box12112_29_gram948_left : Option (Grid 12) := box12112_29_gram948_leftRows.map Grid.ofRows
private theorem box12112_29_gram948_left_eq : splitChild? row12112Orientation.signs box12112_29_gram948_run0 0 0 2 3 (85752499928470) false = box12112_29_gram948_left := by decide +kernel

private def box12112_29_gram948_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram948_run0 0 0 2 3 (85752499928470) true).map Grid.toRows)
private def box12112_29_gram948_right : Option (Grid 12) := box12112_29_gram948_rightRows.map Grid.ofRows
private theorem box12112_29_gram948_right_eq : splitChild? row12112Orientation.signs box12112_29_gram948_run0 0 0 2 3 (85752499928470) true = box12112_29_gram948_right := by decide +kernel

private def box12112_29_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram948_left.bind (run row12112Orientation.signs 29 0x217371b2b14242b14251b241b421423054ba4296b563b1726532b4327132403143216430421072837183b263b372813251326032403143212130))).map Grid.toRows)
private def box12112_29_gram949_run0 : Option (Grid 12) := box12112_29_gram949_run0Rows.map Grid.ofRows
private theorem box12112_29_gram949_run0_eq : (box12112_29_gram948_left.bind (run row12112Orientation.signs 29 0x217371b2b14242b14251b241b421423054ba4296b563b1726532b4327132403143216430421072837183b263b372813251326032403143212130)) = box12112_29_gram949_run0 := by decide +kernel

private theorem box12112_29_gram949_run : box12112_29_gram948_left.bind (run row12112Orientation.signs 29 0x217371b2b14242b14251b241b421423054ba4296b563b1726532b4327132403143216430421072837183b263b372813251326032403143212130) = box12112_29_gram949_run0 :=
  box12112_29_gram949_run0_eq

def box12112_29_gram949 : Tree 12 := .close 29 0x217371b2b14242b14251b241b421423054ba4296b563b1726532b4327132403143216430421072837183b263b372813251326032403143212130
private theorem box12112_29_gram949_checked : box12112_29_gram949.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram948_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram949_run (by decide +kernel)

private def box12112_29_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram948_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram950_run0 : Option (Grid 12) := box12112_29_gram950_run0Rows.map Grid.ofRows
private theorem box12112_29_gram950_run0_eq : (box12112_29_gram948_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram950_run0 := by decide +kernel

private theorem box12112_29_gram950_run : box12112_29_gram948_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram950_run0 :=
  box12112_29_gram950_run0_eq

def box12112_29_gram950 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram950_checked : box12112_29_gram950.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram948_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram950_run (by decide +kernel)

def box12112_29_gram948 : Tree 12 := .split 24 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b3724391b2639362927191626132 2 3 (85752499928470) box12112_29_gram949 box12112_29_gram950
private theorem box12112_29_gram948_checked : box12112_29_gram948.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram944_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram948_run box12112_29_gram948_left_eq box12112_29_gram948_right_eq box12112_29_gram949_checked box12112_29_gram950_checked

def box12112_29_gram944 : Tree 12 := .split 2 0x92717285 3 6 (80115272322727) box12112_29_gram945 box12112_29_gram948
private theorem box12112_29_gram944_checked : box12112_29_gram944.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram942_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram944_run box12112_29_gram944_left_eq box12112_29_gram944_right_eq box12112_29_gram945_checked box12112_29_gram948_checked

def box12112_29_gram942 : Tree 12 := .split 15 0x75217285718382317521b12051207283b063506365328132513260322130 2 8 (-132840422114006) box12112_29_gram943 box12112_29_gram944
private theorem box12112_29_gram942_checked : box12112_29_gram942.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram941_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram942_run box12112_29_gram942_left_eq box12112_29_gram942_right_eq box12112_29_gram943_checked box12112_29_gram944_checked

private def box12112_29_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram941_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram951_run0 : Option (Grid 12) := box12112_29_gram951_run0Rows.map Grid.ofRows
private theorem box12112_29_gram951_run0_eq : (box12112_29_gram941_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram951_run0 := by decide +kernel

private theorem box12112_29_gram951_run : box12112_29_gram941_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram951_run0 :=
  box12112_29_gram951_run0_eq

def box12112_29_gram951 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram951_checked : box12112_29_gram951.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram941_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram951_run (by decide +kernel)

def box12112_29_gram941 : Tree 12 := .split 0 0x0 2 3 (93785122201050) box12112_29_gram942 box12112_29_gram951
private theorem box12112_29_gram941_checked : box12112_29_gram941.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram940_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram941_run box12112_29_gram941_left_eq box12112_29_gram941_right_eq box12112_29_gram942_checked box12112_29_gram951_checked

private def box12112_29_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram940_right.bind (run row12112Orientation.signs 2 0xb120b063))).map Grid.toRows)
private def box12112_29_gram952_run0 : Option (Grid 12) := box12112_29_gram952_run0Rows.map Grid.ofRows
private theorem box12112_29_gram952_run0_eq : (box12112_29_gram940_right.bind (run row12112Orientation.signs 2 0xb120b063)) = box12112_29_gram952_run0 := by decide +kernel

private theorem box12112_29_gram952_run : box12112_29_gram940_right.bind (run row12112Orientation.signs 2 0xb120b063) = box12112_29_gram952_run0 :=
  box12112_29_gram952_run0_eq

private def box12112_29_gram952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram952_run0 0 0 2 3 (93785122201050) false).map Grid.toRows)
private def box12112_29_gram952_left : Option (Grid 12) := box12112_29_gram952_leftRows.map Grid.ofRows
private theorem box12112_29_gram952_left_eq : splitChild? row12112Orientation.signs box12112_29_gram952_run0 0 0 2 3 (93785122201050) false = box12112_29_gram952_left := by decide +kernel

private def box12112_29_gram952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram952_run0 0 0 2 3 (93785122201050) true).map Grid.toRows)
private def box12112_29_gram952_right : Option (Grid 12) := box12112_29_gram952_rightRows.map Grid.ofRows
private theorem box12112_29_gram952_right_eq : splitChild? row12112Orientation.signs box12112_29_gram952_run0 0 0 2 3 (93785122201050) true = box12112_29_gram952_right := by decide +kernel

private def box12112_29_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram952_left.bind (run row12112Orientation.signs 9 0x752151327283916251626532613292712130))).map Grid.toRows)
private def box12112_29_gram953_run0 : Option (Grid 12) := box12112_29_gram953_run0Rows.map Grid.ofRows
private theorem box12112_29_gram953_run0_eq : (box12112_29_gram952_left.bind (run row12112Orientation.signs 9 0x752151327283916251626532613292712130)) = box12112_29_gram953_run0 := by decide +kernel

private theorem box12112_29_gram953_run : box12112_29_gram952_left.bind (run row12112Orientation.signs 9 0x752151327283916251626532613292712130) = box12112_29_gram953_run0 :=
  box12112_29_gram953_run0_eq

private def box12112_29_gram953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram953_run0 0 0 2 8 (-132840422114006) false).map Grid.toRows)
private def box12112_29_gram953_left : Option (Grid 12) := box12112_29_gram953_leftRows.map Grid.ofRows
private theorem box12112_29_gram953_left_eq : splitChild? row12112Orientation.signs box12112_29_gram953_run0 0 0 2 8 (-132840422114006) false = box12112_29_gram953_left := by decide +kernel

private def box12112_29_gram953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram953_run0 0 0 2 8 (-132840422114006) true).map Grid.toRows)
private def box12112_29_gram953_right : Option (Grid 12) := box12112_29_gram953_rightRows.map Grid.ofRows
private theorem box12112_29_gram953_right_eq : splitChild? row12112Orientation.signs box12112_29_gram953_run0 0 0 2 8 (-132840422114006) true = box12112_29_gram953_right := by decide +kernel

private def box12112_29_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram953_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram954_run0 : Option (Grid 12) := box12112_29_gram954_run0Rows.map Grid.ofRows
private theorem box12112_29_gram954_run0_eq : (box12112_29_gram953_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram954_run0 := by decide +kernel

private theorem box12112_29_gram954_run : box12112_29_gram953_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram954_run0 :=
  box12112_29_gram954_run0_eq

def box12112_29_gram954 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram954_checked : box12112_29_gram954.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram953_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram954_run (by decide +kernel)

private def box12112_29_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram953_right.bind (run row12112Orientation.signs 9 0x4210b263b37240314391936292717285b263))).map Grid.toRows)
private def box12112_29_gram955_run0 : Option (Grid 12) := box12112_29_gram955_run0Rows.map Grid.ofRows
private theorem box12112_29_gram955_run0_eq : (box12112_29_gram953_right.bind (run row12112Orientation.signs 9 0x4210b263b37240314391936292717285b263)) = box12112_29_gram955_run0 := by decide +kernel

private theorem box12112_29_gram955_run : box12112_29_gram953_right.bind (run row12112Orientation.signs 9 0x4210b263b37240314391936292717285b263) = box12112_29_gram955_run0 :=
  box12112_29_gram955_run0_eq

private def box12112_29_gram955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram955_run0 0 0 3 6 (103608754035414) false).map Grid.toRows)
private def box12112_29_gram955_left : Option (Grid 12) := box12112_29_gram955_leftRows.map Grid.ofRows
private theorem box12112_29_gram955_left_eq : splitChild? row12112Orientation.signs box12112_29_gram955_run0 0 0 3 6 (103608754035414) false = box12112_29_gram955_left := by decide +kernel

private def box12112_29_gram955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram955_run0 0 0 3 6 (103608754035414) true).map Grid.toRows)
private def box12112_29_gram955_right : Option (Grid 12) := box12112_29_gram955_rightRows.map Grid.ofRows
private theorem box12112_29_gram955_right_eq : splitChild? row12112Orientation.signs box12112_29_gram955_run0 0 0 3 6 (103608754035414) true = box12112_29_gram955_right := by decide +kernel

private def box12112_29_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram955_left.bind (run row12112Orientation.signs 32 0xb172b1424271b241429674b2b172b241b4216430423042967483b17240314321643042304296b263b372b362b43240314321643042304296b263b3724031432164304210b263b37240314321b263b372b3624391b263b3729362916261326032))).map Grid.toRows)
private def box12112_29_gram956_run0 : Option (Grid 12) := box12112_29_gram956_run0Rows.map Grid.ofRows
private theorem box12112_29_gram956_run0_eq : (box12112_29_gram955_left.bind (run row12112Orientation.signs 32 0xb172b1424271b241429674b2b172b241b4216430423042967483b17240314321643042304296b263b372b362b43240314321643042304296b263b3724031432164304210b263b37240314321b263b372b3624391b263b3729362916261326032)) = box12112_29_gram956_run0 := by decide +kernel

private def box12112_29_gram956_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram956_run0.bind (run row12112Orientation.signs 16 0xb172b1424271b241429674b2b172b241b4216430423042967483b17240314321))).map Grid.toRows)
private def box12112_29_gram956_run32 : Option (Grid 12) := box12112_29_gram956_run32Rows.map Grid.ofRows
private theorem box12112_29_gram956_run32_eq : (box12112_29_gram956_run0.bind (run row12112Orientation.signs 16 0xb172b1424271b241429674b2b172b241b4216430423042967483b17240314321)) = box12112_29_gram956_run32 := by decide +kernel

private theorem box12112_29_gram956_run : box12112_29_gram955_left.bind (run row12112Orientation.signs 48 0xb172b1424271b241429674b2b172b241b4216430423042967483b17240314321643042304296b263b372b362b43240314321643042304296b263b3724031432164304210b263b37240314321b263b372b3624391b263b3729362916261326032) = box12112_29_gram956_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb172b1424271b241429674b2b172b241b4216430423042967483b17240314321643042304296b263b372b362b43240314321643042304296b263b3724031432164304210b263b37240314321b263b372b3624391b263b3729362916261326032 box12112_29_gram956_run0_eq (box12112_29_gram956_run32_eq)

def box12112_29_gram956 : Tree 12 := .close 48 0xb172b1424271b241429674b2b172b241b4216430423042967483b17240314321643042304296b263b372b362b43240314321643042304296b263b3724031432164304210b263b37240314321b263b372b3624391b263b3729362916261326032
private theorem box12112_29_gram956_checked : box12112_29_gram956.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram955_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram956_run (by decide +kernel)

private def box12112_29_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram955_right.bind (run row12112Orientation.signs 17 0xb3724210b263b372b3624031b263b372b3624391b263b372b3629362b26391626132))).map Grid.toRows)
private def box12112_29_gram957_run0 : Option (Grid 12) := box12112_29_gram957_run0Rows.map Grid.ofRows
private theorem box12112_29_gram957_run0_eq : (box12112_29_gram955_right.bind (run row12112Orientation.signs 17 0xb3724210b263b372b3624031b263b372b3624391b263b372b3629362b26391626132)) = box12112_29_gram957_run0 := by decide +kernel

private theorem box12112_29_gram957_run : box12112_29_gram955_right.bind (run row12112Orientation.signs 17 0xb3724210b263b372b3624031b263b372b3624391b263b372b3629362b26391626132) = box12112_29_gram957_run0 :=
  box12112_29_gram957_run0_eq

private def box12112_29_gram957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram957_run0 0 0 2 3 (85752499928470) false).map Grid.toRows)
private def box12112_29_gram957_left : Option (Grid 12) := box12112_29_gram957_leftRows.map Grid.ofRows
private theorem box12112_29_gram957_left_eq : splitChild? row12112Orientation.signs box12112_29_gram957_run0 0 0 2 3 (85752499928470) false = box12112_29_gram957_left := by decide +kernel

private def box12112_29_gram957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram957_run0 0 0 2 3 (85752499928470) true).map Grid.toRows)
private def box12112_29_gram957_right : Option (Grid 12) := box12112_29_gram957_rightRows.map Grid.ofRows
private theorem box12112_29_gram957_right_eq : splitChild? row12112Orientation.signs box12112_29_gram957_run0 0 0 2 3 (85752499928470) true = box12112_29_gram957_right := by decide +kernel

private def box12112_29_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram957_left.bind (run row12112Orientation.signs 23 0xb241b4214296b172713264514251652154ba7283b563b26353825182b372b3626532b43281326132513243212130))).map Grid.toRows)
private def box12112_29_gram958_run0 : Option (Grid 12) := box12112_29_gram958_run0Rows.map Grid.ofRows
private theorem box12112_29_gram958_run0_eq : (box12112_29_gram957_left.bind (run row12112Orientation.signs 23 0xb241b4214296b172713264514251652154ba7283b563b26353825182b372b3626532b43281326132513243212130)) = box12112_29_gram958_run0 := by decide +kernel

private theorem box12112_29_gram958_run : box12112_29_gram957_left.bind (run row12112Orientation.signs 23 0xb241b4214296b172713264514251652154ba7283b563b26353825182b372b3626532b43281326132513243212130) = box12112_29_gram958_run0 :=
  box12112_29_gram958_run0_eq

def box12112_29_gram958 : Tree 12 := .close 23 0xb241b4214296b172713264514251652154ba7283b563b26353825182b372b3626532b43281326132513243212130
private theorem box12112_29_gram958_checked : box12112_29_gram958.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram957_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram958_run (by decide +kernel)

private def box12112_29_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram957_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram959_run0 : Option (Grid 12) := box12112_29_gram959_run0Rows.map Grid.ofRows
private theorem box12112_29_gram959_run0_eq : (box12112_29_gram957_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram959_run0 := by decide +kernel

private theorem box12112_29_gram959_run : box12112_29_gram957_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram959_run0 :=
  box12112_29_gram959_run0_eq

def box12112_29_gram959 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram959_checked : box12112_29_gram959.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram957_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram959_run (by decide +kernel)

def box12112_29_gram957 : Tree 12 := .split 17 0xb3724210b263b372b3624031b263b372b3624391b263b372b3629362b26391626132 2 3 (85752499928470) box12112_29_gram958 box12112_29_gram959
private theorem box12112_29_gram957_checked : box12112_29_gram957.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram955_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram957_run box12112_29_gram957_left_eq box12112_29_gram957_right_eq box12112_29_gram958_checked box12112_29_gram959_checked

def box12112_29_gram955 : Tree 12 := .split 9 0x4210b263b37240314391936292717285b263 3 6 (103608754035414) box12112_29_gram956 box12112_29_gram957
private theorem box12112_29_gram955_checked : box12112_29_gram955.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram953_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram955_run box12112_29_gram955_left_eq box12112_29_gram955_right_eq box12112_29_gram956_checked box12112_29_gram957_checked

def box12112_29_gram953 : Tree 12 := .split 9 0x752151327283916251626532613292712130 2 8 (-132840422114006) box12112_29_gram954 box12112_29_gram955
private theorem box12112_29_gram953_checked : box12112_29_gram953.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram952_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram953_run box12112_29_gram953_left_eq box12112_29_gram953_right_eq box12112_29_gram954_checked box12112_29_gram955_checked

private def box12112_29_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram952_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram960_run0 : Option (Grid 12) := box12112_29_gram960_run0Rows.map Grid.ofRows
private theorem box12112_29_gram960_run0_eq : (box12112_29_gram952_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram960_run0 := by decide +kernel

private theorem box12112_29_gram960_run : box12112_29_gram952_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram960_run0 :=
  box12112_29_gram960_run0_eq

def box12112_29_gram960 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram960_checked : box12112_29_gram960.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram952_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram960_run (by decide +kernel)

def box12112_29_gram952 : Tree 12 := .split 2 0xb120b063 2 3 (93785122201050) box12112_29_gram953 box12112_29_gram960
private theorem box12112_29_gram952_checked : box12112_29_gram952.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram940_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram952_run box12112_29_gram952_left_eq box12112_29_gram952_right_eq box12112_29_gram953_checked box12112_29_gram960_checked

def box12112_29_gram940 : Tree 12 := .split 0 0x0 3 6 (91862013179071) box12112_29_gram941 box12112_29_gram952
private theorem box12112_29_gram940_checked : box12112_29_gram940.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram924_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram940_run box12112_29_gram940_left_eq box12112_29_gram940_right_eq box12112_29_gram941_checked box12112_29_gram952_checked

def box12112_29_gram924 : Tree 12 := .split 8 0x61303210728342536582603282312130 3 6 (68368531466384) box12112_29_gram925 box12112_29_gram940
theorem box12112_29_gram924_checked : box12112_29_gram924.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram682_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram924_run box12112_29_gram924_left_eq box12112_29_gram924_right_eq box12112_29_gram925_checked box12112_29_gram940_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
