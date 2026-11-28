module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_31_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram740_right.bind (run row12112Orientation.signs 10 0x8231213061203210728342538132603282312130))).map Grid.toRows)
private def box12112_31_gram1002_run0 : Option (Grid 12) := box12112_31_gram1002_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1002_run0_eq : (box12112_31_gram740_right.bind (run row12112Orientation.signs 10 0x8231213061203210728342538132603282312130)) = box12112_31_gram1002_run0 := by decide +kernel

private theorem box12112_31_gram1002_run : box12112_31_gram740_right.bind (run row12112Orientation.signs 10 0x8231213061203210728342538132603282312130) = box12112_31_gram1002_run0 :=
  box12112_31_gram1002_run0_eq

private def box12112_31_gram1002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1002_run0 0 0 3 6 (69102182796533) false).map Grid.toRows)
private def box12112_31_gram1002_left : Option (Grid 12) := box12112_31_gram1002_leftRows.map Grid.ofRows
private theorem box12112_31_gram1002_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1002_run0 0 0 3 6 (69102182796533) false = box12112_31_gram1002_left := by decide +kernel

private def box12112_31_gram1002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1002_run0 0 0 3 6 (69102182796533) true).map Grid.toRows)
private def box12112_31_gram1002_right : Option (Grid 12) := box12112_31_gram1002_rightRows.map Grid.ofRows
private theorem box12112_31_gram1002_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1002_run0 0 0 3 6 (69102182796533) true = box12112_31_gram1002_right := by decide +kernel

private theorem box12112_31_gram1003_run : box12112_31_gram1002_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram1002_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram1002_left

private def box12112_31_gram1003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1002_left 0 0 3 6 (45669403654382) false).map Grid.toRows)
private def box12112_31_gram1003_left : Option (Grid 12) := box12112_31_gram1003_leftRows.map Grid.ofRows
private theorem box12112_31_gram1003_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1002_left 0 0 3 6 (45669403654382) false = box12112_31_gram1003_left := by decide +kernel

private def box12112_31_gram1003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1002_left 0 0 3 6 (45669403654382) true).map Grid.toRows)
private def box12112_31_gram1003_right : Option (Grid 12) := box12112_31_gram1003_rightRows.map Grid.ofRows
private theorem box12112_31_gram1003_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1002_left 0 0 3 6 (45669403654382) true = box12112_31_gram1003_right := by decide +kernel

private def box12112_31_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1003_left.bind (run row12112Orientation.signs 9 0x512050636582917292867683867386326032))).map Grid.toRows)
private def box12112_31_gram1004_run0 : Option (Grid 12) := box12112_31_gram1004_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1004_run0_eq : (box12112_31_gram1003_left.bind (run row12112Orientation.signs 9 0x512050636582917292867683867386326032)) = box12112_31_gram1004_run0 := by decide +kernel

private theorem box12112_31_gram1004_run : box12112_31_gram1003_left.bind (run row12112Orientation.signs 9 0x512050636582917292867683867386326032) = box12112_31_gram1004_run0 :=
  box12112_31_gram1004_run0_eq

private def box12112_31_gram1004_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1004_run0 0 0 2 3 (94284358141832) false).map Grid.toRows)
private def box12112_31_gram1004_left : Option (Grid 12) := box12112_31_gram1004_leftRows.map Grid.ofRows
private theorem box12112_31_gram1004_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1004_run0 0 0 2 3 (94284358141832) false = box12112_31_gram1004_left := by decide +kernel

private def box12112_31_gram1004_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1004_run0 0 0 2 3 (94284358141832) true).map Grid.toRows)
private def box12112_31_gram1004_right : Option (Grid 12) := box12112_31_gram1004_rightRows.map Grid.ofRows
private theorem box12112_31_gram1004_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1004_run0 0 0 2 3 (94284358141832) true = box12112_31_gram1004_right := by decide +kernel

private def box12112_31_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1004_left.bind (run row12112Orientation.signs 32 0x81966194918381639362649186906430928661949183936290629271907143218690643042109286728591837183936290719031403175214321869092869183706393627632813243919271907182319031421092867283918371837063936286328132613251326032927182312130))).map Grid.toRows)
private def box12112_31_gram1005_run0 : Option (Grid 12) := box12112_31_gram1005_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1005_run0_eq : (box12112_31_gram1004_left.bind (run row12112Orientation.signs 32 0x81966194918381639362649186906430928661949183936290629271907143218690643042109286728591837183936290719031403175214321869092869183706393627632813243919271907182319031421092867283918371837063936286328132613251326032927182312130)) = box12112_31_gram1005_run0 := by decide +kernel

private def box12112_31_gram1005_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1005_run0.bind (run row12112Orientation.signs 24 0x819661949183816393626491869064309286619491839362906292719071432186906430421092867285918371839362))).map Grid.toRows)
private def box12112_31_gram1005_run32 : Option (Grid 12) := box12112_31_gram1005_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1005_run32_eq : (box12112_31_gram1005_run0.bind (run row12112Orientation.signs 24 0x819661949183816393626491869064309286619491839362906292719071432186906430421092867285918371839362)) = box12112_31_gram1005_run32 := by decide +kernel

private theorem box12112_31_gram1005_run : box12112_31_gram1004_left.bind (run row12112Orientation.signs 56 0x81966194918381639362649186906430928661949183936290629271907143218690643042109286728591837183936290719031403175214321869092869183706393627632813243919271907182319031421092867283918371837063936286328132613251326032927182312130) = box12112_31_gram1005_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0x81966194918381639362649186906430928661949183936290629271907143218690643042109286728591837183936290719031403175214321869092869183706393627632813243919271907182319031421092867283918371837063936286328132613251326032927182312130 box12112_31_gram1005_run0_eq (box12112_31_gram1005_run32_eq)

def box12112_31_gram1005 : Tree 12 := .close 56 0x81966194918381639362649186906430928661949183936290629271907143218690643042109286728591837183936290719031403175214321869092869183706393627632813243919271907182319031421092867283918371837063936286328132613251326032927182312130
private theorem box12112_31_gram1005_checked : box12112_31_gram1005.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1004_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1005_run (by decide +kernel)

private def box12112_31_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1004_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_31_gram1006_run0 : Option (Grid 12) := box12112_31_gram1006_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1006_run0_eq : (box12112_31_gram1004_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_31_gram1006_run0 := by decide +kernel

private theorem box12112_31_gram1006_run : box12112_31_gram1004_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_31_gram1006_run0 :=
  box12112_31_gram1006_run0_eq

def box12112_31_gram1006 : Tree 12 := .close 1 0x8032
private theorem box12112_31_gram1006_checked : box12112_31_gram1006.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1004_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1006_run (by decide +kernel)

def box12112_31_gram1004 : Tree 12 := .split 9 0x512050636582917292867683867386326032 2 3 (94284358141832) box12112_31_gram1005 box12112_31_gram1006
private theorem box12112_31_gram1004_checked : box12112_31_gram1004.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1003_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1004_run box12112_31_gram1004_left_eq box12112_31_gram1004_right_eq box12112_31_gram1005_checked box12112_31_gram1006_checked

private theorem box12112_31_gram1007_run : box12112_31_gram1003_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram1003_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram1003_right

private def box12112_31_gram1007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1003_right 0 0 2 3 (94284358141832) false).map Grid.toRows)
private def box12112_31_gram1007_left : Option (Grid 12) := box12112_31_gram1007_leftRows.map Grid.ofRows
private theorem box12112_31_gram1007_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1003_right 0 0 2 3 (94284358141832) false = box12112_31_gram1007_left := by decide +kernel

private def box12112_31_gram1007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1003_right 0 0 2 3 (94284358141832) true).map Grid.toRows)
private def box12112_31_gram1007_right : Option (Grid 12) := box12112_31_gram1007_rightRows.map Grid.ofRows
private theorem box12112_31_gram1007_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1003_right 0 0 2 3 (94284358141832) true = box12112_31_gram1007_right := by decide +kernel

private def box12112_31_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1007_left.bind (run row12112Orientation.signs 7 0x7521513272835162653261322130))).map Grid.toRows)
private def box12112_31_gram1008_run0 : Option (Grid 12) := box12112_31_gram1008_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1008_run0_eq : (box12112_31_gram1007_left.bind (run row12112Orientation.signs 7 0x7521513272835162653261322130)) = box12112_31_gram1008_run0 := by decide +kernel

private theorem box12112_31_gram1008_run : box12112_31_gram1007_left.bind (run row12112Orientation.signs 7 0x7521513272835162653261322130) = box12112_31_gram1008_run0 :=
  box12112_31_gram1008_run0_eq

private def box12112_31_gram1008_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1008_run0 0 0 2 8 (-132884738952890) false).map Grid.toRows)
private def box12112_31_gram1008_left : Option (Grid 12) := box12112_31_gram1008_leftRows.map Grid.ofRows
private theorem box12112_31_gram1008_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1008_run0 0 0 2 8 (-132884738952890) false = box12112_31_gram1008_left := by decide +kernel

private def box12112_31_gram1008_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1008_run0 0 0 2 8 (-132884738952890) true).map Grid.toRows)
private def box12112_31_gram1008_right : Option (Grid 12) := box12112_31_gram1008_rightRows.map Grid.ofRows
private theorem box12112_31_gram1008_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1008_run0 0 0 2 8 (-132884738952890) true = box12112_31_gram1008_right := by decide +kernel

private def box12112_31_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1008_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_31_gram1009_run0 : Option (Grid 12) := box12112_31_gram1009_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1009_run0_eq : (box12112_31_gram1008_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_31_gram1009_run0 := by decide +kernel

private theorem box12112_31_gram1009_run : box12112_31_gram1008_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_31_gram1009_run0 :=
  box12112_31_gram1009_run0_eq

def box12112_31_gram1009 : Tree 12 := .close 1 0x8032
private theorem box12112_31_gram1009_checked : box12112_31_gram1009.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1008_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1009_run (by decide +kernel)

private def box12112_31_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1008_right.bind (run row12112Orientation.signs 5 0x92714210728571838132))).map Grid.toRows)
private def box12112_31_gram1010_run0 : Option (Grid 12) := box12112_31_gram1010_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1010_run0_eq : (box12112_31_gram1008_right.bind (run row12112Orientation.signs 5 0x92714210728571838132)) = box12112_31_gram1010_run0 := by decide +kernel

private theorem box12112_31_gram1010_run : box12112_31_gram1008_right.bind (run row12112Orientation.signs 5 0x92714210728571838132) = box12112_31_gram1010_run0 :=
  box12112_31_gram1010_run0_eq

private def box12112_31_gram1010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1010_run0 0 0 3 6 (57385793225457) false).map Grid.toRows)
private def box12112_31_gram1010_left : Option (Grid 12) := box12112_31_gram1010_leftRows.map Grid.ofRows
private theorem box12112_31_gram1010_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1010_run0 0 0 3 6 (57385793225457) false = box12112_31_gram1010_left := by decide +kernel

private def box12112_31_gram1010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1010_run0 0 0 3 6 (57385793225457) true).map Grid.toRows)
private def box12112_31_gram1010_right : Option (Grid 12) := box12112_31_gram1010_rightRows.map Grid.ofRows
private theorem box12112_31_gram1010_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1010_run0 0 0 3 6 (57385793225457) true = box12112_31_gram1010_right := by decide +kernel

private def box12112_31_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1010_left.bind (run row12112Orientation.signs 25 0x3061619464916194918393626430928692714031432186909062439190719286918386737063936290628632763261326032))).map Grid.toRows)
private def box12112_31_gram1011_run0 : Option (Grid 12) := box12112_31_gram1011_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1011_run0_eq : (box12112_31_gram1010_left.bind (run row12112Orientation.signs 25 0x3061619464916194918393626430928692714031432186909062439190719286918386737063936290628632763261326032)) = box12112_31_gram1011_run0 := by decide +kernel

private theorem box12112_31_gram1011_run : box12112_31_gram1010_left.bind (run row12112Orientation.signs 25 0x3061619464916194918393626430928692714031432186909062439190719286918386737063936290628632763261326032) = box12112_31_gram1011_run0 :=
  box12112_31_gram1011_run0_eq

def box12112_31_gram1011 : Tree 12 := .close 25 0x3061619464916194918393626430928692714031432186909062439190719286918386737063936290628632763261326032
private theorem box12112_31_gram1011_checked : box12112_31_gram1011.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1010_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1011_run (by decide +kernel)

private def box12112_31_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1010_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b372403143919183b2639362))).map Grid.toRows)
private def box12112_31_gram1012_run0 : Option (Grid 12) := box12112_31_gram1012_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1012_run0_eq : (box12112_31_gram1010_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b372403143919183b2639362)) = box12112_31_gram1012_run0 := by decide +kernel

private theorem box12112_31_gram1012_run : box12112_31_gram1010_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b372403143919183b2639362) = box12112_31_gram1012_run0 :=
  box12112_31_gram1012_run0_eq

private def box12112_31_gram1012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1012_run0 0 0 2 3 (85977247831150) false).map Grid.toRows)
private def box12112_31_gram1012_left : Option (Grid 12) := box12112_31_gram1012_leftRows.map Grid.ofRows
private theorem box12112_31_gram1012_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1012_run0 0 0 2 3 (85977247831150) false = box12112_31_gram1012_left := by decide +kernel

private def box12112_31_gram1012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1012_run0 0 0 2 3 (85977247831150) true).map Grid.toRows)
private def box12112_31_gram1012_right : Option (Grid 12) := box12112_31_gram1012_rightRows.map Grid.ofRows
private theorem box12112_31_gram1012_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1012_run0 0 0 2 3 (85977247831150) true = box12112_31_gram1012_right := by decide +kernel

private def box12112_31_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1012_left.bind (run row12112Orientation.signs 32 0x61949174978374b29362b432926174214321643042306194b26342634063b3724031432164304230421092867483728371838673b263845342535382b37286327632813261326032403143212130))).map Grid.toRows)
private def box12112_31_gram1013_run0 : Option (Grid 12) := box12112_31_gram1013_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1013_run0_eq : (box12112_31_gram1012_left.bind (run row12112Orientation.signs 32 0x61949174978374b29362b432926174214321643042306194b26342634063b3724031432164304230421092867483728371838673b263845342535382b37286327632813261326032403143212130)) = box12112_31_gram1013_run0 := by decide +kernel

private def box12112_31_gram1013_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1013_run0.bind (run row12112Orientation.signs 7 0x61949174978374b29362b4329261))).map Grid.toRows)
private def box12112_31_gram1013_run32 : Option (Grid 12) := box12112_31_gram1013_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1013_run32_eq : (box12112_31_gram1013_run0.bind (run row12112Orientation.signs 7 0x61949174978374b29362b4329261)) = box12112_31_gram1013_run32 := by decide +kernel

private theorem box12112_31_gram1013_run : box12112_31_gram1012_left.bind (run row12112Orientation.signs 39 0x61949174978374b29362b432926174214321643042306194b26342634063b3724031432164304230421092867483728371838673b263845342535382b37286327632813261326032403143212130) = box12112_31_gram1013_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x61949174978374b29362b432926174214321643042306194b26342634063b3724031432164304230421092867483728371838673b263845342535382b37286327632813261326032403143212130 box12112_31_gram1013_run0_eq (box12112_31_gram1013_run32_eq)

def box12112_31_gram1013 : Tree 12 := .close 39 0x61949174978374b29362b432926174214321643042306194b26342634063b3724031432164304230421092867483728371838673b263845342535382b37286327632813261326032403143212130
private theorem box12112_31_gram1013_checked : box12112_31_gram1013.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1012_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1013_run (by decide +kernel)

private def box12112_31_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1012_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_31_gram1014_run0 : Option (Grid 12) := box12112_31_gram1014_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1014_run0_eq : (box12112_31_gram1012_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_31_gram1014_run0 := by decide +kernel

private theorem box12112_31_gram1014_run : box12112_31_gram1012_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_31_gram1014_run0 :=
  box12112_31_gram1014_run0_eq

def box12112_31_gram1014 : Tree 12 := .close 1 0x8032
private theorem box12112_31_gram1014_checked : box12112_31_gram1014.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1012_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1014_run (by decide +kernel)

def box12112_31_gram1012 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b372403143919183b2639362 2 3 (85977247831150) box12112_31_gram1013 box12112_31_gram1014
private theorem box12112_31_gram1012_checked : box12112_31_gram1012.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1010_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1012_run box12112_31_gram1012_left_eq box12112_31_gram1012_right_eq box12112_31_gram1013_checked box12112_31_gram1014_checked

def box12112_31_gram1010 : Tree 12 := .split 5 0x92714210728571838132 3 6 (57385793225457) box12112_31_gram1011 box12112_31_gram1012
private theorem box12112_31_gram1010_checked : box12112_31_gram1010.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1008_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1010_run box12112_31_gram1010_left_eq box12112_31_gram1010_right_eq box12112_31_gram1011_checked box12112_31_gram1012_checked

def box12112_31_gram1008 : Tree 12 := .split 7 0x7521513272835162653261322130 2 8 (-132884738952890) box12112_31_gram1009 box12112_31_gram1010
private theorem box12112_31_gram1008_checked : box12112_31_gram1008.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1007_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1008_run box12112_31_gram1008_left_eq box12112_31_gram1008_right_eq box12112_31_gram1009_checked box12112_31_gram1010_checked

private def box12112_31_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1007_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_31_gram1015_run0 : Option (Grid 12) := box12112_31_gram1015_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1015_run0_eq : (box12112_31_gram1007_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_31_gram1015_run0 := by decide +kernel

private theorem box12112_31_gram1015_run : box12112_31_gram1007_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_31_gram1015_run0 :=
  box12112_31_gram1015_run0_eq

def box12112_31_gram1015 : Tree 12 := .close 1 0x8032
private theorem box12112_31_gram1015_checked : box12112_31_gram1015.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1007_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1015_run (by decide +kernel)

def box12112_31_gram1007 : Tree 12 := .split 0 0x0 2 3 (94284358141832) box12112_31_gram1008 box12112_31_gram1015
private theorem box12112_31_gram1007_checked : box12112_31_gram1007.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1003_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1007_run box12112_31_gram1007_left_eq box12112_31_gram1007_right_eq box12112_31_gram1008_checked box12112_31_gram1015_checked

def box12112_31_gram1003 : Tree 12 := .split 0 0x0 3 6 (45669403654382) box12112_31_gram1004 box12112_31_gram1007
private theorem box12112_31_gram1003_checked : box12112_31_gram1003.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1002_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1003_run box12112_31_gram1003_left_eq box12112_31_gram1003_right_eq box12112_31_gram1004_checked box12112_31_gram1007_checked

private theorem box12112_31_gram1016_run : box12112_31_gram1002_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram1002_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram1002_right

private def box12112_31_gram1016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1002_right 0 0 3 6 (92534961938684) false).map Grid.toRows)
private def box12112_31_gram1016_left : Option (Grid 12) := box12112_31_gram1016_leftRows.map Grid.ofRows
private theorem box12112_31_gram1016_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1002_right 0 0 3 6 (92534961938684) false = box12112_31_gram1016_left := by decide +kernel

private def box12112_31_gram1016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1002_right 0 0 3 6 (92534961938684) true).map Grid.toRows)
private def box12112_31_gram1016_right : Option (Grid 12) := box12112_31_gram1016_rightRows.map Grid.ofRows
private theorem box12112_31_gram1016_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1002_right 0 0 3 6 (92534961938684) true = box12112_31_gram1016_right := by decide +kernel

private def box12112_31_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1016_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_31_gram1017_run0 : Option (Grid 12) := box12112_31_gram1017_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1017_run0_eq : (box12112_31_gram1016_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_31_gram1017_run0 := by decide +kernel

private theorem box12112_31_gram1017_run : box12112_31_gram1016_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_31_gram1017_run0 :=
  box12112_31_gram1017_run0_eq

private def box12112_31_gram1017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1017_run0 0 0 2 3 (94284358141832) false).map Grid.toRows)
private def box12112_31_gram1017_left : Option (Grid 12) := box12112_31_gram1017_leftRows.map Grid.ofRows
private theorem box12112_31_gram1017_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1017_run0 0 0 2 3 (94284358141832) false = box12112_31_gram1017_left := by decide +kernel

private def box12112_31_gram1017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1017_run0 0 0 2 3 (94284358141832) true).map Grid.toRows)
private def box12112_31_gram1017_right : Option (Grid 12) := box12112_31_gram1017_rightRows.map Grid.ofRows
private theorem box12112_31_gram1017_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1017_run0 0 0 2 3 (94284358141832) true = box12112_31_gram1017_right := by decide +kernel

private def box12112_31_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1017_left.bind (run row12112Orientation.signs 13 0x752172858231752172837183b162516265328132613251322130))).map Grid.toRows)
private def box12112_31_gram1018_run0 : Option (Grid 12) := box12112_31_gram1018_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1018_run0_eq : (box12112_31_gram1017_left.bind (run row12112Orientation.signs 13 0x752172858231752172837183b162516265328132613251322130)) = box12112_31_gram1018_run0 := by decide +kernel

private theorem box12112_31_gram1018_run : box12112_31_gram1017_left.bind (run row12112Orientation.signs 13 0x752172858231752172837183b162516265328132613251322130) = box12112_31_gram1018_run0 :=
  box12112_31_gram1018_run0_eq

private def box12112_31_gram1018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1018_run0 0 0 2 8 (-132884738952890) false).map Grid.toRows)
private def box12112_31_gram1018_left : Option (Grid 12) := box12112_31_gram1018_leftRows.map Grid.ofRows
private theorem box12112_31_gram1018_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1018_run0 0 0 2 8 (-132884738952890) false = box12112_31_gram1018_left := by decide +kernel

private def box12112_31_gram1018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1018_run0 0 0 2 8 (-132884738952890) true).map Grid.toRows)
private def box12112_31_gram1018_right : Option (Grid 12) := box12112_31_gram1018_rightRows.map Grid.ofRows
private theorem box12112_31_gram1018_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1018_run0 0 0 2 8 (-132884738952890) true = box12112_31_gram1018_right := by decide +kernel

private def box12112_31_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1018_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_31_gram1019_run0 : Option (Grid 12) := box12112_31_gram1019_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1019_run0_eq : (box12112_31_gram1018_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_31_gram1019_run0 := by decide +kernel

private theorem box12112_31_gram1019_run : box12112_31_gram1018_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_31_gram1019_run0 :=
  box12112_31_gram1019_run0_eq

def box12112_31_gram1019 : Tree 12 := .close 1 0x8032
private theorem box12112_31_gram1019_checked : box12112_31_gram1019.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1018_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1019_run (by decide +kernel)

private def box12112_31_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1018_right.bind (run row12112Orientation.signs 3 0x917292717285))).map Grid.toRows)
private def box12112_31_gram1020_run0 : Option (Grid 12) := box12112_31_gram1020_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1020_run0_eq : (box12112_31_gram1018_right.bind (run row12112Orientation.signs 3 0x917292717285)) = box12112_31_gram1020_run0 := by decide +kernel

private theorem box12112_31_gram1020_run : box12112_31_gram1018_right.bind (run row12112Orientation.signs 3 0x917292717285) = box12112_31_gram1020_run0 :=
  box12112_31_gram1020_run0_eq

private def box12112_31_gram1020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1020_run0 0 0 3 6 (80818572367608) false).map Grid.toRows)
private def box12112_31_gram1020_left : Option (Grid 12) := box12112_31_gram1020_leftRows.map Grid.ofRows
private theorem box12112_31_gram1020_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1020_run0 0 0 3 6 (80818572367608) false = box12112_31_gram1020_left := by decide +kernel

private def box12112_31_gram1020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1020_run0 0 0 3 6 (80818572367608) true).map Grid.toRows)
private def box12112_31_gram1020_right : Option (Grid 12) := box12112_31_gram1020_rightRows.map Grid.ofRows
private theorem box12112_31_gram1020_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1020_run0 0 0 3 6 (80818572367608) true = box12112_31_gram1020_right := by decide +kernel

private def box12112_31_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1020_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391b2639362))).map Grid.toRows)
private def box12112_31_gram1021_run0 : Option (Grid 12) := box12112_31_gram1021_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1021_run0_eq : (box12112_31_gram1020_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391b2639362)) = box12112_31_gram1021_run0 := by decide +kernel

private theorem box12112_31_gram1021_run : box12112_31_gram1020_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391b2639362) = box12112_31_gram1021_run0 :=
  box12112_31_gram1021_run0_eq

private def box12112_31_gram1021_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1021_run0 0 0 2 3 (85977247831150) false).map Grid.toRows)
private def box12112_31_gram1021_left : Option (Grid 12) := box12112_31_gram1021_leftRows.map Grid.ofRows
private theorem box12112_31_gram1021_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1021_run0 0 0 2 3 (85977247831150) false = box12112_31_gram1021_left := by decide +kernel

private def box12112_31_gram1021_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1021_run0 0 0 2 3 (85977247831150) true).map Grid.toRows)
private def box12112_31_gram1021_right : Option (Grid 12) := box12112_31_gram1021_rightRows.map Grid.ofRows
private theorem box12112_31_gram1021_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1021_run0 0 0 2 3 (85977247831150) true = box12112_31_gram1021_right := by decide +kernel

private def box12112_31_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1021_left.bind (run row12112Orientation.signs 32 0x217371b2b1424251b24154ba4296b263b372b172b421643042304210b563b263b372b172b4324031b5214321b263b372b17243914251421072837183b2635182b3729362653281325132603292712130))).map Grid.toRows)
private def box12112_31_gram1022_run0 : Option (Grid 12) := box12112_31_gram1022_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1022_run0_eq : (box12112_31_gram1021_left.bind (run row12112Orientation.signs 32 0x217371b2b1424251b24154ba4296b263b372b172b421643042304210b563b263b372b172b4324031b5214321b263b372b17243914251421072837183b2635182b3729362653281325132603292712130)) = box12112_31_gram1022_run0 := by decide +kernel

private def box12112_31_gram1022_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1022_run0.bind (run row12112Orientation.signs 8 0x217371b2b1424251b24154ba4296b263))).map Grid.toRows)
private def box12112_31_gram1022_run32 : Option (Grid 12) := box12112_31_gram1022_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1022_run32_eq : (box12112_31_gram1022_run0.bind (run row12112Orientation.signs 8 0x217371b2b1424251b24154ba4296b263)) = box12112_31_gram1022_run32 := by decide +kernel

private theorem box12112_31_gram1022_run : box12112_31_gram1021_left.bind (run row12112Orientation.signs 40 0x217371b2b1424251b24154ba4296b263b372b172b421643042304210b563b263b372b172b4324031b5214321b263b372b17243914251421072837183b2635182b3729362653281325132603292712130) = box12112_31_gram1022_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x217371b2b1424251b24154ba4296b263b372b172b421643042304210b563b263b372b172b4324031b5214321b263b372b17243914251421072837183b2635182b3729362653281325132603292712130 box12112_31_gram1022_run0_eq (box12112_31_gram1022_run32_eq)

def box12112_31_gram1022 : Tree 12 := .close 40 0x217371b2b1424251b24154ba4296b263b372b172b421643042304210b563b263b372b172b4324031b5214321b263b372b17243914251421072837183b2635182b3729362653281325132603292712130
private theorem box12112_31_gram1022_checked : box12112_31_gram1022.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1021_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1022_run (by decide +kernel)

private def box12112_31_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1021_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_31_gram1023_run0 : Option (Grid 12) := box12112_31_gram1023_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1023_run0_eq : (box12112_31_gram1021_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_31_gram1023_run0 := by decide +kernel

private theorem box12112_31_gram1023_run : box12112_31_gram1021_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_31_gram1023_run0 :=
  box12112_31_gram1023_run0_eq

def box12112_31_gram1023 : Tree 12 := .close 1 0x8032
private theorem box12112_31_gram1023_checked : box12112_31_gram1023.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1021_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1023_run (by decide +kernel)

def box12112_31_gram1021 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391b2639362 2 3 (85977247831150) box12112_31_gram1022 box12112_31_gram1023
private theorem box12112_31_gram1021_checked : box12112_31_gram1021.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1020_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1021_run box12112_31_gram1021_left_eq box12112_31_gram1021_right_eq box12112_31_gram1022_checked box12112_31_gram1023_checked

private def box12112_31_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1020_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b37293629271b26391626132))).map Grid.toRows)
private def box12112_31_gram1024_run0 : Option (Grid 12) := box12112_31_gram1024_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1024_run0_eq : (box12112_31_gram1020_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b37293629271b26391626132)) = box12112_31_gram1024_run0 := by decide +kernel

private theorem box12112_31_gram1024_run : box12112_31_gram1020_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b37293629271b26391626132) = box12112_31_gram1024_run0 :=
  box12112_31_gram1024_run0_eq

private def box12112_31_gram1024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1024_run0 0 0 2 3 (85977247831150) false).map Grid.toRows)
private def box12112_31_gram1024_left : Option (Grid 12) := box12112_31_gram1024_leftRows.map Grid.ofRows
private theorem box12112_31_gram1024_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1024_run0 0 0 2 3 (85977247831150) false = box12112_31_gram1024_left := by decide +kernel

private def box12112_31_gram1024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1024_run0 0 0 2 3 (85977247831150) true).map Grid.toRows)
private def box12112_31_gram1024_right : Option (Grid 12) := box12112_31_gram1024_rightRows.map Grid.ofRows
private theorem box12112_31_gram1024_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1024_run0 0 0 2 3 (85977247831150) true = box12112_31_gram1024_right := by decide +kernel

private def box12112_31_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1024_left.bind (run row12112Orientation.signs 32 0x91749183817374b271b2b142b43242b14251b241b42174214321423054ba4296b372b17264514031b4214321421054bab563b263b372b17293626532b4329271425140314321421072837183b263425353825182b37291628132613251322130))).map Grid.toRows)
private def box12112_31_gram1025_run0 : Option (Grid 12) := box12112_31_gram1025_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1025_run0_eq : (box12112_31_gram1024_left.bind (run row12112Orientation.signs 32 0x91749183817374b271b2b142b43242b14251b241b42174214321423054ba4296b372b17264514031b4214321421054bab563b263b372b17293626532b4329271425140314321421072837183b263425353825182b37291628132613251322130)) = box12112_31_gram1025_run0 := by decide +kernel

private def box12112_31_gram1025_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1025_run0.bind (run row12112Orientation.signs 16 0x91749183817374b271b2b142b43242b14251b241b42174214321423054ba4296))).map Grid.toRows)
private def box12112_31_gram1025_run32 : Option (Grid 12) := box12112_31_gram1025_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1025_run32_eq : (box12112_31_gram1025_run0.bind (run row12112Orientation.signs 16 0x91749183817374b271b2b142b43242b14251b241b42174214321423054ba4296)) = box12112_31_gram1025_run32 := by decide +kernel

private theorem box12112_31_gram1025_run : box12112_31_gram1024_left.bind (run row12112Orientation.signs 48 0x91749183817374b271b2b142b43242b14251b241b42174214321423054ba4296b372b17264514031b4214321421054bab563b263b372b17293626532b4329271425140314321421072837183b263425353825182b37291628132613251322130) = box12112_31_gram1025_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x91749183817374b271b2b142b43242b14251b241b42174214321423054ba4296b372b17264514031b4214321421054bab563b263b372b17293626532b4329271425140314321421072837183b263425353825182b37291628132613251322130 box12112_31_gram1025_run0_eq (box12112_31_gram1025_run32_eq)

def box12112_31_gram1025 : Tree 12 := .close 48 0x91749183817374b271b2b142b43242b14251b241b42174214321423054ba4296b372b17264514031b4214321421054bab563b263b372b17293626532b4329271425140314321421072837183b263425353825182b37291628132613251322130
private theorem box12112_31_gram1025_checked : box12112_31_gram1025.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1024_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1025_run (by decide +kernel)

private def box12112_31_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1024_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_31_gram1026_run0 : Option (Grid 12) := box12112_31_gram1026_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1026_run0_eq : (box12112_31_gram1024_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_31_gram1026_run0 := by decide +kernel

private theorem box12112_31_gram1026_run : box12112_31_gram1024_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_31_gram1026_run0 :=
  box12112_31_gram1026_run0_eq

def box12112_31_gram1026 : Tree 12 := .close 1 0x8032
private theorem box12112_31_gram1026_checked : box12112_31_gram1026.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1024_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1026_run (by decide +kernel)

def box12112_31_gram1024 : Tree 12 := .split 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b37293629271b26391626132 2 3 (85977247831150) box12112_31_gram1025 box12112_31_gram1026
private theorem box12112_31_gram1024_checked : box12112_31_gram1024.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1020_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1024_run box12112_31_gram1024_left_eq box12112_31_gram1024_right_eq box12112_31_gram1025_checked box12112_31_gram1026_checked

def box12112_31_gram1020 : Tree 12 := .split 3 0x917292717285 3 6 (80818572367608) box12112_31_gram1021 box12112_31_gram1024
private theorem box12112_31_gram1020_checked : box12112_31_gram1020.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1018_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1020_run box12112_31_gram1020_left_eq box12112_31_gram1020_right_eq box12112_31_gram1021_checked box12112_31_gram1024_checked

def box12112_31_gram1018 : Tree 12 := .split 13 0x752172858231752172837183b162516265328132613251322130 2 8 (-132884738952890) box12112_31_gram1019 box12112_31_gram1020
private theorem box12112_31_gram1018_checked : box12112_31_gram1018.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1017_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1018_run box12112_31_gram1018_left_eq box12112_31_gram1018_right_eq box12112_31_gram1019_checked box12112_31_gram1020_checked

private def box12112_31_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1017_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_31_gram1027_run0 : Option (Grid 12) := box12112_31_gram1027_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1027_run0_eq : (box12112_31_gram1017_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_31_gram1027_run0 := by decide +kernel

private theorem box12112_31_gram1027_run : box12112_31_gram1017_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_31_gram1027_run0 :=
  box12112_31_gram1027_run0_eq

def box12112_31_gram1027 : Tree 12 := .close 1 0x8032
private theorem box12112_31_gram1027_checked : box12112_31_gram1027.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1017_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1027_run (by decide +kernel)

def box12112_31_gram1017 : Tree 12 := .split 1 0x6582 2 3 (94284358141832) box12112_31_gram1018 box12112_31_gram1027
private theorem box12112_31_gram1017_checked : box12112_31_gram1017.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1016_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1017_run box12112_31_gram1017_left_eq box12112_31_gram1017_right_eq box12112_31_gram1018_checked box12112_31_gram1027_checked

private def box12112_31_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1016_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_31_gram1028_run0 : Option (Grid 12) := box12112_31_gram1028_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1028_run0_eq : (box12112_31_gram1016_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_31_gram1028_run0 := by decide +kernel

private theorem box12112_31_gram1028_run : box12112_31_gram1016_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_31_gram1028_run0 :=
  box12112_31_gram1028_run0_eq

private def box12112_31_gram1028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1028_run0 0 0 2 3 (94284358141832) false).map Grid.toRows)
private def box12112_31_gram1028_left : Option (Grid 12) := box12112_31_gram1028_leftRows.map Grid.ofRows
private theorem box12112_31_gram1028_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1028_run0 0 0 2 3 (94284358141832) false = box12112_31_gram1028_left := by decide +kernel

private def box12112_31_gram1028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1028_run0 0 0 2 3 (94284358141832) true).map Grid.toRows)
private def box12112_31_gram1028_right : Option (Grid 12) := box12112_31_gram1028_rightRows.map Grid.ofRows
private theorem box12112_31_gram1028_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1028_run0 0 0 2 3 (94284358141832) true = box12112_31_gram1028_right := by decide +kernel

private def box12112_31_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1028_left.bind (run row12112Orientation.signs 8 0x75215132512072835063653260322130))).map Grid.toRows)
private def box12112_31_gram1029_run0 : Option (Grid 12) := box12112_31_gram1029_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1029_run0_eq : (box12112_31_gram1028_left.bind (run row12112Orientation.signs 8 0x75215132512072835063653260322130)) = box12112_31_gram1029_run0 := by decide +kernel

private theorem box12112_31_gram1029_run : box12112_31_gram1028_left.bind (run row12112Orientation.signs 8 0x75215132512072835063653260322130) = box12112_31_gram1029_run0 :=
  box12112_31_gram1029_run0_eq

private def box12112_31_gram1029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1029_run0 0 0 2 8 (-132884738952890) false).map Grid.toRows)
private def box12112_31_gram1029_left : Option (Grid 12) := box12112_31_gram1029_leftRows.map Grid.ofRows
private theorem box12112_31_gram1029_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1029_run0 0 0 2 8 (-132884738952890) false = box12112_31_gram1029_left := by decide +kernel

private def box12112_31_gram1029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1029_run0 0 0 2 8 (-132884738952890) true).map Grid.toRows)
private def box12112_31_gram1029_right : Option (Grid 12) := box12112_31_gram1029_rightRows.map Grid.ofRows
private theorem box12112_31_gram1029_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1029_run0 0 0 2 8 (-132884738952890) true = box12112_31_gram1029_right := by decide +kernel

private def box12112_31_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1029_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_31_gram1030_run0 : Option (Grid 12) := box12112_31_gram1030_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1030_run0_eq : (box12112_31_gram1029_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_31_gram1030_run0 := by decide +kernel

private theorem box12112_31_gram1030_run : box12112_31_gram1029_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_31_gram1030_run0 :=
  box12112_31_gram1030_run0_eq

def box12112_31_gram1030 : Tree 12 := .close 1 0x8032
private theorem box12112_31_gram1030_checked : box12112_31_gram1030.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1029_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1030_run (by decide +kernel)

private def box12112_31_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1029_right.bind (run row12112Orientation.signs 2 0x92717285))).map Grid.toRows)
private def box12112_31_gram1031_run0 : Option (Grid 12) := box12112_31_gram1031_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1031_run0_eq : (box12112_31_gram1029_right.bind (run row12112Orientation.signs 2 0x92717285)) = box12112_31_gram1031_run0 := by decide +kernel

private theorem box12112_31_gram1031_run : box12112_31_gram1029_right.bind (run row12112Orientation.signs 2 0x92717285) = box12112_31_gram1031_run0 :=
  box12112_31_gram1031_run0_eq

private def box12112_31_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1031_run0 0 0 3 6 (104251351509759) false).map Grid.toRows)
private def box12112_31_gram1031_left : Option (Grid 12) := box12112_31_gram1031_leftRows.map Grid.ofRows
private theorem box12112_31_gram1031_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1031_run0 0 0 3 6 (104251351509759) false = box12112_31_gram1031_left := by decide +kernel

private def box12112_31_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1031_run0 0 0 3 6 (104251351509759) true).map Grid.toRows)
private def box12112_31_gram1031_right : Option (Grid 12) := box12112_31_gram1031_rightRows.map Grid.ofRows
private theorem box12112_31_gram1031_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1031_run0 0 0 3 6 (104251351509759) true = box12112_31_gram1031_right := by decide +kernel

private def box12112_31_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1031_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b3724391b263b37293629271b26391626132))).map Grid.toRows)
private def box12112_31_gram1032_run0 : Option (Grid 12) := box12112_31_gram1032_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1032_run0_eq : (box12112_31_gram1031_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b3724391b263b37293629271b26391626132)) = box12112_31_gram1032_run0 := by decide +kernel

private theorem box12112_31_gram1032_run : box12112_31_gram1031_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b3724391b263b37293629271b26391626132) = box12112_31_gram1032_run0 :=
  box12112_31_gram1032_run0_eq

private def box12112_31_gram1032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1032_run0 0 0 2 3 (85977247831150) false).map Grid.toRows)
private def box12112_31_gram1032_left : Option (Grid 12) := box12112_31_gram1032_leftRows.map Grid.ofRows
private theorem box12112_31_gram1032_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1032_run0 0 0 2 3 (85977247831150) false = box12112_31_gram1032_left := by decide +kernel

private def box12112_31_gram1032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1032_run0 0 0 2 3 (85977247831150) true).map Grid.toRows)
private def box12112_31_gram1032_right : Option (Grid 12) := box12112_31_gram1032_rightRows.map Grid.ofRows
private theorem box12112_31_gram1032_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1032_run0 0 0 2 3 (85977247831150) true = box12112_31_gram1032_right := by decide +kernel

private def box12112_31_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1032_left.bind (run row12112Orientation.signs 32 0xb142b132426164214296b1946194917442b374b2b372b432645142514321423054ba4296b563b263b372b3626532b432425140317421432164304230421072837183b263425353825182b372b362916281326132513260327431403143212130))).map Grid.toRows)
private def box12112_31_gram1033_run0 : Option (Grid 12) := box12112_31_gram1033_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1033_run0_eq : (box12112_31_gram1032_left.bind (run row12112Orientation.signs 32 0xb142b132426164214296b1946194917442b374b2b372b432645142514321423054ba4296b563b263b372b3626532b432425140317421432164304230421072837183b263425353825182b372b362916281326132513260327431403143212130)) = box12112_31_gram1033_run0 := by decide +kernel

private def box12112_31_gram1033_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1033_run0.bind (run row12112Orientation.signs 16 0xb142b132426164214296b1946194917442b374b2b372b4326451425143214230))).map Grid.toRows)
private def box12112_31_gram1033_run32 : Option (Grid 12) := box12112_31_gram1033_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1033_run32_eq : (box12112_31_gram1033_run0.bind (run row12112Orientation.signs 16 0xb142b132426164214296b1946194917442b374b2b372b4326451425143214230)) = box12112_31_gram1033_run32 := by decide +kernel

private theorem box12112_31_gram1033_run : box12112_31_gram1032_left.bind (run row12112Orientation.signs 48 0xb142b132426164214296b1946194917442b374b2b372b432645142514321423054ba4296b563b263b372b3626532b432425140317421432164304230421072837183b263425353825182b372b362916281326132513260327431403143212130) = box12112_31_gram1033_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb142b132426164214296b1946194917442b374b2b372b432645142514321423054ba4296b563b263b372b3626532b432425140317421432164304230421072837183b263425353825182b372b362916281326132513260327431403143212130 box12112_31_gram1033_run0_eq (box12112_31_gram1033_run32_eq)

def box12112_31_gram1033 : Tree 12 := .close 48 0xb142b132426164214296b1946194917442b374b2b372b432645142514321423054ba4296b563b263b372b3626532b432425140317421432164304230421072837183b263425353825182b372b362916281326132513260327431403143212130
private theorem box12112_31_gram1033_checked : box12112_31_gram1033.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1032_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1033_run (by decide +kernel)

private def box12112_31_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1032_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_31_gram1034_run0 : Option (Grid 12) := box12112_31_gram1034_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1034_run0_eq : (box12112_31_gram1032_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_31_gram1034_run0 := by decide +kernel

private theorem box12112_31_gram1034_run : box12112_31_gram1032_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_31_gram1034_run0 :=
  box12112_31_gram1034_run0_eq

def box12112_31_gram1034 : Tree 12 := .close 1 0x8032
private theorem box12112_31_gram1034_checked : box12112_31_gram1034.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1032_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1034_run (by decide +kernel)

def box12112_31_gram1032 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b3724391b263b37293629271b26391626132 2 3 (85977247831150) box12112_31_gram1033 box12112_31_gram1034
private theorem box12112_31_gram1032_checked : box12112_31_gram1032.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1031_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1032_run box12112_31_gram1032_left_eq box12112_31_gram1032_right_eq box12112_31_gram1033_checked box12112_31_gram1034_checked

private def box12112_31_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1031_right.bind (run row12112Orientation.signs 16 0xb263b3724210b263b372b3624031b263b372b263b3724391b263936291626132))).map Grid.toRows)
private def box12112_31_gram1035_run0 : Option (Grid 12) := box12112_31_gram1035_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1035_run0_eq : (box12112_31_gram1031_right.bind (run row12112Orientation.signs 16 0xb263b3724210b263b372b3624031b263b372b263b3724391b263936291626132)) = box12112_31_gram1035_run0 := by decide +kernel

private theorem box12112_31_gram1035_run : box12112_31_gram1031_right.bind (run row12112Orientation.signs 16 0xb263b3724210b263b372b3624031b263b372b263b3724391b263936291626132) = box12112_31_gram1035_run0 :=
  box12112_31_gram1035_run0_eq

private def box12112_31_gram1035_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1035_run0 0 0 2 3 (85977247831150) false).map Grid.toRows)
private def box12112_31_gram1035_left : Option (Grid 12) := box12112_31_gram1035_leftRows.map Grid.ofRows
private theorem box12112_31_gram1035_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1035_run0 0 0 2 3 (85977247831150) false = box12112_31_gram1035_left := by decide +kernel

private def box12112_31_gram1035_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1035_run0 0 0 2 3 (85977247831150) true).map Grid.toRows)
private def box12112_31_gram1035_right : Option (Grid 12) := box12112_31_gram1035_rightRows.map Grid.ofRows
private theorem box12112_31_gram1035_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1035_run0 0 0 2 3 (85977247831150) true = box12112_31_gram1035_right := by decide +kernel

private def box12112_31_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1035_left.bind (run row12112Orientation.signs 32 0xb194917474b2b172b142b43242514321b980423054ba4296b873b563b263b063b372b362b4329071645142514031652174214321421054ba748372837183b563b263706384535182b372b3629162b062906276326532b4328132613251328032603243212130))).map Grid.toRows)
private def box12112_31_gram1036_run0 : Option (Grid 12) := box12112_31_gram1036_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1036_run0_eq : (box12112_31_gram1035_left.bind (run row12112Orientation.signs 32 0xb194917474b2b172b142b43242514321b980423054ba4296b873b563b263b063b372b362b4329071645142514031652174214321421054ba748372837183b563b263706384535182b372b3629162b062906276326532b4328132613251328032603243212130)) = box12112_31_gram1036_run0 := by decide +kernel

private def box12112_31_gram1036_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1036_run0.bind (run row12112Orientation.signs 19 0xb194917474b2b172b142b43242514321b980423054ba4296b873b563b263b063b372b362b432))).map Grid.toRows)
private def box12112_31_gram1036_run32 : Option (Grid 12) := box12112_31_gram1036_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1036_run32_eq : (box12112_31_gram1036_run0.bind (run row12112Orientation.signs 19 0xb194917474b2b172b142b43242514321b980423054ba4296b873b563b263b063b372b362b432)) = box12112_31_gram1036_run32 := by decide +kernel

private theorem box12112_31_gram1036_run : box12112_31_gram1035_left.bind (run row12112Orientation.signs 51 0xb194917474b2b172b142b43242514321b980423054ba4296b873b563b263b063b372b362b4329071645142514031652174214321421054ba748372837183b563b263706384535182b372b3629162b062906276326532b4328132613251328032603243212130) = box12112_31_gram1036_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xb194917474b2b172b142b43242514321b980423054ba4296b873b563b263b063b372b362b4329071645142514031652174214321421054ba748372837183b563b263706384535182b372b3629162b062906276326532b4328132613251328032603243212130 box12112_31_gram1036_run0_eq (box12112_31_gram1036_run32_eq)

def box12112_31_gram1036 : Tree 12 := .close 51 0xb194917474b2b172b142b43242514321b980423054ba4296b873b563b263b063b372b362b4329071645142514031652174214321421054ba748372837183b563b263706384535182b372b3629162b062906276326532b4328132613251328032603243212130
private theorem box12112_31_gram1036_checked : box12112_31_gram1036.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1035_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1036_run (by decide +kernel)

private def box12112_31_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1035_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_31_gram1037_run0 : Option (Grid 12) := box12112_31_gram1037_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1037_run0_eq : (box12112_31_gram1035_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_31_gram1037_run0 := by decide +kernel

private theorem box12112_31_gram1037_run : box12112_31_gram1035_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_31_gram1037_run0 :=
  box12112_31_gram1037_run0_eq

def box12112_31_gram1037 : Tree 12 := .close 1 0x8032
private theorem box12112_31_gram1037_checked : box12112_31_gram1037.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1035_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1037_run (by decide +kernel)

def box12112_31_gram1035 : Tree 12 := .split 16 0xb263b3724210b263b372b3624031b263b372b263b3724391b263936291626132 2 3 (85977247831150) box12112_31_gram1036 box12112_31_gram1037
private theorem box12112_31_gram1035_checked : box12112_31_gram1035.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1031_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1035_run box12112_31_gram1035_left_eq box12112_31_gram1035_right_eq box12112_31_gram1036_checked box12112_31_gram1037_checked

def box12112_31_gram1031 : Tree 12 := .split 2 0x92717285 3 6 (104251351509759) box12112_31_gram1032 box12112_31_gram1035
private theorem box12112_31_gram1031_checked : box12112_31_gram1031.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1029_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1031_run box12112_31_gram1031_left_eq box12112_31_gram1031_right_eq box12112_31_gram1032_checked box12112_31_gram1035_checked

def box12112_31_gram1029 : Tree 12 := .split 8 0x75215132512072835063653260322130 2 8 (-132884738952890) box12112_31_gram1030 box12112_31_gram1031
private theorem box12112_31_gram1029_checked : box12112_31_gram1029.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1028_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1029_run box12112_31_gram1029_left_eq box12112_31_gram1029_right_eq box12112_31_gram1030_checked box12112_31_gram1031_checked

private def box12112_31_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1028_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_31_gram1038_run0 : Option (Grid 12) := box12112_31_gram1038_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1038_run0_eq : (box12112_31_gram1028_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_31_gram1038_run0 := by decide +kernel

private theorem box12112_31_gram1038_run : box12112_31_gram1028_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_31_gram1038_run0 :=
  box12112_31_gram1038_run0_eq

def box12112_31_gram1038 : Tree 12 := .close 1 0x8032
private theorem box12112_31_gram1038_checked : box12112_31_gram1038.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1028_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1038_run (by decide +kernel)

def box12112_31_gram1028 : Tree 12 := .split 1 0x6582 2 3 (94284358141832) box12112_31_gram1029 box12112_31_gram1038
private theorem box12112_31_gram1028_checked : box12112_31_gram1028.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1016_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1028_run box12112_31_gram1028_left_eq box12112_31_gram1028_right_eq box12112_31_gram1029_checked box12112_31_gram1038_checked

def box12112_31_gram1016 : Tree 12 := .split 0 0x0 3 6 (92534961938684) box12112_31_gram1017 box12112_31_gram1028
private theorem box12112_31_gram1016_checked : box12112_31_gram1016.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1002_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1016_run box12112_31_gram1016_left_eq box12112_31_gram1016_right_eq box12112_31_gram1017_checked box12112_31_gram1028_checked

def box12112_31_gram1002 : Tree 12 := .split 10 0x8231213061203210728342538132603282312130 3 6 (69102182796533) box12112_31_gram1003 box12112_31_gram1016
theorem box12112_31_gram1002_checked : box12112_31_gram1002.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram740_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1002_run box12112_31_gram1002_left_eq box12112_31_gram1002_right_eq box12112_31_gram1003_checked box12112_31_gram1016_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
