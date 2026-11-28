module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

/-! # Gram checks for row 12112 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_10_gram62_run : box12112_10_gram61_left.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram61_left :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram61_left

private def box12112_10_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram61_left 0 0 2 8 (-159110724029404) false).map Grid.toRows)
private def box12112_10_gram62_left : Option (Grid 12) := box12112_10_gram62_leftRows.map Grid.ofRows
private theorem box12112_10_gram62_left_eq : splitChild? row12112Orientation.signs box12112_10_gram61_left 0 0 2 8 (-159110724029404) false = box12112_10_gram62_left := by decide +kernel

private def box12112_10_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram61_left 0 0 2 8 (-159110724029404) true).map Grid.toRows)
private def box12112_10_gram62_right : Option (Grid 12) := box12112_10_gram62_rightRows.map Grid.ofRows
private theorem box12112_10_gram62_right_eq : splitChild? row12112Orientation.signs box12112_10_gram61_left 0 0 2 8 (-159110724029404) true = box12112_10_gram62_right := by decide +kernel

private theorem box12112_10_gram63_run : box12112_10_gram62_left.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram62_left :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram62_left

private def box12112_10_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram62_left 0 0 2 3 (47817726452701) false).map Grid.toRows)
private def box12112_10_gram63_left : Option (Grid 12) := box12112_10_gram63_leftRows.map Grid.ofRows
private theorem box12112_10_gram63_left_eq : splitChild? row12112Orientation.signs box12112_10_gram62_left 0 0 2 3 (47817726452701) false = box12112_10_gram63_left := by decide +kernel

private def box12112_10_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram62_left 0 0 2 3 (47817726452701) true).map Grid.toRows)
private def box12112_10_gram63_right : Option (Grid 12) := box12112_10_gram63_rightRows.map Grid.ofRows
private theorem box12112_10_gram63_right_eq : splitChild? row12112Orientation.signs box12112_10_gram62_left 0 0 2 3 (47817726452701) true = box12112_10_gram63_right := by decide +kernel

private def box12112_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram63_left.bind (run row12112Orientation.signs 4 0x7283863260322130))).map Grid.toRows)
private def box12112_10_gram64_run0 : Option (Grid 12) := box12112_10_gram64_run0Rows.map Grid.ofRows
private theorem box12112_10_gram64_run0_eq : (box12112_10_gram63_left.bind (run row12112Orientation.signs 4 0x7283863260322130)) = box12112_10_gram64_run0 := by decide +kernel

private theorem box12112_10_gram64_run : box12112_10_gram63_left.bind (run row12112Orientation.signs 4 0x7283863260322130) = box12112_10_gram64_run0 :=
  box12112_10_gram64_run0_eq

private def box12112_10_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram64_run0 0 0 3 6 (-58657111847735) false).map Grid.toRows)
private def box12112_10_gram64_left : Option (Grid 12) := box12112_10_gram64_leftRows.map Grid.ofRows
private theorem box12112_10_gram64_left_eq : splitChild? row12112Orientation.signs box12112_10_gram64_run0 0 0 3 6 (-58657111847735) false = box12112_10_gram64_left := by decide +kernel

private def box12112_10_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram64_run0 0 0 3 6 (-58657111847735) true).map Grid.toRows)
private def box12112_10_gram64_right : Option (Grid 12) := box12112_10_gram64_rightRows.map Grid.ofRows
private theorem box12112_10_gram64_right_eq : splitChild? row12112Orientation.signs box12112_10_gram64_run0 0 0 3 6 (-58657111847735) true = box12112_10_gram64_right := by decide +kernel

private def box12112_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram64_left.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_10_gram65_run0 : Option (Grid 12) := box12112_10_gram65_run0Rows.map Grid.ofRows
private theorem box12112_10_gram65_run0_eq : (box12112_10_gram64_left.bind (run row12112Orientation.signs 1 0x8632)) = box12112_10_gram65_run0 := by decide +kernel

private theorem box12112_10_gram65_run : box12112_10_gram64_left.bind (run row12112Orientation.signs 1 0x8632) = box12112_10_gram65_run0 :=
  box12112_10_gram65_run0_eq

private def box12112_10_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram65_run0 0 0 2 8 (-179557149534711) false).map Grid.toRows)
private def box12112_10_gram65_left : Option (Grid 12) := box12112_10_gram65_leftRows.map Grid.ofRows
private theorem box12112_10_gram65_left_eq : splitChild? row12112Orientation.signs box12112_10_gram65_run0 0 0 2 8 (-179557149534711) false = box12112_10_gram65_left := by decide +kernel

private def box12112_10_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram65_run0 0 0 2 8 (-179557149534711) true).map Grid.toRows)
private def box12112_10_gram65_right : Option (Grid 12) := box12112_10_gram65_rightRows.map Grid.ofRows
private theorem box12112_10_gram65_right_eq : splitChild? row12112Orientation.signs box12112_10_gram65_run0 0 0 2 8 (-179557149534711) true = box12112_10_gram65_right := by decide +kernel

private def box12112_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram65_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_10_gram66_run0 : Option (Grid 12) := box12112_10_gram66_run0Rows.map Grid.ofRows
private theorem box12112_10_gram66_run0_eq : (box12112_10_gram65_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_10_gram66_run0 := by decide +kernel

private theorem box12112_10_gram66_run : box12112_10_gram65_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_10_gram66_run0 :=
  box12112_10_gram66_run0_eq

def box12112_10_gram66 : Tree 12 := .close 1 0x8120
private theorem box12112_10_gram66_checked : box12112_10_gram66.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram65_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram66_run (by decide +kernel)

private def box12112_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram65_right.bind (run row12112Orientation.signs 17 0x63959365659395635396936565939582927693657683958265329271928686737263))).map Grid.toRows)
private def box12112_10_gram67_run0 : Option (Grid 12) := box12112_10_gram67_run0Rows.map Grid.ofRows
private theorem box12112_10_gram67_run0_eq : (box12112_10_gram65_right.bind (run row12112Orientation.signs 17 0x63959365659395635396936565939582927693657683958265329271928686737263)) = box12112_10_gram67_run0 := by decide +kernel

private theorem box12112_10_gram67_run : box12112_10_gram65_right.bind (run row12112Orientation.signs 17 0x63959365659395635396936565939582927693657683958265329271928686737263) = box12112_10_gram67_run0 :=
  box12112_10_gram67_run0_eq

def box12112_10_gram67 : Tree 12 := .close 17 0x63959365659395635396936565939582927693657683958265329271928686737263
private theorem box12112_10_gram67_checked : box12112_10_gram67.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram65_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram67_run (by decide +kernel)

def box12112_10_gram65 : Tree 12 := .split 1 0x8632 2 8 (-179557149534711) box12112_10_gram66 box12112_10_gram67
private theorem box12112_10_gram65_checked : box12112_10_gram65.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram64_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram65_run box12112_10_gram65_left_eq box12112_10_gram65_right_eq box12112_10_gram66_checked box12112_10_gram67_checked

private def box12112_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram64_right.bind (run row12112Orientation.signs 5 0x75637683726365326130))).map Grid.toRows)
private def box12112_10_gram68_run0 : Option (Grid 12) := box12112_10_gram68_run0Rows.map Grid.ofRows
private theorem box12112_10_gram68_run0_eq : (box12112_10_gram64_right.bind (run row12112Orientation.signs 5 0x75637683726365326130)) = box12112_10_gram68_run0 := by decide +kernel

private theorem box12112_10_gram68_run : box12112_10_gram64_right.bind (run row12112Orientation.signs 5 0x75637683726365326130) = box12112_10_gram68_run0 :=
  box12112_10_gram68_run0_eq

private def box12112_10_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram68_run0 0 0 2 8 (-182465252328024) false).map Grid.toRows)
private def box12112_10_gram68_left : Option (Grid 12) := box12112_10_gram68_leftRows.map Grid.ofRows
private theorem box12112_10_gram68_left_eq : splitChild? row12112Orientation.signs box12112_10_gram68_run0 0 0 2 8 (-182465252328024) false = box12112_10_gram68_left := by decide +kernel

private def box12112_10_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram68_run0 0 0 2 8 (-182465252328024) true).map Grid.toRows)
private def box12112_10_gram68_right : Option (Grid 12) := box12112_10_gram68_rightRows.map Grid.ofRows
private theorem box12112_10_gram68_right_eq : splitChild? row12112Orientation.signs box12112_10_gram68_run0 0 0 2 8 (-182465252328024) true = box12112_10_gram68_right := by decide +kernel

private def box12112_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram68_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_10_gram69_run0 : Option (Grid 12) := box12112_10_gram69_run0Rows.map Grid.ofRows
private theorem box12112_10_gram69_run0_eq : (box12112_10_gram68_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_10_gram69_run0 := by decide +kernel

private theorem box12112_10_gram69_run : box12112_10_gram68_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_10_gram69_run0 :=
  box12112_10_gram69_run0_eq

def box12112_10_gram69 : Tree 12 := .close 1 0x8120
private theorem box12112_10_gram69_checked : box12112_10_gram69.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram68_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram69_run (by decide +kernel)

private theorem box12112_10_gram70_run : box12112_10_gram68_right.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram68_right :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram68_right

private def box12112_10_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram68_right 0 0 2 3 (33400640345193) false).map Grid.toRows)
private def box12112_10_gram70_left : Option (Grid 12) := box12112_10_gram70_leftRows.map Grid.ofRows
private theorem box12112_10_gram70_left_eq : splitChild? row12112Orientation.signs box12112_10_gram68_right 0 0 2 3 (33400640345193) false = box12112_10_gram70_left := by decide +kernel

private def box12112_10_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram68_right 0 0 2 3 (33400640345193) true).map Grid.toRows)
private def box12112_10_gram70_right : Option (Grid 12) := box12112_10_gram70_rightRows.map Grid.ofRows
private theorem box12112_10_gram70_right_eq : splitChild? row12112Orientation.signs box12112_10_gram68_right 0 0 2 3 (33400640345193) true = box12112_10_gram70_right := by decide +kernel

private def box12112_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram70_left.bind (run row12112Orientation.signs 10 0x7285753271329271728575327285728375322130))).map Grid.toRows)
private def box12112_10_gram71_run0 : Option (Grid 12) := box12112_10_gram71_run0Rows.map Grid.ofRows
private theorem box12112_10_gram71_run0_eq : (box12112_10_gram70_left.bind (run row12112Orientation.signs 10 0x7285753271329271728575327285728375322130)) = box12112_10_gram71_run0 := by decide +kernel

private theorem box12112_10_gram71_run : box12112_10_gram70_left.bind (run row12112Orientation.signs 10 0x7285753271329271728575327285728375322130) = box12112_10_gram71_run0 :=
  box12112_10_gram71_run0_eq

private def box12112_10_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram71_run0 0 0 3 6 (-46635434917082) false).map Grid.toRows)
private def box12112_10_gram71_left : Option (Grid 12) := box12112_10_gram71_leftRows.map Grid.ofRows
private theorem box12112_10_gram71_left_eq : splitChild? row12112Orientation.signs box12112_10_gram71_run0 0 0 3 6 (-46635434917082) false = box12112_10_gram71_left := by decide +kernel

private def box12112_10_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram71_run0 0 0 3 6 (-46635434917082) true).map Grid.toRows)
private def box12112_10_gram71_right : Option (Grid 12) := box12112_10_gram71_rightRows.map Grid.ofRows
private theorem box12112_10_gram71_right_eq : splitChild? row12112Orientation.signs box12112_10_gram71_run0 0 0 3 6 (-46635434917082) true = box12112_10_gram71_right := by decide +kernel

private def box12112_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram71_left.bind (run row12112Orientation.signs 12 0x928595639365958292719276917292867683867386326532))).map Grid.toRows)
private def box12112_10_gram72_run0 : Option (Grid 12) := box12112_10_gram72_run0Rows.map Grid.ofRows
private theorem box12112_10_gram72_run0_eq : (box12112_10_gram71_left.bind (run row12112Orientation.signs 12 0x928595639365958292719276917292867683867386326532)) = box12112_10_gram72_run0 := by decide +kernel

private theorem box12112_10_gram72_run : box12112_10_gram71_left.bind (run row12112Orientation.signs 12 0x928595639365958292719276917292867683867386326532) = box12112_10_gram72_run0 :=
  box12112_10_gram72_run0_eq

def box12112_10_gram72 : Tree 12 := .close 12 0x928595639365958292719276917292867683867386326532
private theorem box12112_10_gram72_checked : box12112_10_gram72.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram71_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram72_run (by decide +kernel)

private def box12112_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram71_right.bind (run row12112Orientation.signs 2 0x93626132))).map Grid.toRows)
private def box12112_10_gram73_run0 : Option (Grid 12) := box12112_10_gram73_run0Rows.map Grid.ofRows
private theorem box12112_10_gram73_run0_eq : (box12112_10_gram71_right.bind (run row12112Orientation.signs 2 0x93626132)) = box12112_10_gram73_run0 := by decide +kernel

private theorem box12112_10_gram73_run : box12112_10_gram71_right.bind (run row12112Orientation.signs 2 0x93626132) = box12112_10_gram73_run0 :=
  box12112_10_gram73_run0_eq

private def box12112_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram73_run0 0 0 2 8 (-170787988178714) false).map Grid.toRows)
private def box12112_10_gram73_left : Option (Grid 12) := box12112_10_gram73_leftRows.map Grid.ofRows
private theorem box12112_10_gram73_left_eq : splitChild? row12112Orientation.signs box12112_10_gram73_run0 0 0 2 8 (-170787988178714) false = box12112_10_gram73_left := by decide +kernel

private def box12112_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram73_run0 0 0 2 8 (-170787988178714) true).map Grid.toRows)
private def box12112_10_gram73_right : Option (Grid 12) := box12112_10_gram73_rightRows.map Grid.ofRows
private theorem box12112_10_gram73_right_eq : splitChild? row12112Orientation.signs box12112_10_gram73_run0 0 0 2 8 (-170787988178714) true = box12112_10_gram73_right := by decide +kernel

private def box12112_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram73_left.bind (run row12112Orientation.signs 23 0x31966395936595639163539691769365958265329271976161979276917672857683758372839183538286328132))).map Grid.toRows)
private def box12112_10_gram74_run0 : Option (Grid 12) := box12112_10_gram74_run0Rows.map Grid.ofRows
private theorem box12112_10_gram74_run0_eq : (box12112_10_gram73_left.bind (run row12112Orientation.signs 23 0x31966395936595639163539691769365958265329271976161979276917672857683758372839183538286328132)) = box12112_10_gram74_run0 := by decide +kernel

private theorem box12112_10_gram74_run : box12112_10_gram73_left.bind (run row12112Orientation.signs 23 0x31966395936595639163539691769365958265329271976161979276917672857683758372839183538286328132) = box12112_10_gram74_run0 :=
  box12112_10_gram74_run0_eq

def box12112_10_gram74 : Tree 12 := .close 23 0x31966395936595639163539691769365958265329271976161979276917672857683758372839183538286328132
private theorem box12112_10_gram74_checked : box12112_10_gram74.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram73_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram74_run (by decide +kernel)

private theorem box12112_10_gram75_run : box12112_10_gram73_right.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram73_right :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram73_right

private def box12112_10_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram73_right 0 0 2 3 (26192097291439) false).map Grid.toRows)
private def box12112_10_gram75_left : Option (Grid 12) := box12112_10_gram75_leftRows.map Grid.ofRows
private theorem box12112_10_gram75_left_eq : splitChild? row12112Orientation.signs box12112_10_gram73_right 0 0 2 3 (26192097291439) false = box12112_10_gram75_left := by decide +kernel

private def box12112_10_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram73_right 0 0 2 3 (26192097291439) true).map Grid.toRows)
private def box12112_10_gram75_right : Option (Grid 12) := box12112_10_gram75_rightRows.map Grid.ofRows
private theorem box12112_10_gram75_right_eq : splitChild? row12112Orientation.signs box12112_10_gram73_right 0 0 2 3 (26192097291439) true = box12112_10_gram75_right := by decide +kernel

private def box12112_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram75_left.bind (run row12112Orientation.signs 16 0x3296928686939271936595828632713292719286728391728652863265322130))).map Grid.toRows)
private def box12112_10_gram76_run0 : Option (Grid 12) := box12112_10_gram76_run0Rows.map Grid.ofRows
private theorem box12112_10_gram76_run0_eq : (box12112_10_gram75_left.bind (run row12112Orientation.signs 16 0x3296928686939271936595828632713292719286728391728652863265322130)) = box12112_10_gram76_run0 := by decide +kernel

private theorem box12112_10_gram76_run : box12112_10_gram75_left.bind (run row12112Orientation.signs 16 0x3296928686939271936595828632713292719286728391728652863265322130) = box12112_10_gram76_run0 :=
  box12112_10_gram76_run0_eq

def box12112_10_gram76 : Tree 12 := .close 16 0x3296928686939271936595828632713292719286728391728652863265322130
private theorem box12112_10_gram76_checked : box12112_10_gram76.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram75_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram76_run (by decide +kernel)

private def box12112_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram75_right.bind (run row12112Orientation.signs 9 0x719676839183936286328132613292712130))).map Grid.toRows)
private def box12112_10_gram77_run0 : Option (Grid 12) := box12112_10_gram77_run0Rows.map Grid.ofRows
private theorem box12112_10_gram77_run0_eq : (box12112_10_gram75_right.bind (run row12112Orientation.signs 9 0x719676839183936286328132613292712130)) = box12112_10_gram77_run0 := by decide +kernel

private theorem box12112_10_gram77_run : box12112_10_gram75_right.bind (run row12112Orientation.signs 9 0x719676839183936286328132613292712130) = box12112_10_gram77_run0 :=
  box12112_10_gram77_run0_eq

def box12112_10_gram77 : Tree 12 := .close 9 0x719676839183936286328132613292712130
private theorem box12112_10_gram77_checked : box12112_10_gram77.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram75_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram77_run (by decide +kernel)

def box12112_10_gram75 : Tree 12 := .split 0 0x0 2 3 (26192097291439) box12112_10_gram76 box12112_10_gram77
private theorem box12112_10_gram75_checked : box12112_10_gram75.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram73_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram75_run box12112_10_gram75_left_eq box12112_10_gram75_right_eq box12112_10_gram76_checked box12112_10_gram77_checked

def box12112_10_gram73 : Tree 12 := .split 2 0x93626132 2 8 (-170787988178714) box12112_10_gram74 box12112_10_gram75
private theorem box12112_10_gram73_checked : box12112_10_gram73.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram71_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram73_run box12112_10_gram73_left_eq box12112_10_gram73_right_eq box12112_10_gram74_checked box12112_10_gram75_checked

def box12112_10_gram71 : Tree 12 := .split 10 0x7285753271329271728575327285728375322130 3 6 (-46635434917082) box12112_10_gram72 box12112_10_gram73
private theorem box12112_10_gram71_checked : box12112_10_gram71.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram70_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram71_run box12112_10_gram71_left_eq box12112_10_gram71_right_eq box12112_10_gram72_checked box12112_10_gram73_checked

private def box12112_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram70_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130))).map Grid.toRows)
private def box12112_10_gram78_run0 : Option (Grid 12) := box12112_10_gram78_run0Rows.map Grid.ofRows
private theorem box12112_10_gram78_run0_eq : (box12112_10_gram70_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130)) = box12112_10_gram78_run0 := by decide +kernel

private theorem box12112_10_gram78_run : box12112_10_gram70_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130) = box12112_10_gram78_run0 :=
  box12112_10_gram78_run0_eq

def box12112_10_gram78 : Tree 12 := .close 7 0x8296928692639362863292712130
private theorem box12112_10_gram78_checked : box12112_10_gram78.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram70_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram78_run (by decide +kernel)

def box12112_10_gram70 : Tree 12 := .split 0 0x0 2 3 (33400640345193) box12112_10_gram71 box12112_10_gram78
private theorem box12112_10_gram70_checked : box12112_10_gram70.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram68_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram70_run box12112_10_gram70_left_eq box12112_10_gram70_right_eq box12112_10_gram71_checked box12112_10_gram78_checked

def box12112_10_gram68 : Tree 12 := .split 5 0x75637683726365326130 2 8 (-182465252328024) box12112_10_gram69 box12112_10_gram70
private theorem box12112_10_gram68_checked : box12112_10_gram68.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram64_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram68_run box12112_10_gram68_left_eq box12112_10_gram68_right_eq box12112_10_gram69_checked box12112_10_gram70_checked

def box12112_10_gram64 : Tree 12 := .split 4 0x7283863260322130 3 6 (-58657111847735) box12112_10_gram65 box12112_10_gram68
private theorem box12112_10_gram64_checked : box12112_10_gram64.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram63_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram64_run box12112_10_gram64_left_eq box12112_10_gram64_right_eq box12112_10_gram65_checked box12112_10_gram68_checked

private def box12112_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram63_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_10_gram79_run0 : Option (Grid 12) := box12112_10_gram79_run0Rows.map Grid.ofRows
private theorem box12112_10_gram79_run0_eq : (box12112_10_gram63_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_10_gram79_run0 := by decide +kernel

private theorem box12112_10_gram79_run : box12112_10_gram63_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_10_gram79_run0 :=
  box12112_10_gram79_run0_eq

def box12112_10_gram79 : Tree 12 := .close 1 0x8032
private theorem box12112_10_gram79_checked : box12112_10_gram79.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram63_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram79_run (by decide +kernel)

def box12112_10_gram63 : Tree 12 := .split 0 0x0 2 3 (47817726452701) box12112_10_gram64 box12112_10_gram79
private theorem box12112_10_gram63_checked : box12112_10_gram63.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram62_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram63_run box12112_10_gram63_left_eq box12112_10_gram63_right_eq box12112_10_gram64_checked box12112_10_gram79_checked

private theorem box12112_10_gram80_run : box12112_10_gram62_right.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram62_right :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram62_right

private def box12112_10_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram62_right 0 0 2 3 (48298547019773) false).map Grid.toRows)
private def box12112_10_gram80_left : Option (Grid 12) := box12112_10_gram80_leftRows.map Grid.ofRows
private theorem box12112_10_gram80_left_eq : splitChild? row12112Orientation.signs box12112_10_gram62_right 0 0 2 3 (48298547019773) false = box12112_10_gram80_left := by decide +kernel

private def box12112_10_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram62_right 0 0 2 3 (48298547019773) true).map Grid.toRows)
private def box12112_10_gram80_right : Option (Grid 12) := box12112_10_gram80_rightRows.map Grid.ofRows
private theorem box12112_10_gram80_right_eq : splitChild? row12112Orientation.signs box12112_10_gram62_right 0 0 2 3 (48298547019773) true = box12112_10_gram80_right := by decide +kernel

private def box12112_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram80_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_10_gram81_run0 : Option (Grid 12) := box12112_10_gram81_run0Rows.map Grid.ofRows
private theorem box12112_10_gram81_run0_eq : (box12112_10_gram80_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_10_gram81_run0 := by decide +kernel

private theorem box12112_10_gram81_run : box12112_10_gram80_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_10_gram81_run0 :=
  box12112_10_gram81_run0_eq

private def box12112_10_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram81_run0 0 0 3 6 (-58657111847735) false).map Grid.toRows)
private def box12112_10_gram81_left : Option (Grid 12) := box12112_10_gram81_leftRows.map Grid.ofRows
private theorem box12112_10_gram81_left_eq : splitChild? row12112Orientation.signs box12112_10_gram81_run0 0 0 3 6 (-58657111847735) false = box12112_10_gram81_left := by decide +kernel

private def box12112_10_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram81_run0 0 0 3 6 (-58657111847735) true).map Grid.toRows)
private def box12112_10_gram81_right : Option (Grid 12) := box12112_10_gram81_rightRows.map Grid.ofRows
private theorem box12112_10_gram81_right_eq : splitChild? row12112Orientation.signs box12112_10_gram81_run0 0 0 3 6 (-58657111847735) true = box12112_10_gram81_right := by decide +kernel

private def box12112_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram81_left.bind (run row12112Orientation.signs 2 0x72636532))).map Grid.toRows)
private def box12112_10_gram82_run0 : Option (Grid 12) := box12112_10_gram82_run0Rows.map Grid.ofRows
private theorem box12112_10_gram82_run0_eq : (box12112_10_gram81_left.bind (run row12112Orientation.signs 2 0x72636532)) = box12112_10_gram82_run0 := by decide +kernel

private theorem box12112_10_gram82_run : box12112_10_gram81_left.bind (run row12112Orientation.signs 2 0x72636532) = box12112_10_gram82_run0 :=
  box12112_10_gram82_run0_eq

private def box12112_10_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram82_run0 0 0 2 8 (-135756195730785) false).map Grid.toRows)
private def box12112_10_gram82_left : Option (Grid 12) := box12112_10_gram82_leftRows.map Grid.ofRows
private theorem box12112_10_gram82_left_eq : splitChild? row12112Orientation.signs box12112_10_gram82_run0 0 0 2 8 (-135756195730785) false = box12112_10_gram82_left := by decide +kernel

private def box12112_10_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram82_run0 0 0 2 8 (-135756195730785) true).map Grid.toRows)
private def box12112_10_gram82_right : Option (Grid 12) := box12112_10_gram82_rightRows.map Grid.ofRows
private theorem box12112_10_gram82_right_eq : splitChild? row12112Orientation.signs box12112_10_gram82_run0 0 0 2 8 (-135756195730785) true = box12112_10_gram82_right := by decide +kernel

private def box12112_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram82_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_10_gram83_run0 : Option (Grid 12) := box12112_10_gram83_run0Rows.map Grid.ofRows
private theorem box12112_10_gram83_run0_eq : (box12112_10_gram82_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_10_gram83_run0 := by decide +kernel

private theorem box12112_10_gram83_run : box12112_10_gram82_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_10_gram83_run0 :=
  box12112_10_gram83_run0_eq

private def box12112_10_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram83_run0 0 0 2 3 (33641050628729) false).map Grid.toRows)
private def box12112_10_gram83_left : Option (Grid 12) := box12112_10_gram83_leftRows.map Grid.ofRows
private theorem box12112_10_gram83_left_eq : splitChild? row12112Orientation.signs box12112_10_gram83_run0 0 0 2 3 (33641050628729) false = box12112_10_gram83_left := by decide +kernel

private def box12112_10_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram83_run0 0 0 2 3 (33641050628729) true).map Grid.toRows)
private def box12112_10_gram83_right : Option (Grid 12) := box12112_10_gram83_rightRows.map Grid.ofRows
private theorem box12112_10_gram83_right_eq : splitChild? row12112Orientation.signs box12112_10_gram83_run0 0 0 2 3 (33641050628729) true = box12112_10_gram83_right := by decide +kernel

private def box12112_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram83_left.bind (run row12112Orientation.signs 3 0x958292712130))).map Grid.toRows)
private def box12112_10_gram84_run0 : Option (Grid 12) := box12112_10_gram84_run0Rows.map Grid.ofRows
private theorem box12112_10_gram84_run0_eq : (box12112_10_gram83_left.bind (run row12112Orientation.signs 3 0x958292712130)) = box12112_10_gram84_run0 := by decide +kernel

private theorem box12112_10_gram84_run : box12112_10_gram83_left.bind (run row12112Orientation.signs 3 0x958292712130) = box12112_10_gram84_run0 :=
  box12112_10_gram84_run0_eq

private def box12112_10_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram84_run0 0 0 3 6 (-70678788778389) false).map Grid.toRows)
private def box12112_10_gram84_left : Option (Grid 12) := box12112_10_gram84_leftRows.map Grid.ofRows
private theorem box12112_10_gram84_left_eq : splitChild? row12112Orientation.signs box12112_10_gram84_run0 0 0 3 6 (-70678788778389) false = box12112_10_gram84_left := by decide +kernel

private def box12112_10_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram84_run0 0 0 3 6 (-70678788778389) true).map Grid.toRows)
private def box12112_10_gram84_right : Option (Grid 12) := box12112_10_gram84_rightRows.map Grid.ofRows
private theorem box12112_10_gram84_right_eq : splitChild? row12112Orientation.signs box12112_10_gram84_run0 0 0 3 6 (-70678788778389) true = box12112_10_gram84_right := by decide +kernel

private def box12112_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram84_left.bind (run row12112Orientation.signs 6 0x928686959285956386326532))).map Grid.toRows)
private def box12112_10_gram85_run0 : Option (Grid 12) := box12112_10_gram85_run0Rows.map Grid.ofRows
private theorem box12112_10_gram85_run0_eq : (box12112_10_gram84_left.bind (run row12112Orientation.signs 6 0x928686959285956386326532)) = box12112_10_gram85_run0 := by decide +kernel

private theorem box12112_10_gram85_run : box12112_10_gram84_left.bind (run row12112Orientation.signs 6 0x928686959285956386326532) = box12112_10_gram85_run0 :=
  box12112_10_gram85_run0_eq

def box12112_10_gram85 : Tree 12 := .close 6 0x928686959285956386326532
private theorem box12112_10_gram85_checked : box12112_10_gram85.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram84_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram85_run (by decide +kernel)

private def box12112_10_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram84_right.bind (run row12112Orientation.signs 5 0x82969285956386526532))).map Grid.toRows)
private def box12112_10_gram86_run0 : Option (Grid 12) := box12112_10_gram86_run0Rows.map Grid.ofRows
private theorem box12112_10_gram86_run0_eq : (box12112_10_gram84_right.bind (run row12112Orientation.signs 5 0x82969285956386526532)) = box12112_10_gram86_run0 := by decide +kernel

private theorem box12112_10_gram86_run : box12112_10_gram84_right.bind (run row12112Orientation.signs 5 0x82969285956386526532) = box12112_10_gram86_run0 :=
  box12112_10_gram86_run0_eq

def box12112_10_gram86 : Tree 12 := .close 5 0x82969285956386526532
private theorem box12112_10_gram86_checked : box12112_10_gram86.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram84_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram86_run (by decide +kernel)

def box12112_10_gram84 : Tree 12 := .split 3 0x958292712130 3 6 (-70678788778389) box12112_10_gram85 box12112_10_gram86
private theorem box12112_10_gram84_checked : box12112_10_gram84.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram83_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram84_run box12112_10_gram84_left_eq box12112_10_gram84_right_eq box12112_10_gram85_checked box12112_10_gram86_checked

private def box12112_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram83_right.bind (run row12112Orientation.signs 11 0x92868695928595639582956293628632653292712130))).map Grid.toRows)
private def box12112_10_gram87_run0 : Option (Grid 12) := box12112_10_gram87_run0Rows.map Grid.ofRows
private theorem box12112_10_gram87_run0_eq : (box12112_10_gram83_right.bind (run row12112Orientation.signs 11 0x92868695928595639582956293628632653292712130)) = box12112_10_gram87_run0 := by decide +kernel

private theorem box12112_10_gram87_run : box12112_10_gram83_right.bind (run row12112Orientation.signs 11 0x92868695928595639582956293628632653292712130) = box12112_10_gram87_run0 :=
  box12112_10_gram87_run0_eq

def box12112_10_gram87 : Tree 12 := .close 11 0x92868695928595639582956293628632653292712130
private theorem box12112_10_gram87_checked : box12112_10_gram87.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram83_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram87_run (by decide +kernel)

def box12112_10_gram83 : Tree 12 := .split 1 0x7283 2 3 (33641050628729) box12112_10_gram84 box12112_10_gram87
private theorem box12112_10_gram83_checked : box12112_10_gram83.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram82_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram83_run box12112_10_gram83_left_eq box12112_10_gram83_right_eq box12112_10_gram84_checked box12112_10_gram87_checked

private def box12112_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram82_right.bind (run row12112Orientation.signs 2 0x72838652))).map Grid.toRows)
private def box12112_10_gram88_run0 : Option (Grid 12) := box12112_10_gram88_run0Rows.map Grid.ofRows
private theorem box12112_10_gram88_run0_eq : (box12112_10_gram82_right.bind (run row12112Orientation.signs 2 0x72838652)) = box12112_10_gram88_run0 := by decide +kernel

private theorem box12112_10_gram88_run : box12112_10_gram82_right.bind (run row12112Orientation.signs 2 0x72838652) = box12112_10_gram88_run0 :=
  box12112_10_gram88_run0_eq

private def box12112_10_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram88_run0 0 0 2 3 (33641050628729) false).map Grid.toRows)
private def box12112_10_gram88_left : Option (Grid 12) := box12112_10_gram88_leftRows.map Grid.ofRows
private theorem box12112_10_gram88_left_eq : splitChild? row12112Orientation.signs box12112_10_gram88_run0 0 0 2 3 (33641050628729) false = box12112_10_gram88_left := by decide +kernel

private def box12112_10_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram88_run0 0 0 2 3 (33641050628729) true).map Grid.toRows)
private def box12112_10_gram88_right : Option (Grid 12) := box12112_10_gram88_rightRows.map Grid.ofRows
private theorem box12112_10_gram88_right_eq : splitChild? row12112Orientation.signs box12112_10_gram88_run0 0 0 2 3 (33641050628729) true = box12112_10_gram88_right := by decide +kernel

private def box12112_10_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram88_left.bind (run row12112Orientation.signs 26 0x98628652659882969286928595638692865265989563653265985398928595639582936292859563936265329287728353828632))).map Grid.toRows)
private def box12112_10_gram89_run0 : Option (Grid 12) := box12112_10_gram89_run0Rows.map Grid.ofRows
private theorem box12112_10_gram89_run0_eq : (box12112_10_gram88_left.bind (run row12112Orientation.signs 26 0x98628652659882969286928595638692865265989563653265985398928595639582936292859563936265329287728353828632)) = box12112_10_gram89_run0 := by decide +kernel

private theorem box12112_10_gram89_run : box12112_10_gram88_left.bind (run row12112Orientation.signs 26 0x98628652659882969286928595638692865265989563653265985398928595639582936292859563936265329287728353828632) = box12112_10_gram89_run0 :=
  box12112_10_gram89_run0_eq

def box12112_10_gram89 : Tree 12 := .close 26 0x98628652659882969286928595638692865265989563653265985398928595639582936292859563936265329287728353828632
private theorem box12112_10_gram89_checked : box12112_10_gram89.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram88_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram89_run (by decide +kernel)

private def box12112_10_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram88_right.bind (run row12112Orientation.signs 17 0x82969285956395629362653292719286728391835382936286328132713292712130))).map Grid.toRows)
private def box12112_10_gram90_run0 : Option (Grid 12) := box12112_10_gram90_run0Rows.map Grid.ofRows
private theorem box12112_10_gram90_run0_eq : (box12112_10_gram88_right.bind (run row12112Orientation.signs 17 0x82969285956395629362653292719286728391835382936286328132713292712130)) = box12112_10_gram90_run0 := by decide +kernel

private theorem box12112_10_gram90_run : box12112_10_gram88_right.bind (run row12112Orientation.signs 17 0x82969285956395629362653292719286728391835382936286328132713292712130) = box12112_10_gram90_run0 :=
  box12112_10_gram90_run0_eq

def box12112_10_gram90 : Tree 12 := .close 17 0x82969285956395629362653292719286728391835382936286328132713292712130
private theorem box12112_10_gram90_checked : box12112_10_gram90.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram88_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram90_run (by decide +kernel)

def box12112_10_gram88 : Tree 12 := .split 2 0x72838652 2 3 (33641050628729) box12112_10_gram89 box12112_10_gram90
private theorem box12112_10_gram88_checked : box12112_10_gram88.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram82_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram88_run box12112_10_gram88_left_eq box12112_10_gram88_right_eq box12112_10_gram89_checked box12112_10_gram90_checked

def box12112_10_gram82 : Tree 12 := .split 2 0x72636532 2 8 (-135756195730785) box12112_10_gram83 box12112_10_gram88
private theorem box12112_10_gram82_checked : box12112_10_gram82.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram81_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram82_run box12112_10_gram82_left_eq box12112_10_gram82_right_eq box12112_10_gram83_checked box12112_10_gram88_checked

private def box12112_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram81_right.bind (run row12112Orientation.signs 3 0x726365326130))).map Grid.toRows)
private def box12112_10_gram91_run0 : Option (Grid 12) := box12112_10_gram91_run0Rows.map Grid.ofRows
private theorem box12112_10_gram91_run0_eq : (box12112_10_gram81_right.bind (run row12112Orientation.signs 3 0x726365326130)) = box12112_10_gram91_run0 := by decide +kernel

private theorem box12112_10_gram91_run : box12112_10_gram81_right.bind (run row12112Orientation.signs 3 0x726365326130) = box12112_10_gram91_run0 :=
  box12112_10_gram91_run0_eq

private def box12112_10_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram91_run0 0 0 2 8 (-135756195730785) false).map Grid.toRows)
private def box12112_10_gram91_left : Option (Grid 12) := box12112_10_gram91_leftRows.map Grid.ofRows
private theorem box12112_10_gram91_left_eq : splitChild? row12112Orientation.signs box12112_10_gram91_run0 0 0 2 8 (-135756195730785) false = box12112_10_gram91_left := by decide +kernel

private def box12112_10_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram91_run0 0 0 2 8 (-135756195730785) true).map Grid.toRows)
private def box12112_10_gram91_right : Option (Grid 12) := box12112_10_gram91_rightRows.map Grid.ofRows
private theorem box12112_10_gram91_right_eq : splitChild? row12112Orientation.signs box12112_10_gram91_run0 0 0 2 8 (-135756195730785) true = box12112_10_gram91_right := by decide +kernel

private theorem box12112_10_gram92_run : box12112_10_gram91_left.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram91_left :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram91_left

private def box12112_10_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram91_left 0 0 2 3 (33641050628729) false).map Grid.toRows)
private def box12112_10_gram92_left : Option (Grid 12) := box12112_10_gram92_leftRows.map Grid.ofRows
private theorem box12112_10_gram92_left_eq : splitChild? row12112Orientation.signs box12112_10_gram91_left 0 0 2 3 (33641050628729) false = box12112_10_gram92_left := by decide +kernel

private def box12112_10_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram91_left 0 0 2 3 (33641050628729) true).map Grid.toRows)
private def box12112_10_gram92_right : Option (Grid 12) := box12112_10_gram92_rightRows.map Grid.ofRows
private theorem box12112_10_gram92_right_eq : splitChild? row12112Orientation.signs box12112_10_gram91_left 0 0 2 3 (33641050628729) true = box12112_10_gram92_right := by decide +kernel

private def box12112_10_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram92_left.bind (run row12112Orientation.signs 7 0x9271917272835162865265322130))).map Grid.toRows)
private def box12112_10_gram93_run0 : Option (Grid 12) := box12112_10_gram93_run0Rows.map Grid.ofRows
private theorem box12112_10_gram93_run0_eq : (box12112_10_gram92_left.bind (run row12112Orientation.signs 7 0x9271917272835162865265322130)) = box12112_10_gram93_run0 := by decide +kernel

private theorem box12112_10_gram93_run : box12112_10_gram92_left.bind (run row12112Orientation.signs 7 0x9271917272835162865265322130) = box12112_10_gram93_run0 :=
  box12112_10_gram93_run0_eq

private def box12112_10_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram93_run0 0 0 3 6 (-46635434917082) false).map Grid.toRows)
private def box12112_10_gram93_left : Option (Grid 12) := box12112_10_gram93_leftRows.map Grid.ofRows
private theorem box12112_10_gram93_left_eq : splitChild? row12112Orientation.signs box12112_10_gram93_run0 0 0 3 6 (-46635434917082) false = box12112_10_gram93_left := by decide +kernel

private def box12112_10_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram93_run0 0 0 3 6 (-46635434917082) true).map Grid.toRows)
private def box12112_10_gram93_right : Option (Grid 12) := box12112_10_gram93_rightRows.map Grid.ofRows
private theorem box12112_10_gram93_right_eq : splitChild? row12112Orientation.signs box12112_10_gram93_run0 0 0 3 6 (-46635434917082) true = box12112_10_gram93_right := by decide +kernel

private def box12112_10_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram93_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_10_gram94_run0 : Option (Grid 12) := box12112_10_gram94_run0Rows.map Grid.ofRows
private theorem box12112_10_gram94_run0_eq : (box12112_10_gram93_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_10_gram94_run0 := by decide +kernel

private theorem box12112_10_gram94_run : box12112_10_gram93_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_10_gram94_run0 :=
  box12112_10_gram94_run0_eq

private def box12112_10_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram94_run0 0 0 2 8 (-147433459880095) false).map Grid.toRows)
private def box12112_10_gram94_left : Option (Grid 12) := box12112_10_gram94_leftRows.map Grid.ofRows
private theorem box12112_10_gram94_left_eq : splitChild? row12112Orientation.signs box12112_10_gram94_run0 0 0 2 8 (-147433459880095) false = box12112_10_gram94_left := by decide +kernel

private def box12112_10_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram94_run0 0 0 2 8 (-147433459880095) true).map Grid.toRows)
private def box12112_10_gram94_right : Option (Grid 12) := box12112_10_gram94_rightRows.map Grid.ofRows
private theorem box12112_10_gram94_right_eq : splitChild? row12112Orientation.signs box12112_10_gram94_run0 0 0 2 8 (-147433459880095) true = box12112_10_gram94_right := by decide +kernel

private def box12112_10_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram94_left.bind (run row12112Orientation.signs 6 0x928595639365958292868632))).map Grid.toRows)
private def box12112_10_gram95_run0 : Option (Grid 12) := box12112_10_gram95_run0Rows.map Grid.ofRows
private theorem box12112_10_gram95_run0_eq : (box12112_10_gram94_left.bind (run row12112Orientation.signs 6 0x928595639365958292868632)) = box12112_10_gram95_run0 := by decide +kernel

private theorem box12112_10_gram95_run : box12112_10_gram94_left.bind (run row12112Orientation.signs 6 0x928595639365958292868632) = box12112_10_gram95_run0 :=
  box12112_10_gram95_run0_eq

def box12112_10_gram95 : Tree 12 := .close 6 0x928595639365958292868632
private theorem box12112_10_gram95_checked : box12112_10_gram95.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram94_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram95_run (by decide +kernel)

private def box12112_10_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram94_right.bind (run row12112Orientation.signs 8 0x92869276928576837283956353828632))).map Grid.toRows)
private def box12112_10_gram96_run0 : Option (Grid 12) := box12112_10_gram96_run0Rows.map Grid.ofRows
private theorem box12112_10_gram96_run0_eq : (box12112_10_gram94_right.bind (run row12112Orientation.signs 8 0x92869276928576837283956353828632)) = box12112_10_gram96_run0 := by decide +kernel

private theorem box12112_10_gram96_run : box12112_10_gram94_right.bind (run row12112Orientation.signs 8 0x92869276928576837283956353828632) = box12112_10_gram96_run0 :=
  box12112_10_gram96_run0_eq

def box12112_10_gram96 : Tree 12 := .close 8 0x92869276928576837283956353828632
private theorem box12112_10_gram96_checked : box12112_10_gram96.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram94_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram96_run (by decide +kernel)

def box12112_10_gram94 : Tree 12 := .split 1 0x6532 2 8 (-147433459880095) box12112_10_gram95 box12112_10_gram96
private theorem box12112_10_gram94_checked : box12112_10_gram94.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram93_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram94_run box12112_10_gram94_left_eq box12112_10_gram94_right_eq box12112_10_gram95_checked box12112_10_gram96_checked

private def box12112_10_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram93_right.bind (run row12112Orientation.signs 18 0xb263b372b263b163b372b263b372b263b372b263b3767683863251639362865265326132))).map Grid.toRows)
private def box12112_10_gram97_run0 : Option (Grid 12) := box12112_10_gram97_run0Rows.map Grid.ofRows
private theorem box12112_10_gram97_run0_eq : (box12112_10_gram93_right.bind (run row12112Orientation.signs 18 0xb263b372b263b163b372b263b372b263b372b263b3767683863251639362865265326132)) = box12112_10_gram97_run0 := by decide +kernel

private theorem box12112_10_gram97_run : box12112_10_gram93_right.bind (run row12112Orientation.signs 18 0xb263b372b263b163b372b263b372b263b372b263b3767683863251639362865265326132) = box12112_10_gram97_run0 :=
  box12112_10_gram97_run0_eq

private def box12112_10_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram97_run0 0 0 2 8 (-147433459880095) false).map Grid.toRows)
private def box12112_10_gram97_left : Option (Grid 12) := box12112_10_gram97_leftRows.map Grid.ofRows
private theorem box12112_10_gram97_left_eq : splitChild? row12112Orientation.signs box12112_10_gram97_run0 0 0 2 8 (-147433459880095) false = box12112_10_gram97_left := by decide +kernel

private def box12112_10_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram97_run0 0 0 2 8 (-147433459880095) true).map Grid.toRows)
private def box12112_10_gram97_right : Option (Grid 12) := box12112_10_gram97_rightRows.map Grid.ofRows
private theorem box12112_10_gram97_right_eq : splitChild? row12112Orientation.signs box12112_10_gram97_run0 0 0 2 8 (-147433459880095) true = box12112_10_gram97_right := by decide +kernel

private def box12112_10_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram97_left.bind (run row12112Orientation.signs 2 0xb263b372))).map Grid.toRows)
private def box12112_10_gram98_run0 : Option (Grid 12) := box12112_10_gram98_run0Rows.map Grid.ofRows
private theorem box12112_10_gram98_run0_eq : (box12112_10_gram97_left.bind (run row12112Orientation.signs 2 0xb263b372)) = box12112_10_gram98_run0 := by decide +kernel

private theorem box12112_10_gram98_run : box12112_10_gram97_left.bind (run row12112Orientation.signs 2 0xb263b372) = box12112_10_gram98_run0 :=
  box12112_10_gram98_run0_eq

private def box12112_10_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram98_run0 0 0 2 3 (26312302433207) false).map Grid.toRows)
private def box12112_10_gram98_left : Option (Grid 12) := box12112_10_gram98_leftRows.map Grid.ofRows
private theorem box12112_10_gram98_left_eq : splitChild? row12112Orientation.signs box12112_10_gram98_run0 0 0 2 3 (26312302433207) false = box12112_10_gram98_left := by decide +kernel

private def box12112_10_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram98_run0 0 0 2 3 (26312302433207) true).map Grid.toRows)
private def box12112_10_gram98_right : Option (Grid 12) := box12112_10_gram98_rightRows.map Grid.ofRows
private theorem box12112_10_gram98_right_eq : splitChild? row12112Orientation.signs box12112_10_gram98_run0 0 0 2 3 (26312302433207) true = box12112_10_gram98_right := by decide +kernel

private def box12112_10_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram98_left.bind (run row12112Orientation.signs 17 0xb1a5a194b5635163b37291726532b132713292867283b2635382b372863261322130))).map Grid.toRows)
private def box12112_10_gram99_run0 : Option (Grid 12) := box12112_10_gram99_run0Rows.map Grid.ofRows
private theorem box12112_10_gram99_run0_eq : (box12112_10_gram98_left.bind (run row12112Orientation.signs 17 0xb1a5a194b5635163b37291726532b132713292867283b2635382b372863261322130)) = box12112_10_gram99_run0 := by decide +kernel

private theorem box12112_10_gram99_run : box12112_10_gram98_left.bind (run row12112Orientation.signs 17 0xb1a5a194b5635163b37291726532b132713292867283b2635382b372863261322130) = box12112_10_gram99_run0 :=
  box12112_10_gram99_run0_eq

def box12112_10_gram99 : Tree 12 := .close 17 0xb1a5a194b5635163b37291726532b132713292867283b2635382b372863261322130
private theorem box12112_10_gram99_checked : box12112_10_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram98_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram99_run (by decide +kernel)

private def box12112_10_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram98_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130))).map Grid.toRows)
private def box12112_10_gram100_run0 : Option (Grid 12) := box12112_10_gram100_run0Rows.map Grid.ofRows
private theorem box12112_10_gram100_run0_eq : (box12112_10_gram98_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130)) = box12112_10_gram100_run0 := by decide +kernel

private theorem box12112_10_gram100_run : box12112_10_gram98_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130) = box12112_10_gram100_run0 :=
  box12112_10_gram100_run0_eq

def box12112_10_gram100 : Tree 12 := .close 10 0xb1a5a19491839362b532b1328132513292712130
private theorem box12112_10_gram100_checked : box12112_10_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram98_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram100_run (by decide +kernel)

def box12112_10_gram98 : Tree 12 := .split 2 0xb263b372 2 3 (26312302433207) box12112_10_gram99 box12112_10_gram100
private theorem box12112_10_gram98_checked : box12112_10_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram97_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram98_run box12112_10_gram98_left_eq box12112_10_gram98_right_eq box12112_10_gram99_checked box12112_10_gram100_checked

private def box12112_10_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram97_right.bind (run row12112Orientation.signs 17 0x328772969286928576b386939563b37293626532928692837283b2635382b3728632))).map Grid.toRows)
private def box12112_10_gram101_run0 : Option (Grid 12) := box12112_10_gram101_run0Rows.map Grid.ofRows
private theorem box12112_10_gram101_run0_eq : (box12112_10_gram97_right.bind (run row12112Orientation.signs 17 0x328772969286928576b386939563b37293626532928692837283b2635382b3728632)) = box12112_10_gram101_run0 := by decide +kernel

private theorem box12112_10_gram101_run : box12112_10_gram97_right.bind (run row12112Orientation.signs 17 0x328772969286928576b386939563b37293626532928692837283b2635382b3728632) = box12112_10_gram101_run0 :=
  box12112_10_gram101_run0_eq

def box12112_10_gram101 : Tree 12 := .close 17 0x328772969286928576b386939563b37293626532928692837283b2635382b3728632
private theorem box12112_10_gram101_checked : box12112_10_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram97_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram101_run (by decide +kernel)

def box12112_10_gram97 : Tree 12 := .split 18 0xb263b372b263b163b372b263b372b263b372b263b3767683863251639362865265326132 2 8 (-147433459880095) box12112_10_gram98 box12112_10_gram101
private theorem box12112_10_gram97_checked : box12112_10_gram97.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram93_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram97_run box12112_10_gram97_left_eq box12112_10_gram97_right_eq box12112_10_gram98_checked box12112_10_gram101_checked

def box12112_10_gram93 : Tree 12 := .split 7 0x9271917272835162865265322130 3 6 (-46635434917082) box12112_10_gram94 box12112_10_gram97
private theorem box12112_10_gram93_checked : box12112_10_gram93.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram92_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram93_run box12112_10_gram93_left_eq box12112_10_gram93_right_eq box12112_10_gram94_checked box12112_10_gram97_checked

private def box12112_10_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram92_right.bind (run row12112Orientation.signs 6 0x958292717283726386322130))).map Grid.toRows)
private def box12112_10_gram102_run0 : Option (Grid 12) := box12112_10_gram102_run0Rows.map Grid.ofRows
private theorem box12112_10_gram102_run0_eq : (box12112_10_gram92_right.bind (run row12112Orientation.signs 6 0x958292717283726386322130)) = box12112_10_gram102_run0 := by decide +kernel

private theorem box12112_10_gram102_run : box12112_10_gram92_right.bind (run row12112Orientation.signs 6 0x958292717283726386322130) = box12112_10_gram102_run0 :=
  box12112_10_gram102_run0_eq

private def box12112_10_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram102_run0 0 0 3 6 (-46635434917082) false).map Grid.toRows)
private def box12112_10_gram102_left : Option (Grid 12) := box12112_10_gram102_leftRows.map Grid.ofRows
private theorem box12112_10_gram102_left_eq : splitChild? row12112Orientation.signs box12112_10_gram102_run0 0 0 3 6 (-46635434917082) false = box12112_10_gram102_left := by decide +kernel

private def box12112_10_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram102_run0 0 0 3 6 (-46635434917082) true).map Grid.toRows)
private def box12112_10_gram102_right : Option (Grid 12) := box12112_10_gram102_rightRows.map Grid.ofRows
private theorem box12112_10_gram102_right_eq : splitChild? row12112Orientation.signs box12112_10_gram102_run0 0 0 3 6 (-46635434917082) true = box12112_10_gram102_right := by decide +kernel

private def box12112_10_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram102_left.bind (run row12112Orientation.signs 8 0x92868695928595639562936286326532))).map Grid.toRows)
private def box12112_10_gram103_run0 : Option (Grid 12) := box12112_10_gram103_run0Rows.map Grid.ofRows
private theorem box12112_10_gram103_run0_eq : (box12112_10_gram102_left.bind (run row12112Orientation.signs 8 0x92868695928595639562936286326532)) = box12112_10_gram103_run0 := by decide +kernel

private theorem box12112_10_gram103_run : box12112_10_gram102_left.bind (run row12112Orientation.signs 8 0x92868695928595639562936286326532) = box12112_10_gram103_run0 :=
  box12112_10_gram103_run0_eq

def box12112_10_gram103 : Tree 12 := .close 8 0x92868695928595639562936286326532
private theorem box12112_10_gram103_checked : box12112_10_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram102_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram103_run (by decide +kernel)

private def box12112_10_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram102_right.bind (run row12112Orientation.signs 10 0x9862865286328296928595639562926393626532))).map Grid.toRows)
private def box12112_10_gram104_run0 : Option (Grid 12) := box12112_10_gram104_run0Rows.map Grid.ofRows
private theorem box12112_10_gram104_run0_eq : (box12112_10_gram102_right.bind (run row12112Orientation.signs 10 0x9862865286328296928595639562926393626532)) = box12112_10_gram104_run0 := by decide +kernel

private theorem box12112_10_gram104_run : box12112_10_gram102_right.bind (run row12112Orientation.signs 10 0x9862865286328296928595639562926393626532) = box12112_10_gram104_run0 :=
  box12112_10_gram104_run0_eq

def box12112_10_gram104 : Tree 12 := .close 10 0x9862865286328296928595639562926393626532
private theorem box12112_10_gram104_checked : box12112_10_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram102_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram104_run (by decide +kernel)

def box12112_10_gram102 : Tree 12 := .split 6 0x958292717283726386322130 3 6 (-46635434917082) box12112_10_gram103 box12112_10_gram104
private theorem box12112_10_gram102_checked : box12112_10_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram92_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram102_run box12112_10_gram102_left_eq box12112_10_gram102_right_eq box12112_10_gram103_checked box12112_10_gram104_checked

def box12112_10_gram92 : Tree 12 := .split 0 0x0 2 3 (33641050628729) box12112_10_gram93 box12112_10_gram102
private theorem box12112_10_gram92_checked : box12112_10_gram92.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram91_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram92_run box12112_10_gram92_left_eq box12112_10_gram92_right_eq box12112_10_gram93_checked box12112_10_gram102_checked

private def box12112_10_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram91_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_10_gram105_run0 : Option (Grid 12) := box12112_10_gram105_run0Rows.map Grid.ofRows
private theorem box12112_10_gram105_run0_eq : (box12112_10_gram91_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_10_gram105_run0 := by decide +kernel

private theorem box12112_10_gram105_run : box12112_10_gram91_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_10_gram105_run0 :=
  box12112_10_gram105_run0_eq

private def box12112_10_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram105_run0 0 0 2 3 (33641050628729) false).map Grid.toRows)
private def box12112_10_gram105_left : Option (Grid 12) := box12112_10_gram105_leftRows.map Grid.ofRows
private theorem box12112_10_gram105_left_eq : splitChild? row12112Orientation.signs box12112_10_gram105_run0 0 0 2 3 (33641050628729) false = box12112_10_gram105_left := by decide +kernel

private def box12112_10_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram105_run0 0 0 2 3 (33641050628729) true).map Grid.toRows)
private def box12112_10_gram105_right : Option (Grid 12) := box12112_10_gram105_rightRows.map Grid.ofRows
private theorem box12112_10_gram105_right_eq : splitChild? row12112Orientation.signs box12112_10_gram105_run0 0 0 2 3 (33641050628729) true = box12112_10_gram105_right := by decide +kernel

private def box12112_10_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram105_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b132513254bab3874296b4536453b832b532431054bab387b873b263b832b532b43240314310b387b873b263b372b83240314296b2639263b37243819283b263b37293626532813242109286b276b165768372838163516353825162863261322130))).map Grid.toRows)
private def box12112_10_gram106_run0 : Option (Grid 12) := box12112_10_gram106_run0Rows.map Grid.ofRows
private theorem box12112_10_gram106_run0_eq : (box12112_10_gram105_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b132513254bab3874296b4536453b832b532431054bab387b873b263b832b532b43240314310b387b873b263b372b83240314296b2639263b37243819283b263b37293626532813242109286b276b165768372838163516353825162863261322130)) = box12112_10_gram106_run0 := by decide +kernel

private def box12112_10_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram106_run0.bind (run row12112Orientation.signs 20 0xb1a4a154b432b132513254bab3874296b4536453b832b532431054bab387b873b263b832b532b432))).map Grid.toRows)
private def box12112_10_gram106_run32 : Option (Grid 12) := box12112_10_gram106_run32Rows.map Grid.ofRows
private theorem box12112_10_gram106_run32_eq : (box12112_10_gram106_run0.bind (run row12112Orientation.signs 20 0xb1a4a154b432b132513254bab3874296b4536453b832b532431054bab387b873b263b832b532b432)) = box12112_10_gram106_run32 := by decide +kernel

private theorem box12112_10_gram106_run : box12112_10_gram105_left.bind (run row12112Orientation.signs 52 0xb1a4a154b432b132513254bab3874296b4536453b832b532431054bab387b873b263b832b532b43240314310b387b873b263b372b83240314296b2639263b37243819283b263b37293626532813242109286b276b165768372838163516353825162863261322130) = box12112_10_gram106_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xb1a4a154b432b132513254bab3874296b4536453b832b532431054bab387b873b263b832b532b43240314310b387b873b263b372b83240314296b2639263b37243819283b263b37293626532813242109286b276b165768372838163516353825162863261322130 box12112_10_gram106_run0_eq (box12112_10_gram106_run32_eq)

def box12112_10_gram106 : Tree 12 := .close 52 0xb1a4a154b432b132513254bab3874296b4536453b832b532431054bab387b873b263b832b532b43240314310b387b873b263b372b83240314296b2639263b37243819283b263b37293626532813242109286b276b165768372838163516353825162863261322130
private theorem box12112_10_gram106_checked : box12112_10_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram105_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram106_run (by decide +kernel)

private def box12112_10_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram105_right.bind (run row12112Orientation.signs 7 0x9271728381635162863261322130))).map Grid.toRows)
private def box12112_10_gram107_run0 : Option (Grid 12) := box12112_10_gram107_run0Rows.map Grid.ofRows
private theorem box12112_10_gram107_run0_eq : (box12112_10_gram105_right.bind (run row12112Orientation.signs 7 0x9271728381635162863261322130)) = box12112_10_gram107_run0 := by decide +kernel

private theorem box12112_10_gram107_run : box12112_10_gram105_right.bind (run row12112Orientation.signs 7 0x9271728381635162863261322130) = box12112_10_gram107_run0 :=
  box12112_10_gram107_run0_eq

private def box12112_10_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram107_run0 0 0 3 6 (-46635434917082) false).map Grid.toRows)
private def box12112_10_gram107_left : Option (Grid 12) := box12112_10_gram107_leftRows.map Grid.ofRows
private theorem box12112_10_gram107_left_eq : splitChild? row12112Orientation.signs box12112_10_gram107_run0 0 0 3 6 (-46635434917082) false = box12112_10_gram107_left := by decide +kernel

private def box12112_10_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram107_run0 0 0 3 6 (-46635434917082) true).map Grid.toRows)
private def box12112_10_gram107_right : Option (Grid 12) := box12112_10_gram107_rightRows.map Grid.ofRows
private theorem box12112_10_gram107_right_eq : splitChild? row12112Orientation.signs box12112_10_gram107_run0 0 0 3 6 (-46635434917082) true = box12112_10_gram107_right := by decide +kernel

private def box12112_10_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram107_left.bind (run row12112Orientation.signs 17 0x92869276928576838692956286526598928595639582936292869263936286326532))).map Grid.toRows)
private def box12112_10_gram108_run0 : Option (Grid 12) := box12112_10_gram108_run0Rows.map Grid.ofRows
private theorem box12112_10_gram108_run0_eq : (box12112_10_gram107_left.bind (run row12112Orientation.signs 17 0x92869276928576838692956286526598928595639582936292869263936286326532)) = box12112_10_gram108_run0 := by decide +kernel

private theorem box12112_10_gram108_run : box12112_10_gram107_left.bind (run row12112Orientation.signs 17 0x92869276928576838692956286526598928595639582936292869263936286326532) = box12112_10_gram108_run0 :=
  box12112_10_gram108_run0_eq

def box12112_10_gram108 : Tree 12 := .close 17 0x92869276928576838692956286526598928595639582936292869263936286326532
private theorem box12112_10_gram108_checked : box12112_10_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram107_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram108_run (by decide +kernel)

private def box12112_10_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram107_right.bind (run row12112Orientation.signs 32 0xa8b5a28576b3b8738673b2638063b372b832b53276b3b263b372b263b372b263b063b372a0525132503253989563b2639582b3729562b276b1657683926350639362863265326032))).map Grid.toRows)
private def box12112_10_gram109_run0 : Option (Grid 12) := box12112_10_gram109_run0Rows.map Grid.ofRows
private theorem box12112_10_gram109_run0_eq : (box12112_10_gram107_right.bind (run row12112Orientation.signs 32 0xa8b5a28576b3b8738673b2638063b372b832b53276b3b263b372b263b372b263b063b372a0525132503253989563b2639582b3729562b276b1657683926350639362863265326032)) = box12112_10_gram109_run0 := by decide +kernel

private def box12112_10_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram109_run0.bind (run row12112Orientation.signs 4 0xa8b5a28576b3b873))).map Grid.toRows)
private def box12112_10_gram109_run32 : Option (Grid 12) := box12112_10_gram109_run32Rows.map Grid.ofRows
private theorem box12112_10_gram109_run32_eq : (box12112_10_gram109_run0.bind (run row12112Orientation.signs 4 0xa8b5a28576b3b873)) = box12112_10_gram109_run32 := by decide +kernel

private theorem box12112_10_gram109_run : box12112_10_gram107_right.bind (run row12112Orientation.signs 36 0xa8b5a28576b3b8738673b2638063b372b832b53276b3b263b372b263b372b263b063b372a0525132503253989563b2639582b3729562b276b1657683926350639362863265326032) = box12112_10_gram109_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xa8b5a28576b3b8738673b2638063b372b832b53276b3b263b372b263b372b263b063b372a0525132503253989563b2639582b3729562b276b1657683926350639362863265326032 box12112_10_gram109_run0_eq (box12112_10_gram109_run32_eq)

private def box12112_10_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram109_run32 0 0 2 8 (-124078931581475) false).map Grid.toRows)
private def box12112_10_gram109_left : Option (Grid 12) := box12112_10_gram109_leftRows.map Grid.ofRows
private theorem box12112_10_gram109_left_eq : splitChild? row12112Orientation.signs box12112_10_gram109_run32 0 0 2 8 (-124078931581475) false = box12112_10_gram109_left := by decide +kernel

private def box12112_10_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram109_run32 0 0 2 8 (-124078931581475) true).map Grid.toRows)
private def box12112_10_gram109_right : Option (Grid 12) := box12112_10_gram109_rightRows.map Grid.ofRows
private theorem box12112_10_gram109_right_eq : splitChild? row12112Orientation.signs box12112_10_gram109_run32 0 0 2 8 (-124078931581475) true = box12112_10_gram109_right := by decide +kernel

private def box12112_10_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram109_left.bind (run row12112Orientation.signs 11 0xb194b963b972b372b1729172b9627296928672838632))).map Grid.toRows)
private def box12112_10_gram110_run0 : Option (Grid 12) := box12112_10_gram110_run0Rows.map Grid.ofRows
private theorem box12112_10_gram110_run0_eq : (box12112_10_gram109_left.bind (run row12112Orientation.signs 11 0xb194b963b972b372b1729172b9627296928672838632)) = box12112_10_gram110_run0 := by decide +kernel

private theorem box12112_10_gram110_run : box12112_10_gram109_left.bind (run row12112Orientation.signs 11 0xb194b963b972b372b1729172b9627296928672838632) = box12112_10_gram110_run0 :=
  box12112_10_gram110_run0_eq

def box12112_10_gram110 : Tree 12 := .close 11 0xb194b963b972b372b1729172b9627296928672838632
private theorem box12112_10_gram110_checked : box12112_10_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram109_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram110_run (by decide +kernel)

private def box12112_10_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram109_right.bind (run row12112Orientation.signs 32 0xb194b983b873b4a2b9629362b132a2b142b14251a15051baa0b8b38754969286a8b5b1a5a194b8738673b56365825382a182918251825082b372b8328632b1328132b0328032))).map Grid.toRows)
private def box12112_10_gram111_run0 : Option (Grid 12) := box12112_10_gram111_run0Rows.map Grid.ofRows
private theorem box12112_10_gram111_run0_eq : (box12112_10_gram109_right.bind (run row12112Orientation.signs 32 0xb194b983b873b4a2b9629362b132a2b142b14251a15051baa0b8b38754969286a8b5b1a5a194b8738673b56365825382a182918251825082b372b8328632b1328132b0328032)) = box12112_10_gram111_run0 := by decide +kernel

private def box12112_10_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram111_run0.bind (run row12112Orientation.signs 3 0xb194b983b873))).map Grid.toRows)
private def box12112_10_gram111_run32 : Option (Grid 12) := box12112_10_gram111_run32Rows.map Grid.ofRows
private theorem box12112_10_gram111_run32_eq : (box12112_10_gram111_run0.bind (run row12112Orientation.signs 3 0xb194b983b873)) = box12112_10_gram111_run32 := by decide +kernel

private theorem box12112_10_gram111_run : box12112_10_gram109_right.bind (run row12112Orientation.signs 35 0xb194b983b873b4a2b9629362b132a2b142b14251a15051baa0b8b38754969286a8b5b1a5a194b8738673b56365825382a182918251825082b372b8328632b1328132b0328032) = box12112_10_gram111_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb194b983b873b4a2b9629362b132a2b142b14251a15051baa0b8b38754969286a8b5b1a5a194b8738673b56365825382a182918251825082b372b8328632b1328132b0328032 box12112_10_gram111_run0_eq (box12112_10_gram111_run32_eq)

def box12112_10_gram111 : Tree 12 := .close 35 0xb194b983b873b4a2b9629362b132a2b142b14251a15051baa0b8b38754969286a8b5b1a5a194b8738673b56365825382a182918251825082b372b8328632b1328132b0328032
private theorem box12112_10_gram111_checked : box12112_10_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram109_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram111_run (by decide +kernel)

def box12112_10_gram109 : Tree 12 := .split 36 0xa8b5a28576b3b8738673b2638063b372b832b53276b3b263b372b263b372b263b063b372a0525132503253989563b2639582b3729562b276b1657683926350639362863265326032 2 8 (-124078931581475) box12112_10_gram110 box12112_10_gram111
private theorem box12112_10_gram109_checked : box12112_10_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram107_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram109_run box12112_10_gram109_left_eq box12112_10_gram109_right_eq box12112_10_gram110_checked box12112_10_gram111_checked

def box12112_10_gram107 : Tree 12 := .split 7 0x9271728381635162863261322130 3 6 (-46635434917082) box12112_10_gram108 box12112_10_gram109
private theorem box12112_10_gram107_checked : box12112_10_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram105_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram107_run box12112_10_gram107_left_eq box12112_10_gram107_right_eq box12112_10_gram108_checked box12112_10_gram109_checked

def box12112_10_gram105 : Tree 12 := .split 1 0x8652 2 3 (33641050628729) box12112_10_gram106 box12112_10_gram107
private theorem box12112_10_gram105_checked : box12112_10_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram91_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram105_run box12112_10_gram105_left_eq box12112_10_gram105_right_eq box12112_10_gram106_checked box12112_10_gram107_checked

def box12112_10_gram91 : Tree 12 := .split 3 0x726365326130 2 8 (-135756195730785) box12112_10_gram92 box12112_10_gram105
private theorem box12112_10_gram91_checked : box12112_10_gram91.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram81_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram91_run box12112_10_gram91_left_eq box12112_10_gram91_right_eq box12112_10_gram92_checked box12112_10_gram105_checked

def box12112_10_gram81 : Tree 12 := .split 1 0x6032 3 6 (-58657111847735) box12112_10_gram82 box12112_10_gram91
private theorem box12112_10_gram81_checked : box12112_10_gram81.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram80_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram81_run box12112_10_gram81_left_eq box12112_10_gram81_right_eq box12112_10_gram82_checked box12112_10_gram91_checked

private def box12112_10_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram80_right.bind (run row12112Orientation.signs 5 0x92719172728372632130))).map Grid.toRows)
private def box12112_10_gram112_run0 : Option (Grid 12) := box12112_10_gram112_run0Rows.map Grid.ofRows
private theorem box12112_10_gram112_run0_eq : (box12112_10_gram80_right.bind (run row12112Orientation.signs 5 0x92719172728372632130)) = box12112_10_gram112_run0 := by decide +kernel

private theorem box12112_10_gram112_run : box12112_10_gram80_right.bind (run row12112Orientation.signs 5 0x92719172728372632130) = box12112_10_gram112_run0 :=
  box12112_10_gram112_run0_eq

private def box12112_10_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram112_run0 0 0 3 6 (-58657111847735) false).map Grid.toRows)
private def box12112_10_gram112_left : Option (Grid 12) := box12112_10_gram112_leftRows.map Grid.ofRows
private theorem box12112_10_gram112_left_eq : splitChild? row12112Orientation.signs box12112_10_gram112_run0 0 0 3 6 (-58657111847735) false = box12112_10_gram112_left := by decide +kernel

private def box12112_10_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram112_run0 0 0 3 6 (-58657111847735) true).map Grid.toRows)
private def box12112_10_gram112_right : Option (Grid 12) := box12112_10_gram112_rightRows.map Grid.ofRows
private theorem box12112_10_gram112_right_eq : splitChild? row12112Orientation.signs box12112_10_gram112_run0 0 0 3 6 (-58657111847735) true = box12112_10_gram112_right := by decide +kernel

private def box12112_10_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram112_left.bind (run row12112Orientation.signs 18 0x928592659563958265826598829695628632927182967283863282968673936286326532))).map Grid.toRows)
private def box12112_10_gram113_run0 : Option (Grid 12) := box12112_10_gram113_run0Rows.map Grid.ofRows
private theorem box12112_10_gram113_run0_eq : (box12112_10_gram112_left.bind (run row12112Orientation.signs 18 0x928592659563958265826598829695628632927182967283863282968673936286326532)) = box12112_10_gram113_run0 := by decide +kernel

private theorem box12112_10_gram113_run : box12112_10_gram112_left.bind (run row12112Orientation.signs 18 0x928592659563958265826598829695628632927182967283863282968673936286326532) = box12112_10_gram113_run0 :=
  box12112_10_gram113_run0_eq

def box12112_10_gram113 : Tree 12 := .close 18 0x928592659563958265826598829695628632927182967283863282968673936286326532
private theorem box12112_10_gram113_checked : box12112_10_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram112_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram113_run (by decide +kernel)

private def box12112_10_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram112_right.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_10_gram114_run0 : Option (Grid 12) := box12112_10_gram114_run0Rows.map Grid.ofRows
private theorem box12112_10_gram114_run0_eq : (box12112_10_gram112_right.bind (run row12112Orientation.signs 1 0x8673)) = box12112_10_gram114_run0 := by decide +kernel

private theorem box12112_10_gram114_run : box12112_10_gram112_right.bind (run row12112Orientation.signs 1 0x8673) = box12112_10_gram114_run0 :=
  box12112_10_gram114_run0_eq

private def box12112_10_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram114_run0 0 0 2 8 (-135756195730785) false).map Grid.toRows)
private def box12112_10_gram114_left : Option (Grid 12) := box12112_10_gram114_leftRows.map Grid.ofRows
private theorem box12112_10_gram114_left_eq : splitChild? row12112Orientation.signs box12112_10_gram114_run0 0 0 2 8 (-135756195730785) false = box12112_10_gram114_left := by decide +kernel

private def box12112_10_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram114_run0 0 0 2 8 (-135756195730785) true).map Grid.toRows)
private def box12112_10_gram114_right : Option (Grid 12) := box12112_10_gram114_rightRows.map Grid.ofRows
private theorem box12112_10_gram114_right_eq : splitChild? row12112Orientation.signs box12112_10_gram114_run0 0 0 2 8 (-135756195730785) true = box12112_10_gram114_right := by decide +kernel

private def box12112_10_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram114_left.bind (run row12112Orientation.signs 10 0x9286869286329271829672969286768372838632))).map Grid.toRows)
private def box12112_10_gram115_run0 : Option (Grid 12) := box12112_10_gram115_run0Rows.map Grid.ofRows
private theorem box12112_10_gram115_run0_eq : (box12112_10_gram114_left.bind (run row12112Orientation.signs 10 0x9286869286329271829672969286768372838632)) = box12112_10_gram115_run0 := by decide +kernel

private theorem box12112_10_gram115_run : box12112_10_gram114_left.bind (run row12112Orientation.signs 10 0x9286869286329271829672969286768372838632) = box12112_10_gram115_run0 :=
  box12112_10_gram115_run0_eq

def box12112_10_gram115 : Tree 12 := .close 10 0x9286869286329271829672969286768372838632
private theorem box12112_10_gram115_checked : box12112_10_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram114_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram115_run (by decide +kernel)

private theorem box12112_10_gram116_run : box12112_10_gram114_right.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram114_right :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram114_right

private def box12112_10_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram114_right 0 0 2 3 (62956043410817) false).map Grid.toRows)
private def box12112_10_gram116_left : Option (Grid 12) := box12112_10_gram116_leftRows.map Grid.ofRows
private theorem box12112_10_gram116_left_eq : splitChild? row12112Orientation.signs box12112_10_gram114_right 0 0 2 3 (62956043410817) false = box12112_10_gram116_left := by decide +kernel

private def box12112_10_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram114_right 0 0 2 3 (62956043410817) true).map Grid.toRows)
private def box12112_10_gram116_right : Option (Grid 12) := box12112_10_gram116_rightRows.map Grid.ofRows
private theorem box12112_10_gram116_right_eq : splitChild? row12112Orientation.signs box12112_10_gram114_right 0 0 2 3 (62956043410817) true = box12112_10_gram116_right := by decide +kernel

private def box12112_10_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram116_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_10_gram117_run0 : Option (Grid 12) := box12112_10_gram117_run0Rows.map Grid.ofRows
private theorem box12112_10_gram117_run0_eq : (box12112_10_gram116_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_10_gram117_run0 := by decide +kernel

private theorem box12112_10_gram117_run : box12112_10_gram116_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_10_gram117_run0 :=
  box12112_10_gram117_run0_eq

private def box12112_10_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram117_run0 0 0 3 6 (-46635434917082) false).map Grid.toRows)
private def box12112_10_gram117_left : Option (Grid 12) := box12112_10_gram117_leftRows.map Grid.ofRows
private theorem box12112_10_gram117_left_eq : splitChild? row12112Orientation.signs box12112_10_gram117_run0 0 0 3 6 (-46635434917082) false = box12112_10_gram117_left := by decide +kernel

private def box12112_10_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram117_run0 0 0 3 6 (-46635434917082) true).map Grid.toRows)
private def box12112_10_gram117_right : Option (Grid 12) := box12112_10_gram117_rightRows.map Grid.ofRows
private theorem box12112_10_gram117_right_eq : splitChild? row12112Orientation.signs box12112_10_gram117_run0 0 0 3 6 (-46635434917082) true = box12112_10_gram117_right := by decide +kernel

private def box12112_10_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram117_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532))).map Grid.toRows)
private def box12112_10_gram118_run0 : Option (Grid 12) := box12112_10_gram118_run0Rows.map Grid.ofRows
private theorem box12112_10_gram118_run0_eq : (box12112_10_gram117_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532)) = box12112_10_gram118_run0 := by decide +kernel

private theorem box12112_10_gram118_run : box12112_10_gram117_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532) = box12112_10_gram118_run0 :=
  box12112_10_gram118_run0_eq

def box12112_10_gram118 : Tree 12 := .close 7 0x8296928595639562936286326532
private theorem box12112_10_gram118_checked : box12112_10_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram117_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram118_run (by decide +kernel)

private def box12112_10_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram117_right.bind (run row12112Orientation.signs 6 0x956286739263936276326532))).map Grid.toRows)
private def box12112_10_gram119_run0 : Option (Grid 12) := box12112_10_gram119_run0Rows.map Grid.ofRows
private theorem box12112_10_gram119_run0_eq : (box12112_10_gram117_right.bind (run row12112Orientation.signs 6 0x956286739263936276326532)) = box12112_10_gram119_run0 := by decide +kernel

private theorem box12112_10_gram119_run : box12112_10_gram117_right.bind (run row12112Orientation.signs 6 0x956286739263936276326532) = box12112_10_gram119_run0 :=
  box12112_10_gram119_run0_eq

private def box12112_10_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram119_run0 0 0 2 8 (-124078931581475) false).map Grid.toRows)
private def box12112_10_gram119_left : Option (Grid 12) := box12112_10_gram119_leftRows.map Grid.ofRows
private theorem box12112_10_gram119_left_eq : splitChild? row12112Orientation.signs box12112_10_gram119_run0 0 0 2 8 (-124078931581475) false = box12112_10_gram119_left := by decide +kernel

private def box12112_10_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram119_run0 0 0 2 8 (-124078931581475) true).map Grid.toRows)
private def box12112_10_gram119_right : Option (Grid 12) := box12112_10_gram119_rightRows.map Grid.ofRows
private theorem box12112_10_gram119_right_eq : splitChild? row12112Orientation.signs box12112_10_gram119_run0 0 0 2 8 (-124078931581475) true = box12112_10_gram119_right := by decide +kernel

private def box12112_10_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram119_left.bind (run row12112Orientation.signs 5 0x98628632829692868632))).map Grid.toRows)
private def box12112_10_gram120_run0 : Option (Grid 12) := box12112_10_gram120_run0Rows.map Grid.ofRows
private theorem box12112_10_gram120_run0_eq : (box12112_10_gram119_left.bind (run row12112Orientation.signs 5 0x98628632829692868632)) = box12112_10_gram120_run0 := by decide +kernel

private theorem box12112_10_gram120_run : box12112_10_gram119_left.bind (run row12112Orientation.signs 5 0x98628632829692868632) = box12112_10_gram120_run0 :=
  box12112_10_gram120_run0_eq

def box12112_10_gram120 : Tree 12 := .close 5 0x98628632829692868632
private theorem box12112_10_gram120_checked : box12112_10_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram119_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram120_run (by decide +kernel)

private def box12112_10_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram119_right.bind (run row12112Orientation.signs 13 0x9286928595638692936286526598928692859563658253828632))).map Grid.toRows)
private def box12112_10_gram121_run0 : Option (Grid 12) := box12112_10_gram121_run0Rows.map Grid.ofRows
private theorem box12112_10_gram121_run0_eq : (box12112_10_gram119_right.bind (run row12112Orientation.signs 13 0x9286928595638692936286526598928692859563658253828632)) = box12112_10_gram121_run0 := by decide +kernel

private theorem box12112_10_gram121_run : box12112_10_gram119_right.bind (run row12112Orientation.signs 13 0x9286928595638692936286526598928692859563658253828632) = box12112_10_gram121_run0 :=
  box12112_10_gram121_run0_eq

def box12112_10_gram121 : Tree 12 := .close 13 0x9286928595638692936286526598928692859563658253828632
private theorem box12112_10_gram121_checked : box12112_10_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram119_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram121_run (by decide +kernel)

def box12112_10_gram119 : Tree 12 := .split 6 0x956286739263936276326532 2 8 (-124078931581475) box12112_10_gram120 box12112_10_gram121
private theorem box12112_10_gram119_checked : box12112_10_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram117_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram119_run box12112_10_gram119_left_eq box12112_10_gram119_right_eq box12112_10_gram120_checked box12112_10_gram121_checked

def box12112_10_gram117 : Tree 12 := .split 2 0x92717283 3 6 (-46635434917082) box12112_10_gram118 box12112_10_gram119
private theorem box12112_10_gram117_checked : box12112_10_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram116_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram117_run box12112_10_gram117_left_eq box12112_10_gram117_right_eq box12112_10_gram118_checked box12112_10_gram119_checked

private def box12112_10_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram116_right.bind (run row12112Orientation.signs 11 0x92859265958295626598829695628632653292712130))).map Grid.toRows)
private def box12112_10_gram122_run0 : Option (Grid 12) := box12112_10_gram122_run0Rows.map Grid.ofRows
private theorem box12112_10_gram122_run0_eq : (box12112_10_gram116_right.bind (run row12112Orientation.signs 11 0x92859265958295626598829695628632653292712130)) = box12112_10_gram122_run0 := by decide +kernel

private theorem box12112_10_gram122_run : box12112_10_gram116_right.bind (run row12112Orientation.signs 11 0x92859265958295626598829695628632653292712130) = box12112_10_gram122_run0 :=
  box12112_10_gram122_run0_eq

def box12112_10_gram122 : Tree 12 := .close 11 0x92859265958295626598829695628632653292712130
private theorem box12112_10_gram122_checked : box12112_10_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram116_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram122_run (by decide +kernel)

def box12112_10_gram116 : Tree 12 := .split 0 0x0 2 3 (62956043410817) box12112_10_gram117 box12112_10_gram122
private theorem box12112_10_gram116_checked : box12112_10_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram114_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram116_run box12112_10_gram116_left_eq box12112_10_gram116_right_eq box12112_10_gram117_checked box12112_10_gram122_checked

def box12112_10_gram114 : Tree 12 := .split 1 0x8673 2 8 (-135756195730785) box12112_10_gram115 box12112_10_gram116
private theorem box12112_10_gram114_checked : box12112_10_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram112_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram114_run box12112_10_gram114_left_eq box12112_10_gram114_right_eq box12112_10_gram115_checked box12112_10_gram116_checked

def box12112_10_gram112 : Tree 12 := .split 5 0x92719172728372632130 3 6 (-58657111847735) box12112_10_gram113 box12112_10_gram114
private theorem box12112_10_gram112_checked : box12112_10_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram80_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram112_run box12112_10_gram112_left_eq box12112_10_gram112_right_eq box12112_10_gram113_checked box12112_10_gram114_checked

def box12112_10_gram80 : Tree 12 := .split 0 0x0 2 3 (48298547019773) box12112_10_gram81 box12112_10_gram112
private theorem box12112_10_gram80_checked : box12112_10_gram80.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram62_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram80_run box12112_10_gram80_left_eq box12112_10_gram80_right_eq box12112_10_gram81_checked box12112_10_gram112_checked

def box12112_10_gram62 : Tree 12 := .split 0 0x0 2 8 (-159110724029404) box12112_10_gram63 box12112_10_gram80
theorem box12112_10_gram62_checked : box12112_10_gram62.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram61_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram62_run box12112_10_gram62_left_eq box12112_10_gram62_right_eq box12112_10_gram63_checked box12112_10_gram80_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
