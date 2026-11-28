module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

/-! # Gram checks for row 12112 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_6_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram145_right.bind (run row12112Orientation.signs 8 0x51329271512072835063653260322130))).map Grid.toRows)
private def box12112_6_gram171_run0 : Option (Grid 12) := box12112_6_gram171_run0Rows.map Grid.ofRows
private theorem box12112_6_gram171_run0_eq : (box12112_6_gram145_right.bind (run row12112Orientation.signs 8 0x51329271512072835063653260322130)) = box12112_6_gram171_run0 := by decide +kernel

private theorem box12112_6_gram171_run : box12112_6_gram145_right.bind (run row12112Orientation.signs 8 0x51329271512072835063653260322130) = box12112_6_gram171_run0 :=
  box12112_6_gram171_run0_eq

private def box12112_6_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram171_run0 0 0 3 6 (-12295930791605) false).map Grid.toRows)
private def box12112_6_gram171_left : Option (Grid 12) := box12112_6_gram171_leftRows.map Grid.ofRows
private theorem box12112_6_gram171_left_eq : splitChild? row12112Orientation.signs box12112_6_gram171_run0 0 0 3 6 (-12295930791605) false = box12112_6_gram171_left := by decide +kernel

private def box12112_6_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram171_run0 0 0 3 6 (-12295930791605) true).map Grid.toRows)
private def box12112_6_gram171_right : Option (Grid 12) := box12112_6_gram171_rightRows.map Grid.ofRows
private theorem box12112_6_gram171_right_eq : splitChild? row12112Orientation.signs box12112_6_gram171_run0 0 0 3 6 (-12295930791605) true = box12112_6_gram171_right := by decide +kernel

private theorem box12112_6_gram172_run : box12112_6_gram171_left.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram171_left :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram171_left

private def box12112_6_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram171_left 0 0 2 8 (-134486167441727) false).map Grid.toRows)
private def box12112_6_gram172_left : Option (Grid 12) := box12112_6_gram172_leftRows.map Grid.ofRows
private theorem box12112_6_gram172_left_eq : splitChild? row12112Orientation.signs box12112_6_gram171_left 0 0 2 8 (-134486167441727) false = box12112_6_gram172_left := by decide +kernel

private def box12112_6_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram171_left 0 0 2 8 (-134486167441727) true).map Grid.toRows)
private def box12112_6_gram172_right : Option (Grid 12) := box12112_6_gram172_rightRows.map Grid.ofRows
private theorem box12112_6_gram172_right_eq : splitChild? row12112Orientation.signs box12112_6_gram171_left 0 0 2 8 (-134486167441727) true = box12112_6_gram172_right := by decide +kernel

private def box12112_6_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram172_left.bind (run row12112Orientation.signs 5 0x72857521728575217283))).map Grid.toRows)
private def box12112_6_gram173_run0 : Option (Grid 12) := box12112_6_gram173_run0Rows.map Grid.ofRows
private theorem box12112_6_gram173_run0_eq : (box12112_6_gram172_left.bind (run row12112Orientation.signs 5 0x72857521728575217283)) = box12112_6_gram173_run0 := by decide +kernel

private theorem box12112_6_gram173_run : box12112_6_gram172_left.bind (run row12112Orientation.signs 5 0x72857521728575217283) = box12112_6_gram173_run0 :=
  box12112_6_gram173_run0_eq

private def box12112_6_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram173_run0 0 0 2 3 (62322884549082) false).map Grid.toRows)
private def box12112_6_gram173_left : Option (Grid 12) := box12112_6_gram173_leftRows.map Grid.ofRows
private theorem box12112_6_gram173_left_eq : splitChild? row12112Orientation.signs box12112_6_gram173_run0 0 0 2 3 (62322884549082) false = box12112_6_gram173_left := by decide +kernel

private def box12112_6_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram173_run0 0 0 2 3 (62322884549082) true).map Grid.toRows)
private def box12112_6_gram173_right : Option (Grid 12) := box12112_6_gram173_rightRows.map Grid.ofRows
private theorem box12112_6_gram173_right_eq : splitChild? row12112Orientation.signs box12112_6_gram173_run0 0 0 2 3 (62322884549082) true = box12112_6_gram173_right := by decide +kernel

private def box12112_6_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram173_left.bind (run row12112Orientation.signs 29 0x82969286863292718690829692867285869275329271907172857283918371839362906281528052863275328132513270326032503292712130))).map Grid.toRows)
private def box12112_6_gram174_run0 : Option (Grid 12) := box12112_6_gram174_run0Rows.map Grid.ofRows
private theorem box12112_6_gram174_run0_eq : (box12112_6_gram173_left.bind (run row12112Orientation.signs 29 0x82969286863292718690829692867285869275329271907172857283918371839362906281528052863275328132513270326032503292712130)) = box12112_6_gram174_run0 := by decide +kernel

private theorem box12112_6_gram174_run : box12112_6_gram173_left.bind (run row12112Orientation.signs 29 0x82969286863292718690829692867285869275329271907172857283918371839362906281528052863275328132513270326032503292712130) = box12112_6_gram174_run0 :=
  box12112_6_gram174_run0_eq

def box12112_6_gram174 : Tree 12 := .close 29 0x82969286863292718690829692867285869275329271907172857283918371839362906281528052863275328132513270326032503292712130
private theorem box12112_6_gram174_checked : box12112_6_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram173_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram174_run (by decide +kernel)

private def box12112_6_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram173_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130))).map Grid.toRows)
private def box12112_6_gram175_run0 : Option (Grid 12) := box12112_6_gram175_run0Rows.map Grid.ofRows
private theorem box12112_6_gram175_run0_eq : (box12112_6_gram173_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130)) = box12112_6_gram175_run0 := by decide +kernel

private theorem box12112_6_gram175_run : box12112_6_gram173_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130) = box12112_6_gram175_run0 :=
  box12112_6_gram175_run0_eq

def box12112_6_gram175 : Tree 12 := .close 8 0x92869285869295628632653292712130
private theorem box12112_6_gram175_checked : box12112_6_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram173_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram175_run (by decide +kernel)

def box12112_6_gram173 : Tree 12 := .split 5 0x72857521728575217283 2 3 (62322884549082) box12112_6_gram174 box12112_6_gram175
private theorem box12112_6_gram173_checked : box12112_6_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram172_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram173_run box12112_6_gram173_left_eq box12112_6_gram173_right_eq box12112_6_gram174_checked box12112_6_gram175_checked

private theorem box12112_6_gram176_run : box12112_6_gram172_right.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram172_right :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram172_right

private def box12112_6_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram172_right 0 0 2 3 (62322884549082) false).map Grid.toRows)
private def box12112_6_gram176_left : Option (Grid 12) := box12112_6_gram176_leftRows.map Grid.ofRows
private theorem box12112_6_gram176_left_eq : splitChild? row12112Orientation.signs box12112_6_gram172_right 0 0 2 3 (62322884549082) false = box12112_6_gram176_left := by decide +kernel

private def box12112_6_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram172_right 0 0 2 3 (62322884549082) true).map Grid.toRows)
private def box12112_6_gram176_right : Option (Grid 12) := box12112_6_gram176_rightRows.map Grid.ofRows
private theorem box12112_6_gram176_right_eq : splitChild? row12112Orientation.signs box12112_6_gram172_right 0 0 2 3 (62322884549082) true = box12112_6_gram176_right := by decide +kernel

private def box12112_6_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram176_left.bind (run row12112Orientation.signs 19 0x9071713270327283905272819271728571838132918393628152863281325132503292712130))).map Grid.toRows)
private def box12112_6_gram177_run0 : Option (Grid 12) := box12112_6_gram177_run0Rows.map Grid.ofRows
private theorem box12112_6_gram177_run0_eq : (box12112_6_gram176_left.bind (run row12112Orientation.signs 19 0x9071713270327283905272819271728571838132918393628152863281325132503292712130)) = box12112_6_gram177_run0 := by decide +kernel

private theorem box12112_6_gram177_run : box12112_6_gram176_left.bind (run row12112Orientation.signs 19 0x9071713270327283905272819271728571838132918393628152863281325132503292712130) = box12112_6_gram177_run0 :=
  box12112_6_gram177_run0_eq

private def box12112_6_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram177_run0 0 0 3 6 (-24372421880738) false).map Grid.toRows)
private def box12112_6_gram177_left : Option (Grid 12) := box12112_6_gram177_leftRows.map Grid.ofRows
private theorem box12112_6_gram177_left_eq : splitChild? row12112Orientation.signs box12112_6_gram177_run0 0 0 3 6 (-24372421880738) false = box12112_6_gram177_left := by decide +kernel

private def box12112_6_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram177_run0 0 0 3 6 (-24372421880738) true).map Grid.toRows)
private def box12112_6_gram177_right : Option (Grid 12) := box12112_6_gram177_rightRows.map Grid.ofRows
private theorem box12112_6_gram177_right_eq : splitChild? row12112Orientation.signs box12112_6_gram177_run0 0 0 3 6 (-24372421880738) true = box12112_6_gram177_right := by decide +kernel

private def box12112_6_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram177_left.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b3729362a1526532b1325132a2b1a251b32153869286b1a5a1949183b563b263b37293626532b1325132869053869286b2638063b3729062653286909286b2638063b37290629071869092869183b2638063b3729362906286909286b2638063b372906286909286b2638063b3728690b2767683806390718690918386739362b16290628632763261326032))).map Grid.toRows)
private def box12112_6_gram178_run0 : Option (Grid 12) := box12112_6_gram178_run0Rows.map Grid.ofRows
private theorem box12112_6_gram178_run0_eq : (box12112_6_gram177_left.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b3729362a1526532b1325132a2b1a251b32153869286b1a5a1949183b563b263b37293626532b1325132869053869286b2638063b3729062653286909286b2638063b37290629071869092869183b2638063b3729362906286909286b2638063b372906286909286b2638063b3728690b2767683806390718690918386739362b16290628632763261326032)) = box12112_6_gram178_run0 := by decide +kernel

private def box12112_6_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram178_run0.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b3729362a1526532b1325132a2b1a251b32153869286b1a5a1949183b563b263b37293626532b1325132869053869286b2638063b3729062653286909286b2638063b3729062907186909286))).map Grid.toRows)
private def box12112_6_gram178_run32 : Option (Grid 12) := box12112_6_gram178_run32Rows.map Grid.ofRows
private theorem box12112_6_gram178_run32_eq : (box12112_6_gram178_run0.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b3729362a1526532b1325132a2b1a251b32153869286b1a5a1949183b563b263b37293626532b1325132869053869286b2638063b3729062653286909286b2638063b3729062907186909286)) = box12112_6_gram178_run32 := by decide +kernel

private def box12112_6_gram178_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram178_run32.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b563b3729362a1526532b1325132))).map Grid.toRows)
private def box12112_6_gram178_run64 : Option (Grid 12) := box12112_6_gram178_run64Rows.map Grid.ofRows
private theorem box12112_6_gram178_run64_eq : (box12112_6_gram178_run32.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b563b3729362a1526532b1325132)) = box12112_6_gram178_run64 := by decide +kernel

private theorem box12112_6_gram178_run : box12112_6_gram177_left.bind (run row12112Orientation.signs 75 0x51bab1a5a1949183b563b3729362a1526532b1325132a2b1a251b32153869286b1a5a1949183b563b263b37293626532b1325132869053869286b2638063b3729062653286909286b2638063b37290629071869092869183b2638063b3729362906286909286b2638063b372906286909286b2638063b3728690b2767683806390718690918386739362b16290628632763261326032) = box12112_6_gram178_run64 :=
  run_from_eq row12112Orientation.signs 32 43 0x51bab1a5a1949183b563b3729362a1526532b1325132a2b1a251b32153869286b1a5a1949183b563b263b37293626532b1325132869053869286b2638063b3729062653286909286b2638063b37290629071869092869183b2638063b3729362906286909286b2638063b372906286909286b2638063b3728690b2767683806390718690918386739362b16290628632763261326032 box12112_6_gram178_run0_eq (run_from_eq row12112Orientation.signs 32 11 0x51bab1a5a1949183b563b3729362a1526532b1325132a2b1a251b32153869286b1a5a1949183b563b263b37293626532b1325132869053869286b2638063b3729062653286909286b2638063b3729062907186909286 box12112_6_gram178_run32_eq (box12112_6_gram178_run64_eq))

def box12112_6_gram178 : Tree 12 := .close 75 0x51bab1a5a1949183b563b3729362a1526532b1325132a2b1a251b32153869286b1a5a1949183b563b263b37293626532b1325132869053869286b2638063b3729062653286909286b2638063b37290629071869092869183b2638063b3729362906286909286b2638063b372906286909286b2638063b3728690b2767683806390718690918386739362b16290628632763261326032
private theorem box12112_6_gram178_checked : box12112_6_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram177_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram178_run (by decide +kernel)

private def box12112_6_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram177_right.bind (run row12112Orientation.signs 32 0x21977296928691a486b376b3b873a152a2b1b3218690b1a5b563b263b372a152b132a2b1b1a5b563b263b372b172b263b372b263b372b263b372b276b165a194768391839362906286527632653261326032))).map Grid.toRows)
private def box12112_6_gram179_run0 : Option (Grid 12) := box12112_6_gram179_run0Rows.map Grid.ofRows
private theorem box12112_6_gram179_run0_eq : (box12112_6_gram177_right.bind (run row12112Orientation.signs 32 0x21977296928691a486b376b3b873a152a2b1b3218690b1a5b563b263b372a152b132a2b1b1a5b563b263b372b172b263b372b263b372b263b372b276b165a194768391839362906286527632653261326032)) = box12112_6_gram179_run0 := by decide +kernel

private def box12112_6_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram179_run0.bind (run row12112Orientation.signs 9 0x21977296928691a486b376b3b873a152a2b1))).map Grid.toRows)
private def box12112_6_gram179_run32 : Option (Grid 12) := box12112_6_gram179_run32Rows.map Grid.ofRows
private theorem box12112_6_gram179_run32_eq : (box12112_6_gram179_run0.bind (run row12112Orientation.signs 9 0x21977296928691a486b376b3b873a152a2b1)) = box12112_6_gram179_run32 := by decide +kernel

private theorem box12112_6_gram179_run : box12112_6_gram177_right.bind (run row12112Orientation.signs 41 0x21977296928691a486b376b3b873a152a2b1b3218690b1a5b563b263b372a152b132a2b1b1a5b563b263b372b172b263b372b263b372b263b372b276b165a194768391839362906286527632653261326032) = box12112_6_gram179_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x21977296928691a486b376b3b873a152a2b1b3218690b1a5b563b263b372a152b132a2b1b1a5b563b263b372b172b263b372b263b372b263b372b276b165a194768391839362906286527632653261326032 box12112_6_gram179_run0_eq (box12112_6_gram179_run32_eq)

def box12112_6_gram179 : Tree 12 := .close 41 0x21977296928691a486b376b3b873a152a2b1b3218690b1a5b563b263b372a152b132a2b1b1a5b563b263b372b172b263b372b263b372b263b372b276b165a194768391839362906286527632653261326032
private theorem box12112_6_gram179_checked : box12112_6_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram177_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram179_run (by decide +kernel)

def box12112_6_gram177 : Tree 12 := .split 19 0x9071713270327283905272819271728571838132918393628152863281325132503292712130 3 6 (-24372421880738) box12112_6_gram178 box12112_6_gram179
private theorem box12112_6_gram177_checked : box12112_6_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram176_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram177_run box12112_6_gram177_left_eq box12112_6_gram177_right_eq box12112_6_gram178_checked box12112_6_gram179_checked

private def box12112_6_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram176_right.bind (run row12112Orientation.signs 32 0x816481638491649164818690648061989086816380638491869061989065918381638063958265829362869092868063907186909052703290719021728586929582956270329271752172839183726393628152863265328132613251326032503292712130))).map Grid.toRows)
private def box12112_6_gram180_run0 : Option (Grid 12) := box12112_6_gram180_run0Rows.map Grid.ofRows
private theorem box12112_6_gram180_run0_eq : (box12112_6_gram176_right.bind (run row12112Orientation.signs 32 0x816481638491649164818690648061989086816380638491869061989065918381638063958265829362869092868063907186909052703290719021728586929582956270329271752172839183726393628152863265328132613251326032503292712130)) = box12112_6_gram180_run0 := by decide +kernel

private def box12112_6_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram180_run0.bind (run row12112Orientation.signs 19 0x8164816384916491648186906480619890868163806384918690619890659183816380639582))).map Grid.toRows)
private def box12112_6_gram180_run32 : Option (Grid 12) := box12112_6_gram180_run32Rows.map Grid.ofRows
private theorem box12112_6_gram180_run32_eq : (box12112_6_gram180_run0.bind (run row12112Orientation.signs 19 0x8164816384916491648186906480619890868163806384918690619890659183816380639582)) = box12112_6_gram180_run32 := by decide +kernel

private theorem box12112_6_gram180_run : box12112_6_gram176_right.bind (run row12112Orientation.signs 51 0x816481638491649164818690648061989086816380638491869061989065918381638063958265829362869092868063907186909052703290719021728586929582956270329271752172839183726393628152863265328132613251326032503292712130) = box12112_6_gram180_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0x816481638491649164818690648061989086816380638491869061989065918381638063958265829362869092868063907186909052703290719021728586929582956270329271752172839183726393628152863265328132613251326032503292712130 box12112_6_gram180_run0_eq (box12112_6_gram180_run32_eq)

def box12112_6_gram180 : Tree 12 := .close 51 0x816481638491649164818690648061989086816380638491869061989065918381638063958265829362869092868063907186909052703290719021728586929582956270329271752172839183726393628152863265328132613251326032503292712130
private theorem box12112_6_gram180_checked : box12112_6_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram176_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram180_run (by decide +kernel)

def box12112_6_gram176 : Tree 12 := .split 0 0x0 2 3 (62322884549082) box12112_6_gram177 box12112_6_gram180
private theorem box12112_6_gram176_checked : box12112_6_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram172_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram176_run box12112_6_gram176_left_eq box12112_6_gram176_right_eq box12112_6_gram177_checked box12112_6_gram180_checked

def box12112_6_gram172 : Tree 12 := .split 0 0x0 2 8 (-134486167441727) box12112_6_gram173 box12112_6_gram176
private theorem box12112_6_gram172_checked : box12112_6_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram171_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram172_run box12112_6_gram172_left_eq box12112_6_gram172_right_eq box12112_6_gram173_checked box12112_6_gram176_checked

private def box12112_6_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram171_right.bind (run row12112Orientation.signs 2 0x72639362))).map Grid.toRows)
private def box12112_6_gram181_run0 : Option (Grid 12) := box12112_6_gram181_run0Rows.map Grid.ofRows
private theorem box12112_6_gram181_run0_eq : (box12112_6_gram171_right.bind (run row12112Orientation.signs 2 0x72639362)) = box12112_6_gram181_run0 := by decide +kernel

private theorem box12112_6_gram181_run : box12112_6_gram171_right.bind (run row12112Orientation.signs 2 0x72639362) = box12112_6_gram181_run0 :=
  box12112_6_gram181_run0_eq

private def box12112_6_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram181_run0 0 0 2 8 (-134486167441727) false).map Grid.toRows)
private def box12112_6_gram181_left : Option (Grid 12) := box12112_6_gram181_leftRows.map Grid.ofRows
private theorem box12112_6_gram181_left_eq : splitChild? row12112Orientation.signs box12112_6_gram181_run0 0 0 2 8 (-134486167441727) false = box12112_6_gram181_left := by decide +kernel

private def box12112_6_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram181_run0 0 0 2 8 (-134486167441727) true).map Grid.toRows)
private def box12112_6_gram181_right : Option (Grid 12) := box12112_6_gram181_rightRows.map Grid.ofRows
private theorem box12112_6_gram181_right_eq : splitChild? row12112Orientation.signs box12112_6_gram181_run0 0 0 2 8 (-134486167441727) true = box12112_6_gram181_right := by decide +kernel

private def box12112_6_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram181_left.bind (run row12112Orientation.signs 7 0x7285752172857521728391838132))).map Grid.toRows)
private def box12112_6_gram182_run0 : Option (Grid 12) := box12112_6_gram182_run0Rows.map Grid.ofRows
private theorem box12112_6_gram182_run0_eq : (box12112_6_gram181_left.bind (run row12112Orientation.signs 7 0x7285752172857521728391838132)) = box12112_6_gram182_run0 := by decide +kernel

private theorem box12112_6_gram182_run : box12112_6_gram181_left.bind (run row12112Orientation.signs 7 0x7285752172857521728391838132) = box12112_6_gram182_run0 :=
  box12112_6_gram182_run0_eq

private def box12112_6_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram182_run0 0 0 2 3 (62322884549082) false).map Grid.toRows)
private def box12112_6_gram182_left : Option (Grid 12) := box12112_6_gram182_leftRows.map Grid.ofRows
private theorem box12112_6_gram182_left_eq : splitChild? row12112Orientation.signs box12112_6_gram182_run0 0 0 2 3 (62322884549082) false = box12112_6_gram182_left := by decide +kernel

private def box12112_6_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram182_run0 0 0 2 3 (62322884549082) true).map Grid.toRows)
private def box12112_6_gram182_right : Option (Grid 12) := box12112_6_gram182_rightRows.map Grid.ofRows
private theorem box12112_6_gram182_right_eq : splitChild? row12112Orientation.signs box12112_6_gram182_run0 0 0 2 3 (62322884549082) true = box12112_6_gram182_right := by decide +kernel

private def box12112_6_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram182_left.bind (run row12112Orientation.signs 32 0x54bab563b4635463b372b43243216480421042969286b26372638063b372849140318690648076839183b26372638063b3729362906284914391907186909286728576839183b26380639362906286909286b3767683753290718690713270329071403172857632753271327032439172857283918393629062865281528052863275326532813251326032503292712130))).map Grid.toRows)
private def box12112_6_gram183_run0 : Option (Grid 12) := box12112_6_gram183_run0Rows.map Grid.ofRows
private theorem box12112_6_gram183_run0_eq : (box12112_6_gram182_left.bind (run row12112Orientation.signs 32 0x54bab563b4635463b372b43243216480421042969286b26372638063b372849140318690648076839183b26372638063b3729362906284914391907186909286728576839183b26380639362906286909286b3767683753290718690713270329071403172857632753271327032439172857283918393629062865281528052863275326532813251326032503292712130)) = box12112_6_gram183_run0 := by decide +kernel

private def box12112_6_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram183_run0.bind (run row12112Orientation.signs 32 0x54bab563b4635463b372b43243216480421042969286b26372638063b372849140318690648076839183b26372638063b3729362906284914391907186909286728576839183b26380639362906286909286))).map Grid.toRows)
private def box12112_6_gram183_run32 : Option (Grid 12) := box12112_6_gram183_run32Rows.map Grid.ofRows
private theorem box12112_6_gram183_run32_eq : (box12112_6_gram183_run0.bind (run row12112Orientation.signs 32 0x54bab563b4635463b372b43243216480421042969286b26372638063b372849140318690648076839183b26372638063b3729362906284914391907186909286728576839183b26380639362906286909286)) = box12112_6_gram183_run32 := by decide +kernel

private def box12112_6_gram183_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram183_run32.bind (run row12112Orientation.signs 9 0x54bab563b4635463b372b432432164804210))).map Grid.toRows)
private def box12112_6_gram183_run64 : Option (Grid 12) := box12112_6_gram183_run64Rows.map Grid.ofRows
private theorem box12112_6_gram183_run64_eq : (box12112_6_gram183_run32.bind (run row12112Orientation.signs 9 0x54bab563b4635463b372b432432164804210)) = box12112_6_gram183_run64 := by decide +kernel

private theorem box12112_6_gram183_run : box12112_6_gram182_left.bind (run row12112Orientation.signs 73 0x54bab563b4635463b372b43243216480421042969286b26372638063b372849140318690648076839183b26372638063b3729362906284914391907186909286728576839183b26380639362906286909286b3767683753290718690713270329071403172857632753271327032439172857283918393629062865281528052863275326532813251326032503292712130) = box12112_6_gram183_run64 :=
  run_from_eq row12112Orientation.signs 32 41 0x54bab563b4635463b372b43243216480421042969286b26372638063b372849140318690648076839183b26372638063b3729362906284914391907186909286728576839183b26380639362906286909286b3767683753290718690713270329071403172857632753271327032439172857283918393629062865281528052863275326532813251326032503292712130 box12112_6_gram183_run0_eq (run_from_eq row12112Orientation.signs 32 9 0x54bab563b4635463b372b43243216480421042969286b26372638063b372849140318690648076839183b26372638063b3729362906284914391907186909286728576839183b26380639362906286909286 box12112_6_gram183_run32_eq (box12112_6_gram183_run64_eq))

def box12112_6_gram183 : Tree 12 := .close 73 0x54bab563b4635463b372b43243216480421042969286b26372638063b372849140318690648076839183b26372638063b3729362906284914391907186909286728576839183b26380639362906286909286b3767683753290718690713270329071403172857632753271327032439172857283918393629062865281528052863275326532813251326032503292712130
private theorem box12112_6_gram183_checked : box12112_6_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram182_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram183_run (by decide +kernel)

private def box12112_6_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram182_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130))).map Grid.toRows)
private def box12112_6_gram184_run0 : Option (Grid 12) := box12112_6_gram184_run0Rows.map Grid.ofRows
private theorem box12112_6_gram184_run0_eq : (box12112_6_gram182_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130)) = box12112_6_gram184_run0 := by decide +kernel

private theorem box12112_6_gram184_run : box12112_6_gram182_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130) = box12112_6_gram184_run0 :=
  box12112_6_gram184_run0_eq

def box12112_6_gram184 : Tree 12 := .close 6 0x829692868692863292712130
private theorem box12112_6_gram184_checked : box12112_6_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram182_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram184_run (by decide +kernel)

def box12112_6_gram182 : Tree 12 := .split 7 0x7285752172857521728391838132 2 3 (62322884549082) box12112_6_gram183 box12112_6_gram184
private theorem box12112_6_gram182_checked : box12112_6_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram181_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram182_run box12112_6_gram182_left_eq box12112_6_gram182_right_eq box12112_6_gram183_checked box12112_6_gram184_checked

private theorem box12112_6_gram185_run : box12112_6_gram181_right.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram181_right :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram181_right

private def box12112_6_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram181_right 0 0 2 3 (62322884549082) false).map Grid.toRows)
private def box12112_6_gram185_left : Option (Grid 12) := box12112_6_gram185_leftRows.map Grid.ofRows
private theorem box12112_6_gram185_left_eq : splitChild? row12112Orientation.signs box12112_6_gram181_right 0 0 2 3 (62322884549082) false = box12112_6_gram185_left := by decide +kernel

private def box12112_6_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram181_right 0 0 2 3 (62322884549082) true).map Grid.toRows)
private def box12112_6_gram185_right : Option (Grid 12) := box12112_6_gram185_rightRows.map Grid.ofRows
private theorem box12112_6_gram185_right_eq : splitChild? row12112Orientation.signs box12112_6_gram181_right 0 0 2 3 (62322884549082) true = box12112_6_gram185_right := by decide +kernel

private def box12112_6_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram185_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251baa152b132a2b1b1a5b563b263b372b132b263b372b263b3727283b263b37272818132b165a19472839183b26393628152653281326132513292712130))).map Grid.toRows)
private def box12112_6_gram186_run0 : Option (Grid 12) := box12112_6_gram186_run0Rows.map Grid.ofRows
private theorem box12112_6_gram186_run0_eq : (box12112_6_gram185_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251baa152b132a2b1b1a5b563b263b372b132b263b372b263b3727283b263b37272818132b165a19472839183b26393628152653281326132513292712130)) = box12112_6_gram186_run0 := by decide +kernel

private def box12112_6_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram186_run0.bind (run row12112Orientation.signs 3 0xb1a5a1949183))).map Grid.toRows)
private def box12112_6_gram186_run32 : Option (Grid 12) := box12112_6_gram186_run32Rows.map Grid.ofRows
private theorem box12112_6_gram186_run32_eq : (box12112_6_gram186_run0.bind (run row12112Orientation.signs 3 0xb1a5a1949183)) = box12112_6_gram186_run32 := by decide +kernel

private theorem box12112_6_gram186_run : box12112_6_gram185_left.bind (run row12112Orientation.signs 35 0xb1a5a1949183815251baa152b132a2b1b1a5b563b263b372b132b263b372b263b3727283b263b37272818132b165a19472839183b26393628152653281326132513292712130) = box12112_6_gram186_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a5a1949183815251baa152b132a2b1b1a5b563b263b372b132b263b372b263b3727283b263b37272818132b165a19472839183b26393628152653281326132513292712130 box12112_6_gram186_run0_eq (box12112_6_gram186_run32_eq)

def box12112_6_gram186 : Tree 12 := .close 35 0xb1a5a1949183815251baa152b132a2b1b1a5b563b263b372b132b263b372b263b3727283b263b37272818132b165a19472839183b26393628152653281326132513292712130
private theorem box12112_6_gram186_checked : box12112_6_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram185_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram186_run (by decide +kernel)

private def box12112_6_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram185_right.bind (run row12112Orientation.signs 26 0x76838063869080638690806386908063869090717032728586929271752172839183726393629062863281325132603292712130))).map Grid.toRows)
private def box12112_6_gram187_run0 : Option (Grid 12) := box12112_6_gram187_run0Rows.map Grid.ofRows
private theorem box12112_6_gram187_run0_eq : (box12112_6_gram185_right.bind (run row12112Orientation.signs 26 0x76838063869080638690806386908063869090717032728586929271752172839183726393629062863281325132603292712130)) = box12112_6_gram187_run0 := by decide +kernel

private theorem box12112_6_gram187_run : box12112_6_gram185_right.bind (run row12112Orientation.signs 26 0x76838063869080638690806386908063869090717032728586929271752172839183726393629062863281325132603292712130) = box12112_6_gram187_run0 :=
  box12112_6_gram187_run0_eq

private def box12112_6_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram187_run0 0 0 3 6 (-219439702473) false).map Grid.toRows)
private def box12112_6_gram187_left : Option (Grid 12) := box12112_6_gram187_leftRows.map Grid.ofRows
private theorem box12112_6_gram187_left_eq : splitChild? row12112Orientation.signs box12112_6_gram187_run0 0 0 3 6 (-219439702473) false = box12112_6_gram187_left := by decide +kernel

private def box12112_6_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram187_run0 0 0 3 6 (-219439702473) true).map Grid.toRows)
private def box12112_6_gram187_right : Option (Grid 12) := box12112_6_gram187_rightRows.map Grid.ofRows
private theorem box12112_6_gram187_right_eq : splitChild? row12112Orientation.signs box12112_6_gram187_run0 0 0 3 6 (-219439702473) true = box12112_6_gram187_right := by decide +kernel

private def box12112_6_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram187_left.bind (run row12112Orientation.signs 32 0x76b272b1b27172b6b1a57683b563b2636582b3727132513286905386b2637263806365829062907186909286b3767683718381638063706390718690a1947683918380639362b16290628632653261326032))).map Grid.toRows)
private def box12112_6_gram188_run0 : Option (Grid 12) := box12112_6_gram188_run0Rows.map Grid.ofRows
private theorem box12112_6_gram188_run0_eq : (box12112_6_gram187_left.bind (run row12112Orientation.signs 32 0x76b272b1b27172b6b1a57683b563b2636582b3727132513286905386b2637263806365829062907186909286b3767683718381638063706390718690a1947683918380639362b16290628632653261326032)) = box12112_6_gram188_run0 := by decide +kernel

private def box12112_6_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram188_run0.bind (run row12112Orientation.signs 9 0x76b272b1b27172b6b1a57683b563b2636582))).map Grid.toRows)
private def box12112_6_gram188_run32 : Option (Grid 12) := box12112_6_gram188_run32Rows.map Grid.ofRows
private theorem box12112_6_gram188_run32_eq : (box12112_6_gram188_run0.bind (run row12112Orientation.signs 9 0x76b272b1b27172b6b1a57683b563b2636582)) = box12112_6_gram188_run32 := by decide +kernel

private theorem box12112_6_gram188_run : box12112_6_gram187_left.bind (run row12112Orientation.signs 41 0x76b272b1b27172b6b1a57683b563b2636582b3727132513286905386b2637263806365829062907186909286b3767683718381638063706390718690a1947683918380639362b16290628632653261326032) = box12112_6_gram188_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x76b272b1b27172b6b1a57683b563b2636582b3727132513286905386b2637263806365829062907186909286b3767683718381638063706390718690a1947683918380639362b16290628632653261326032 box12112_6_gram188_run0_eq (box12112_6_gram188_run32_eq)

def box12112_6_gram188 : Tree 12 := .close 41 0x76b272b1b27172b6b1a57683b563b2636582b3727132513286905386b2637263806365829062907186909286b3767683718381638063706390718690a1947683918380639362b16290628632653261326032
private theorem box12112_6_gram188_checked : box12112_6_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram187_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram188_run (by decide +kernel)

private def box12112_6_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram187_right.bind (run row12112Orientation.signs 32 0xb76376b2b37272b1b271b321b1a5a19476839183b563b2637263b372b17293626532713251329271869053867683b26372638063b37271329071869076837183b26372638163806390718690b376768371838163806370639071869076839183806370639362b16290626532613260328690))).map Grid.toRows)
private def box12112_6_gram189_run0 : Option (Grid 12) := box12112_6_gram189_run0Rows.map Grid.ofRows
private theorem box12112_6_gram189_run0_eq : (box12112_6_gram187_right.bind (run row12112Orientation.signs 32 0xb76376b2b37272b1b271b321b1a5a19476839183b563b2637263b372b17293626532713251329271869053867683b26372638063b37271329071869076837183b26372638163806390718690b376768371838163806370639071869076839183806370639362b16290626532613260328690)) = box12112_6_gram189_run0 := by decide +kernel

private def box12112_6_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram189_run0.bind (run row12112Orientation.signs 25 0xb76376b2b37272b1b271b321b1a5a19476839183b563b2637263b372b17293626532713251329271869053867683b2637263))).map Grid.toRows)
private def box12112_6_gram189_run32 : Option (Grid 12) := box12112_6_gram189_run32Rows.map Grid.ofRows
private theorem box12112_6_gram189_run32_eq : (box12112_6_gram189_run0.bind (run row12112Orientation.signs 25 0xb76376b2b37272b1b271b321b1a5a19476839183b563b2637263b372b17293626532713251329271869053867683b2637263)) = box12112_6_gram189_run32 := by decide +kernel

private theorem box12112_6_gram189_run : box12112_6_gram187_right.bind (run row12112Orientation.signs 57 0xb76376b2b37272b1b271b321b1a5a19476839183b563b2637263b372b17293626532713251329271869053867683b26372638063b37271329071869076837183b26372638163806390718690b376768371838163806370639071869076839183806370639362b16290626532613260328690) = box12112_6_gram189_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0xb76376b2b37272b1b271b321b1a5a19476839183b563b2637263b372b17293626532713251329271869053867683b26372638063b37271329071869076837183b26372638163806390718690b376768371838163806370639071869076839183806370639362b16290626532613260328690 box12112_6_gram189_run0_eq (box12112_6_gram189_run32_eq)

def box12112_6_gram189 : Tree 12 := .close 57 0xb76376b2b37272b1b271b321b1a5a19476839183b563b2637263b372b17293626532713251329271869053867683b26372638063b37271329071869076837183b26372638163806390718690b376768371838163806370639071869076839183806370639362b16290626532613260328690
private theorem box12112_6_gram189_checked : box12112_6_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram187_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram189_run (by decide +kernel)

def box12112_6_gram187 : Tree 12 := .split 26 0x76838063869080638690806386908063869090717032728586929271752172839183726393629062863281325132603292712130 3 6 (-219439702473) box12112_6_gram188 box12112_6_gram189
private theorem box12112_6_gram187_checked : box12112_6_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram185_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram187_run box12112_6_gram187_left_eq box12112_6_gram187_right_eq box12112_6_gram188_checked box12112_6_gram189_checked

def box12112_6_gram185 : Tree 12 := .split 0 0x0 2 3 (62322884549082) box12112_6_gram186 box12112_6_gram187
private theorem box12112_6_gram185_checked : box12112_6_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram181_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram185_run box12112_6_gram185_left_eq box12112_6_gram185_right_eq box12112_6_gram186_checked box12112_6_gram187_checked

def box12112_6_gram181 : Tree 12 := .split 2 0x72639362 2 8 (-134486167441727) box12112_6_gram182 box12112_6_gram185
private theorem box12112_6_gram181_checked : box12112_6_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram171_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram181_run box12112_6_gram181_left_eq box12112_6_gram181_right_eq box12112_6_gram182_checked box12112_6_gram185_checked

def box12112_6_gram171 : Tree 12 := .split 8 0x51329271512072835063653260322130 3 6 (-12295930791605) box12112_6_gram172 box12112_6_gram181
theorem box12112_6_gram171_checked : box12112_6_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram145_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram171_run box12112_6_gram171_left_eq box12112_6_gram171_right_eq box12112_6_gram172_checked box12112_6_gram181_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
