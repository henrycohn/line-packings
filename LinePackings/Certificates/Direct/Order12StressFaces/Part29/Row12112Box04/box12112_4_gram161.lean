module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.Bounds

/-! # Gram checks for row 12112 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_4_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram139_right.bind (run row12112Orientation.signs 8 0x51329271512072835063653260322130))).map Grid.toRows)
private def box12112_4_gram161_run0 : Option (Grid 12) := box12112_4_gram161_run0Rows.map Grid.ofRows
private theorem box12112_4_gram161_run0_eq : (box12112_4_gram139_right.bind (run row12112Orientation.signs 8 0x51329271512072835063653260322130)) = box12112_4_gram161_run0 := by decide +kernel

private theorem box12112_4_gram161_run : box12112_4_gram139_right.bind (run row12112Orientation.signs 8 0x51329271512072835063653260322130) = box12112_4_gram161_run0 :=
  box12112_4_gram161_run0_eq

private def box12112_4_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram161_run0 0 0 3 6 (-13151546745596) false).map Grid.toRows)
private def box12112_4_gram161_left : Option (Grid 12) := box12112_4_gram161_leftRows.map Grid.ofRows
private theorem box12112_4_gram161_left_eq : splitChild? row12112Orientation.signs box12112_4_gram161_run0 0 0 3 6 (-13151546745596) false = box12112_4_gram161_left := by decide +kernel

private def box12112_4_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram161_run0 0 0 3 6 (-13151546745596) true).map Grid.toRows)
private def box12112_4_gram161_right : Option (Grid 12) := box12112_4_gram161_rightRows.map Grid.ofRows
private theorem box12112_4_gram161_right_eq : splitChild? row12112Orientation.signs box12112_4_gram161_run0 0 0 3 6 (-13151546745596) true = box12112_4_gram161_right := by decide +kernel

private def box12112_4_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram161_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_4_gram162_run0 : Option (Grid 12) := box12112_4_gram162_run0Rows.map Grid.ofRows
private theorem box12112_4_gram162_run0_eq : (box12112_4_gram161_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_4_gram162_run0 := by decide +kernel

private theorem box12112_4_gram162_run : box12112_4_gram161_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_4_gram162_run0 :=
  box12112_4_gram162_run0_eq

private def box12112_4_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram162_run0 0 0 2 8 (-133852244287611) false).map Grid.toRows)
private def box12112_4_gram162_left : Option (Grid 12) := box12112_4_gram162_leftRows.map Grid.ofRows
private theorem box12112_4_gram162_left_eq : splitChild? row12112Orientation.signs box12112_4_gram162_run0 0 0 2 8 (-133852244287611) false = box12112_4_gram162_left := by decide +kernel

private def box12112_4_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram162_run0 0 0 2 8 (-133852244287611) true).map Grid.toRows)
private def box12112_4_gram162_right : Option (Grid 12) := box12112_4_gram162_rightRows.map Grid.ofRows
private theorem box12112_4_gram162_right_eq : splitChild? row12112Orientation.signs box12112_4_gram162_run0 0 0 2 8 (-133852244287611) true = box12112_4_gram162_right := by decide +kernel

private def box12112_4_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram162_left.bind (run row12112Orientation.signs 3 0x728575217283))).map Grid.toRows)
private def box12112_4_gram163_run0 : Option (Grid 12) := box12112_4_gram163_run0Rows.map Grid.ofRows
private theorem box12112_4_gram163_run0_eq : (box12112_4_gram162_left.bind (run row12112Orientation.signs 3 0x728575217283)) = box12112_4_gram163_run0 := by decide +kernel

private theorem box12112_4_gram163_run : box12112_4_gram162_left.bind (run row12112Orientation.signs 3 0x728575217283) = box12112_4_gram163_run0 :=
  box12112_4_gram163_run0_eq

private def box12112_4_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram163_run0 0 0 2 3 (61999078473407) false).map Grid.toRows)
private def box12112_4_gram163_left : Option (Grid 12) := box12112_4_gram163_leftRows.map Grid.ofRows
private theorem box12112_4_gram163_left_eq : splitChild? row12112Orientation.signs box12112_4_gram163_run0 0 0 2 3 (61999078473407) false = box12112_4_gram163_left := by decide +kernel

private def box12112_4_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram163_run0 0 0 2 3 (61999078473407) true).map Grid.toRows)
private def box12112_4_gram163_right : Option (Grid 12) := box12112_4_gram163_rightRows.map Grid.ofRows
private theorem box12112_4_gram163_right_eq : splitChild? row12112Orientation.signs box12112_4_gram163_run0 0 0 2 3 (61999078473407) true = box12112_4_gram163_right := by decide +kernel

private def box12112_4_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram163_left.bind (run row12112Orientation.signs 26 0x82969286863292718690829692868692713292719071728572839183718393629062815286327532813251327032603292712130))).map Grid.toRows)
private def box12112_4_gram164_run0 : Option (Grid 12) := box12112_4_gram164_run0Rows.map Grid.ofRows
private theorem box12112_4_gram164_run0_eq : (box12112_4_gram163_left.bind (run row12112Orientation.signs 26 0x82969286863292718690829692868692713292719071728572839183718393629062815286327532813251327032603292712130)) = box12112_4_gram164_run0 := by decide +kernel

private theorem box12112_4_gram164_run : box12112_4_gram163_left.bind (run row12112Orientation.signs 26 0x82969286863292718690829692868692713292719071728572839183718393629062815286327532813251327032603292712130) = box12112_4_gram164_run0 :=
  box12112_4_gram164_run0_eq

def box12112_4_gram164 : Tree 12 := .close 26 0x82969286863292718690829692868692713292719071728572839183718393629062815286327532813251327032603292712130
private theorem box12112_4_gram164_checked : box12112_4_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram163_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram164_run (by decide +kernel)

private def box12112_4_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram163_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130))).map Grid.toRows)
private def box12112_4_gram165_run0 : Option (Grid 12) := box12112_4_gram165_run0Rows.map Grid.ofRows
private theorem box12112_4_gram165_run0_eq : (box12112_4_gram163_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130)) = box12112_4_gram165_run0 := by decide +kernel

private theorem box12112_4_gram165_run : box12112_4_gram163_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130) = box12112_4_gram165_run0 :=
  box12112_4_gram165_run0_eq

def box12112_4_gram165 : Tree 12 := .close 8 0x92869285869295628632653292712130
private theorem box12112_4_gram165_checked : box12112_4_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram163_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram165_run (by decide +kernel)

def box12112_4_gram163 : Tree 12 := .split 3 0x728575217283 2 3 (61999078473407) box12112_4_gram164 box12112_4_gram165
private theorem box12112_4_gram163_checked : box12112_4_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram162_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram163_run box12112_4_gram163_left_eq box12112_4_gram163_right_eq box12112_4_gram164_checked box12112_4_gram165_checked

private theorem box12112_4_gram166_run : box12112_4_gram162_right.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram162_right :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram162_right

private def box12112_4_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram162_right 0 0 2 3 (61999078473407) false).map Grid.toRows)
private def box12112_4_gram166_left : Option (Grid 12) := box12112_4_gram166_leftRows.map Grid.ofRows
private theorem box12112_4_gram166_left_eq : splitChild? row12112Orientation.signs box12112_4_gram162_right 0 0 2 3 (61999078473407) false = box12112_4_gram166_left := by decide +kernel

private def box12112_4_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram162_right 0 0 2 3 (61999078473407) true).map Grid.toRows)
private def box12112_4_gram166_right : Option (Grid 12) := box12112_4_gram166_rightRows.map Grid.ofRows
private theorem box12112_4_gram166_right_eq : splitChild? row12112Orientation.signs box12112_4_gram162_right 0 0 2 3 (61999078473407) true = box12112_4_gram166_right := by decide +kernel

private def box12112_4_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram166_left.bind (run row12112Orientation.signs 21 0xb372b2969271907171327032728372819021813291839362b16286528152653281326132513292712130))).map Grid.toRows)
private def box12112_4_gram167_run0 : Option (Grid 12) := box12112_4_gram167_run0Rows.map Grid.ofRows
private theorem box12112_4_gram167_run0_eq : (box12112_4_gram166_left.bind (run row12112Orientation.signs 21 0xb372b2969271907171327032728372819021813291839362b16286528152653281326132513292712130)) = box12112_4_gram167_run0 := by decide +kernel

private theorem box12112_4_gram167_run : box12112_4_gram166_left.bind (run row12112Orientation.signs 21 0xb372b2969271907171327032728372819021813291839362b16286528152653281326132513292712130) = box12112_4_gram167_run0 :=
  box12112_4_gram167_run0_eq

private def box12112_4_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram167_run0 0 0 3 6 (-25255047837343) false).map Grid.toRows)
private def box12112_4_gram167_left : Option (Grid 12) := box12112_4_gram167_leftRows.map Grid.ofRows
private theorem box12112_4_gram167_left_eq : splitChild? row12112Orientation.signs box12112_4_gram167_run0 0 0 3 6 (-25255047837343) false = box12112_4_gram167_left := by decide +kernel

private def box12112_4_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram167_run0 0 0 3 6 (-25255047837343) true).map Grid.toRows)
private def box12112_4_gram167_right : Option (Grid 12) := box12112_4_gram167_rightRows.map Grid.ofRows
private theorem box12112_4_gram167_right_eq : splitChild? row12112Orientation.signs box12112_4_gram167_run0 0 0 3 6 (-25255047837343) true = box12112_4_gram167_right := by decide +kernel

private def box12112_4_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram167_left.bind (run row12112Orientation.signs 32 0x21b7b1a5a1949183b563b263b3729362a15265325132a2b1a251b32153869286b1a5a1949183b563b263b372b1729362653251328690538692869073b263b372936286909286b2638063b372906286909286b2638063b37290718690b27676839183b263806393629062863265326032))).map Grid.toRows)
private def box12112_4_gram168_run0 : Option (Grid 12) := box12112_4_gram168_run0Rows.map Grid.ofRows
private theorem box12112_4_gram168_run0_eq : (box12112_4_gram167_left.bind (run row12112Orientation.signs 32 0x21b7b1a5a1949183b563b263b3729362a15265325132a2b1a251b32153869286b1a5a1949183b563b263b372b1729362653251328690538692869073b263b372936286909286b2638063b372906286909286b2638063b37290718690b27676839183b263806393629062863265326032)) = box12112_4_gram168_run0 := by decide +kernel

private def box12112_4_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram168_run0.bind (run row12112Orientation.signs 24 0x21b7b1a5a1949183b563b263b3729362a15265325132a2b1a251b32153869286b1a5a1949183b563b263b372b1729362))).map Grid.toRows)
private def box12112_4_gram168_run32 : Option (Grid 12) := box12112_4_gram168_run32Rows.map Grid.ofRows
private theorem box12112_4_gram168_run32_eq : (box12112_4_gram168_run0.bind (run row12112Orientation.signs 24 0x21b7b1a5a1949183b563b263b3729362a15265325132a2b1a251b32153869286b1a5a1949183b563b263b372b1729362)) = box12112_4_gram168_run32 := by decide +kernel

private theorem box12112_4_gram168_run : box12112_4_gram167_left.bind (run row12112Orientation.signs 56 0x21b7b1a5a1949183b563b263b3729362a15265325132a2b1a251b32153869286b1a5a1949183b563b263b372b1729362653251328690538692869073b263b372936286909286b2638063b372906286909286b2638063b37290718690b27676839183b263806393629062863265326032) = box12112_4_gram168_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0x21b7b1a5a1949183b563b263b3729362a15265325132a2b1a251b32153869286b1a5a1949183b563b263b372b1729362653251328690538692869073b263b372936286909286b2638063b372906286909286b2638063b37290718690b27676839183b263806393629062863265326032 box12112_4_gram168_run0_eq (box12112_4_gram168_run32_eq)

def box12112_4_gram168 : Tree 12 := .close 56 0x21b7b1a5a1949183b563b263b3729362a15265325132a2b1a251b32153869286b1a5a1949183b563b263b372b1729362653251328690538692869073b263b372936286909286b2638063b372906286909286b2638063b37290718690b27676839183b263806393629062863265326032
private theorem box12112_4_gram168_checked : box12112_4_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram167_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram168_run (by decide +kernel)

private def box12112_4_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram167_right.bind (run row12112Orientation.signs 25 0x21977296928686b376b3b873b372b3218690b1a5b563b263b372b263b372b172b263b372a1949183b2639362906265326032))).map Grid.toRows)
private def box12112_4_gram169_run0 : Option (Grid 12) := box12112_4_gram169_run0Rows.map Grid.ofRows
private theorem box12112_4_gram169_run0_eq : (box12112_4_gram167_right.bind (run row12112Orientation.signs 25 0x21977296928686b376b3b873b372b3218690b1a5b563b263b372b263b372b172b263b372a1949183b2639362906265326032)) = box12112_4_gram169_run0 := by decide +kernel

private theorem box12112_4_gram169_run : box12112_4_gram167_right.bind (run row12112Orientation.signs 25 0x21977296928686b376b3b873b372b3218690b1a5b563b263b372b263b372b172b263b372a1949183b2639362906265326032) = box12112_4_gram169_run0 :=
  box12112_4_gram169_run0_eq

def box12112_4_gram169 : Tree 12 := .close 25 0x21977296928686b376b3b873b372b3218690b1a5b563b263b372b263b372b172b263b372a1949183b2639362906265326032
private theorem box12112_4_gram169_checked : box12112_4_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram167_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram169_run (by decide +kernel)

def box12112_4_gram167 : Tree 12 := .split 21 0xb372b2969271907171327032728372819021813291839362b16286528152653281326132513292712130 3 6 (-25255047837343) box12112_4_gram168 box12112_4_gram169
private theorem box12112_4_gram167_checked : box12112_4_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram166_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram167_run box12112_4_gram167_left_eq box12112_4_gram167_right_eq box12112_4_gram168_checked box12112_4_gram169_checked

private def box12112_4_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram166_right.bind (run row12112Orientation.signs 32 0x864186908490619890868163806384919071869061989183718381639362905286909586928680636582907186909052703290719021728586929582956270329271752172839183726393628152863265328132613251326032503292712130))).map Grid.toRows)
private def box12112_4_gram170_run0 : Option (Grid 12) := box12112_4_gram170_run0Rows.map Grid.ofRows
private theorem box12112_4_gram170_run0_eq : (box12112_4_gram166_right.bind (run row12112Orientation.signs 32 0x864186908490619890868163806384919071869061989183718381639362905286909586928680636582907186909052703290719021728586929582956270329271752172839183726393628152863265328132613251326032503292712130)) = box12112_4_gram170_run0 := by decide +kernel

private def box12112_4_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram170_run0.bind (run row12112Orientation.signs 16 0x8641869084906198908681638063849190718690619891837183816393629052))).map Grid.toRows)
private def box12112_4_gram170_run32 : Option (Grid 12) := box12112_4_gram170_run32Rows.map Grid.ofRows
private theorem box12112_4_gram170_run32_eq : (box12112_4_gram170_run0.bind (run row12112Orientation.signs 16 0x8641869084906198908681638063849190718690619891837183816393629052)) = box12112_4_gram170_run32 := by decide +kernel

private theorem box12112_4_gram170_run : box12112_4_gram166_right.bind (run row12112Orientation.signs 48 0x864186908490619890868163806384919071869061989183718381639362905286909586928680636582907186909052703290719021728586929582956270329271752172839183726393628152863265328132613251326032503292712130) = box12112_4_gram170_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x864186908490619890868163806384919071869061989183718381639362905286909586928680636582907186909052703290719021728586929582956270329271752172839183726393628152863265328132613251326032503292712130 box12112_4_gram170_run0_eq (box12112_4_gram170_run32_eq)

def box12112_4_gram170 : Tree 12 := .close 48 0x864186908490619890868163806384919071869061989183718381639362905286909586928680636582907186909052703290719021728586929582956270329271752172839183726393628152863265328132613251326032503292712130
private theorem box12112_4_gram170_checked : box12112_4_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram166_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram170_run (by decide +kernel)

def box12112_4_gram166 : Tree 12 := .split 0 0x0 2 3 (61999078473407) box12112_4_gram167 box12112_4_gram170
private theorem box12112_4_gram166_checked : box12112_4_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram162_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram166_run box12112_4_gram166_left_eq box12112_4_gram166_right_eq box12112_4_gram167_checked box12112_4_gram170_checked

def box12112_4_gram162 : Tree 12 := .split 1 0x7263 2 8 (-133852244287611) box12112_4_gram163 box12112_4_gram166
private theorem box12112_4_gram162_checked : box12112_4_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram161_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram162_run box12112_4_gram162_left_eq box12112_4_gram162_right_eq box12112_4_gram163_checked box12112_4_gram166_checked

private def box12112_4_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram161_right.bind (run row12112Orientation.signs 2 0x72639362))).map Grid.toRows)
private def box12112_4_gram171_run0 : Option (Grid 12) := box12112_4_gram171_run0Rows.map Grid.ofRows
private theorem box12112_4_gram171_run0_eq : (box12112_4_gram161_right.bind (run row12112Orientation.signs 2 0x72639362)) = box12112_4_gram171_run0 := by decide +kernel

private theorem box12112_4_gram171_run : box12112_4_gram161_right.bind (run row12112Orientation.signs 2 0x72639362) = box12112_4_gram171_run0 :=
  box12112_4_gram171_run0_eq

private def box12112_4_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram171_run0 0 0 2 8 (-133852244287611) false).map Grid.toRows)
private def box12112_4_gram171_left : Option (Grid 12) := box12112_4_gram171_leftRows.map Grid.ofRows
private theorem box12112_4_gram171_left_eq : splitChild? row12112Orientation.signs box12112_4_gram171_run0 0 0 2 8 (-133852244287611) false = box12112_4_gram171_left := by decide +kernel

private def box12112_4_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram171_run0 0 0 2 8 (-133852244287611) true).map Grid.toRows)
private def box12112_4_gram171_right : Option (Grid 12) := box12112_4_gram171_rightRows.map Grid.ofRows
private theorem box12112_4_gram171_right_eq : splitChild? row12112Orientation.signs box12112_4_gram171_run0 0 0 2 8 (-133852244287611) true = box12112_4_gram171_right := by decide +kernel

private def box12112_4_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram171_left.bind (run row12112Orientation.signs 7 0x7285752172857521728391838132))).map Grid.toRows)
private def box12112_4_gram172_run0 : Option (Grid 12) := box12112_4_gram172_run0Rows.map Grid.ofRows
private theorem box12112_4_gram172_run0_eq : (box12112_4_gram171_left.bind (run row12112Orientation.signs 7 0x7285752172857521728391838132)) = box12112_4_gram172_run0 := by decide +kernel

private theorem box12112_4_gram172_run : box12112_4_gram171_left.bind (run row12112Orientation.signs 7 0x7285752172857521728391838132) = box12112_4_gram172_run0 :=
  box12112_4_gram172_run0_eq

private def box12112_4_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram172_run0 0 0 2 3 (61999078473407) false).map Grid.toRows)
private def box12112_4_gram172_left : Option (Grid 12) := box12112_4_gram172_leftRows.map Grid.ofRows
private theorem box12112_4_gram172_left_eq : splitChild? row12112Orientation.signs box12112_4_gram172_run0 0 0 2 3 (61999078473407) false = box12112_4_gram172_left := by decide +kernel

private def box12112_4_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram172_run0 0 0 2 3 (61999078473407) true).map Grid.toRows)
private def box12112_4_gram172_right : Option (Grid 12) := box12112_4_gram172_rightRows.map Grid.ofRows
private theorem box12112_4_gram172_right_eq : splitChild? row12112Orientation.signs box12112_4_gram172_run0 0 0 2 3 (61999078473407) true = box12112_4_gram172_right := by decide +kernel

private def box12112_4_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram172_left.bind (run row12112Orientation.signs 32 0x61b771b6b1a5619476b37683b563b372b172a1727132a251b32186906480b1a5b563b2637263b372b1729062713284919071403176839183b263726381638063b372936243918690928676839183b263726380639362906286909286b376768390718690763271327032907172857532713270327285a194728391839362b1629062865280528632753265328132613251326032503292712130))).map Grid.toRows)
private def box12112_4_gram173_run0 : Option (Grid 12) := box12112_4_gram173_run0Rows.map Grid.ofRows
private theorem box12112_4_gram173_run0_eq : (box12112_4_gram172_left.bind (run row12112Orientation.signs 32 0x61b771b6b1a5619476b37683b563b372b172a1727132a251b32186906480b1a5b563b2637263b372b1729062713284919071403176839183b263726381638063b372936243918690928676839183b263726380639362906286909286b376768390718690763271327032907172857532713270327285a194728391839362b1629062865280528632753265328132613251326032503292712130)) = box12112_4_gram173_run0 := by decide +kernel

private def box12112_4_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram173_run0.bind (run row12112Orientation.signs 32 0x61b771b6b1a5619476b37683b563b372b172a1727132a251b32186906480b1a5b563b2637263b372b1729062713284919071403176839183b263726381638063b372936243918690928676839183b26372638063936290628690))).map Grid.toRows)
private def box12112_4_gram173_run32 : Option (Grid 12) := box12112_4_gram173_run32Rows.map Grid.ofRows
private theorem box12112_4_gram173_run32_eq : (box12112_4_gram173_run0.bind (run row12112Orientation.signs 32 0x61b771b6b1a5619476b37683b563b372b172a1727132a251b32186906480b1a5b563b2637263b372b1729062713284919071403176839183b263726381638063b372936243918690928676839183b26372638063936290628690)) = box12112_4_gram173_run32 := by decide +kernel

private def box12112_4_gram173_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram173_run32.bind (run row12112Orientation.signs 13 0x61b771b6b1a5619476b37683b563b372b172a1727132a251b321))).map Grid.toRows)
private def box12112_4_gram173_run64 : Option (Grid 12) := box12112_4_gram173_run64Rows.map Grid.ofRows
private theorem box12112_4_gram173_run64_eq : (box12112_4_gram173_run32.bind (run row12112Orientation.signs 13 0x61b771b6b1a5619476b37683b563b372b172a1727132a251b321)) = box12112_4_gram173_run64 := by decide +kernel

private theorem box12112_4_gram173_run : box12112_4_gram172_left.bind (run row12112Orientation.signs 77 0x61b771b6b1a5619476b37683b563b372b172a1727132a251b32186906480b1a5b563b2637263b372b1729062713284919071403176839183b263726381638063b372936243918690928676839183b263726380639362906286909286b376768390718690763271327032907172857532713270327285a194728391839362b1629062865280528632753265328132613251326032503292712130) = box12112_4_gram173_run64 :=
  run_from_eq row12112Orientation.signs 32 45 0x61b771b6b1a5619476b37683b563b372b172a1727132a251b32186906480b1a5b563b2637263b372b1729062713284919071403176839183b263726381638063b372936243918690928676839183b263726380639362906286909286b376768390718690763271327032907172857532713270327285a194728391839362b1629062865280528632753265328132613251326032503292712130 box12112_4_gram173_run0_eq (run_from_eq row12112Orientation.signs 32 13 0x61b771b6b1a5619476b37683b563b372b172a1727132a251b32186906480b1a5b563b2637263b372b1729062713284919071403176839183b263726381638063b372936243918690928676839183b26372638063936290628690 box12112_4_gram173_run32_eq (box12112_4_gram173_run64_eq))

def box12112_4_gram173 : Tree 12 := .close 77 0x61b771b6b1a5619476b37683b563b372b172a1727132a251b32186906480b1a5b563b2637263b372b1729062713284919071403176839183b263726381638063b372936243918690928676839183b263726380639362906286909286b376768390718690763271327032907172857532713270327285a194728391839362b1629062865280528632753265328132613251326032503292712130
private theorem box12112_4_gram173_checked : box12112_4_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram172_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram173_run (by decide +kernel)

private def box12112_4_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram172_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130))).map Grid.toRows)
private def box12112_4_gram174_run0 : Option (Grid 12) := box12112_4_gram174_run0Rows.map Grid.ofRows
private theorem box12112_4_gram174_run0_eq : (box12112_4_gram172_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130)) = box12112_4_gram174_run0 := by decide +kernel

private theorem box12112_4_gram174_run : box12112_4_gram172_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130) = box12112_4_gram174_run0 :=
  box12112_4_gram174_run0_eq

def box12112_4_gram174 : Tree 12 := .close 6 0x829692868692863292712130
private theorem box12112_4_gram174_checked : box12112_4_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram172_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram174_run (by decide +kernel)

def box12112_4_gram172 : Tree 12 := .split 7 0x7285752172857521728391838132 2 3 (61999078473407) box12112_4_gram173 box12112_4_gram174
private theorem box12112_4_gram172_checked : box12112_4_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram171_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram172_run box12112_4_gram172_left_eq box12112_4_gram172_right_eq box12112_4_gram173_checked box12112_4_gram174_checked

private theorem box12112_4_gram175_run : box12112_4_gram171_right.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram171_right :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram171_right

private def box12112_4_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram171_right 0 0 2 3 (61999078473407) false).map Grid.toRows)
private def box12112_4_gram175_left : Option (Grid 12) := box12112_4_gram175_leftRows.map Grid.ofRows
private theorem box12112_4_gram175_left_eq : splitChild? row12112Orientation.signs box12112_4_gram171_right 0 0 2 3 (61999078473407) false = box12112_4_gram175_left := by decide +kernel

private def box12112_4_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram171_right 0 0 2 3 (61999078473407) true).map Grid.toRows)
private def box12112_4_gram175_right : Option (Grid 12) := box12112_4_gram175_rightRows.map Grid.ofRows
private theorem box12112_4_gram175_right_eq : splitChild? row12112Orientation.signs box12112_4_gram171_right 0 0 2 3 (61999078473407) true = box12112_4_gram175_right := by decide +kernel

private def box12112_4_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram175_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151baa1b8a8b5b1a5b873b563b263b372a152b832b132a2b1b321b1a5b563b263b372b172b263b37271327283b263b37272818132b165a19472839183b26393628152653281326132513292712130))).map Grid.toRows)
private def box12112_4_gram176_run0 : Option (Grid 12) := box12112_4_gram176_run0Rows.map Grid.ofRows
private theorem box12112_4_gram176_run0_eq : (box12112_4_gram175_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151baa1b8a8b5b1a5b873b563b263b372a152b832b132a2b1b321b1a5b563b263b372b172b263b37271327283b263b37272818132b165a19472839183b26393628152653281326132513292712130)) = box12112_4_gram176_run0 := by decide +kernel

private def box12112_4_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram176_run0.bind (run row12112Orientation.signs 11 0xb1a2a152a2b1a25151baa1b8a8b5b1a5b873b563b263))).map Grid.toRows)
private def box12112_4_gram176_run32 : Option (Grid 12) := box12112_4_gram176_run32Rows.map Grid.ofRows
private theorem box12112_4_gram176_run32_eq : (box12112_4_gram176_run0.bind (run row12112Orientation.signs 11 0xb1a2a152a2b1a25151baa1b8a8b5b1a5b873b563b263)) = box12112_4_gram176_run32 := by decide +kernel

private theorem box12112_4_gram176_run : box12112_4_gram175_left.bind (run row12112Orientation.signs 43 0xb1a2a152a2b1a25151baa1b8a8b5b1a5b873b563b263b372a152b832b132a2b1b321b1a5b563b263b372b172b263b37271327283b263b37272818132b165a19472839183b26393628152653281326132513292712130) = box12112_4_gram176_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb1a2a152a2b1a25151baa1b8a8b5b1a5b873b563b263b372a152b832b132a2b1b321b1a5b563b263b372b172b263b37271327283b263b37272818132b165a19472839183b26393628152653281326132513292712130 box12112_4_gram176_run0_eq (box12112_4_gram176_run32_eq)

def box12112_4_gram176 : Tree 12 := .close 43 0xb1a2a152a2b1a25151baa1b8a8b5b1a5b873b563b263b372a152b832b132a2b1b321b1a5b563b263b372b172b263b37271327283b263b37272818132b165a19472839183b26393628152653281326132513292712130
private theorem box12112_4_gram176_checked : box12112_4_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram175_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram176_run (by decide +kernel)

private def box12112_4_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram175_right.bind (run row12112Orientation.signs 32 0x7263806370329071869076837263806370328690768372638063907186907683806370329071869072638063703290717683726370328690768372638063869076838063869090717032728586929271752172839183726393629062863281325132603292712130))).map Grid.toRows)
private def box12112_4_gram177_run0 : Option (Grid 12) := box12112_4_gram177_run0Rows.map Grid.ofRows
private theorem box12112_4_gram177_run0_eq : (box12112_4_gram175_right.bind (run row12112Orientation.signs 32 0x7263806370329071869076837263806370328690768372638063907186907683806370329071869072638063703290717683726370328690768372638063869076838063869090717032728586929271752172839183726393629062863281325132603292712130)) = box12112_4_gram177_run0 := by decide +kernel

private def box12112_4_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram177_run0.bind (run row12112Orientation.signs 20 0x72638063703290718690768372638063703286907683726380639071869076838063703290718690))).map Grid.toRows)
private def box12112_4_gram177_run32 : Option (Grid 12) := box12112_4_gram177_run32Rows.map Grid.ofRows
private theorem box12112_4_gram177_run32_eq : (box12112_4_gram177_run0.bind (run row12112Orientation.signs 20 0x72638063703290718690768372638063703286907683726380639071869076838063703290718690)) = box12112_4_gram177_run32 := by decide +kernel

private theorem box12112_4_gram177_run : box12112_4_gram175_right.bind (run row12112Orientation.signs 52 0x7263806370329071869076837263806370328690768372638063907186907683806370329071869072638063703290717683726370328690768372638063869076838063869090717032728586929271752172839183726393629062863281325132603292712130) = box12112_4_gram177_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x7263806370329071869076837263806370328690768372638063907186907683806370329071869072638063703290717683726370328690768372638063869076838063869090717032728586929271752172839183726393629062863281325132603292712130 box12112_4_gram177_run0_eq (box12112_4_gram177_run32_eq)

private def box12112_4_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram177_run32 0 0 3 6 (-1048045653849) false).map Grid.toRows)
private def box12112_4_gram177_left : Option (Grid 12) := box12112_4_gram177_leftRows.map Grid.ofRows
private theorem box12112_4_gram177_left_eq : splitChild? row12112Orientation.signs box12112_4_gram177_run32 0 0 3 6 (-1048045653849) false = box12112_4_gram177_left := by decide +kernel

private def box12112_4_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram177_run32 0 0 3 6 (-1048045653849) true).map Grid.toRows)
private def box12112_4_gram177_right : Option (Grid 12) := box12112_4_gram177_rightRows.map Grid.ofRows
private theorem box12112_4_gram177_right_eq : splitChild? row12112Orientation.signs box12112_4_gram177_run32 0 0 3 6 (-1048045653849) true = box12112_4_gram177_right := by decide +kernel

private def box12112_4_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram177_left.bind (run row12112Orientation.signs 32 0xb683b873b863b372b3218690b1a5b563b263726380636582b1729062713251329071869053869286b37676837183b2637263816380637063658290718690b376a194768391837183816380639362b16290628632653261327032603290718690))).map Grid.toRows)
private def box12112_4_gram178_run0 : Option (Grid 12) := box12112_4_gram178_run0Rows.map Grid.ofRows
private theorem box12112_4_gram178_run0_eq : (box12112_4_gram177_left.bind (run row12112Orientation.signs 32 0xb683b873b863b372b3218690b1a5b563b263726380636582b1729062713251329071869053869286b37676837183b2637263816380637063658290718690b376a194768391837183816380639362b16290628632653261327032603290718690)) = box12112_4_gram178_run0 := by decide +kernel

private def box12112_4_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram178_run0.bind (run row12112Orientation.signs 16 0xb683b873b863b372b3218690b1a5b563b263726380636582b172906271325132))).map Grid.toRows)
private def box12112_4_gram178_run32 : Option (Grid 12) := box12112_4_gram178_run32Rows.map Grid.ofRows
private theorem box12112_4_gram178_run32_eq : (box12112_4_gram178_run0.bind (run row12112Orientation.signs 16 0xb683b873b863b372b3218690b1a5b563b263726380636582b172906271325132)) = box12112_4_gram178_run32 := by decide +kernel

private theorem box12112_4_gram178_run : box12112_4_gram177_left.bind (run row12112Orientation.signs 48 0xb683b873b863b372b3218690b1a5b563b263726380636582b1729062713251329071869053869286b37676837183b2637263816380637063658290718690b376a194768391837183816380639362b16290628632653261327032603290718690) = box12112_4_gram178_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb683b873b863b372b3218690b1a5b563b263726380636582b1729062713251329071869053869286b37676837183b2637263816380637063658290718690b376a194768391837183816380639362b16290628632653261327032603290718690 box12112_4_gram178_run0_eq (box12112_4_gram178_run32_eq)

def box12112_4_gram178 : Tree 12 := .close 48 0xb683b873b863b372b3218690b1a5b563b263726380636582b1729062713251329071869053869286b37676837183b2637263816380637063658290718690b376a194768391837183816380639362b16290628632653261327032603290718690
private theorem box12112_4_gram178_checked : box12112_4_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram177_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram178_run (by decide +kernel)

private def box12112_4_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram177_right.bind (run row12112Orientation.signs 32 0xb873b863b37272b1b271b321b1a5b563b2637263b372b1727132513253867683b26372638690b3767683806390718690a1949183806370639362b162906265327132613260329071))).map Grid.toRows)
private def box12112_4_gram179_run0 : Option (Grid 12) := box12112_4_gram179_run0Rows.map Grid.ofRows
private theorem box12112_4_gram179_run0_eq : (box12112_4_gram177_right.bind (run row12112Orientation.signs 32 0xb873b863b37272b1b271b321b1a5b563b2637263b372b1727132513253867683b26372638690b3767683806390718690a1949183806370639362b162906265327132613260329071)) = box12112_4_gram179_run0 := by decide +kernel

private def box12112_4_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram179_run0.bind (run row12112Orientation.signs 4 0xb873b863b37272b1))).map Grid.toRows)
private def box12112_4_gram179_run32 : Option (Grid 12) := box12112_4_gram179_run32Rows.map Grid.ofRows
private theorem box12112_4_gram179_run32_eq : (box12112_4_gram179_run0.bind (run row12112Orientation.signs 4 0xb873b863b37272b1)) = box12112_4_gram179_run32 := by decide +kernel

private theorem box12112_4_gram179_run : box12112_4_gram177_right.bind (run row12112Orientation.signs 36 0xb873b863b37272b1b271b321b1a5b563b2637263b372b1727132513253867683b26372638690b3767683806390718690a1949183806370639362b162906265327132613260329071) = box12112_4_gram179_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb873b863b37272b1b271b321b1a5b563b2637263b372b1727132513253867683b26372638690b3767683806390718690a1949183806370639362b162906265327132613260329071 box12112_4_gram179_run0_eq (box12112_4_gram179_run32_eq)

def box12112_4_gram179 : Tree 12 := .close 36 0xb873b863b37272b1b271b321b1a5b563b2637263b372b1727132513253867683b26372638690b3767683806390718690a1949183806370639362b162906265327132613260329071
private theorem box12112_4_gram179_checked : box12112_4_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram177_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram179_run (by decide +kernel)

def box12112_4_gram177 : Tree 12 := .split 52 0x7263806370329071869076837263806370328690768372638063907186907683806370329071869072638063703290717683726370328690768372638063869076838063869090717032728586929271752172839183726393629062863281325132603292712130 3 6 (-1048045653849) box12112_4_gram178 box12112_4_gram179
private theorem box12112_4_gram177_checked : box12112_4_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram175_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram177_run box12112_4_gram177_left_eq box12112_4_gram177_right_eq box12112_4_gram178_checked box12112_4_gram179_checked

def box12112_4_gram175 : Tree 12 := .split 0 0x0 2 3 (61999078473407) box12112_4_gram176 box12112_4_gram177
private theorem box12112_4_gram175_checked : box12112_4_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram171_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram175_run box12112_4_gram175_left_eq box12112_4_gram175_right_eq box12112_4_gram176_checked box12112_4_gram177_checked

def box12112_4_gram171 : Tree 12 := .split 2 0x72639362 2 8 (-133852244287611) box12112_4_gram172 box12112_4_gram175
private theorem box12112_4_gram171_checked : box12112_4_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram161_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram171_run box12112_4_gram171_left_eq box12112_4_gram171_right_eq box12112_4_gram172_checked box12112_4_gram175_checked

def box12112_4_gram161 : Tree 12 := .split 8 0x51329271512072835063653260322130 3 6 (-13151546745596) box12112_4_gram162 box12112_4_gram171
theorem box12112_4_gram161_checked : box12112_4_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram139_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram161_run box12112_4_gram161_left_eq box12112_4_gram161_right_eq box12112_4_gram162_checked box12112_4_gram171_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
