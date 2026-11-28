module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.Bounds

/-! # Gram checks for row 12112 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_3_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram135_right.bind (run row12112Orientation.signs 8 0x51329271512072835063653260322130))).map Grid.toRows)
private def box12112_3_gram157_run0 : Option (Grid 12) := box12112_3_gram157_run0Rows.map Grid.ofRows
private theorem box12112_3_gram157_run0_eq : (box12112_3_gram135_right.bind (run row12112Orientation.signs 8 0x51329271512072835063653260322130)) = box12112_3_gram157_run0 := by decide +kernel

private theorem box12112_3_gram157_run : box12112_3_gram135_right.bind (run row12112Orientation.signs 8 0x51329271512072835063653260322130) = box12112_3_gram157_run0 :=
  box12112_3_gram157_run0_eq

private def box12112_3_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram157_run0 0 0 3 6 (-13577571635840) false).map Grid.toRows)
private def box12112_3_gram157_left : Option (Grid 12) := box12112_3_gram157_leftRows.map Grid.ofRows
private theorem box12112_3_gram157_left_eq : splitChild? row12112Orientation.signs box12112_3_gram157_run0 0 0 3 6 (-13577571635840) false = box12112_3_gram157_left := by decide +kernel

private def box12112_3_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram157_run0 0 0 3 6 (-13577571635840) true).map Grid.toRows)
private def box12112_3_gram157_right : Option (Grid 12) := box12112_3_gram157_rightRows.map Grid.ofRows
private theorem box12112_3_gram157_right_eq : splitChild? row12112Orientation.signs box12112_3_gram157_run0 0 0 3 6 (-13577571635840) true = box12112_3_gram157_right := by decide +kernel

private def box12112_3_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram157_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_3_gram158_run0 : Option (Grid 12) := box12112_3_gram158_run0Rows.map Grid.ofRows
private theorem box12112_3_gram158_run0_eq : (box12112_3_gram157_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_3_gram158_run0 := by decide +kernel

private theorem box12112_3_gram158_run : box12112_3_gram157_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_3_gram158_run0 :=
  box12112_3_gram158_run0_eq

private def box12112_3_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram158_run0 0 0 2 8 (-133535555458156) false).map Grid.toRows)
private def box12112_3_gram158_left : Option (Grid 12) := box12112_3_gram158_leftRows.map Grid.ofRows
private theorem box12112_3_gram158_left_eq : splitChild? row12112Orientation.signs box12112_3_gram158_run0 0 0 2 8 (-133535555458156) false = box12112_3_gram158_left := by decide +kernel

private def box12112_3_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram158_run0 0 0 2 8 (-133535555458156) true).map Grid.toRows)
private def box12112_3_gram158_right : Option (Grid 12) := box12112_3_gram158_rightRows.map Grid.ofRows
private theorem box12112_3_gram158_right_eq : splitChild? row12112Orientation.signs box12112_3_gram158_run0 0 0 2 8 (-133535555458156) true = box12112_3_gram158_right := by decide +kernel

private def box12112_3_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram158_left.bind (run row12112Orientation.signs 3 0x728575217283))).map Grid.toRows)
private def box12112_3_gram159_run0 : Option (Grid 12) := box12112_3_gram159_run0Rows.map Grid.ofRows
private theorem box12112_3_gram159_run0_eq : (box12112_3_gram158_left.bind (run row12112Orientation.signs 3 0x728575217283)) = box12112_3_gram159_run0 := by decide +kernel

private theorem box12112_3_gram159_run : box12112_3_gram158_left.bind (run row12112Orientation.signs 3 0x728575217283) = box12112_3_gram159_run0 :=
  box12112_3_gram159_run0_eq

private def box12112_3_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram159_run0 0 0 2 3 (61835483174425) false).map Grid.toRows)
private def box12112_3_gram159_left : Option (Grid 12) := box12112_3_gram159_leftRows.map Grid.ofRows
private theorem box12112_3_gram159_left_eq : splitChild? row12112Orientation.signs box12112_3_gram159_run0 0 0 2 3 (61835483174425) false = box12112_3_gram159_left := by decide +kernel

private def box12112_3_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram159_run0 0 0 2 3 (61835483174425) true).map Grid.toRows)
private def box12112_3_gram159_right : Option (Grid 12) := box12112_3_gram159_rightRows.map Grid.ofRows
private theorem box12112_3_gram159_right_eq : splitChild? row12112Orientation.signs box12112_3_gram159_run0 0 0 2 3 (61835483174425) true = box12112_3_gram159_right := by decide +kernel

private def box12112_3_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram159_left.bind (run row12112Orientation.signs 26 0x82969286863292718690829692868692713292719071728572839183718393629062815286327532813251327032603292712130))).map Grid.toRows)
private def box12112_3_gram160_run0 : Option (Grid 12) := box12112_3_gram160_run0Rows.map Grid.ofRows
private theorem box12112_3_gram160_run0_eq : (box12112_3_gram159_left.bind (run row12112Orientation.signs 26 0x82969286863292718690829692868692713292719071728572839183718393629062815286327532813251327032603292712130)) = box12112_3_gram160_run0 := by decide +kernel

private theorem box12112_3_gram160_run : box12112_3_gram159_left.bind (run row12112Orientation.signs 26 0x82969286863292718690829692868692713292719071728572839183718393629062815286327532813251327032603292712130) = box12112_3_gram160_run0 :=
  box12112_3_gram160_run0_eq

def box12112_3_gram160 : Tree 12 := .close 26 0x82969286863292718690829692868692713292719071728572839183718393629062815286327532813251327032603292712130
private theorem box12112_3_gram160_checked : box12112_3_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram159_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram160_run (by decide +kernel)

private def box12112_3_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram159_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130))).map Grid.toRows)
private def box12112_3_gram161_run0 : Option (Grid 12) := box12112_3_gram161_run0Rows.map Grid.ofRows
private theorem box12112_3_gram161_run0_eq : (box12112_3_gram159_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130)) = box12112_3_gram161_run0 := by decide +kernel

private theorem box12112_3_gram161_run : box12112_3_gram159_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130) = box12112_3_gram161_run0 :=
  box12112_3_gram161_run0_eq

def box12112_3_gram161 : Tree 12 := .close 8 0x92869285869295628632653292712130
private theorem box12112_3_gram161_checked : box12112_3_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram159_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram161_run (by decide +kernel)

def box12112_3_gram159 : Tree 12 := .split 3 0x728575217283 2 3 (61835483174425) box12112_3_gram160 box12112_3_gram161
private theorem box12112_3_gram159_checked : box12112_3_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram158_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram159_run box12112_3_gram159_left_eq box12112_3_gram159_right_eq box12112_3_gram160_checked box12112_3_gram161_checked

private theorem box12112_3_gram162_run : box12112_3_gram158_right.bind (run row12112Orientation.signs 0 0x0) = box12112_3_gram158_right :=
  run_from_zero row12112Orientation.signs 0 box12112_3_gram158_right

private def box12112_3_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram158_right 0 0 2 3 (61835483174425) false).map Grid.toRows)
private def box12112_3_gram162_left : Option (Grid 12) := box12112_3_gram162_leftRows.map Grid.ofRows
private theorem box12112_3_gram162_left_eq : splitChild? row12112Orientation.signs box12112_3_gram158_right 0 0 2 3 (61835483174425) false = box12112_3_gram162_left := by decide +kernel

private def box12112_3_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram158_right 0 0 2 3 (61835483174425) true).map Grid.toRows)
private def box12112_3_gram162_right : Option (Grid 12) := box12112_3_gram162_rightRows.map Grid.ofRows
private theorem box12112_3_gram162_right_eq : splitChild? row12112Orientation.signs box12112_3_gram158_right 0 0 2 3 (61835483174425) true = box12112_3_gram162_right := by decide +kernel

private def box12112_3_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram162_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b26390718690b296907371327032927190717283905271327032728181329271728391839362b162865281526532813261325132603292712130))).map Grid.toRows)
private def box12112_3_gram163_run0 : Option (Grid 12) := box12112_3_gram163_run0Rows.map Grid.ofRows
private theorem box12112_3_gram163_run0_eq : (box12112_3_gram162_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b26390718690b296907371327032927190717283905271327032728181329271728391839362b162865281526532813261325132603292712130)) = box12112_3_gram163_run0 := by decide +kernel

private def box12112_3_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram163_run0.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b372b263b372b263))).map Grid.toRows)
private def box12112_3_gram163_run32 : Option (Grid 12) := box12112_3_gram163_run32Rows.map Grid.ofRows
private theorem box12112_3_gram163_run32_eq : (box12112_3_gram163_run0.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b372b263b372b263)) = box12112_3_gram163_run32 := by decide +kernel

private theorem box12112_3_gram163_run : box12112_3_gram162_left.bind (run row12112Orientation.signs 43 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b26390718690b296907371327032927190717283905271327032728181329271728391839362b162865281526532813261325132603292712130) = box12112_3_gram163_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b26390718690b296907371327032927190717283905271327032728181329271728391839362b162865281526532813261325132603292712130 box12112_3_gram163_run0_eq (box12112_3_gram163_run32_eq)

private def box12112_3_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram163_run32 0 0 3 6 (-25694478668519) false).map Grid.toRows)
private def box12112_3_gram163_left : Option (Grid 12) := box12112_3_gram163_leftRows.map Grid.ofRows
private theorem box12112_3_gram163_left_eq : splitChild? row12112Orientation.signs box12112_3_gram163_run32 0 0 3 6 (-25694478668519) false = box12112_3_gram163_left := by decide +kernel

private def box12112_3_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram163_run32 0 0 3 6 (-25694478668519) true).map Grid.toRows)
private def box12112_3_gram163_right : Option (Grid 12) := box12112_3_gram163_rightRows.map Grid.ofRows
private theorem box12112_3_gram163_right_eq : splitChild? row12112Orientation.signs box12112_3_gram163_run32 0 0 3 6 (-25694478668519) true = box12112_3_gram163_right := by decide +kernel

private def box12112_3_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram163_left.bind (run row12112Orientation.signs 32 0x21b7b1a5a1949183b5639362a15265325132a2b1a25153869286b1a5a1949183b3729362b132869092869073b563b26380637063b372869076b3b2638063b37293629062863265326032))).map Grid.toRows)
private def box12112_3_gram164_run0 : Option (Grid 12) := box12112_3_gram164_run0Rows.map Grid.ofRows
private theorem box12112_3_gram164_run0_eq : (box12112_3_gram163_left.bind (run row12112Orientation.signs 32 0x21b7b1a5a1949183b5639362a15265325132a2b1a25153869286b1a5a1949183b3729362b132869092869073b563b26380637063b372869076b3b2638063b37293629062863265326032)) = box12112_3_gram164_run0 := by decide +kernel

private def box12112_3_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram164_run0.bind (run row12112Orientation.signs 5 0x21b7b1a5a1949183b563))).map Grid.toRows)
private def box12112_3_gram164_run32 : Option (Grid 12) := box12112_3_gram164_run32Rows.map Grid.ofRows
private theorem box12112_3_gram164_run32_eq : (box12112_3_gram164_run0.bind (run row12112Orientation.signs 5 0x21b7b1a5a1949183b563)) = box12112_3_gram164_run32 := by decide +kernel

private theorem box12112_3_gram164_run : box12112_3_gram163_left.bind (run row12112Orientation.signs 37 0x21b7b1a5a1949183b5639362a15265325132a2b1a25153869286b1a5a1949183b3729362b132869092869073b563b26380637063b372869076b3b2638063b37293629062863265326032) = box12112_3_gram164_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x21b7b1a5a1949183b5639362a15265325132a2b1a25153869286b1a5a1949183b3729362b132869092869073b563b26380637063b372869076b3b2638063b37293629062863265326032 box12112_3_gram164_run0_eq (box12112_3_gram164_run32_eq)

def box12112_3_gram164 : Tree 12 := .close 37 0x21b7b1a5a1949183b5639362a15265325132a2b1a25153869286b1a5a1949183b3729362b132869092869073b563b26380637063b372869076b3b2638063b37293629062863265326032
private theorem box12112_3_gram164_checked : box12112_3_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram163_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram164_run (by decide +kernel)

private def box12112_3_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram163_right.bind (run row12112Orientation.signs 19 0x927676b37683b372b3218690b1a5a1949183b563b2638063b3729362906286326532b1326032))).map Grid.toRows)
private def box12112_3_gram165_run0 : Option (Grid 12) := box12112_3_gram165_run0Rows.map Grid.ofRows
private theorem box12112_3_gram165_run0_eq : (box12112_3_gram163_right.bind (run row12112Orientation.signs 19 0x927676b37683b372b3218690b1a5a1949183b563b2638063b3729362906286326532b1326032)) = box12112_3_gram165_run0 := by decide +kernel

private theorem box12112_3_gram165_run : box12112_3_gram163_right.bind (run row12112Orientation.signs 19 0x927676b37683b372b3218690b1a5a1949183b563b2638063b3729362906286326532b1326032) = box12112_3_gram165_run0 :=
  box12112_3_gram165_run0_eq

def box12112_3_gram165 : Tree 12 := .close 19 0x927676b37683b372b3218690b1a5a1949183b563b2638063b3729362906286326532b1326032
private theorem box12112_3_gram165_checked : box12112_3_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram163_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram165_run (by decide +kernel)

def box12112_3_gram163 : Tree 12 := .split 43 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b26390718690b296907371327032927190717283905271327032728181329271728391839362b162865281526532813261325132603292712130 3 6 (-25694478668519) box12112_3_gram164 box12112_3_gram165
private theorem box12112_3_gram163_checked : box12112_3_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram162_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram163_run box12112_3_gram163_left_eq box12112_3_gram163_right_eq box12112_3_gram164_checked box12112_3_gram165_checked

private def box12112_3_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram162_right.bind (run row12112Orientation.signs 32 0x63106198609881969186816380638690619881939183936290528690958692868063658290718690905270329071902172858692958295627032927175217283918372639362863265328132613251326032503292712130))).map Grid.toRows)
private def box12112_3_gram166_run0 : Option (Grid 12) := box12112_3_gram166_run0Rows.map Grid.ofRows
private theorem box12112_3_gram166_run0_eq : (box12112_3_gram162_right.bind (run row12112Orientation.signs 32 0x63106198609881969186816380638690619881939183936290528690958692868063658290718690905270329071902172858692958295627032927175217283918372639362863265328132613251326032503292712130)) = box12112_3_gram166_run0 := by decide +kernel

private def box12112_3_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram166_run0.bind (run row12112Orientation.signs 12 0x631061986098819691868163806386906198819391839362))).map Grid.toRows)
private def box12112_3_gram166_run32 : Option (Grid 12) := box12112_3_gram166_run32Rows.map Grid.ofRows
private theorem box12112_3_gram166_run32_eq : (box12112_3_gram166_run0.bind (run row12112Orientation.signs 12 0x631061986098819691868163806386906198819391839362)) = box12112_3_gram166_run32 := by decide +kernel

private theorem box12112_3_gram166_run : box12112_3_gram162_right.bind (run row12112Orientation.signs 44 0x63106198609881969186816380638690619881939183936290528690958692868063658290718690905270329071902172858692958295627032927175217283918372639362863265328132613251326032503292712130) = box12112_3_gram166_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x63106198609881969186816380638690619881939183936290528690958692868063658290718690905270329071902172858692958295627032927175217283918372639362863265328132613251326032503292712130 box12112_3_gram166_run0_eq (box12112_3_gram166_run32_eq)

def box12112_3_gram166 : Tree 12 := .close 44 0x63106198609881969186816380638690619881939183936290528690958692868063658290718690905270329071902172858692958295627032927175217283918372639362863265328132613251326032503292712130
private theorem box12112_3_gram166_checked : box12112_3_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram162_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram166_run (by decide +kernel)

def box12112_3_gram162 : Tree 12 := .split 0 0x0 2 3 (61835483174425) box12112_3_gram163 box12112_3_gram166
private theorem box12112_3_gram162_checked : box12112_3_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram158_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram162_run box12112_3_gram162_left_eq box12112_3_gram162_right_eq box12112_3_gram163_checked box12112_3_gram166_checked

def box12112_3_gram158 : Tree 12 := .split 1 0x7263 2 8 (-133535555458156) box12112_3_gram159 box12112_3_gram162
private theorem box12112_3_gram158_checked : box12112_3_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram157_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram158_run box12112_3_gram158_left_eq box12112_3_gram158_right_eq box12112_3_gram159_checked box12112_3_gram162_checked

private def box12112_3_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram157_right.bind (run row12112Orientation.signs 2 0x72639362))).map Grid.toRows)
private def box12112_3_gram167_run0 : Option (Grid 12) := box12112_3_gram167_run0Rows.map Grid.ofRows
private theorem box12112_3_gram167_run0_eq : (box12112_3_gram157_right.bind (run row12112Orientation.signs 2 0x72639362)) = box12112_3_gram167_run0 := by decide +kernel

private theorem box12112_3_gram167_run : box12112_3_gram157_right.bind (run row12112Orientation.signs 2 0x72639362) = box12112_3_gram167_run0 :=
  box12112_3_gram167_run0_eq

private def box12112_3_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram167_run0 0 0 2 8 (-133535555458156) false).map Grid.toRows)
private def box12112_3_gram167_left : Option (Grid 12) := box12112_3_gram167_leftRows.map Grid.ofRows
private theorem box12112_3_gram167_left_eq : splitChild? row12112Orientation.signs box12112_3_gram167_run0 0 0 2 8 (-133535555458156) false = box12112_3_gram167_left := by decide +kernel

private def box12112_3_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram167_run0 0 0 2 8 (-133535555458156) true).map Grid.toRows)
private def box12112_3_gram167_right : Option (Grid 12) := box12112_3_gram167_rightRows.map Grid.ofRows
private theorem box12112_3_gram167_right_eq : splitChild? row12112Orientation.signs box12112_3_gram167_run0 0 0 2 8 (-133535555458156) true = box12112_3_gram167_right := by decide +kernel

private def box12112_3_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram167_left.bind (run row12112Orientation.signs 9 0x728575217285752172857521728391838132))).map Grid.toRows)
private def box12112_3_gram168_run0 : Option (Grid 12) := box12112_3_gram168_run0Rows.map Grid.ofRows
private theorem box12112_3_gram168_run0_eq : (box12112_3_gram167_left.bind (run row12112Orientation.signs 9 0x728575217285752172857521728391838132)) = box12112_3_gram168_run0 := by decide +kernel

private theorem box12112_3_gram168_run : box12112_3_gram167_left.bind (run row12112Orientation.signs 9 0x728575217285752172857521728391838132) = box12112_3_gram168_run0 :=
  box12112_3_gram168_run0_eq

private def box12112_3_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram168_run0 0 0 2 3 (61835483174425) false).map Grid.toRows)
private def box12112_3_gram168_left : Option (Grid 12) := box12112_3_gram168_leftRows.map Grid.ofRows
private theorem box12112_3_gram168_left_eq : splitChild? row12112Orientation.signs box12112_3_gram168_run0 0 0 2 3 (61835483174425) false = box12112_3_gram168_left := by decide +kernel

private def box12112_3_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram168_run0 0 0 2 3 (61835483174425) true).map Grid.toRows)
private def box12112_3_gram168_right : Option (Grid 12) := box12112_3_gram168_rightRows.map Grid.ofRows
private theorem box12112_3_gram168_right_eq : splitChild? row12112Orientation.signs box12112_3_gram168_run0 0 0 2 3 (61835483174425) true = box12112_3_gram168_right := by decide +kernel

private def box12112_3_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram168_left.bind (run row12112Orientation.signs 32 0xb194b983b873b463b372b172b962b432713272b1b2719271b32143216480421042969286b1a5b563b26372638063b372a17271328491a25140318690648076839183b263726381638063b372a172936290627132849143918690928676839183b2637263806393629062907186909286b3767683806371327032907186907285753271327032907140317285869276327532713270324391a2517285a194728391839362b1629062815280528632753265328132613251326032503292712130))).map Grid.toRows)
private def box12112_3_gram169_run0 : Option (Grid 12) := box12112_3_gram169_run0Rows.map Grid.ofRows
private theorem box12112_3_gram169_run0_eq : (box12112_3_gram168_left.bind (run row12112Orientation.signs 32 0xb194b983b873b463b372b172b962b432713272b1b2719271b32143216480421042969286b1a5b563b26372638063b372a17271328491a25140318690648076839183b263726381638063b372a172936290627132849143918690928676839183b2637263806393629062907186909286b3767683806371327032907186907285753271327032907140317285869276327532713270324391a2517285a194728391839362b1629062815280528632753265328132613251326032503292712130)) = box12112_3_gram169_run0 := by decide +kernel

private def box12112_3_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram169_run0.bind (run row12112Orientation.signs 32 0xb194b983b873b463b372b172b962b432713272b1b2719271b32143216480421042969286b1a5b563b26372638063b372a17271328491a25140318690648076839183b263726381638063b372a172936290627132849143918690928676839183b2637263806393629062907186909286b3767683806371327032907186907285))).map Grid.toRows)
private def box12112_3_gram169_run32 : Option (Grid 12) := box12112_3_gram169_run32Rows.map Grid.ofRows
private theorem box12112_3_gram169_run32_eq : (box12112_3_gram169_run0.bind (run row12112Orientation.signs 32 0xb194b983b873b463b372b172b962b432713272b1b2719271b32143216480421042969286b1a5b563b26372638063b372a17271328491a25140318690648076839183b263726381638063b372a172936290627132849143918690928676839183b2637263806393629062907186909286b3767683806371327032907186907285)) = box12112_3_gram169_run32 := by decide +kernel

private def box12112_3_gram169_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram169_run32.bind (run row12112Orientation.signs 32 0xb194b983b873b463b372b172b962b432713272b1b2719271b32143216480421042969286b1a5b563b26372638063b372a17271328491a2514031869064807683))).map Grid.toRows)
private def box12112_3_gram169_run64 : Option (Grid 12) := box12112_3_gram169_run64Rows.map Grid.ofRows
private theorem box12112_3_gram169_run64_eq : (box12112_3_gram169_run32.bind (run row12112Orientation.signs 32 0xb194b983b873b463b372b172b962b432713272b1b2719271b32143216480421042969286b1a5b563b26372638063b372a17271328491a2514031869064807683)) = box12112_3_gram169_run64 := by decide +kernel

private theorem box12112_3_gram169_run : box12112_3_gram168_left.bind (run row12112Orientation.signs 96 0xb194b983b873b463b372b172b962b432713272b1b2719271b32143216480421042969286b1a5b563b26372638063b372a17271328491a25140318690648076839183b263726381638063b372a172936290627132849143918690928676839183b2637263806393629062907186909286b3767683806371327032907186907285753271327032907140317285869276327532713270324391a2517285a194728391839362b1629062815280528632753265328132613251326032503292712130) = box12112_3_gram169_run64 :=
  run_from_eq row12112Orientation.signs 32 64 0xb194b983b873b463b372b172b962b432713272b1b2719271b32143216480421042969286b1a5b563b26372638063b372a17271328491a25140318690648076839183b263726381638063b372a172936290627132849143918690928676839183b2637263806393629062907186909286b3767683806371327032907186907285753271327032907140317285869276327532713270324391a2517285a194728391839362b1629062815280528632753265328132613251326032503292712130 box12112_3_gram169_run0_eq (run_from_eq row12112Orientation.signs 32 32 0xb194b983b873b463b372b172b962b432713272b1b2719271b32143216480421042969286b1a5b563b26372638063b372a17271328491a25140318690648076839183b263726381638063b372a172936290627132849143918690928676839183b2637263806393629062907186909286b3767683806371327032907186907285 box12112_3_gram169_run32_eq (box12112_3_gram169_run64_eq))

def box12112_3_gram169 : Tree 12 := .close 96 0xb194b983b873b463b372b172b962b432713272b1b2719271b32143216480421042969286b1a5b563b26372638063b372a17271328491a25140318690648076839183b263726381638063b372a172936290627132849143918690928676839183b2637263806393629062907186909286b3767683806371327032907186907285753271327032907140317285869276327532713270324391a2517285a194728391839362b1629062815280528632753265328132613251326032503292712130
private theorem box12112_3_gram169_checked : box12112_3_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram168_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram169_run (by decide +kernel)

private def box12112_3_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram168_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130))).map Grid.toRows)
private def box12112_3_gram170_run0 : Option (Grid 12) := box12112_3_gram170_run0Rows.map Grid.ofRows
private theorem box12112_3_gram170_run0_eq : (box12112_3_gram168_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130)) = box12112_3_gram170_run0 := by decide +kernel

private theorem box12112_3_gram170_run : box12112_3_gram168_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130) = box12112_3_gram170_run0 :=
  box12112_3_gram170_run0_eq

def box12112_3_gram170 : Tree 12 := .close 6 0x829692868692863292712130
private theorem box12112_3_gram170_checked : box12112_3_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram168_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram170_run (by decide +kernel)

def box12112_3_gram168 : Tree 12 := .split 9 0x728575217285752172857521728391838132 2 3 (61835483174425) box12112_3_gram169 box12112_3_gram170
private theorem box12112_3_gram168_checked : box12112_3_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram167_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram168_run box12112_3_gram168_left_eq box12112_3_gram168_right_eq box12112_3_gram169_checked box12112_3_gram170_checked

private theorem box12112_3_gram171_run : box12112_3_gram167_right.bind (run row12112Orientation.signs 0 0x0) = box12112_3_gram167_right :=
  run_from_zero row12112Orientation.signs 0 box12112_3_gram167_right

private def box12112_3_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram167_right 0 0 2 3 (61835483174425) false).map Grid.toRows)
private def box12112_3_gram171_left : Option (Grid 12) := box12112_3_gram171_leftRows.map Grid.ofRows
private theorem box12112_3_gram171_left_eq : splitChild? row12112Orientation.signs box12112_3_gram167_right 0 0 2 3 (61835483174425) false = box12112_3_gram171_left := by decide +kernel

private def box12112_3_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram167_right 0 0 2 3 (61835483174425) true).map Grid.toRows)
private def box12112_3_gram171_right : Option (Grid 12) := box12112_3_gram171_rightRows.map Grid.ofRows
private theorem box12112_3_gram171_right_eq : splitChild? row12112Orientation.signs box12112_3_gram167_right 0 0 2 3 (61835483174425) true = box12112_3_gram171_right := by decide +kernel

private def box12112_3_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram171_left.bind (run row12112Orientation.signs 32 0x825151baa1b8a8b5b1a5b873b563b372a152b832b132a2b1b321b1a5b563b263b372b172b263b3727283b263b37272818132b165a19472839183b26393628152653281326132513292712130))).map Grid.toRows)
private def box12112_3_gram172_run0 : Option (Grid 12) := box12112_3_gram172_run0Rows.map Grid.ofRows
private theorem box12112_3_gram172_run0_eq : (box12112_3_gram171_left.bind (run row12112Orientation.signs 32 0x825151baa1b8a8b5b1a5b873b563b372a152b832b132a2b1b321b1a5b563b263b372b172b263b3727283b263b37272818132b165a19472839183b26393628152653281326132513292712130)) = box12112_3_gram172_run0 := by decide +kernel

private def box12112_3_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram172_run0.bind (run row12112Orientation.signs 6 0x825151baa1b8a8b5b1a5b873))).map Grid.toRows)
private def box12112_3_gram172_run32 : Option (Grid 12) := box12112_3_gram172_run32Rows.map Grid.ofRows
private theorem box12112_3_gram172_run32_eq : (box12112_3_gram172_run0.bind (run row12112Orientation.signs 6 0x825151baa1b8a8b5b1a5b873)) = box12112_3_gram172_run32 := by decide +kernel

private theorem box12112_3_gram172_run : box12112_3_gram171_left.bind (run row12112Orientation.signs 38 0x825151baa1b8a8b5b1a5b873b563b372a152b832b132a2b1b321b1a5b563b263b372b172b263b3727283b263b37272818132b165a19472839183b26393628152653281326132513292712130) = box12112_3_gram172_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x825151baa1b8a8b5b1a5b873b563b372a152b832b132a2b1b321b1a5b563b263b372b172b263b3727283b263b37272818132b165a19472839183b26393628152653281326132513292712130 box12112_3_gram172_run0_eq (box12112_3_gram172_run32_eq)

def box12112_3_gram172 : Tree 12 := .close 38 0x825151baa1b8a8b5b1a5b873b563b372a152b832b132a2b1b321b1a5b563b263b372b172b263b3727283b263b37272818132b165a19472839183b26393628152653281326132513292712130
private theorem box12112_3_gram172_checked : box12112_3_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram171_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram172_run (by decide +kernel)

private def box12112_3_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram171_right.bind (run row12112Orientation.signs 32 0x806371327032869072638063907176837132703286907263806390718690768380637032869072638063869076838063869090717032728575217283918393629062865286326532813251326032927172302130))).map Grid.toRows)
private def box12112_3_gram173_run0 : Option (Grid 12) := box12112_3_gram173_run0Rows.map Grid.ofRows
private theorem box12112_3_gram173_run0_eq : (box12112_3_gram171_right.bind (run row12112Orientation.signs 32 0x806371327032869072638063907176837132703286907263806390718690768380637032869072638063869076838063869090717032728575217283918393629062865286326532813251326032927172302130)) = box12112_3_gram173_run0 := by decide +kernel

private def box12112_3_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram173_run0.bind (run row12112Orientation.signs 10 0x8063713270328690726380639071768371327032))).map Grid.toRows)
private def box12112_3_gram173_run32 : Option (Grid 12) := box12112_3_gram173_run32Rows.map Grid.ofRows
private theorem box12112_3_gram173_run32_eq : (box12112_3_gram173_run0.bind (run row12112Orientation.signs 10 0x8063713270328690726380639071768371327032)) = box12112_3_gram173_run32 := by decide +kernel

private theorem box12112_3_gram173_run : box12112_3_gram171_right.bind (run row12112Orientation.signs 42 0x806371327032869072638063907176837132703286907263806390718690768380637032869072638063869076838063869090717032728575217283918393629062865286326532813251326032927172302130) = box12112_3_gram173_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x806371327032869072638063907176837132703286907263806390718690768380637032869072638063869076838063869090717032728575217283918393629062865286326532813251326032927172302130 box12112_3_gram173_run0_eq (box12112_3_gram173_run32_eq)

private def box12112_3_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram173_run32 0 0 3 6 (-1460664603161) false).map Grid.toRows)
private def box12112_3_gram173_left : Option (Grid 12) := box12112_3_gram173_leftRows.map Grid.ofRows
private theorem box12112_3_gram173_left_eq : splitChild? row12112Orientation.signs box12112_3_gram173_run32 0 0 3 6 (-1460664603161) false = box12112_3_gram173_left := by decide +kernel

private def box12112_3_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram173_run32 0 0 3 6 (-1460664603161) true).map Grid.toRows)
private def box12112_3_gram173_right : Option (Grid 12) := box12112_3_gram173_rightRows.map Grid.ofRows
private theorem box12112_3_gram173_right_eq : splitChild? row12112Orientation.signs box12112_3_gram173_run32 0 0 3 6 (-1460664603161) true = box12112_3_gram173_right := by decide +kernel

private def box12112_3_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram173_left.bind (run row12112Orientation.signs 32 0x21b7b1a5b563b2637263658271325132869072b65386b3767683806365829062907186909286a19491837183b263816380639362b1629062863265326132603290718690))).map Grid.toRows)
private def box12112_3_gram174_run0 : Option (Grid 12) := box12112_3_gram174_run0Rows.map Grid.ofRows
private theorem box12112_3_gram174_run0_eq : (box12112_3_gram173_left.bind (run row12112Orientation.signs 32 0x21b7b1a5b563b2637263658271325132869072b65386b3767683806365829062907186909286a19491837183b263816380639362b1629062863265326132603290718690)) = box12112_3_gram174_run0 := by decide +kernel

private def box12112_3_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram174_run0.bind (run row12112Orientation.signs 2 0x21b7b1a5))).map Grid.toRows)
private def box12112_3_gram174_run32 : Option (Grid 12) := box12112_3_gram174_run32Rows.map Grid.ofRows
private theorem box12112_3_gram174_run32_eq : (box12112_3_gram174_run0.bind (run row12112Orientation.signs 2 0x21b7b1a5)) = box12112_3_gram174_run32 := by decide +kernel

private theorem box12112_3_gram174_run : box12112_3_gram173_left.bind (run row12112Orientation.signs 34 0x21b7b1a5b563b2637263658271325132869072b65386b3767683806365829062907186909286a19491837183b263816380639362b1629062863265326132603290718690) = box12112_3_gram174_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x21b7b1a5b563b2637263658271325132869072b65386b3767683806365829062907186909286a19491837183b263816380639362b1629062863265326132603290718690 box12112_3_gram174_run0_eq (box12112_3_gram174_run32_eq)

def box12112_3_gram174 : Tree 12 := .close 34 0x21b7b1a5b563b2637263658271325132869072b65386b3767683806365829062907186909286a19491837183b263816380639362b1629062863265326132603290718690
private theorem box12112_3_gram174_checked : box12112_3_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram173_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram174_run (by decide +kernel)

private def box12112_3_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram173_right.bind (run row12112Orientation.signs 29 0x21b7b1a5b563b2637263b37265327132513253867683b26372638690b3767683806390718690a194918370639362b16290626532613260329071))).map Grid.toRows)
private def box12112_3_gram175_run0 : Option (Grid 12) := box12112_3_gram175_run0Rows.map Grid.ofRows
private theorem box12112_3_gram175_run0_eq : (box12112_3_gram173_right.bind (run row12112Orientation.signs 29 0x21b7b1a5b563b2637263b37265327132513253867683b26372638690b3767683806390718690a194918370639362b16290626532613260329071)) = box12112_3_gram175_run0 := by decide +kernel

private theorem box12112_3_gram175_run : box12112_3_gram173_right.bind (run row12112Orientation.signs 29 0x21b7b1a5b563b2637263b37265327132513253867683b26372638690b3767683806390718690a194918370639362b16290626532613260329071) = box12112_3_gram175_run0 :=
  box12112_3_gram175_run0_eq

def box12112_3_gram175 : Tree 12 := .close 29 0x21b7b1a5b563b2637263b37265327132513253867683b26372638690b3767683806390718690a194918370639362b16290626532613260329071
private theorem box12112_3_gram175_checked : box12112_3_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram173_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram175_run (by decide +kernel)

def box12112_3_gram173 : Tree 12 := .split 42 0x806371327032869072638063907176837132703286907263806390718690768380637032869072638063869076838063869090717032728575217283918393629062865286326532813251326032927172302130 3 6 (-1460664603161) box12112_3_gram174 box12112_3_gram175
private theorem box12112_3_gram173_checked : box12112_3_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram171_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram173_run box12112_3_gram173_left_eq box12112_3_gram173_right_eq box12112_3_gram174_checked box12112_3_gram175_checked

def box12112_3_gram171 : Tree 12 := .split 0 0x0 2 3 (61835483174425) box12112_3_gram172 box12112_3_gram173
private theorem box12112_3_gram171_checked : box12112_3_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram167_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram171_run box12112_3_gram171_left_eq box12112_3_gram171_right_eq box12112_3_gram172_checked box12112_3_gram173_checked

def box12112_3_gram167 : Tree 12 := .split 2 0x72639362 2 8 (-133535555458156) box12112_3_gram168 box12112_3_gram171
private theorem box12112_3_gram167_checked : box12112_3_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram157_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram167_run box12112_3_gram167_left_eq box12112_3_gram167_right_eq box12112_3_gram168_checked box12112_3_gram171_checked

def box12112_3_gram157 : Tree 12 := .split 8 0x51329271512072835063653260322130 3 6 (-13577571635840) box12112_3_gram158 box12112_3_gram167
theorem box12112_3_gram157_checked : box12112_3_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram135_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram157_run box12112_3_gram157_left_eq box12112_3_gram157_right_eq box12112_3_gram158_checked box12112_3_gram167_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
