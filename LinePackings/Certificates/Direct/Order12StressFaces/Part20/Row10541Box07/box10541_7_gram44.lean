module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box07.Bounds

/-! # Gram checks for row 10541 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10541_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram0_right.bind (run row10541Orientation.signs 6 0x403143804310607340314380))).map Grid.toRows)
private def box10541_7_gram44_run0 : Option (Grid 12) := box10541_7_gram44_run0Rows.map Grid.ofRows
private theorem box10541_7_gram44_run0_eq : (box10541_7_gram0_right.bind (run row10541Orientation.signs 6 0x403143804310607340314380)) = box10541_7_gram44_run0 := by decide +kernel

private theorem box10541_7_gram44_run : box10541_7_gram0_right.bind (run row10541Orientation.signs 6 0x403143804310607340314380) = box10541_7_gram44_run0 :=
  box10541_7_gram44_run0_eq

private def box10541_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram44_run0 0 0 4 6 (-113944985933378) false).map Grid.toRows)
private def box10541_7_gram44_left : Option (Grid 12) := box10541_7_gram44_leftRows.map Grid.ofRows
private theorem box10541_7_gram44_left_eq : splitChild? row10541Orientation.signs box10541_7_gram44_run0 0 0 4 6 (-113944985933378) false = box10541_7_gram44_left := by decide +kernel

private def box10541_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram44_run0 0 0 4 6 (-113944985933378) true).map Grid.toRows)
private def box10541_7_gram44_right : Option (Grid 12) := box10541_7_gram44_rightRows.map Grid.ofRows
private theorem box10541_7_gram44_right_eq : splitChild? row10541Orientation.signs box10541_7_gram44_run0 0 0 4 6 (-113944985933378) true = box10541_7_gram44_right := by decide +kernel

private def box10541_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram44_left.bind (run row10541Orientation.signs 1 0x4380))).map Grid.toRows)
private def box10541_7_gram45_run0 : Option (Grid 12) := box10541_7_gram45_run0Rows.map Grid.ofRows
private theorem box10541_7_gram45_run0_eq : (box10541_7_gram44_left.bind (run row10541Orientation.signs 1 0x4380)) = box10541_7_gram45_run0 := by decide +kernel

private theorem box10541_7_gram45_run : box10541_7_gram44_left.bind (run row10541Orientation.signs 1 0x4380) = box10541_7_gram45_run0 :=
  box10541_7_gram45_run0_eq

private def box10541_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram45_run0 0 0 3 4 (93671216558097) false).map Grid.toRows)
private def box10541_7_gram45_left : Option (Grid 12) := box10541_7_gram45_leftRows.map Grid.ofRows
private theorem box10541_7_gram45_left_eq : splitChild? row10541Orientation.signs box10541_7_gram45_run0 0 0 3 4 (93671216558097) false = box10541_7_gram45_left := by decide +kernel

private def box10541_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram45_run0 0 0 3 4 (93671216558097) true).map Grid.toRows)
private def box10541_7_gram45_right : Option (Grid 12) := box10541_7_gram45_rightRows.map Grid.ofRows
private theorem box10541_7_gram45_right_eq : splitChild? row10541Orientation.signs box10541_7_gram45_run0 0 0 3 4 (93671216558097) true = box10541_7_gram45_right := by decide +kernel

private def box10541_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram45_left.bind (run row10541Orientation.signs 15 0x403143808031403181434380803140314380814340314380934190414031))).map Grid.toRows)
private def box10541_7_gram46_run0 : Option (Grid 12) := box10541_7_gram46_run0Rows.map Grid.ofRows
private theorem box10541_7_gram46_run0_eq : (box10541_7_gram45_left.bind (run row10541Orientation.signs 15 0x403143808031403181434380803140314380814340314380934190414031)) = box10541_7_gram46_run0 := by decide +kernel

private theorem box10541_7_gram46_run : box10541_7_gram45_left.bind (run row10541Orientation.signs 15 0x403143808031403181434380803140314380814340314380934190414031) = box10541_7_gram46_run0 :=
  box10541_7_gram46_run0_eq

private def box10541_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram46_run0 0 0 3 6 (160344178163677) false).map Grid.toRows)
private def box10541_7_gram46_left : Option (Grid 12) := box10541_7_gram46_leftRows.map Grid.ofRows
private theorem box10541_7_gram46_left_eq : splitChild? row10541Orientation.signs box10541_7_gram46_run0 0 0 3 6 (160344178163677) false = box10541_7_gram46_left := by decide +kernel

private def box10541_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram46_run0 0 0 3 6 (160344178163677) true).map Grid.toRows)
private def box10541_7_gram46_right : Option (Grid 12) := box10541_7_gram46_rightRows.map Grid.ofRows
private theorem box10541_7_gram46_right_eq : splitChild? row10541Orientation.signs box10541_7_gram46_run0 0 0 3 6 (160344178163677) true = box10541_7_gram46_right := by decide +kernel

private theorem box10541_7_gram47_run : box10541_7_gram46_left.bind (run row10541Orientation.signs 0 0x0) = box10541_7_gram46_left :=
  run_from_zero row10541Orientation.signs 0 box10541_7_gram46_left

private def box10541_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram46_left 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box10541_7_gram47_left : Option (Grid 12) := box10541_7_gram47_leftRows.map Grid.ofRows
private theorem box10541_7_gram47_left_eq : splitChild? row10541Orientation.signs box10541_7_gram46_left 0 0 4 6 (-160344178163677) false = box10541_7_gram47_left := by decide +kernel

private def box10541_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram46_left 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box10541_7_gram47_right : Option (Grid 12) := box10541_7_gram47_rightRows.map Grid.ofRows
private theorem box10541_7_gram47_right_eq : splitChild? row10541Orientation.signs box10541_7_gram46_left 0 0 4 6 (-160344178163677) true = box10541_7_gram47_right := by decide +kernel

private def box10541_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram47_left.bind (run row10541Orientation.signs 3 0xa964a6946194))).map Grid.toRows)
private def box10541_7_gram48_run0 : Option (Grid 12) := box10541_7_gram48_run0Rows.map Grid.ofRows
private theorem box10541_7_gram48_run0_eq : (box10541_7_gram47_left.bind (run row10541Orientation.signs 3 0xa964a6946194)) = box10541_7_gram48_run0 := by decide +kernel

private theorem box10541_7_gram48_run : box10541_7_gram47_left.bind (run row10541Orientation.signs 3 0xa964a6946194) = box10541_7_gram48_run0 :=
  box10541_7_gram48_run0_eq

private def box10541_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram48_run0 0 0 3 6 (137144582048527) false).map Grid.toRows)
private def box10541_7_gram48_left : Option (Grid 12) := box10541_7_gram48_leftRows.map Grid.ofRows
private theorem box10541_7_gram48_left_eq : splitChild? row10541Orientation.signs box10541_7_gram48_run0 0 0 3 6 (137144582048527) false = box10541_7_gram48_left := by decide +kernel

private def box10541_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram48_run0 0 0 3 6 (137144582048527) true).map Grid.toRows)
private def box10541_7_gram48_right : Option (Grid 12) := box10541_7_gram48_rightRows.map Grid.ofRows
private theorem box10541_7_gram48_right_eq : splitChild? row10541Orientation.signs box10541_7_gram48_run0 0 0 3 6 (137144582048527) true = box10541_7_gram48_right := by decide +kernel

private def box10541_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram48_left.bind (run row10541Orientation.signs 32 0x4296726342639271324021304296726342639271324021304296726342639271324021304296726342639271324021304296726342639271324021304296726342639271324021304296726342639271324021307263426332404296927121707263321021707430a07372637063))).map Grid.toRows)
private def box10541_7_gram49_run0 : Option (Grid 12) := box10541_7_gram49_run0Rows.map Grid.ofRows
private theorem box10541_7_gram49_run0_eq : (box10541_7_gram48_left.bind (run row10541Orientation.signs 32 0x4296726342639271324021304296726342639271324021304296726342639271324021304296726342639271324021304296726342639271324021304296726342639271324021304296726342639271324021307263426332404296927121707263321021707430a07372637063)) = box10541_7_gram49_run0 := by decide +kernel

private def box10541_7_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram49_run0.bind (run row10541Orientation.signs 23 0x42967263426392713240213042967263426392713240213042967263426392713240213042967263426392713240))).map Grid.toRows)
private def box10541_7_gram49_run32 : Option (Grid 12) := box10541_7_gram49_run32Rows.map Grid.ofRows
private theorem box10541_7_gram49_run32_eq : (box10541_7_gram49_run0.bind (run row10541Orientation.signs 23 0x42967263426392713240213042967263426392713240213042967263426392713240213042967263426392713240)) = box10541_7_gram49_run32 := by decide +kernel

private theorem box10541_7_gram49_run : box10541_7_gram48_left.bind (run row10541Orientation.signs 55 0x4296726342639271324021304296726342639271324021304296726342639271324021304296726342639271324021304296726342639271324021304296726342639271324021304296726342639271324021307263426332404296927121707263321021707430a07372637063) = box10541_7_gram49_run32 :=
  run_from_eq row10541Orientation.signs 32 23 0x4296726342639271324021304296726342639271324021304296726342639271324021304296726342639271324021304296726342639271324021304296726342639271324021304296726342639271324021307263426332404296927121707263321021707430a07372637063 box10541_7_gram49_run0_eq (box10541_7_gram49_run32_eq)

private def box10541_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram49_run32 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box10541_7_gram49_left : Option (Grid 12) := box10541_7_gram49_leftRows.map Grid.ofRows
private theorem box10541_7_gram49_left_eq : splitChild? row10541Orientation.signs box10541_7_gram49_run32 0 0 4 6 (-183543774278827) false = box10541_7_gram49_left := by decide +kernel

private def box10541_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram49_run32 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box10541_7_gram49_right : Option (Grid 12) := box10541_7_gram49_rightRows.map Grid.ofRows
private theorem box10541_7_gram49_right_eq : splitChild? row10541Orientation.signs box10541_7_gram49_run32 0 0 4 6 (-183543774278827) true = box10541_7_gram49_right := by decide +kernel

private def box10541_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram49_left.bind (run row10541Orientation.signs 23 0x9380984093108094908493629062927198a0213021966194a96497647263a6439062743261326032927132402130))).map Grid.toRows)
private def box10541_7_gram50_run0 : Option (Grid 12) := box10541_7_gram50_run0Rows.map Grid.ofRows
private theorem box10541_7_gram50_run0_eq : (box10541_7_gram49_left.bind (run row10541Orientation.signs 23 0x9380984093108094908493629062927198a0213021966194a96497647263a6439062743261326032927132402130)) = box10541_7_gram50_run0 := by decide +kernel

private theorem box10541_7_gram50_run : box10541_7_gram49_left.bind (run row10541Orientation.signs 23 0x9380984093108094908493629062927198a0213021966194a96497647263a6439062743261326032927132402130) = box10541_7_gram50_run0 :=
  box10541_7_gram50_run0_eq

def box10541_7_gram50 : Tree 12 := .close 23 0x9380984093108094908493629062927198a0213021966194a96497647263a6439062743261326032927132402130
private theorem box10541_7_gram50_checked : box10541_7_gram50.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram49_left = true :=
  Tree.checkToFrom_close_eq box10541_7_gram50_run (by decide +kernel)

private def box10541_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram49_right.bind (run row10541Orientation.signs 11 0x908490629271976198a0a96497649062743261326032))).map Grid.toRows)
private def box10541_7_gram51_run0 : Option (Grid 12) := box10541_7_gram51_run0Rows.map Grid.ofRows
private theorem box10541_7_gram51_run0_eq : (box10541_7_gram49_right.bind (run row10541Orientation.signs 11 0x908490629271976198a0a96497649062743261326032)) = box10541_7_gram51_run0 := by decide +kernel

private theorem box10541_7_gram51_run : box10541_7_gram49_right.bind (run row10541Orientation.signs 11 0x908490629271976198a0a96497649062743261326032) = box10541_7_gram51_run0 :=
  box10541_7_gram51_run0_eq

def box10541_7_gram51 : Tree 12 := .close 11 0x908490629271976198a0a96497649062743261326032
private theorem box10541_7_gram51_checked : box10541_7_gram51.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram49_right = true :=
  Tree.checkToFrom_close_eq box10541_7_gram51_run (by decide +kernel)

def box10541_7_gram49 : Tree 12 := .split 55 0x4296726342639271324021304296726342639271324021304296726342639271324021304296726342639271324021304296726342639271324021304296726342639271324021304296726342639271324021307263426332404296927121707263321021707430a07372637063 4 6 (-183543774278827) box10541_7_gram50 box10541_7_gram51
private theorem box10541_7_gram49_checked : box10541_7_gram49.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram48_left = true :=
  Tree.checkToFrom_split_eq box10541_7_gram49_run box10541_7_gram49_left_eq box10541_7_gram49_right_eq box10541_7_gram50_checked box10541_7_gram51_checked

private def box10541_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram48_right.bind (run row10541Orientation.signs 28 0x7091976197419031973091309310749693769084906261329271972198a021703240a0737263426332404296906292712170607372637063))).map Grid.toRows)
private def box10541_7_gram52_run0 : Option (Grid 12) := box10541_7_gram52_run0Rows.map Grid.ofRows
private theorem box10541_7_gram52_run0_eq : (box10541_7_gram48_right.bind (run row10541Orientation.signs 28 0x7091976197419031973091309310749693769084906261329271972198a021703240a0737263426332404296906292712170607372637063)) = box10541_7_gram52_run0 := by decide +kernel

private theorem box10541_7_gram52_run : box10541_7_gram48_right.bind (run row10541Orientation.signs 28 0x7091976197419031973091309310749693769084906261329271972198a021703240a0737263426332404296906292712170607372637063) = box10541_7_gram52_run0 :=
  box10541_7_gram52_run0_eq

def box10541_7_gram52 : Tree 12 := .close 28 0x7091976197419031973091309310749693769084906261329271972198a021703240a0737263426332404296906292712170607372637063
private theorem box10541_7_gram52_checked : box10541_7_gram52.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram48_right = true :=
  Tree.checkToFrom_close_eq box10541_7_gram52_run (by decide +kernel)

def box10541_7_gram48 : Tree 12 := .split 3 0xa964a6946194 3 6 (137144582048527) box10541_7_gram49 box10541_7_gram52
private theorem box10541_7_gram48_checked : box10541_7_gram48.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram47_left = true :=
  Tree.checkToFrom_split_eq box10541_7_gram48_run box10541_7_gram48_left_eq box10541_7_gram48_right_eq box10541_7_gram49_checked box10541_7_gram52_checked

private theorem box10541_7_gram53_run : box10541_7_gram47_right.bind (run row10541Orientation.signs 0 0x0) = box10541_7_gram47_right :=
  run_from_zero row10541Orientation.signs 0 box10541_7_gram47_right

private def box10541_7_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram47_right 0 0 3 6 (137144582048527) false).map Grid.toRows)
private def box10541_7_gram53_left : Option (Grid 12) := box10541_7_gram53_leftRows.map Grid.ofRows
private theorem box10541_7_gram53_left_eq : splitChild? row10541Orientation.signs box10541_7_gram47_right 0 0 3 6 (137144582048527) false = box10541_7_gram53_left := by decide +kernel

private def box10541_7_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram47_right 0 0 3 6 (137144582048527) true).map Grid.toRows)
private def box10541_7_gram53_right : Option (Grid 12) := box10541_7_gram53_rightRows.map Grid.ofRows
private theorem box10541_7_gram53_right_eq : splitChild? row10541Orientation.signs box10541_7_gram47_right 0 0 3 6 (137144582048527) true = box10541_7_gram53_right := by decide +kernel

private def box10541_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram53_left.bind (run row10541Orientation.signs 32 0x9062923190319310936090849362906292719831324021304210429621969764726393629271324021307420421042962196976472639271324021307420421042962196976472639271324021307420421042962196726392713240213042104296219672639271324021307263426332404296927121704210976472632170326074306130726370636043))).map Grid.toRows)
private def box10541_7_gram54_run0 : Option (Grid 12) := box10541_7_gram54_run0Rows.map Grid.ofRows
private theorem box10541_7_gram54_run0_eq : (box10541_7_gram53_left.bind (run row10541Orientation.signs 32 0x9062923190319310936090849362906292719831324021304210429621969764726393629271324021307420421042962196976472639271324021307420421042962196976472639271324021307420421042962196726392713240213042104296219672639271324021307263426332404296927121704210976472632170326074306130726370636043)) = box10541_7_gram54_run0 := by decide +kernel

private def box10541_7_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram54_run0.bind (run row10541Orientation.signs 32 0x90629231903193109360908493629062927198313240213042104296219697647263936292713240213074204210429621969764726392713240213074204210429621969764726392713240))).map Grid.toRows)
private def box10541_7_gram54_run32 : Option (Grid 12) := box10541_7_gram54_run32Rows.map Grid.ofRows
private theorem box10541_7_gram54_run32_eq : (box10541_7_gram54_run0.bind (run row10541Orientation.signs 32 0x90629231903193109360908493629062927198313240213042104296219697647263936292713240213074204210429621969764726392713240213074204210429621969764726392713240)) = box10541_7_gram54_run32 := by decide +kernel

private def box10541_7_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram54_run32.bind (run row10541Orientation.signs 6 0x906292319031931093609084))).map Grid.toRows)
private def box10541_7_gram54_run64 : Option (Grid 12) := box10541_7_gram54_run64Rows.map Grid.ofRows
private theorem box10541_7_gram54_run64_eq : (box10541_7_gram54_run32.bind (run row10541Orientation.signs 6 0x906292319031931093609084)) = box10541_7_gram54_run64 := by decide +kernel

private theorem box10541_7_gram54_run : box10541_7_gram53_left.bind (run row10541Orientation.signs 70 0x9062923190319310936090849362906292719831324021304210429621969764726393629271324021307420421042962196976472639271324021307420421042962196976472639271324021307420421042962196726392713240213042104296219672639271324021307263426332404296927121704210976472632170326074306130726370636043) = box10541_7_gram54_run64 :=
  run_from_eq row10541Orientation.signs 32 38 0x9062923190319310936090849362906292719831324021304210429621969764726393629271324021307420421042962196976472639271324021307420421042962196976472639271324021307420421042962196726392713240213042104296219672639271324021307263426332404296927121704210976472632170326074306130726370636043 box10541_7_gram54_run0_eq (run_from_eq row10541Orientation.signs 32 6 0x90629231903193109360908493629062927198313240213042104296219697647263936292713240213074204210429621969764726392713240213074204210429621969764726392713240 box10541_7_gram54_run32_eq (box10541_7_gram54_run64_eq))

def box10541_7_gram54 : Tree 12 := .close 70 0x9062923190319310936090849362906292719831324021304210429621969764726393629271324021307420421042962196976472639271324021307420421042962196976472639271324021307420421042962196726392713240213042104296219672639271324021307263426332404296927121704210976472632170326074306130726370636043
private theorem box10541_7_gram54_checked : box10541_7_gram54.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram53_left = true :=
  Tree.checkToFrom_close_eq box10541_7_gram54_run (by decide +kernel)

private def box10541_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram53_right.bind (run row10541Orientation.signs 24 0x319091309310937690626032927190719721217090849764726332407430742042104296927143802170807372637063))).map Grid.toRows)
private def box10541_7_gram55_run0 : Option (Grid 12) := box10541_7_gram55_run0Rows.map Grid.ofRows
private theorem box10541_7_gram55_run0_eq : (box10541_7_gram53_right.bind (run row10541Orientation.signs 24 0x319091309310937690626032927190719721217090849764726332407430742042104296927143802170807372637063)) = box10541_7_gram55_run0 := by decide +kernel

private theorem box10541_7_gram55_run : box10541_7_gram53_right.bind (run row10541Orientation.signs 24 0x319091309310937690626032927190719721217090849764726332407430742042104296927143802170807372637063) = box10541_7_gram55_run0 :=
  box10541_7_gram55_run0_eq

def box10541_7_gram55 : Tree 12 := .close 24 0x319091309310937690626032927190719721217090849764726332407430742042104296927143802170807372637063
private theorem box10541_7_gram55_checked : box10541_7_gram55.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram53_right = true :=
  Tree.checkToFrom_close_eq box10541_7_gram55_run (by decide +kernel)

def box10541_7_gram53 : Tree 12 := .split 0 0x0 3 6 (137144582048527) box10541_7_gram54 box10541_7_gram55
private theorem box10541_7_gram53_checked : box10541_7_gram53.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram47_right = true :=
  Tree.checkToFrom_split_eq box10541_7_gram53_run box10541_7_gram53_left_eq box10541_7_gram53_right_eq box10541_7_gram54_checked box10541_7_gram55_checked

def box10541_7_gram47 : Tree 12 := .split 0 0x0 4 6 (-160344178163677) box10541_7_gram48 box10541_7_gram53
private theorem box10541_7_gram47_checked : box10541_7_gram47.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram46_left = true :=
  Tree.checkToFrom_split_eq box10541_7_gram47_run box10541_7_gram47_left_eq box10541_7_gram47_right_eq box10541_7_gram48_checked box10541_7_gram53_checked

private def box10541_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram46_right.bind (run row10541Orientation.signs 13 0x7430321040314380213032104031438021303276807360737063))).map Grid.toRows)
private def box10541_7_gram56_run0 : Option (Grid 12) := box10541_7_gram56_run0Rows.map Grid.ofRows
private theorem box10541_7_gram56_run0_eq : (box10541_7_gram46_right.bind (run row10541Orientation.signs 13 0x7430321040314380213032104031438021303276807360737063)) = box10541_7_gram56_run0 := by decide +kernel

private theorem box10541_7_gram56_run : box10541_7_gram46_right.bind (run row10541Orientation.signs 13 0x7430321040314380213032104031438021303276807360737063) = box10541_7_gram56_run0 :=
  box10541_7_gram56_run0_eq

private def box10541_7_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram56_run0 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box10541_7_gram56_left : Option (Grid 12) := box10541_7_gram56_leftRows.map Grid.ofRows
private theorem box10541_7_gram56_left_eq : splitChild? row10541Orientation.signs box10541_7_gram56_run0 0 0 4 6 (-160344178163677) false = box10541_7_gram56_left := by decide +kernel

private def box10541_7_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram56_run0 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box10541_7_gram56_right : Option (Grid 12) := box10541_7_gram56_rightRows.map Grid.ofRows
private theorem box10541_7_gram56_right_eq : splitChild? row10541Orientation.signs box10541_7_gram56_run0 0 0 4 6 (-160344178163677) true = box10541_7_gram56_right := by decide +kernel

private def box10541_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram56_left.bind (run row10541Orientation.signs 1 0x6194))).map Grid.toRows)
private def box10541_7_gram57_run0 : Option (Grid 12) := box10541_7_gram57_run0Rows.map Grid.ofRows
private theorem box10541_7_gram57_run0_eq : (box10541_7_gram56_left.bind (run row10541Orientation.signs 1 0x6194)) = box10541_7_gram57_run0 := by decide +kernel

private theorem box10541_7_gram57_run : box10541_7_gram56_left.bind (run row10541Orientation.signs 1 0x6194) = box10541_7_gram57_run0 :=
  box10541_7_gram57_run0_eq

private def box10541_7_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram57_run0 0 0 3 6 (183543774278826) false).map Grid.toRows)
private def box10541_7_gram57_left : Option (Grid 12) := box10541_7_gram57_leftRows.map Grid.ofRows
private theorem box10541_7_gram57_left_eq : splitChild? row10541Orientation.signs box10541_7_gram57_run0 0 0 3 6 (183543774278826) false = box10541_7_gram57_left := by decide +kernel

private def box10541_7_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram57_run0 0 0 3 6 (183543774278826) true).map Grid.toRows)
private def box10541_7_gram57_right : Option (Grid 12) := box10541_7_gram57_rightRows.map Grid.ofRows
private theorem box10541_7_gram57_right_eq : splitChild? row10541Orientation.signs box10541_7_gram57_run0 0 0 3 6 (183543774278826) true = box10541_7_gram57_right := by decide +kernel

private def box10541_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram57_left.bind (run row10541Orientation.signs 7 0x4087749697212170873072637063))).map Grid.toRows)
private def box10541_7_gram58_run0 : Option (Grid 12) := box10541_7_gram58_run0Rows.map Grid.ofRows
private theorem box10541_7_gram58_run0_eq : (box10541_7_gram57_left.bind (run row10541Orientation.signs 7 0x4087749697212170873072637063)) = box10541_7_gram58_run0 := by decide +kernel

private theorem box10541_7_gram58_run : box10541_7_gram57_left.bind (run row10541Orientation.signs 7 0x4087749697212170873072637063) = box10541_7_gram58_run0 :=
  box10541_7_gram58_run0_eq

def box10541_7_gram58 : Tree 12 := .close 7 0x4087749697212170873072637063
private theorem box10541_7_gram58_checked : box10541_7_gram58.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram57_left = true :=
  Tree.checkToFrom_close_eq box10541_7_gram58_run (by decide +kernel)

private def box10541_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram57_right.bind (run row10541Orientation.signs 7 0x9271926172606130213032766073))).map Grid.toRows)
private def box10541_7_gram59_run0 : Option (Grid 12) := box10541_7_gram59_run0Rows.map Grid.ofRows
private theorem box10541_7_gram59_run0_eq : (box10541_7_gram57_right.bind (run row10541Orientation.signs 7 0x9271926172606130213032766073)) = box10541_7_gram59_run0 := by decide +kernel

private theorem box10541_7_gram59_run : box10541_7_gram57_right.bind (run row10541Orientation.signs 7 0x9271926172606130213032766073) = box10541_7_gram59_run0 :=
  box10541_7_gram59_run0_eq

def box10541_7_gram59 : Tree 12 := .close 7 0x9271926172606130213032766073
private theorem box10541_7_gram59_checked : box10541_7_gram59.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram57_right = true :=
  Tree.checkToFrom_close_eq box10541_7_gram59_run (by decide +kernel)

def box10541_7_gram57 : Tree 12 := .split 1 0x6194 3 6 (183543774278826) box10541_7_gram58 box10541_7_gram59
private theorem box10541_7_gram57_checked : box10541_7_gram57.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram56_left = true :=
  Tree.checkToFrom_split_eq box10541_7_gram57_run box10541_7_gram57_left_eq box10541_7_gram57_right_eq box10541_7_gram58_checked box10541_7_gram59_checked

private def box10541_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram56_right.bind (run row10541Orientation.signs 1 0x9764))).map Grid.toRows)
private def box10541_7_gram60_run0 : Option (Grid 12) := box10541_7_gram60_run0Rows.map Grid.ofRows
private theorem box10541_7_gram60_run0_eq : (box10541_7_gram56_right.bind (run row10541Orientation.signs 1 0x9764)) = box10541_7_gram60_run0 := by decide +kernel

private theorem box10541_7_gram60_run : box10541_7_gram56_right.bind (run row10541Orientation.signs 1 0x9764) = box10541_7_gram60_run0 :=
  box10541_7_gram60_run0_eq

private def box10541_7_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram60_run0 0 0 3 6 (183543774278826) false).map Grid.toRows)
private def box10541_7_gram60_left : Option (Grid 12) := box10541_7_gram60_leftRows.map Grid.ofRows
private theorem box10541_7_gram60_left_eq : splitChild? row10541Orientation.signs box10541_7_gram60_run0 0 0 3 6 (183543774278826) false = box10541_7_gram60_left := by decide +kernel

private def box10541_7_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram60_run0 0 0 3 6 (183543774278826) true).map Grid.toRows)
private def box10541_7_gram60_right : Option (Grid 12) := box10541_7_gram60_rightRows.map Grid.ofRows
private theorem box10541_7_gram60_right_eq : splitChild? row10541Orientation.signs box10541_7_gram60_run0 0 0 3 6 (183543774278826) true = box10541_7_gram60_right := by decide +kernel

private def box10541_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram60_left.bind (run row10541Orientation.signs 17 0x31909130931093769764906292719071726197212170743061309084607372637063))).map Grid.toRows)
private def box10541_7_gram61_run0 : Option (Grid 12) := box10541_7_gram61_run0Rows.map Grid.ofRows
private theorem box10541_7_gram61_run0_eq : (box10541_7_gram60_left.bind (run row10541Orientation.signs 17 0x31909130931093769764906292719071726197212170743061309084607372637063)) = box10541_7_gram61_run0 := by decide +kernel

private theorem box10541_7_gram61_run : box10541_7_gram60_left.bind (run row10541Orientation.signs 17 0x31909130931093769764906292719071726197212170743061309084607372637063) = box10541_7_gram61_run0 :=
  box10541_7_gram61_run0_eq

def box10541_7_gram61 : Tree 12 := .close 17 0x31909130931093769764906292719071726197212170743061309084607372637063
private theorem box10541_7_gram61_checked : box10541_7_gram61.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram60_left = true :=
  Tree.checkToFrom_close_eq box10541_7_gram61_run (by decide +kernel)

private def box10541_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram60_right.bind (run row10541Orientation.signs 12 0x976497619721748072608730613021303276807360737063))).map Grid.toRows)
private def box10541_7_gram62_run0 : Option (Grid 12) := box10541_7_gram62_run0Rows.map Grid.ofRows
private theorem box10541_7_gram62_run0_eq : (box10541_7_gram60_right.bind (run row10541Orientation.signs 12 0x976497619721748072608730613021303276807360737063)) = box10541_7_gram62_run0 := by decide +kernel

private theorem box10541_7_gram62_run : box10541_7_gram60_right.bind (run row10541Orientation.signs 12 0x976497619721748072608730613021303276807360737063) = box10541_7_gram62_run0 :=
  box10541_7_gram62_run0_eq

def box10541_7_gram62 : Tree 12 := .close 12 0x976497619721748072608730613021303276807360737063
private theorem box10541_7_gram62_checked : box10541_7_gram62.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram60_right = true :=
  Tree.checkToFrom_close_eq box10541_7_gram62_run (by decide +kernel)

def box10541_7_gram60 : Tree 12 := .split 1 0x9764 3 6 (183543774278826) box10541_7_gram61 box10541_7_gram62
private theorem box10541_7_gram60_checked : box10541_7_gram60.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram56_right = true :=
  Tree.checkToFrom_split_eq box10541_7_gram60_run box10541_7_gram60_left_eq box10541_7_gram60_right_eq box10541_7_gram61_checked box10541_7_gram62_checked

def box10541_7_gram56 : Tree 12 := .split 13 0x7430321040314380213032104031438021303276807360737063 4 6 (-160344178163677) box10541_7_gram57 box10541_7_gram60
private theorem box10541_7_gram56_checked : box10541_7_gram56.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram46_right = true :=
  Tree.checkToFrom_split_eq box10541_7_gram56_run box10541_7_gram56_left_eq box10541_7_gram56_right_eq box10541_7_gram57_checked box10541_7_gram60_checked

def box10541_7_gram46 : Tree 12 := .split 15 0x403143808031403181434380803140314380814340314380934190414031 3 6 (160344178163677) box10541_7_gram47 box10541_7_gram56
private theorem box10541_7_gram46_checked : box10541_7_gram46.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram45_left = true :=
  Tree.checkToFrom_split_eq box10541_7_gram46_run box10541_7_gram46_left_eq box10541_7_gram46_right_eq box10541_7_gram47_checked box10541_7_gram56_checked

private def box10541_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram45_right.bind (run row10541Orientation.signs 9 0x708380434031431040314310403143104031))).map Grid.toRows)
private def box10541_7_gram63_run0 : Option (Grid 12) := box10541_7_gram63_run0Rows.map Grid.ofRows
private theorem box10541_7_gram63_run0_eq : (box10541_7_gram45_right.bind (run row10541Orientation.signs 9 0x708380434031431040314310403143104031)) = box10541_7_gram63_run0 := by decide +kernel

private theorem box10541_7_gram63_run : box10541_7_gram45_right.bind (run row10541Orientation.signs 9 0x708380434031431040314310403143104031) = box10541_7_gram63_run0 :=
  box10541_7_gram63_run0_eq

private def box10541_7_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram63_run0 0 0 3 6 (160344178163677) false).map Grid.toRows)
private def box10541_7_gram63_left : Option (Grid 12) := box10541_7_gram63_leftRows.map Grid.ofRows
private theorem box10541_7_gram63_left_eq : splitChild? row10541Orientation.signs box10541_7_gram63_run0 0 0 3 6 (160344178163677) false = box10541_7_gram63_left := by decide +kernel

private def box10541_7_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram63_run0 0 0 3 6 (160344178163677) true).map Grid.toRows)
private def box10541_7_gram63_right : Option (Grid 12) := box10541_7_gram63_rightRows.map Grid.ofRows
private theorem box10541_7_gram63_right_eq : splitChild? row10541Orientation.signs box10541_7_gram63_run0 0 0 3 6 (160344178163677) true = box10541_7_gram63_right := by decide +kernel

private def box10541_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram63_left.bind (run row10541Orientation.signs 14 0x6130607370838143a043804374304310403143107263706340314310))).map Grid.toRows)
private def box10541_7_gram64_run0 : Option (Grid 12) := box10541_7_gram64_run0Rows.map Grid.ofRows
private theorem box10541_7_gram64_run0_eq : (box10541_7_gram63_left.bind (run row10541Orientation.signs 14 0x6130607370838143a043804374304310403143107263706340314310)) = box10541_7_gram64_run0 := by decide +kernel

private theorem box10541_7_gram64_run : box10541_7_gram63_left.bind (run row10541Orientation.signs 14 0x6130607370838143a043804374304310403143107263706340314310) = box10541_7_gram64_run0 :=
  box10541_7_gram64_run0_eq

private def box10541_7_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram64_run0 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box10541_7_gram64_left : Option (Grid 12) := box10541_7_gram64_leftRows.map Grid.ofRows
private theorem box10541_7_gram64_left_eq : splitChild? row10541Orientation.signs box10541_7_gram64_run0 0 0 4 6 (-160344178163677) false = box10541_7_gram64_left := by decide +kernel

private def box10541_7_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram64_run0 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box10541_7_gram64_right : Option (Grid 12) := box10541_7_gram64_rightRows.map Grid.ofRows
private theorem box10541_7_gram64_right_eq : splitChild? row10541Orientation.signs box10541_7_gram64_run0 0 0 4 6 (-160344178163677) true = box10541_7_gram64_right := by decide +kernel

private def box10541_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram64_left.bind (run row10541Orientation.signs 9 0x708387a3a39493849764749698a4a964a643))).map Grid.toRows)
private def box10541_7_gram65_run0 : Option (Grid 12) := box10541_7_gram65_run0Rows.map Grid.ofRows
private theorem box10541_7_gram65_run0_eq : (box10541_7_gram64_left.bind (run row10541Orientation.signs 9 0x708387a3a39493849764749698a4a964a643)) = box10541_7_gram65_run0 := by decide +kernel

private theorem box10541_7_gram65_run : box10541_7_gram64_left.bind (run row10541Orientation.signs 9 0x708387a3a39493849764749698a4a964a643) = box10541_7_gram65_run0 :=
  box10541_7_gram65_run0_eq

private def box10541_7_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram65_run0 0 0 3 6 (137144582048527) false).map Grid.toRows)
private def box10541_7_gram65_left : Option (Grid 12) := box10541_7_gram65_leftRows.map Grid.ofRows
private theorem box10541_7_gram65_left_eq : splitChild? row10541Orientation.signs box10541_7_gram65_run0 0 0 3 6 (137144582048527) false = box10541_7_gram65_left := by decide +kernel

private def box10541_7_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram65_run0 0 0 3 6 (137144582048527) true).map Grid.toRows)
private def box10541_7_gram65_right : Option (Grid 12) := box10541_7_gram65_rightRows.map Grid.ofRows
private theorem box10541_7_gram65_right_eq : splitChild? row10541Orientation.signs box10541_7_gram65_run0 0 0 3 6 (137144582048527) true = box10541_7_gram65_right := by decide +kernel

private def box10541_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram65_left.bind (run row10541Orientation.signs 17 0x90849062927198a072404296976474a290629271427021707430a073726342637063))).map Grid.toRows)
private def box10541_7_gram66_run0 : Option (Grid 12) := box10541_7_gram66_run0Rows.map Grid.ofRows
private theorem box10541_7_gram66_run0_eq : (box10541_7_gram65_left.bind (run row10541Orientation.signs 17 0x90849062927198a072404296976474a290629271427021707430a073726342637063)) = box10541_7_gram66_run0 := by decide +kernel

private theorem box10541_7_gram66_run : box10541_7_gram65_left.bind (run row10541Orientation.signs 17 0x90849062927198a072404296976474a290629271427021707430a073726342637063) = box10541_7_gram66_run0 :=
  box10541_7_gram66_run0_eq

def box10541_7_gram66 : Tree 12 := .close 17 0x90849062927198a072404296976474a290629271427021707430a073726342637063
private theorem box10541_7_gram66_checked : box10541_7_gram66.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram65_left = true :=
  Tree.checkToFrom_close_eq box10541_7_gram66_run (by decide +kernel)

private def box10541_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram65_right.bind (run row10541Orientation.signs 10 0x90849062987192719761613097a66073a6436143))).map Grid.toRows)
private def box10541_7_gram67_run0 : Option (Grid 12) := box10541_7_gram67_run0Rows.map Grid.ofRows
private theorem box10541_7_gram67_run0_eq : (box10541_7_gram65_right.bind (run row10541Orientation.signs 10 0x90849062987192719761613097a66073a6436143)) = box10541_7_gram67_run0 := by decide +kernel

private theorem box10541_7_gram67_run : box10541_7_gram65_right.bind (run row10541Orientation.signs 10 0x90849062987192719761613097a66073a6436143) = box10541_7_gram67_run0 :=
  box10541_7_gram67_run0_eq

def box10541_7_gram67 : Tree 12 := .close 10 0x90849062987192719761613097a66073a6436143
private theorem box10541_7_gram67_checked : box10541_7_gram67.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram65_right = true :=
  Tree.checkToFrom_close_eq box10541_7_gram67_run (by decide +kernel)

def box10541_7_gram65 : Tree 12 := .split 9 0x708387a3a39493849764749698a4a964a643 3 6 (137144582048527) box10541_7_gram66 box10541_7_gram67
private theorem box10541_7_gram65_checked : box10541_7_gram65.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram64_left = true :=
  Tree.checkToFrom_split_eq box10541_7_gram65_run box10541_7_gram65_left_eq box10541_7_gram65_right_eq box10541_7_gram66_checked box10541_7_gram67_checked

private def box10541_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram64_right.bind (run row10541Orientation.signs 9 0x984080949084906298719271976197646140))).map Grid.toRows)
private def box10541_7_gram68_run0 : Option (Grid 12) := box10541_7_gram68_run0Rows.map Grid.ofRows
private theorem box10541_7_gram68_run0_eq : (box10541_7_gram64_right.bind (run row10541Orientation.signs 9 0x984080949084906298719271976197646140)) = box10541_7_gram68_run0 := by decide +kernel

private theorem box10541_7_gram68_run : box10541_7_gram64_right.bind (run row10541Orientation.signs 9 0x984080949084906298719271976197646140) = box10541_7_gram68_run0 :=
  box10541_7_gram68_run0_eq

def box10541_7_gram68 : Tree 12 := .close 9 0x984080949084906298719271976197646140
private theorem box10541_7_gram68_checked : box10541_7_gram68.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram64_right = true :=
  Tree.checkToFrom_close_eq box10541_7_gram68_run (by decide +kernel)

def box10541_7_gram64 : Tree 12 := .split 14 0x6130607370838143a043804374304310403143107263706340314310 4 6 (-160344178163677) box10541_7_gram65 box10541_7_gram68
private theorem box10541_7_gram64_checked : box10541_7_gram64.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram63_left = true :=
  Tree.checkToFrom_split_eq box10541_7_gram64_run box10541_7_gram64_left_eq box10541_7_gram64_right_eq box10541_7_gram65_checked box10541_7_gram68_checked

private def box10541_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram63_right.bind (run row10541Orientation.signs 14 0x43204296927172614031217072606140643061304310327660737063))).map Grid.toRows)
private def box10541_7_gram69_run0 : Option (Grid 12) := box10541_7_gram69_run0Rows.map Grid.ofRows
private theorem box10541_7_gram69_run0_eq : (box10541_7_gram63_right.bind (run row10541Orientation.signs 14 0x43204296927172614031217072606140643061304310327660737063)) = box10541_7_gram69_run0 := by decide +kernel

private theorem box10541_7_gram69_run : box10541_7_gram63_right.bind (run row10541Orientation.signs 14 0x43204296927172614031217072606140643061304310327660737063) = box10541_7_gram69_run0 :=
  box10541_7_gram69_run0_eq

def box10541_7_gram69 : Tree 12 := .close 14 0x43204296927172614031217072606140643061304310327660737063
private theorem box10541_7_gram69_checked : box10541_7_gram69.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram63_right = true :=
  Tree.checkToFrom_close_eq box10541_7_gram69_run (by decide +kernel)

def box10541_7_gram63 : Tree 12 := .split 9 0x708380434031431040314310403143104031 3 6 (160344178163677) box10541_7_gram64 box10541_7_gram69
private theorem box10541_7_gram63_checked : box10541_7_gram63.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram45_right = true :=
  Tree.checkToFrom_split_eq box10541_7_gram63_run box10541_7_gram63_left_eq box10541_7_gram63_right_eq box10541_7_gram64_checked box10541_7_gram69_checked

def box10541_7_gram45 : Tree 12 := .split 1 0x4380 3 4 (93671216558097) box10541_7_gram46 box10541_7_gram63
private theorem box10541_7_gram45_checked : box10541_7_gram45.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram44_left = true :=
  Tree.checkToFrom_split_eq box10541_7_gram45_run box10541_7_gram45_left_eq box10541_7_gram45_right_eq box10541_7_gram46_checked box10541_7_gram63_checked

private def box10541_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram44_right.bind (run row10541Orientation.signs 4 0x4310403143804310))).map Grid.toRows)
private def box10541_7_gram70_run0 : Option (Grid 12) := box10541_7_gram70_run0Rows.map Grid.ofRows
private theorem box10541_7_gram70_run0_eq : (box10541_7_gram44_right.bind (run row10541Orientation.signs 4 0x4310403143804310)) = box10541_7_gram70_run0 := by decide +kernel

private theorem box10541_7_gram70_run : box10541_7_gram44_right.bind (run row10541Orientation.signs 4 0x4310403143804310) = box10541_7_gram70_run0 :=
  box10541_7_gram70_run0_eq

private def box10541_7_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram70_run0 0 0 3 4 (93671216558097) false).map Grid.toRows)
private def box10541_7_gram70_left : Option (Grid 12) := box10541_7_gram70_leftRows.map Grid.ofRows
private theorem box10541_7_gram70_left_eq : splitChild? row10541Orientation.signs box10541_7_gram70_run0 0 0 3 4 (93671216558097) false = box10541_7_gram70_left := by decide +kernel

private def box10541_7_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram70_run0 0 0 3 4 (93671216558097) true).map Grid.toRows)
private def box10541_7_gram70_right : Option (Grid 12) := box10541_7_gram70_rightRows.map Grid.ofRows
private theorem box10541_7_gram70_right_eq : splitChild? row10541Orientation.signs box10541_7_gram70_run0 0 0 3 4 (93671216558097) true = box10541_7_gram70_right := by decide +kernel

private def box10541_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram70_left.bind (run row10541Orientation.signs 7 0x4031438040314380403143804031))).map Grid.toRows)
private def box10541_7_gram71_run0 : Option (Grid 12) := box10541_7_gram71_run0Rows.map Grid.ofRows
private theorem box10541_7_gram71_run0_eq : (box10541_7_gram70_left.bind (run row10541Orientation.signs 7 0x4031438040314380403143804031)) = box10541_7_gram71_run0 := by decide +kernel

private theorem box10541_7_gram71_run : box10541_7_gram70_left.bind (run row10541Orientation.signs 7 0x4031438040314380403143804031) = box10541_7_gram71_run0 :=
  box10541_7_gram71_run0_eq

private def box10541_7_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram71_run0 0 0 3 6 (160344178163677) false).map Grid.toRows)
private def box10541_7_gram71_left : Option (Grid 12) := box10541_7_gram71_leftRows.map Grid.ofRows
private theorem box10541_7_gram71_left_eq : splitChild? row10541Orientation.signs box10541_7_gram71_run0 0 0 3 6 (160344178163677) false = box10541_7_gram71_left := by decide +kernel

private def box10541_7_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram71_run0 0 0 3 6 (160344178163677) true).map Grid.toRows)
private def box10541_7_gram71_right : Option (Grid 12) := box10541_7_gram71_rightRows.map Grid.ofRows
private theorem box10541_7_gram71_right_eq : splitChild? row10541Orientation.signs box10541_7_gram71_run0 0 0 3 6 (160344178163677) true = box10541_7_gram71_right := by decide +kernel

private def box10541_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram71_left.bind (run row10541Orientation.signs 18 0x107370636043719292719761726140312170436063406130726370636043326063406043))).map Grid.toRows)
private def box10541_7_gram72_run0 : Option (Grid 12) := box10541_7_gram72_run0Rows.map Grid.ofRows
private theorem box10541_7_gram72_run0_eq : (box10541_7_gram71_left.bind (run row10541Orientation.signs 18 0x107370636043719292719761726140312170436063406130726370636043326063406043)) = box10541_7_gram72_run0 := by decide +kernel

private theorem box10541_7_gram72_run : box10541_7_gram71_left.bind (run row10541Orientation.signs 18 0x107370636043719292719761726140312170436063406130726370636043326063406043) = box10541_7_gram72_run0 :=
  box10541_7_gram72_run0_eq

def box10541_7_gram72 : Tree 12 := .close 18 0x107370636043719292719761726140312170436063406130726370636043326063406043
private theorem box10541_7_gram72_checked : box10541_7_gram72.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram71_left = true :=
  Tree.checkToFrom_close_eq box10541_7_gram72_run (by decide +kernel)

private def box10541_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram71_right.bind (run row10541Orientation.signs 4 0x3210213032766073))).map Grid.toRows)
private def box10541_7_gram73_run0 : Option (Grid 12) := box10541_7_gram73_run0Rows.map Grid.ofRows
private theorem box10541_7_gram73_run0_eq : (box10541_7_gram71_right.bind (run row10541Orientation.signs 4 0x3210213032766073)) = box10541_7_gram73_run0 := by decide +kernel

private theorem box10541_7_gram73_run : box10541_7_gram71_right.bind (run row10541Orientation.signs 4 0x3210213032766073) = box10541_7_gram73_run0 :=
  box10541_7_gram73_run0_eq

private def box10541_7_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram73_run0 0 0 4 6 (-67545793703079) false).map Grid.toRows)
private def box10541_7_gram73_left : Option (Grid 12) := box10541_7_gram73_leftRows.map Grid.ofRows
private theorem box10541_7_gram73_left_eq : splitChild? row10541Orientation.signs box10541_7_gram73_run0 0 0 4 6 (-67545793703079) false = box10541_7_gram73_left := by decide +kernel

private def box10541_7_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram73_run0 0 0 4 6 (-67545793703079) true).map Grid.toRows)
private def box10541_7_gram73_right : Option (Grid 12) := box10541_7_gram73_rightRows.map Grid.ofRows
private theorem box10541_7_gram73_right_eq : splitChild? row10541Orientation.signs box10541_7_gram73_run0 0 0 4 6 (-67545793703079) true = box10541_7_gram73_right := by decide +kernel

private theorem box10541_7_gram74_run : box10541_7_gram73_left.bind (run row10541Orientation.signs 0 0x0) = box10541_7_gram73_left :=
  run_from_zero row10541Orientation.signs 0 box10541_7_gram73_left

private def box10541_7_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram73_left 0 0 3 6 (183543774278826) false).map Grid.toRows)
private def box10541_7_gram74_left : Option (Grid 12) := box10541_7_gram74_leftRows.map Grid.ofRows
private theorem box10541_7_gram74_left_eq : splitChild? row10541Orientation.signs box10541_7_gram73_left 0 0 3 6 (183543774278826) false = box10541_7_gram74_left := by decide +kernel

private def box10541_7_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram73_left 0 0 3 6 (183543774278826) true).map Grid.toRows)
private def box10541_7_gram74_right : Option (Grid 12) := box10541_7_gram74_rightRows.map Grid.ofRows
private theorem box10541_7_gram74_right_eq : splitChild? row10541Orientation.signs box10541_7_gram73_left 0 0 3 6 (183543774278826) true = box10541_7_gram74_right := by decide +kernel

private def box10541_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram74_left.bind (run row10541Orientation.signs 11 0x72107296719621969271972121706130726370636043))).map Grid.toRows)
private def box10541_7_gram75_run0 : Option (Grid 12) := box10541_7_gram75_run0Rows.map Grid.ofRows
private theorem box10541_7_gram75_run0_eq : (box10541_7_gram74_left.bind (run row10541Orientation.signs 11 0x72107296719621969271972121706130726370636043)) = box10541_7_gram75_run0 := by decide +kernel

private theorem box10541_7_gram75_run : box10541_7_gram74_left.bind (run row10541Orientation.signs 11 0x72107296719621969271972121706130726370636043) = box10541_7_gram75_run0 :=
  box10541_7_gram75_run0_eq

def box10541_7_gram75 : Tree 12 := .close 11 0x72107296719621969271972121706130726370636043
private theorem box10541_7_gram75_checked : box10541_7_gram75.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram74_left = true :=
  Tree.checkToFrom_close_eq box10541_7_gram75_run (by decide +kernel)

private def box10541_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram74_right.bind (run row10541Orientation.signs 10 0x2196927692719721726061302130327660737063))).map Grid.toRows)
private def box10541_7_gram76_run0 : Option (Grid 12) := box10541_7_gram76_run0Rows.map Grid.ofRows
private theorem box10541_7_gram76_run0_eq : (box10541_7_gram74_right.bind (run row10541Orientation.signs 10 0x2196927692719721726061302130327660737063)) = box10541_7_gram76_run0 := by decide +kernel

private theorem box10541_7_gram76_run : box10541_7_gram74_right.bind (run row10541Orientation.signs 10 0x2196927692719721726061302130327660737063) = box10541_7_gram76_run0 :=
  box10541_7_gram76_run0_eq

def box10541_7_gram76 : Tree 12 := .close 10 0x2196927692719721726061302130327660737063
private theorem box10541_7_gram76_checked : box10541_7_gram76.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram74_right = true :=
  Tree.checkToFrom_close_eq box10541_7_gram76_run (by decide +kernel)

def box10541_7_gram74 : Tree 12 := .split 0 0x0 3 6 (183543774278826) box10541_7_gram75 box10541_7_gram76
private theorem box10541_7_gram74_checked : box10541_7_gram74.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram73_left = true :=
  Tree.checkToFrom_split_eq box10541_7_gram74_run box10541_7_gram74_left_eq box10541_7_gram74_right_eq box10541_7_gram75_checked box10541_7_gram76_checked

private def box10541_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram73_right.bind (run row10541Orientation.signs 4 0x6043436063406043))).map Grid.toRows)
private def box10541_7_gram77_run0 : Option (Grid 12) := box10541_7_gram77_run0Rows.map Grid.ofRows
private theorem box10541_7_gram77_run0_eq : (box10541_7_gram73_right.bind (run row10541Orientation.signs 4 0x6043436063406043)) = box10541_7_gram77_run0 := by decide +kernel

private theorem box10541_7_gram77_run : box10541_7_gram73_right.bind (run row10541Orientation.signs 4 0x6043436063406043) = box10541_7_gram77_run0 :=
  box10541_7_gram77_run0_eq

def box10541_7_gram77 : Tree 12 := .close 4 0x6043436063406043
private theorem box10541_7_gram77_checked : box10541_7_gram77.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram73_right = true :=
  Tree.checkToFrom_close_eq box10541_7_gram77_run (by decide +kernel)

def box10541_7_gram73 : Tree 12 := .split 4 0x3210213032766073 4 6 (-67545793703079) box10541_7_gram74 box10541_7_gram77
private theorem box10541_7_gram73_checked : box10541_7_gram73.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram71_right = true :=
  Tree.checkToFrom_split_eq box10541_7_gram73_run box10541_7_gram73_left_eq box10541_7_gram73_right_eq box10541_7_gram74_checked box10541_7_gram77_checked

def box10541_7_gram71 : Tree 12 := .split 7 0x4031438040314380403143804031 3 6 (160344178163677) box10541_7_gram72 box10541_7_gram73
private theorem box10541_7_gram71_checked : box10541_7_gram71.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram70_left = true :=
  Tree.checkToFrom_split_eq box10541_7_gram71_run box10541_7_gram71_left_eq box10541_7_gram71_right_eq box10541_7_gram72_checked box10541_7_gram73_checked

private def box10541_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram70_right.bind (run row10541Orientation.signs 32 0x60949064906260429271904142312130642072a842769764607374a28231423163403240213064204276708360738143804374a2423140316340324021304310607342314031324082302130431070838043423140313240431042104031431042764031743043104031))).map Grid.toRows)
private def box10541_7_gram78_run0 : Option (Grid 12) := box10541_7_gram78_run0Rows.map Grid.ofRows
private theorem box10541_7_gram78_run0_eq : (box10541_7_gram70_right.bind (run row10541Orientation.signs 32 0x60949064906260429271904142312130642072a842769764607374a28231423163403240213064204276708360738143804374a2423140316340324021304310607342314031324082302130431070838043423140313240431042104031431042764031743043104031)) = box10541_7_gram78_run0 := by decide +kernel

private def box10541_7_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_gram78_run0.bind (run row10541Orientation.signs 21 0x60949064906260429271904142312130642072a842769764607374a28231423163403240213064204276))).map Grid.toRows)
private def box10541_7_gram78_run32 : Option (Grid 12) := box10541_7_gram78_run32Rows.map Grid.ofRows
private theorem box10541_7_gram78_run32_eq : (box10541_7_gram78_run0.bind (run row10541Orientation.signs 21 0x60949064906260429271904142312130642072a842769764607374a28231423163403240213064204276)) = box10541_7_gram78_run32 := by decide +kernel

private theorem box10541_7_gram78_run : box10541_7_gram70_right.bind (run row10541Orientation.signs 53 0x60949064906260429271904142312130642072a842769764607374a28231423163403240213064204276708360738143804374a2423140316340324021304310607342314031324082302130431070838043423140313240431042104031431042764031743043104031) = box10541_7_gram78_run32 :=
  run_from_eq row10541Orientation.signs 32 21 0x60949064906260429271904142312130642072a842769764607374a28231423163403240213064204276708360738143804374a2423140316340324021304310607342314031324082302130431070838043423140313240431042104031431042764031743043104031 box10541_7_gram78_run0_eq (box10541_7_gram78_run32_eq)

def box10541_7_gram78 : Tree 12 := .close 53 0x60949064906260429271904142312130642072a842769764607374a28231423163403240213064204276708360738143804374a2423140316340324021304310607342314031324082302130431070838043423140313240431042104031431042764031743043104031
private theorem box10541_7_gram78_checked : box10541_7_gram78.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram70_right = true :=
  Tree.checkToFrom_close_eq box10541_7_gram78_run (by decide +kernel)

def box10541_7_gram70 : Tree 12 := .split 4 0x4310403143804310 3 4 (93671216558097) box10541_7_gram71 box10541_7_gram78
private theorem box10541_7_gram70_checked : box10541_7_gram70.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram44_right = true :=
  Tree.checkToFrom_split_eq box10541_7_gram70_run box10541_7_gram70_left_eq box10541_7_gram70_right_eq box10541_7_gram71_checked box10541_7_gram78_checked

def box10541_7_gram44 : Tree 12 := .split 6 0x403143804310607340314380 4 6 (-113944985933378) box10541_7_gram45 box10541_7_gram70
theorem box10541_7_gram44_checked : box10541_7_gram44.checkToFrom row10541Orientation.signs (fun _ => false) box10541_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box10541_7_gram44_run box10541_7_gram44_left_eq box10541_7_gram44_right_eq box10541_7_gram45_checked box10541_7_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
