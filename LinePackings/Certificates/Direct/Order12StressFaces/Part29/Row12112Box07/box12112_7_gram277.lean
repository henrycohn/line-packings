module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.Bounds

/-! # Gram checks for row 12112 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_7_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram195_right.bind (run row12112Orientation.signs 11 0x42103210213032102130321021303210213032102130))).map Grid.toRows)
private def box12112_7_gram277_run0 : Option (Grid 12) := box12112_7_gram277_run0Rows.map Grid.ofRows
private theorem box12112_7_gram277_run0_eq : (box12112_7_gram195_right.bind (run row12112Orientation.signs 11 0x42103210213032102130321021303210213032102130)) = box12112_7_gram277_run0 := by decide +kernel

private theorem box12112_7_gram277_run : box12112_7_gram195_right.bind (run row12112Orientation.signs 11 0x42103210213032102130321021303210213032102130) = box12112_7_gram277_run0 :=
  box12112_7_gram277_run0_eq

private def box12112_7_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram277_run0 0 0 3 6 (-35942960478354) false).map Grid.toRows)
private def box12112_7_gram277_left : Option (Grid 12) := box12112_7_gram277_leftRows.map Grid.ofRows
private theorem box12112_7_gram277_left_eq : splitChild? row12112Orientation.signs box12112_7_gram277_run0 0 0 3 6 (-35942960478354) false = box12112_7_gram277_left := by decide +kernel

private def box12112_7_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram277_run0 0 0 3 6 (-35942960478354) true).map Grid.toRows)
private def box12112_7_gram277_right : Option (Grid 12) := box12112_7_gram277_rightRows.map Grid.ofRows
private theorem box12112_7_gram277_right_eq : splitChild? row12112Orientation.signs box12112_7_gram277_run0 0 0 3 6 (-35942960478354) true = box12112_7_gram277_right := by decide +kernel

private def box12112_7_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram277_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_7_gram278_run0 : Option (Grid 12) := box12112_7_gram278_run0Rows.map Grid.ofRows
private theorem box12112_7_gram278_run0_eq : (box12112_7_gram277_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_7_gram278_run0 := by decide +kernel

private theorem box12112_7_gram278_run : box12112_7_gram277_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_7_gram278_run0 :=
  box12112_7_gram278_run0_eq

private def box12112_7_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram278_run0 0 0 2 8 (-64341176766532) false).map Grid.toRows)
private def box12112_7_gram278_left : Option (Grid 12) := box12112_7_gram278_leftRows.map Grid.ofRows
private theorem box12112_7_gram278_left_eq : splitChild? row12112Orientation.signs box12112_7_gram278_run0 0 0 2 8 (-64341176766532) false = box12112_7_gram278_left := by decide +kernel

private def box12112_7_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram278_run0 0 0 2 8 (-64341176766532) true).map Grid.toRows)
private def box12112_7_gram278_right : Option (Grid 12) := box12112_7_gram278_rightRows.map Grid.ofRows
private theorem box12112_7_gram278_right_eq : splitChild? row12112Orientation.signs box12112_7_gram278_run0 0 0 2 8 (-64341176766532) true = box12112_7_gram278_right := by decide +kernel

private def box12112_7_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram278_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_7_gram279_run0 : Option (Grid 12) := box12112_7_gram279_run0Rows.map Grid.ofRows
private theorem box12112_7_gram279_run0_eq : (box12112_7_gram278_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_7_gram279_run0 := by decide +kernel

private theorem box12112_7_gram279_run : box12112_7_gram278_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_7_gram279_run0 :=
  box12112_7_gram279_run0_eq

private def box12112_7_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram279_run0 0 0 3 6 (-60044158835480) false).map Grid.toRows)
private def box12112_7_gram279_left : Option (Grid 12) := box12112_7_gram279_leftRows.map Grid.ofRows
private theorem box12112_7_gram279_left_eq : splitChild? row12112Orientation.signs box12112_7_gram279_run0 0 0 3 6 (-60044158835480) false = box12112_7_gram279_left := by decide +kernel

private def box12112_7_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram279_run0 0 0 3 6 (-60044158835480) true).map Grid.toRows)
private def box12112_7_gram279_right : Option (Grid 12) := box12112_7_gram279_rightRows.map Grid.ofRows
private theorem box12112_7_gram279_right_eq : splitChild? row12112Orientation.signs box12112_7_gram279_run0 0 0 3 6 (-60044158835480) true = box12112_7_gram279_right := by decide +kernel

private def box12112_7_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram279_left.bind (run row12112Orientation.signs 15 0x926565939582658293829562936265988296928692858673956286326532))).map Grid.toRows)
private def box12112_7_gram280_run0 : Option (Grid 12) := box12112_7_gram280_run0Rows.map Grid.ofRows
private theorem box12112_7_gram280_run0_eq : (box12112_7_gram279_left.bind (run row12112Orientation.signs 15 0x926565939582658293829562936265988296928692858673956286326532)) = box12112_7_gram280_run0 := by decide +kernel

private theorem box12112_7_gram280_run : box12112_7_gram279_left.bind (run row12112Orientation.signs 15 0x926565939582658293829562936265988296928692858673956286326532) = box12112_7_gram280_run0 :=
  box12112_7_gram280_run0_eq

def box12112_7_gram280 : Tree 12 := .close 15 0x926565939582658293829562936265988296928692858673956286326532
private theorem box12112_7_gram280_checked : box12112_7_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram279_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram280_run (by decide +kernel)

private def box12112_7_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram279_right.bind (run row12112Orientation.signs 2 0x95626532))).map Grid.toRows)
private def box12112_7_gram281_run0 : Option (Grid 12) := box12112_7_gram281_run0Rows.map Grid.ofRows
private theorem box12112_7_gram281_run0_eq : (box12112_7_gram279_right.bind (run row12112Orientation.signs 2 0x95626532)) = box12112_7_gram281_run0 := by decide +kernel

private theorem box12112_7_gram281_run : box12112_7_gram279_right.bind (run row12112Orientation.signs 2 0x95626532) = box12112_7_gram281_run0 :=
  box12112_7_gram281_run0_eq

private def box12112_7_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram281_run0 0 0 2 8 (-87828585099818) false).map Grid.toRows)
private def box12112_7_gram281_left : Option (Grid 12) := box12112_7_gram281_leftRows.map Grid.ofRows
private theorem box12112_7_gram281_left_eq : splitChild? row12112Orientation.signs box12112_7_gram281_run0 0 0 2 8 (-87828585099818) false = box12112_7_gram281_left := by decide +kernel

private def box12112_7_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram281_run0 0 0 2 8 (-87828585099818) true).map Grid.toRows)
private def box12112_7_gram281_right : Option (Grid 12) := box12112_7_gram281_rightRows.map Grid.ofRows
private theorem box12112_7_gram281_right_eq : splitChild? row12112Orientation.signs box12112_7_gram281_run0 0 0 2 8 (-87828585099818) true = box12112_7_gram281_right := by decide +kernel

private def box12112_7_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram281_left.bind (run row12112Orientation.signs 3 0x829692858632))).map Grid.toRows)
private def box12112_7_gram282_run0 : Option (Grid 12) := box12112_7_gram282_run0Rows.map Grid.ofRows
private theorem box12112_7_gram282_run0_eq : (box12112_7_gram281_left.bind (run row12112Orientation.signs 3 0x829692858632)) = box12112_7_gram282_run0 := by decide +kernel

private theorem box12112_7_gram282_run : box12112_7_gram281_left.bind (run row12112Orientation.signs 3 0x829692858632) = box12112_7_gram282_run0 :=
  box12112_7_gram282_run0_eq

def box12112_7_gram282 : Tree 12 := .close 3 0x829692858632
private theorem box12112_7_gram282_checked : box12112_7_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram281_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram282_run (by decide +kernel)

private def box12112_7_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram281_right.bind (run row12112Orientation.signs 10 0x9071867370329271902172837183918281328032))).map Grid.toRows)
private def box12112_7_gram283_run0 : Option (Grid 12) := box12112_7_gram283_run0Rows.map Grid.ofRows
private theorem box12112_7_gram283_run0_eq : (box12112_7_gram281_right.bind (run row12112Orientation.signs 10 0x9071867370329271902172837183918281328032)) = box12112_7_gram283_run0 := by decide +kernel

private theorem box12112_7_gram283_run : box12112_7_gram281_right.bind (run row12112Orientation.signs 10 0x9071867370329271902172837183918281328032) = box12112_7_gram283_run0 :=
  box12112_7_gram283_run0_eq

private def box12112_7_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram283_run0 0 0 3 6 (-47993559656917) false).map Grid.toRows)
private def box12112_7_gram283_left : Option (Grid 12) := box12112_7_gram283_leftRows.map Grid.ofRows
private theorem box12112_7_gram283_left_eq : splitChild? row12112Orientation.signs box12112_7_gram283_run0 0 0 3 6 (-47993559656917) false = box12112_7_gram283_left := by decide +kernel

private def box12112_7_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram283_run0 0 0 3 6 (-47993559656917) true).map Grid.toRows)
private def box12112_7_gram283_right : Option (Grid 12) := box12112_7_gram283_rightRows.map Grid.ofRows
private theorem box12112_7_gram283_right_eq : splitChild? row12112Orientation.signs box12112_7_gram283_run0 0 0 3 6 (-47993559656917) true = box12112_7_gram283_right := by decide +kernel

private def box12112_7_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram283_left.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_7_gram284_run0 : Option (Grid 12) := box12112_7_gram284_run0Rows.map Grid.ofRows
private theorem box12112_7_gram284_run0_eq : (box12112_7_gram283_left.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_7_gram284_run0 := by decide +kernel

private theorem box12112_7_gram284_run : box12112_7_gram283_left.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_7_gram284_run0 :=
  box12112_7_gram284_run0_eq

def box12112_7_gram284 : Tree 12 := .close 3 0x829692868632
private theorem box12112_7_gram284_checked : box12112_7_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram283_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram284_run (by decide +kernel)

private def box12112_7_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram283_right.bind (run row12112Orientation.signs 23 0x64838491439143818461869064806198806391829062869092868063906286906130928686739362906276326032))).map Grid.toRows)
private def box12112_7_gram285_run0 : Option (Grid 12) := box12112_7_gram285_run0Rows.map Grid.ofRows
private theorem box12112_7_gram285_run0_eq : (box12112_7_gram283_right.bind (run row12112Orientation.signs 23 0x64838491439143818461869064806198806391829062869092868063906286906130928686739362906276326032)) = box12112_7_gram285_run0 := by decide +kernel

private theorem box12112_7_gram285_run : box12112_7_gram283_right.bind (run row12112Orientation.signs 23 0x64838491439143818461869064806198806391829062869092868063906286906130928686739362906276326032) = box12112_7_gram285_run0 :=
  box12112_7_gram285_run0_eq

def box12112_7_gram285 : Tree 12 := .close 23 0x64838491439143818461869064806198806391829062869092868063906286906130928686739362906276326032
private theorem box12112_7_gram285_checked : box12112_7_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram283_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram285_run (by decide +kernel)

def box12112_7_gram283 : Tree 12 := .split 10 0x9071867370329271902172837183918281328032 3 6 (-47993559656917) box12112_7_gram284 box12112_7_gram285
private theorem box12112_7_gram283_checked : box12112_7_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram281_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram283_run box12112_7_gram283_left_eq box12112_7_gram283_right_eq box12112_7_gram284_checked box12112_7_gram285_checked

def box12112_7_gram281 : Tree 12 := .split 2 0x95626532 2 8 (-87828585099818) box12112_7_gram282 box12112_7_gram283
private theorem box12112_7_gram281_checked : box12112_7_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram279_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram281_run box12112_7_gram281_left_eq box12112_7_gram281_right_eq box12112_7_gram282_checked box12112_7_gram283_checked

def box12112_7_gram279 : Tree 12 := .split 3 0x927172838632 3 6 (-60044158835480) box12112_7_gram280 box12112_7_gram281
private theorem box12112_7_gram279_checked : box12112_7_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram278_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram279_run box12112_7_gram279_left_eq box12112_7_gram279_right_eq box12112_7_gram280_checked box12112_7_gram281_checked

private def box12112_7_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram278_right.bind (run row12112Orientation.signs 6 0x432142854381842142858132))).map Grid.toRows)
private def box12112_7_gram286_run0 : Option (Grid 12) := box12112_7_gram286_run0Rows.map Grid.ofRows
private theorem box12112_7_gram286_run0_eq : (box12112_7_gram278_right.bind (run row12112Orientation.signs 6 0x432142854381842142858132)) = box12112_7_gram286_run0 := by decide +kernel

private theorem box12112_7_gram286_run : box12112_7_gram278_right.bind (run row12112Orientation.signs 6 0x432142854381842142858132) = box12112_7_gram286_run0 :=
  box12112_7_gram286_run0_eq

def box12112_7_gram286 : Tree 12 := .close 6 0x432142854381842142858132
private theorem box12112_7_gram286_checked : box12112_7_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram278_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram286_run (by decide +kernel)

def box12112_7_gram278 : Tree 12 := .split 1 0x7263 2 8 (-64341176766532) box12112_7_gram279 box12112_7_gram286
private theorem box12112_7_gram278_checked : box12112_7_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram277_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram278_run box12112_7_gram278_left_eq box12112_7_gram278_right_eq box12112_7_gram279_checked box12112_7_gram286_checked

private def box12112_7_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram277_right.bind (run row12112Orientation.signs 4 0x5132512050636032))).map Grid.toRows)
private def box12112_7_gram287_run0 : Option (Grid 12) := box12112_7_gram287_run0Rows.map Grid.ofRows
private theorem box12112_7_gram287_run0_eq : (box12112_7_gram277_right.bind (run row12112Orientation.signs 4 0x5132512050636032)) = box12112_7_gram287_run0 := by decide +kernel

private theorem box12112_7_gram287_run : box12112_7_gram277_right.bind (run row12112Orientation.signs 4 0x5132512050636032) = box12112_7_gram287_run0 :=
  box12112_7_gram287_run0_eq

private def box12112_7_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram287_run0 0 0 2 8 (-64341176766532) false).map Grid.toRows)
private def box12112_7_gram287_left : Option (Grid 12) := box12112_7_gram287_leftRows.map Grid.ofRows
private theorem box12112_7_gram287_left_eq : splitChild? row12112Orientation.signs box12112_7_gram287_run0 0 0 2 8 (-64341176766532) false = box12112_7_gram287_left := by decide +kernel

private def box12112_7_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram287_run0 0 0 2 8 (-64341176766532) true).map Grid.toRows)
private def box12112_7_gram287_right : Option (Grid 12) := box12112_7_gram287_rightRows.map Grid.ofRows
private theorem box12112_7_gram287_right_eq : splitChild? row12112Orientation.signs box12112_7_gram287_run0 0 0 2 8 (-64341176766532) true = box12112_7_gram287_right := by decide +kernel

private def box12112_7_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram287_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_7_gram288_run0 : Option (Grid 12) := box12112_7_gram288_run0Rows.map Grid.ofRows
private theorem box12112_7_gram288_run0_eq : (box12112_7_gram287_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_7_gram288_run0 := by decide +kernel

private theorem box12112_7_gram288_run : box12112_7_gram287_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_7_gram288_run0 :=
  box12112_7_gram288_run0_eq

private def box12112_7_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram288_run0 0 0 3 6 (-11841762121228) false).map Grid.toRows)
private def box12112_7_gram288_left : Option (Grid 12) := box12112_7_gram288_leftRows.map Grid.ofRows
private theorem box12112_7_gram288_left_eq : splitChild? row12112Orientation.signs box12112_7_gram288_run0 0 0 3 6 (-11841762121228) false = box12112_7_gram288_left := by decide +kernel

private def box12112_7_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram288_run0 0 0 3 6 (-11841762121228) true).map Grid.toRows)
private def box12112_7_gram288_right : Option (Grid 12) := box12112_7_gram288_rightRows.map Grid.ofRows
private theorem box12112_7_gram288_right_eq : splitChild? row12112Orientation.signs box12112_7_gram288_run0 0 0 3 6 (-11841762121228) true = box12112_7_gram288_right := by decide +kernel

private def box12112_7_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram288_left.bind (run row12112Orientation.signs 2 0x72639362))).map Grid.toRows)
private def box12112_7_gram289_run0 : Option (Grid 12) := box12112_7_gram289_run0Rows.map Grid.ofRows
private theorem box12112_7_gram289_run0_eq : (box12112_7_gram288_left.bind (run row12112Orientation.signs 2 0x72639362)) = box12112_7_gram289_run0 := by decide +kernel

private theorem box12112_7_gram289_run : box12112_7_gram288_left.bind (run row12112Orientation.signs 2 0x72639362) = box12112_7_gram289_run0 :=
  box12112_7_gram289_run0_eq

private def box12112_7_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram289_run0 0 0 2 8 (-87828585099818) false).map Grid.toRows)
private def box12112_7_gram289_left : Option (Grid 12) := box12112_7_gram289_leftRows.map Grid.ofRows
private theorem box12112_7_gram289_left_eq : splitChild? row12112Orientation.signs box12112_7_gram289_run0 0 0 2 8 (-87828585099818) false = box12112_7_gram289_left := by decide +kernel

private def box12112_7_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram289_run0 0 0 2 8 (-87828585099818) true).map Grid.toRows)
private def box12112_7_gram289_right : Option (Grid 12) := box12112_7_gram289_rightRows.map Grid.ofRows
private theorem box12112_7_gram289_right_eq : splitChild? row12112Orientation.signs box12112_7_gram289_run0 0 0 2 8 (-87828585099818) true = box12112_7_gram289_right := by decide +kernel

private def box12112_7_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram289_left.bind (run row12112Orientation.signs 10 0x8296863282968632829692717283918386328132))).map Grid.toRows)
private def box12112_7_gram290_run0 : Option (Grid 12) := box12112_7_gram290_run0Rows.map Grid.ofRows
private theorem box12112_7_gram290_run0_eq : (box12112_7_gram289_left.bind (run row12112Orientation.signs 10 0x8296863282968632829692717283918386328132)) = box12112_7_gram290_run0 := by decide +kernel

private theorem box12112_7_gram290_run : box12112_7_gram289_left.bind (run row12112Orientation.signs 10 0x8296863282968632829692717283918386328132) = box12112_7_gram290_run0 :=
  box12112_7_gram290_run0_eq

def box12112_7_gram290 : Tree 12 := .close 10 0x8296863282968632829692717283918386328132
private theorem box12112_7_gram290_checked : box12112_7_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram289_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram290_run (by decide +kernel)

private def box12112_7_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram289_right.bind (run row12112Orientation.signs 8 0x90718673763270329021728391828132))).map Grid.toRows)
private def box12112_7_gram291_run0 : Option (Grid 12) := box12112_7_gram291_run0Rows.map Grid.ofRows
private theorem box12112_7_gram291_run0_eq : (box12112_7_gram289_right.bind (run row12112Orientation.signs 8 0x90718673763270329021728391828132)) = box12112_7_gram291_run0 := by decide +kernel

private theorem box12112_7_gram291_run : box12112_7_gram289_right.bind (run row12112Orientation.signs 8 0x90718673763270329021728391828132) = box12112_7_gram291_run0 :=
  box12112_7_gram291_run0_eq

private def box12112_7_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram291_run0 0 0 3 6 (-23892361299791) false).map Grid.toRows)
private def box12112_7_gram291_left : Option (Grid 12) := box12112_7_gram291_leftRows.map Grid.ofRows
private theorem box12112_7_gram291_left_eq : splitChild? row12112Orientation.signs box12112_7_gram291_run0 0 0 3 6 (-23892361299791) false = box12112_7_gram291_left := by decide +kernel

private def box12112_7_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram291_run0 0 0 3 6 (-23892361299791) true).map Grid.toRows)
private def box12112_7_gram291_right : Option (Grid 12) := box12112_7_gram291_rightRows.map Grid.ofRows
private theorem box12112_7_gram291_right_eq : splitChild? row12112Orientation.signs box12112_7_gram291_run0 0 0 3 6 (-23892361299791) true = box12112_7_gram291_right := by decide +kernel

private def box12112_7_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram291_left.bind (run row12112Orientation.signs 11 0x63216130619464808690906393629286806386326032))).map Grid.toRows)
private def box12112_7_gram292_run0 : Option (Grid 12) := box12112_7_gram292_run0Rows.map Grid.ofRows
private theorem box12112_7_gram292_run0_eq : (box12112_7_gram291_left.bind (run row12112Orientation.signs 11 0x63216130619464808690906393629286806386326032)) = box12112_7_gram292_run0 := by decide +kernel

private theorem box12112_7_gram292_run : box12112_7_gram291_left.bind (run row12112Orientation.signs 11 0x63216130619464808690906393629286806386326032) = box12112_7_gram292_run0 :=
  box12112_7_gram292_run0_eq

def box12112_7_gram292 : Tree 12 := .close 11 0x63216130619464808690906393629286806386326032
private theorem box12112_7_gram292_checked : box12112_7_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram291_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram292_run (by decide +kernel)

private def box12112_7_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram291_right.bind (run row12112Orientation.signs 7 0x3261619464806130806386326032))).map Grid.toRows)
private def box12112_7_gram293_run0 : Option (Grid 12) := box12112_7_gram293_run0Rows.map Grid.ofRows
private theorem box12112_7_gram293_run0_eq : (box12112_7_gram291_right.bind (run row12112Orientation.signs 7 0x3261619464806130806386326032)) = box12112_7_gram293_run0 := by decide +kernel

private theorem box12112_7_gram293_run : box12112_7_gram291_right.bind (run row12112Orientation.signs 7 0x3261619464806130806386326032) = box12112_7_gram293_run0 :=
  box12112_7_gram293_run0_eq

def box12112_7_gram293 : Tree 12 := .close 7 0x3261619464806130806386326032
private theorem box12112_7_gram293_checked : box12112_7_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram291_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram293_run (by decide +kernel)

def box12112_7_gram291 : Tree 12 := .split 8 0x90718673763270329021728391828132 3 6 (-23892361299791) box12112_7_gram292 box12112_7_gram293
private theorem box12112_7_gram291_checked : box12112_7_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram289_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram291_run box12112_7_gram291_left_eq box12112_7_gram291_right_eq box12112_7_gram292_checked box12112_7_gram293_checked

def box12112_7_gram289 : Tree 12 := .split 2 0x72639362 2 8 (-87828585099818) box12112_7_gram290 box12112_7_gram291
private theorem box12112_7_gram289_checked : box12112_7_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram288_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram289_run box12112_7_gram289_left_eq box12112_7_gram289_right_eq box12112_7_gram290_checked box12112_7_gram291_checked

private def box12112_7_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram288_right.bind (run row12112Orientation.signs 3 0x936260326130))).map Grid.toRows)
private def box12112_7_gram294_run0 : Option (Grid 12) := box12112_7_gram294_run0Rows.map Grid.ofRows
private theorem box12112_7_gram294_run0_eq : (box12112_7_gram288_right.bind (run row12112Orientation.signs 3 0x936260326130)) = box12112_7_gram294_run0 := by decide +kernel

private theorem box12112_7_gram294_run : box12112_7_gram288_right.bind (run row12112Orientation.signs 3 0x936260326130) = box12112_7_gram294_run0 :=
  box12112_7_gram294_run0_eq

private def box12112_7_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram294_run0 0 0 2 8 (-87828585099818) false).map Grid.toRows)
private def box12112_7_gram294_left : Option (Grid 12) := box12112_7_gram294_leftRows.map Grid.ofRows
private theorem box12112_7_gram294_left_eq : splitChild? row12112Orientation.signs box12112_7_gram294_run0 0 0 2 8 (-87828585099818) false = box12112_7_gram294_left := by decide +kernel

private def box12112_7_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram294_run0 0 0 2 8 (-87828585099818) true).map Grid.toRows)
private def box12112_7_gram294_right : Option (Grid 12) := box12112_7_gram294_rightRows.map Grid.ofRows
private theorem box12112_7_gram294_right_eq : splitChild? row12112Orientation.signs box12112_7_gram294_run0 0 0 2 8 (-87828585099818) true = box12112_7_gram294_right := by decide +kernel

private def box12112_7_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram294_left.bind (run row12112Orientation.signs 10 0x9071703272857521902176837283918386328132))).map Grid.toRows)
private def box12112_7_gram295_run0 : Option (Grid 12) := box12112_7_gram295_run0Rows.map Grid.ofRows
private theorem box12112_7_gram295_run0_eq : (box12112_7_gram294_left.bind (run row12112Orientation.signs 10 0x9071703272857521902176837283918386328132)) = box12112_7_gram295_run0 := by decide +kernel

private theorem box12112_7_gram295_run : box12112_7_gram294_left.bind (run row12112Orientation.signs 10 0x9071703272857521902176837283918386328132) = box12112_7_gram295_run0 :=
  box12112_7_gram295_run0_eq

private def box12112_7_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram295_run0 0 0 3 6 (208837057335) false).map Grid.toRows)
private def box12112_7_gram295_left : Option (Grid 12) := box12112_7_gram295_leftRows.map Grid.ofRows
private theorem box12112_7_gram295_left_eq : splitChild? row12112Orientation.signs box12112_7_gram295_run0 0 0 3 6 (208837057335) false = box12112_7_gram295_left := by decide +kernel

private def box12112_7_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram295_run0 0 0 3 6 (208837057335) true).map Grid.toRows)
private def box12112_7_gram295_right : Option (Grid 12) := box12112_7_gram295_rightRows.map Grid.ofRows
private theorem box12112_7_gram295_right_eq : splitChild? row12112Orientation.signs box12112_7_gram295_run0 0 0 3 6 (208837057335) true = box12112_7_gram295_right := by decide +kernel

private def box12112_7_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram295_left.bind (run row12112Orientation.signs 32 0x846384536453546143214296538692866194658286906480549690638063956293629271869092868063658290718690867370639071768390637063936286327632653261326032))).map Grid.toRows)
private def box12112_7_gram296_run0 : Option (Grid 12) := box12112_7_gram296_run0Rows.map Grid.ofRows
private theorem box12112_7_gram296_run0_eq : (box12112_7_gram295_left.bind (run row12112Orientation.signs 32 0x846384536453546143214296538692866194658286906480549690638063956293629271869092868063658290718690867370639071768390637063936286327632653261326032)) = box12112_7_gram296_run0 := by decide +kernel

private def box12112_7_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram296_run0.bind (run row12112Orientation.signs 4 0x8463845364535461))).map Grid.toRows)
private def box12112_7_gram296_run32 : Option (Grid 12) := box12112_7_gram296_run32Rows.map Grid.ofRows
private theorem box12112_7_gram296_run32_eq : (box12112_7_gram296_run0.bind (run row12112Orientation.signs 4 0x8463845364535461)) = box12112_7_gram296_run32 := by decide +kernel

private theorem box12112_7_gram296_run : box12112_7_gram295_left.bind (run row12112Orientation.signs 36 0x846384536453546143214296538692866194658286906480549690638063956293629271869092868063658290718690867370639071768390637063936286327632653261326032) = box12112_7_gram296_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x846384536453546143214296538692866194658286906480549690638063956293629271869092868063658290718690867370639071768390637063936286327632653261326032 box12112_7_gram296_run0_eq (box12112_7_gram296_run32_eq)

def box12112_7_gram296 : Tree 12 := .close 36 0x846384536453546143214296538692866194658286906480549690638063956293629271869092868063658290718690867370639071768390637063936286327632653261326032
private theorem box12112_7_gram296_checked : box12112_7_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram295_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram296_run (by decide +kernel)

private def box12112_7_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram295_right.bind (run row12112Orientation.signs 32 0xb3877183b873b863b26372638163906380639362927190718690b387619476837183b873b863816380637063907186906480b3875386619476b39183b873b8639063806370636582b37293627132927190718690648076b3b2637263906380637063b3729362713292719071869076b376839183b263726390638063b37293627132703292719071869076839183b26372638063b37293627132703292719071869076839183b263726390638063b37293627132703292719071869076839183b26372639063806393627132927190718690b37676837183726381638063869081307683806390718690806370639071869076839183906370639362b1628652653261326032))).map Grid.toRows)
private def box12112_7_gram297_run0 : Option (Grid 12) := box12112_7_gram297_run0Rows.map Grid.ofRows
private theorem box12112_7_gram297_run0_eq : (box12112_7_gram295_right.bind (run row12112Orientation.signs 32 0xb3877183b873b863b26372638163906380639362927190718690b387619476837183b873b863816380637063907186906480b3875386619476b39183b873b8639063806370636582b37293627132927190718690648076b3b2637263906380637063b3729362713292719071869076b376839183b263726390638063b37293627132703292719071869076839183b26372638063b37293627132703292719071869076839183b263726390638063b37293627132703292719071869076839183b26372639063806393627132927190718690b37676837183726381638063869081307683806390718690806370639071869076839183906370639362b1628652653261326032)) = box12112_7_gram297_run0 := by decide +kernel

private def box12112_7_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram297_run0.bind (run row12112Orientation.signs 32 0xb3877183b873b863b26372638163906380639362927190718690b387619476837183b873b863816380637063907186906480b3875386619476b39183b873b8639063806370636582b37293627132927190718690648076b3b2637263906380637063b3729362713292719071869076b376839183b263726390638063b37293627132703292719071869076839183b26372638063b37293627132703292719071869076839183b263726390638063b37293627132703292719071869076839183b26372639063))).map Grid.toRows)
private def box12112_7_gram297_run32 : Option (Grid 12) := box12112_7_gram297_run32Rows.map Grid.ofRows
private theorem box12112_7_gram297_run32_eq : (box12112_7_gram297_run0.bind (run row12112Orientation.signs 32 0xb3877183b873b863b26372638163906380639362927190718690b387619476837183b873b863816380637063907186906480b3875386619476b39183b873b8639063806370636582b37293627132927190718690648076b3b2637263906380637063b3729362713292719071869076b376839183b263726390638063b37293627132703292719071869076839183b26372638063b37293627132703292719071869076839183b263726390638063b37293627132703292719071869076839183b26372639063)) = box12112_7_gram297_run32 := by decide +kernel

private def box12112_7_gram297_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram297_run32.bind (run row12112Orientation.signs 32 0xb3877183b873b863b26372638163906380639362927190718690b387619476837183b873b863816380637063907186906480b3875386619476b39183b873b8639063806370636582b37293627132927190718690648076b3b2637263906380637063b3729362713292719071869076b376839183b263726390638063b3729362713270329271))).map Grid.toRows)
private def box12112_7_gram297_run64 : Option (Grid 12) := box12112_7_gram297_run64Rows.map Grid.ofRows
private theorem box12112_7_gram297_run64_eq : (box12112_7_gram297_run32.bind (run row12112Orientation.signs 32 0xb3877183b873b863b26372638163906380639362927190718690b387619476837183b873b863816380637063907186906480b3875386619476b39183b873b8639063806370636582b37293627132927190718690648076b3b2637263906380637063b3729362713292719071869076b376839183b263726390638063b3729362713270329271)) = box12112_7_gram297_run64 := by decide +kernel

private def box12112_7_gram297_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram297_run64.bind (run row12112Orientation.signs 32 0xb3877183b873b863b26372638163906380639362927190718690b387619476837183b873b863816380637063907186906480b3875386619476b39183b873b863906380637063))).map Grid.toRows)
private def box12112_7_gram297_run96 : Option (Grid 12) := box12112_7_gram297_run96Rows.map Grid.ofRows
private theorem box12112_7_gram297_run96_eq : (box12112_7_gram297_run64.bind (run row12112Orientation.signs 32 0xb3877183b873b863b26372638163906380639362927190718690b387619476837183b873b863816380637063907186906480b3875386619476b39183b873b863906380637063)) = box12112_7_gram297_run96 := by decide +kernel

private def box12112_7_gram297_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram297_run96.bind (run row12112Orientation.signs 3 0xb3877183b873))).map Grid.toRows)
private def box12112_7_gram297_run128 : Option (Grid 12) := box12112_7_gram297_run128Rows.map Grid.ofRows
private theorem box12112_7_gram297_run128_eq : (box12112_7_gram297_run96.bind (run row12112Orientation.signs 3 0xb3877183b873)) = box12112_7_gram297_run128 := by decide +kernel

private theorem box12112_7_gram297_run : box12112_7_gram295_right.bind (run row12112Orientation.signs 131 0xb3877183b873b863b26372638163906380639362927190718690b387619476837183b873b863816380637063907186906480b3875386619476b39183b873b8639063806370636582b37293627132927190718690648076b3b2637263906380637063b3729362713292719071869076b376839183b263726390638063b37293627132703292719071869076839183b26372638063b37293627132703292719071869076839183b263726390638063b37293627132703292719071869076839183b26372639063806393627132927190718690b37676837183726381638063869081307683806390718690806370639071869076839183906370639362b1628652653261326032) = box12112_7_gram297_run128 :=
  run_from_eq row12112Orientation.signs 32 99 0xb3877183b873b863b26372638163906380639362927190718690b387619476837183b873b863816380637063907186906480b3875386619476b39183b873b8639063806370636582b37293627132927190718690648076b3b2637263906380637063b3729362713292719071869076b376839183b263726390638063b37293627132703292719071869076839183b26372638063b37293627132703292719071869076839183b263726390638063b37293627132703292719071869076839183b26372639063806393627132927190718690b37676837183726381638063869081307683806390718690806370639071869076839183906370639362b1628652653261326032 box12112_7_gram297_run0_eq (run_from_eq row12112Orientation.signs 32 67 0xb3877183b873b863b26372638163906380639362927190718690b387619476837183b873b863816380637063907186906480b3875386619476b39183b873b8639063806370636582b37293627132927190718690648076b3b2637263906380637063b3729362713292719071869076b376839183b263726390638063b37293627132703292719071869076839183b26372638063b37293627132703292719071869076839183b263726390638063b37293627132703292719071869076839183b26372639063 box12112_7_gram297_run32_eq (run_from_eq row12112Orientation.signs 32 35 0xb3877183b873b863b26372638163906380639362927190718690b387619476837183b873b863816380637063907186906480b3875386619476b39183b873b8639063806370636582b37293627132927190718690648076b3b2637263906380637063b3729362713292719071869076b376839183b263726390638063b3729362713270329271 box12112_7_gram297_run64_eq (run_from_eq row12112Orientation.signs 32 3 0xb3877183b873b863b26372638163906380639362927190718690b387619476837183b873b863816380637063907186906480b3875386619476b39183b873b863906380637063 box12112_7_gram297_run96_eq (box12112_7_gram297_run128_eq))))

private def box12112_7_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram297_run128 0 0 2 8 (-99572289266461) false).map Grid.toRows)
private def box12112_7_gram297_left : Option (Grid 12) := box12112_7_gram297_leftRows.map Grid.ofRows
private theorem box12112_7_gram297_left_eq : splitChild? row12112Orientation.signs box12112_7_gram297_run128 0 0 2 8 (-99572289266461) false = box12112_7_gram297_left := by decide +kernel

private def box12112_7_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram297_run128 0 0 2 8 (-99572289266461) true).map Grid.toRows)
private def box12112_7_gram297_right : Option (Grid 12) := box12112_7_gram297_rightRows.map Grid.ofRows
private theorem box12112_7_gram297_right_eq : splitChild? row12112Orientation.signs box12112_7_gram297_run128 0 0 2 8 (-99572289266461) true = box12112_7_gram297_right := by decide +kernel

private def box12112_7_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram297_left.bind (run row12112Orientation.signs 10 0xb1a5a1949183b56365825182b172863281328690))).map Grid.toRows)
private def box12112_7_gram298_run0 : Option (Grid 12) := box12112_7_gram298_run0Rows.map Grid.ofRows
private theorem box12112_7_gram298_run0_eq : (box12112_7_gram297_left.bind (run row12112Orientation.signs 10 0xb1a5a1949183b56365825182b172863281328690)) = box12112_7_gram298_run0 := by decide +kernel

private theorem box12112_7_gram298_run : box12112_7_gram297_left.bind (run row12112Orientation.signs 10 0xb1a5a1949183b56365825182b172863281328690) = box12112_7_gram298_run0 :=
  box12112_7_gram298_run0_eq

def box12112_7_gram298 : Tree 12 := .close 10 0xb1a5a1949183b56365825182b172863281328690
private theorem box12112_7_gram298_checked : box12112_7_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram297_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram298_run (by decide +kernel)

private def box12112_7_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram297_right.bind (run row12112Orientation.signs 10 0xb1a5a194b5636582538291825182b17281328690))).map Grid.toRows)
private def box12112_7_gram299_run0 : Option (Grid 12) := box12112_7_gram299_run0Rows.map Grid.ofRows
private theorem box12112_7_gram299_run0_eq : (box12112_7_gram297_right.bind (run row12112Orientation.signs 10 0xb1a5a194b5636582538291825182b17281328690)) = box12112_7_gram299_run0 := by decide +kernel

private theorem box12112_7_gram299_run : box12112_7_gram297_right.bind (run row12112Orientation.signs 10 0xb1a5a194b5636582538291825182b17281328690) = box12112_7_gram299_run0 :=
  box12112_7_gram299_run0_eq

def box12112_7_gram299 : Tree 12 := .close 10 0xb1a5a194b5636582538291825182b17281328690
private theorem box12112_7_gram299_checked : box12112_7_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram297_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram299_run (by decide +kernel)

def box12112_7_gram297 : Tree 12 := .split 131 0xb3877183b873b863b26372638163906380639362927190718690b387619476837183b873b863816380637063907186906480b3875386619476b39183b873b8639063806370636582b37293627132927190718690648076b3b2637263906380637063b3729362713292719071869076b376839183b263726390638063b37293627132703292719071869076839183b26372638063b37293627132703292719071869076839183b263726390638063b37293627132703292719071869076839183b26372639063806393627132927190718690b37676837183726381638063869081307683806390718690806370639071869076839183906370639362b1628652653261326032 2 8 (-99572289266461) box12112_7_gram298 box12112_7_gram299
private theorem box12112_7_gram297_checked : box12112_7_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram295_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram297_run box12112_7_gram297_left_eq box12112_7_gram297_right_eq box12112_7_gram298_checked box12112_7_gram299_checked

def box12112_7_gram295 : Tree 12 := .split 10 0x9071703272857521902176837283918386328132 3 6 (208837057335) box12112_7_gram296 box12112_7_gram297
private theorem box12112_7_gram295_checked : box12112_7_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram294_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram295_run box12112_7_gram295_left_eq box12112_7_gram295_right_eq box12112_7_gram296_checked box12112_7_gram297_checked

private def box12112_7_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram294_right.bind (run row12112Orientation.signs 9 0x619464808063863286526532538291828132))).map Grid.toRows)
private def box12112_7_gram300_run0 : Option (Grid 12) := box12112_7_gram300_run0Rows.map Grid.ofRows
private theorem box12112_7_gram300_run0_eq : (box12112_7_gram294_right.bind (run row12112Orientation.signs 9 0x619464808063863286526532538291828132)) = box12112_7_gram300_run0 := by decide +kernel

private theorem box12112_7_gram300_run : box12112_7_gram294_right.bind (run row12112Orientation.signs 9 0x619464808063863286526532538291828132) = box12112_7_gram300_run0 :=
  box12112_7_gram300_run0_eq

private def box12112_7_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram300_run0 0 0 3 6 (208837057335) false).map Grid.toRows)
private def box12112_7_gram300_left : Option (Grid 12) := box12112_7_gram300_leftRows.map Grid.ofRows
private theorem box12112_7_gram300_left_eq : splitChild? row12112Orientation.signs box12112_7_gram300_run0 0 0 3 6 (208837057335) false = box12112_7_gram300_left := by decide +kernel

private def box12112_7_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram300_run0 0 0 3 6 (208837057335) true).map Grid.toRows)
private def box12112_7_gram300_right : Option (Grid 12) := box12112_7_gram300_rightRows.map Grid.ofRows
private theorem box12112_7_gram300_right_eq : splitChild? row12112Orientation.signs box12112_7_gram300_run0 0 0 3 6 (208837057335) true = box12112_7_gram300_right := by decide +kernel

private def box12112_7_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram300_left.bind (run row12112Orientation.signs 4 0x6194918484616132))).map Grid.toRows)
private def box12112_7_gram301_run0 : Option (Grid 12) := box12112_7_gram301_run0Rows.map Grid.ofRows
private theorem box12112_7_gram301_run0_eq : (box12112_7_gram300_left.bind (run row12112Orientation.signs 4 0x6194918484616132)) = box12112_7_gram301_run0 := by decide +kernel

private theorem box12112_7_gram301_run : box12112_7_gram300_left.bind (run row12112Orientation.signs 4 0x6194918484616132) = box12112_7_gram301_run0 :=
  box12112_7_gram301_run0_eq

def box12112_7_gram301 : Tree 12 := .close 4 0x6194918484616132
private theorem box12112_7_gram301_checked : box12112_7_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram300_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram301_run (by decide +kernel)

private def box12112_7_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram300_right.bind (run row12112Orientation.signs 5 0x61949184846186326132))).map Grid.toRows)
private def box12112_7_gram302_run0 : Option (Grid 12) := box12112_7_gram302_run0Rows.map Grid.ofRows
private theorem box12112_7_gram302_run0_eq : (box12112_7_gram300_right.bind (run row12112Orientation.signs 5 0x61949184846186326132)) = box12112_7_gram302_run0 := by decide +kernel

private theorem box12112_7_gram302_run : box12112_7_gram300_right.bind (run row12112Orientation.signs 5 0x61949184846186326132) = box12112_7_gram302_run0 :=
  box12112_7_gram302_run0_eq

def box12112_7_gram302 : Tree 12 := .close 5 0x61949184846186326132
private theorem box12112_7_gram302_checked : box12112_7_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram300_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram302_run (by decide +kernel)

def box12112_7_gram300 : Tree 12 := .split 9 0x619464808063863286526532538291828132 3 6 (208837057335) box12112_7_gram301 box12112_7_gram302
private theorem box12112_7_gram300_checked : box12112_7_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram294_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram300_run box12112_7_gram300_left_eq box12112_7_gram300_right_eq box12112_7_gram301_checked box12112_7_gram302_checked

def box12112_7_gram294 : Tree 12 := .split 3 0x936260326130 2 8 (-87828585099818) box12112_7_gram295 box12112_7_gram300
private theorem box12112_7_gram294_checked : box12112_7_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram288_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram294_run box12112_7_gram294_left_eq box12112_7_gram294_right_eq box12112_7_gram295_checked box12112_7_gram300_checked

def box12112_7_gram288 : Tree 12 := .split 2 0x92717283 3 6 (-11841762121228) box12112_7_gram289 box12112_7_gram294
private theorem box12112_7_gram288_checked : box12112_7_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram287_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram288_run box12112_7_gram288_left_eq box12112_7_gram288_right_eq box12112_7_gram289_checked box12112_7_gram294_checked

private def box12112_7_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram287_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132))).map Grid.toRows)
private def box12112_7_gram303_run0 : Option (Grid 12) := box12112_7_gram303_run0Rows.map Grid.ofRows
private theorem box12112_7_gram303_run0_eq : (box12112_7_gram287_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132)) = box12112_7_gram303_run0 := by decide +kernel

private theorem box12112_7_gram303_run : box12112_7_gram287_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132) = box12112_7_gram303_run0 :=
  box12112_7_gram303_run0_eq

def box12112_7_gram303 : Tree 12 := .close 9 0x432043984285936292718421428572838132
private theorem box12112_7_gram303_checked : box12112_7_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram287_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram303_run (by decide +kernel)

def box12112_7_gram287 : Tree 12 := .split 4 0x5132512050636032 2 8 (-64341176766532) box12112_7_gram288 box12112_7_gram303
private theorem box12112_7_gram287_checked : box12112_7_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram277_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram287_run box12112_7_gram287_left_eq box12112_7_gram287_right_eq box12112_7_gram288_checked box12112_7_gram303_checked

def box12112_7_gram277 : Tree 12 := .split 11 0x42103210213032102130321021303210213032102130 3 6 (-35942960478354) box12112_7_gram278 box12112_7_gram287
theorem box12112_7_gram277_checked : box12112_7_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram195_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram277_run box12112_7_gram277_left_eq box12112_7_gram277_right_eq box12112_7_gram278_checked box12112_7_gram287_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
