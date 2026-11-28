module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_16_gram519_run : box27686_16_gram518_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram518_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram518_left

private def box27686_16_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram518_left 0 0 3 7 (63678530527681) false).map Grid.toRows)
private def box27686_16_gram519_left : Option (Grid 12) := box27686_16_gram519_leftRows.map Grid.ofRows
private theorem box27686_16_gram519_left_eq : splitChild? row27686Orientation.signs box27686_16_gram518_left 0 0 3 7 (63678530527681) false = box27686_16_gram519_left := by decide +kernel

private def box27686_16_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram518_left 0 0 3 7 (63678530527681) true).map Grid.toRows)
private def box27686_16_gram519_right : Option (Grid 12) := box27686_16_gram519_rightRows.map Grid.ofRows
private theorem box27686_16_gram519_right_eq : splitChild? row27686Orientation.signs box27686_16_gram518_left 0 0 3 7 (63678530527681) true = box27686_16_gram519_right := by decide +kernel

private def box27686_16_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram519_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_16_gram520_run0 : Option (Grid 12) := box27686_16_gram520_run0Rows.map Grid.ofRows
private theorem box27686_16_gram520_run0_eq : (box27686_16_gram519_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_16_gram520_run0 := by decide +kernel

private theorem box27686_16_gram520_run : box27686_16_gram519_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_16_gram520_run0 :=
  box27686_16_gram520_run0_eq

private def box27686_16_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram520_run0 0 0 1 10 (68405297885429) false).map Grid.toRows)
private def box27686_16_gram520_left : Option (Grid 12) := box27686_16_gram520_leftRows.map Grid.ofRows
private theorem box27686_16_gram520_left_eq : splitChild? row27686Orientation.signs box27686_16_gram520_run0 0 0 1 10 (68405297885429) false = box27686_16_gram520_left := by decide +kernel

private def box27686_16_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram520_run0 0 0 1 10 (68405297885429) true).map Grid.toRows)
private def box27686_16_gram520_right : Option (Grid 12) := box27686_16_gram520_rightRows.map Grid.ofRows
private theorem box27686_16_gram520_right_eq : splitChild? row27686Orientation.signs box27686_16_gram520_run0 0 0 1 10 (68405297885429) true = box27686_16_gram520_right := by decide +kernel

private def box27686_16_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram520_left.bind (run row27686Orientation.signs 2 0x32102173))).map Grid.toRows)
private def box27686_16_gram521_run0 : Option (Grid 12) := box27686_16_gram521_run0Rows.map Grid.ofRows
private theorem box27686_16_gram521_run0_eq : (box27686_16_gram520_left.bind (run row27686Orientation.signs 2 0x32102173)) = box27686_16_gram521_run0 := by decide +kernel

private theorem box27686_16_gram521_run : box27686_16_gram520_left.bind (run row27686Orientation.signs 2 0x32102173) = box27686_16_gram521_run0 :=
  box27686_16_gram521_run0_eq

private def box27686_16_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram521_run0 0 0 1 7 (-153037123871789) false).map Grid.toRows)
private def box27686_16_gram521_left : Option (Grid 12) := box27686_16_gram521_leftRows.map Grid.ofRows
private theorem box27686_16_gram521_left_eq : splitChild? row27686Orientation.signs box27686_16_gram521_run0 0 0 1 7 (-153037123871789) false = box27686_16_gram521_left := by decide +kernel

private def box27686_16_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram521_run0 0 0 1 7 (-153037123871789) true).map Grid.toRows)
private def box27686_16_gram521_right : Option (Grid 12) := box27686_16_gram521_rightRows.map Grid.ofRows
private theorem box27686_16_gram521_right_eq : splitChild? row27686Orientation.signs box27686_16_gram521_run0 0 0 1 7 (-153037123871789) true = box27686_16_gram521_right := by decide +kernel

private def box27686_16_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram521_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_16_gram522_run0 : Option (Grid 12) := box27686_16_gram522_run0Rows.map Grid.ofRows
private theorem box27686_16_gram522_run0_eq : (box27686_16_gram521_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_16_gram522_run0 := by decide +kernel

private theorem box27686_16_gram522_run : box27686_16_gram521_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_16_gram522_run0 :=
  box27686_16_gram522_run0_eq

def box27686_16_gram522 : Tree 12 := .close 3 0x321021733271
private theorem box27686_16_gram522_checked : box27686_16_gram522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram521_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram522_run (by decide +kernel)

private def box27686_16_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram521_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_16_gram523_run0 : Option (Grid 12) := box27686_16_gram523_run0Rows.map Grid.ofRows
private theorem box27686_16_gram523_run0_eq : (box27686_16_gram521_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_16_gram523_run0 := by decide +kernel

private theorem box27686_16_gram523_run : box27686_16_gram521_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_16_gram523_run0 :=
  box27686_16_gram523_run0_eq

private def box27686_16_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram523_run0 0 0 3 7 (39803604224388) false).map Grid.toRows)
private def box27686_16_gram523_left : Option (Grid 12) := box27686_16_gram523_leftRows.map Grid.ofRows
private theorem box27686_16_gram523_left_eq : splitChild? row27686Orientation.signs box27686_16_gram523_run0 0 0 3 7 (39803604224388) false = box27686_16_gram523_left := by decide +kernel

private def box27686_16_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram523_run0 0 0 3 7 (39803604224388) true).map Grid.toRows)
private def box27686_16_gram523_right : Option (Grid 12) := box27686_16_gram523_rightRows.map Grid.ofRows
private theorem box27686_16_gram523_right_eq : splitChild? row27686Orientation.signs box27686_16_gram523_run0 0 0 3 7 (39803604224388) true = box27686_16_gram523_right := by decide +kernel

private theorem box27686_16_gram524_run : box27686_16_gram523_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram523_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram523_left

private def box27686_16_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram523_left 0 0 1 10 (45318166141760) false).map Grid.toRows)
private def box27686_16_gram524_left : Option (Grid 12) := box27686_16_gram524_leftRows.map Grid.ofRows
private theorem box27686_16_gram524_left_eq : splitChild? row27686Orientation.signs box27686_16_gram523_left 0 0 1 10 (45318166141760) false = box27686_16_gram524_left := by decide +kernel

private def box27686_16_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram523_left 0 0 1 10 (45318166141760) true).map Grid.toRows)
private def box27686_16_gram524_right : Option (Grid 12) := box27686_16_gram524_rightRows.map Grid.ofRows
private theorem box27686_16_gram524_right_eq : splitChild? row27686Orientation.signs box27686_16_gram523_left 0 0 1 10 (45318166141760) true = box27686_16_gram524_right := by decide +kernel

private def box27686_16_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram524_left.bind (run row27686Orientation.signs 7 0x632032102173765385a175a154a1))).map Grid.toRows)
private def box27686_16_gram525_run0 : Option (Grid 12) := box27686_16_gram525_run0Rows.map Grid.ofRows
private theorem box27686_16_gram525_run0_eq : (box27686_16_gram524_left.bind (run row27686Orientation.signs 7 0x632032102173765385a175a154a1)) = box27686_16_gram525_run0 := by decide +kernel

private theorem box27686_16_gram525_run : box27686_16_gram524_left.bind (run row27686Orientation.signs 7 0x632032102173765385a175a154a1) = box27686_16_gram525_run0 :=
  box27686_16_gram525_run0_eq

private def box27686_16_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram525_run0 0 0 1 7 (-133808342622278) false).map Grid.toRows)
private def box27686_16_gram525_left : Option (Grid 12) := box27686_16_gram525_leftRows.map Grid.ofRows
private theorem box27686_16_gram525_left_eq : splitChild? row27686Orientation.signs box27686_16_gram525_run0 0 0 1 7 (-133808342622278) false = box27686_16_gram525_left := by decide +kernel

private def box27686_16_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram525_run0 0 0 1 7 (-133808342622278) true).map Grid.toRows)
private def box27686_16_gram525_right : Option (Grid 12) := box27686_16_gram525_rightRows.map Grid.ofRows
private theorem box27686_16_gram525_right_eq : splitChild? row27686Orientation.signs box27686_16_gram525_run0 0 0 1 7 (-133808342622278) true = box27686_16_gram525_right := by decide +kernel

private def box27686_16_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram525_left.bind (run row27686Orientation.signs 32 0x91848493986386a184a1a47163714371a651637084a571a561a5a675967361736073756376538521532163704370974082302130321052a76375917321737653607275a1a4715471a27132717031))).map Grid.toRows)
private def box27686_16_gram526_run0 : Option (Grid 12) := box27686_16_gram526_run0Rows.map Grid.ofRows
private theorem box27686_16_gram526_run0_eq : (box27686_16_gram525_left.bind (run row27686Orientation.signs 32 0x91848493986386a184a1a47163714371a651637084a571a561a5a675967361736073756376538521532163704370974082302130321052a76375917321737653607275a1a4715471a27132717031)) = box27686_16_gram526_run0 := by decide +kernel

private def box27686_16_gram526_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram526_run0.bind (run row27686Orientation.signs 7 0x91848493986386a184a1a4716371))).map Grid.toRows)
private def box27686_16_gram526_run32 : Option (Grid 12) := box27686_16_gram526_run32Rows.map Grid.ofRows
private theorem box27686_16_gram526_run32_eq : (box27686_16_gram526_run0.bind (run row27686Orientation.signs 7 0x91848493986386a184a1a4716371)) = box27686_16_gram526_run32 := by decide +kernel

private theorem box27686_16_gram526_run : box27686_16_gram525_left.bind (run row27686Orientation.signs 39 0x91848493986386a184a1a47163714371a651637084a571a561a5a675967361736073756376538521532163704370974082302130321052a76375917321737653607275a1a4715471a27132717031) = box27686_16_gram526_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x91848493986386a184a1a47163714371a651637084a571a561a5a675967361736073756376538521532163704370974082302130321052a76375917321737653607275a1a4715471a27132717031 box27686_16_gram526_run0_eq (box27686_16_gram526_run32_eq)

def box27686_16_gram526 : Tree 12 := .close 39 0x91848493986386a184a1a47163714371a651637084a571a561a5a675967361736073756376538521532163704370974082302130321052a76375917321737653607275a1a4715471a27132717031
private theorem box27686_16_gram526_checked : box27686_16_gram526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram525_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram526_run (by decide +kernel)

private def box27686_16_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram525_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a341403143714370a4717031))).map Grid.toRows)
private def box27686_16_gram527_run0 : Option (Grid 12) := box27686_16_gram527_run0Rows.map Grid.ofRows
private theorem box27686_16_gram527_run0_eq : (box27686_16_gram525_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a341403143714370a4717031)) = box27686_16_gram527_run0 := by decide +kernel

private theorem box27686_16_gram527_run : box27686_16_gram525_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a341403143714370a4717031) = box27686_16_gram527_run0 :=
  box27686_16_gram527_run0_eq

def box27686_16_gram527 : Tree 12 := .close 11 0x987387a19871974087a3a341403143714370a4717031
private theorem box27686_16_gram527_checked : box27686_16_gram527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram525_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram527_run (by decide +kernel)

def box27686_16_gram525 : Tree 12 := .split 7 0x632032102173765385a175a154a1 1 7 (-133808342622278) box27686_16_gram526 box27686_16_gram527
private theorem box27686_16_gram525_checked : box27686_16_gram525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram524_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram525_run box27686_16_gram525_left_eq box27686_16_gram525_right_eq box27686_16_gram526_checked box27686_16_gram527_checked

private theorem box27686_16_gram528_run : box27686_16_gram524_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram524_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram524_right

private def box27686_16_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram524_right 0 0 1 7 (-133808342622278) false).map Grid.toRows)
private def box27686_16_gram528_left : Option (Grid 12) := box27686_16_gram528_leftRows.map Grid.ofRows
private theorem box27686_16_gram528_left_eq : splitChild? row27686Orientation.signs box27686_16_gram524_right 0 0 1 7 (-133808342622278) false = box27686_16_gram528_left := by decide +kernel

private def box27686_16_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram524_right 0 0 1 7 (-133808342622278) true).map Grid.toRows)
private def box27686_16_gram528_right : Option (Grid 12) := box27686_16_gram528_rightRows.map Grid.ofRows
private theorem box27686_16_gram528_right_eq : splitChild? row27686Orientation.signs box27686_16_gram524_right 0 0 1 7 (-133808342622278) true = box27686_16_gram528_right := by decide +kernel

private def box27686_16_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram528_left.bind (run row27686Orientation.signs 19 0x91a791a4a194a9839871a3419870974087a380a3a0734371a941a341437091749173a4717031))).map Grid.toRows)
private def box27686_16_gram529_run0 : Option (Grid 12) := box27686_16_gram529_run0Rows.map Grid.ofRows
private theorem box27686_16_gram529_run0_eq : (box27686_16_gram528_left.bind (run row27686Orientation.signs 19 0x91a791a4a194a9839871a3419870974087a380a3a0734371a941a341437091749173a4717031)) = box27686_16_gram529_run0 := by decide +kernel

private theorem box27686_16_gram529_run : box27686_16_gram528_left.bind (run row27686Orientation.signs 19 0x91a791a4a194a9839871a3419870974087a380a3a0734371a941a341437091749173a4717031) = box27686_16_gram529_run0 :=
  box27686_16_gram529_run0_eq

def box27686_16_gram529 : Tree 12 := .close 19 0x91a791a4a194a9839871a3419870974087a380a3a0734371a941a341437091749173a4717031
private theorem box27686_16_gram529_checked : box27686_16_gram529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram528_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram529_run (by decide +kernel)

private def box27686_16_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram528_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031))).map Grid.toRows)
private def box27686_16_gram530_run0 : Option (Grid 12) := box27686_16_gram530_run0Rows.map Grid.ofRows
private theorem box27686_16_gram530_run0_eq : (box27686_16_gram528_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031)) = box27686_16_gram530_run0 := by decide +kernel

private theorem box27686_16_gram530_run : box27686_16_gram528_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031) = box27686_16_gram530_run0 :=
  box27686_16_gram530_run0_eq

def box27686_16_gram530 : Tree 12 := .close 12 0x987387a19870974087a3a34140314371435154a1a4717031
private theorem box27686_16_gram530_checked : box27686_16_gram530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram528_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram530_run (by decide +kernel)

def box27686_16_gram528 : Tree 12 := .split 0 0x0 1 7 (-133808342622278) box27686_16_gram529 box27686_16_gram530
private theorem box27686_16_gram528_checked : box27686_16_gram528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram524_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram528_run box27686_16_gram528_left_eq box27686_16_gram528_right_eq box27686_16_gram529_checked box27686_16_gram530_checked

def box27686_16_gram524 : Tree 12 := .split 0 0x0 1 10 (45318166141760) box27686_16_gram525 box27686_16_gram528
private theorem box27686_16_gram524_checked : box27686_16_gram524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram523_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram524_run box27686_16_gram524_left_eq box27686_16_gram524_right_eq box27686_16_gram525_checked box27686_16_gram528_checked

private def box27686_16_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram523_right.bind (run row27686Orientation.signs 13 0x8273923121303210213032102130321092302130917332717031))).map Grid.toRows)
private def box27686_16_gram531_run0 : Option (Grid 12) := box27686_16_gram531_run0Rows.map Grid.ofRows
private theorem box27686_16_gram531_run0_eq : (box27686_16_gram523_right.bind (run row27686Orientation.signs 13 0x8273923121303210213032102130321092302130917332717031)) = box27686_16_gram531_run0 := by decide +kernel

private theorem box27686_16_gram531_run : box27686_16_gram523_right.bind (run row27686Orientation.signs 13 0x8273923121303210213032102130321092302130917332717031) = box27686_16_gram531_run0 :=
  box27686_16_gram531_run0_eq

private def box27686_16_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram531_run0 0 0 1 10 (45318166141760) false).map Grid.toRows)
private def box27686_16_gram531_left : Option (Grid 12) := box27686_16_gram531_leftRows.map Grid.ofRows
private theorem box27686_16_gram531_left_eq : splitChild? row27686Orientation.signs box27686_16_gram531_run0 0 0 1 10 (45318166141760) false = box27686_16_gram531_left := by decide +kernel

private def box27686_16_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram531_run0 0 0 1 10 (45318166141760) true).map Grid.toRows)
private def box27686_16_gram531_right : Option (Grid 12) := box27686_16_gram531_rightRows.map Grid.ofRows
private theorem box27686_16_gram531_right_eq : splitChild? row27686Orientation.signs box27686_16_gram531_run0 0 0 1 10 (45318166141760) true = box27686_16_gram531_right := by decide +kernel

private def box27686_16_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram531_left.bind (run row27686Orientation.signs 22 0x61a56072a62161a561737653a62163206173607276536320607276536320605285a175a154a152a1a271a251))).map Grid.toRows)
private def box27686_16_gram532_run0 : Option (Grid 12) := box27686_16_gram532_run0Rows.map Grid.ofRows
private theorem box27686_16_gram532_run0_eq : (box27686_16_gram531_left.bind (run row27686Orientation.signs 22 0x61a56072a62161a561737653a62163206173607276536320607276536320605285a175a154a152a1a271a251)) = box27686_16_gram532_run0 := by decide +kernel

private theorem box27686_16_gram532_run : box27686_16_gram531_left.bind (run row27686Orientation.signs 22 0x61a56072a62161a561737653a62163206173607276536320607276536320605285a175a154a152a1a271a251) = box27686_16_gram532_run0 :=
  box27686_16_gram532_run0_eq

private def box27686_16_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram532_run0 0 0 1 7 (-133808342622278) false).map Grid.toRows)
private def box27686_16_gram532_left : Option (Grid 12) := box27686_16_gram532_leftRows.map Grid.ofRows
private theorem box27686_16_gram532_left_eq : splitChild? row27686Orientation.signs box27686_16_gram532_run0 0 0 1 7 (-133808342622278) false = box27686_16_gram532_left := by decide +kernel

private def box27686_16_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram532_run0 0 0 1 7 (-133808342622278) true).map Grid.toRows)
private def box27686_16_gram532_right : Option (Grid 12) := box27686_16_gram532_rightRows.map Grid.ofRows
private theorem box27686_16_gram532_right_eq : splitChild? row27686Orientation.signs box27686_16_gram532_run0 0 0 1 7 (-133808342622278) true = box27686_16_gram532_right := by decide +kernel

private def box27686_16_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram532_left.bind (run row27686Orientation.signs 9 0x9074978398328732703282a1a27132718731))).map Grid.toRows)
private def box27686_16_gram533_run0 : Option (Grid 12) := box27686_16_gram533_run0Rows.map Grid.ofRows
private theorem box27686_16_gram533_run0_eq : (box27686_16_gram532_left.bind (run row27686Orientation.signs 9 0x9074978398328732703282a1a27132718731)) = box27686_16_gram533_run0 := by decide +kernel

private theorem box27686_16_gram533_run : box27686_16_gram532_left.bind (run row27686Orientation.signs 9 0x9074978398328732703282a1a27132718731) = box27686_16_gram533_run0 :=
  box27686_16_gram533_run0_eq

def box27686_16_gram533 : Tree 12 := .close 9 0x9074978398328732703282a1a27132718731
private theorem box27686_16_gram533_checked : box27686_16_gram533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram532_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram533_run (by decide +kernel)

private def box27686_16_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram532_right.bind (run row27686Orientation.signs 18 0x8174849387a143819871874184a184a5547185219740756352a1a47163714371a2716320))).map Grid.toRows)
private def box27686_16_gram534_run0 : Option (Grid 12) := box27686_16_gram534_run0Rows.map Grid.ofRows
private theorem box27686_16_gram534_run0_eq : (box27686_16_gram532_right.bind (run row27686Orientation.signs 18 0x8174849387a143819871874184a184a5547185219740756352a1a47163714371a2716320)) = box27686_16_gram534_run0 := by decide +kernel

private theorem box27686_16_gram534_run : box27686_16_gram532_right.bind (run row27686Orientation.signs 18 0x8174849387a143819871874184a184a5547185219740756352a1a47163714371a2716320) = box27686_16_gram534_run0 :=
  box27686_16_gram534_run0_eq

def box27686_16_gram534 : Tree 12 := .close 18 0x8174849387a143819871874184a184a5547185219740756352a1a47163714371a2716320
private theorem box27686_16_gram534_checked : box27686_16_gram534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram532_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram534_run (by decide +kernel)

def box27686_16_gram532 : Tree 12 := .split 22 0x61a56072a62161a561737653a62163206173607276536320607276536320605285a175a154a152a1a271a251 1 7 (-133808342622278) box27686_16_gram533 box27686_16_gram534
private theorem box27686_16_gram532_checked : box27686_16_gram532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram531_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram532_run box27686_16_gram532_left_eq box27686_16_gram532_right_eq box27686_16_gram533_checked box27686_16_gram534_checked

private theorem box27686_16_gram535_run : box27686_16_gram531_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram531_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram531_right

private def box27686_16_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram531_right 0 0 1 7 (-133808342622278) false).map Grid.toRows)
private def box27686_16_gram535_left : Option (Grid 12) := box27686_16_gram535_leftRows.map Grid.ofRows
private theorem box27686_16_gram535_left_eq : splitChild? row27686Orientation.signs box27686_16_gram531_right 0 0 1 7 (-133808342622278) false = box27686_16_gram535_left := by decide +kernel

private def box27686_16_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram531_right 0 0 1 7 (-133808342622278) true).map Grid.toRows)
private def box27686_16_gram535_right : Option (Grid 12) := box27686_16_gram535_rightRows.map Grid.ofRows
private theorem box27686_16_gram535_right_eq : splitChild? row27686Orientation.signs box27686_16_gram531_right 0 0 1 7 (-133808342622278) true = box27686_16_gram535_right := by decide +kernel

private def box27686_16_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram535_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_16_gram536_run0 : Option (Grid 12) := box27686_16_gram536_run0Rows.map Grid.ofRows
private theorem box27686_16_gram536_run0_eq : (box27686_16_gram535_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_16_gram536_run0 := by decide +kernel

private theorem box27686_16_gram536_run : box27686_16_gram535_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_16_gram536_run0 :=
  box27686_16_gram536_run0_eq

def box27686_16_gram536 : Tree 12 := .close 2 0x31203271
private theorem box27686_16_gram536_checked : box27686_16_gram536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram535_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram536_run (by decide +kernel)

private def box27686_16_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram535_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471))).map Grid.toRows)
private def box27686_16_gram537_run0 : Option (Grid 12) := box27686_16_gram537_run0Rows.map Grid.ofRows
private theorem box27686_16_gram537_run0_eq : (box27686_16_gram535_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471)) = box27686_16_gram537_run0 := by decide +kernel

private theorem box27686_16_gram537_run : box27686_16_gram535_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471) = box27686_16_gram537_run0 :=
  box27686_16_gram537_run0_eq

private def box27686_16_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram537_run0 0 0 3 7 (51741067376034) false).map Grid.toRows)
private def box27686_16_gram537_left : Option (Grid 12) := box27686_16_gram537_leftRows.map Grid.ofRows
private theorem box27686_16_gram537_left_eq : splitChild? row27686Orientation.signs box27686_16_gram537_run0 0 0 3 7 (51741067376034) false = box27686_16_gram537_left := by decide +kernel

private def box27686_16_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram537_run0 0 0 3 7 (51741067376034) true).map Grid.toRows)
private def box27686_16_gram537_right : Option (Grid 12) := box27686_16_gram537_rightRows.map Grid.ofRows
private theorem box27686_16_gram537_right_eq : splitChild? row27686Orientation.signs box27686_16_gram537_run0 0 0 3 7 (51741067376034) true = box27686_16_gram537_right := by decide +kernel

private def box27686_16_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram537_left.bind (run row27686Orientation.signs 7 0x90839873807387a1974087a3a371))).map Grid.toRows)
private def box27686_16_gram538_run0 : Option (Grid 12) := box27686_16_gram538_run0Rows.map Grid.ofRows
private theorem box27686_16_gram538_run0_eq : (box27686_16_gram537_left.bind (run row27686Orientation.signs 7 0x90839873807387a1974087a3a371)) = box27686_16_gram538_run0 := by decide +kernel

private theorem box27686_16_gram538_run : box27686_16_gram537_left.bind (run row27686Orientation.signs 7 0x90839873807387a1974087a3a371) = box27686_16_gram538_run0 :=
  box27686_16_gram538_run0_eq

def box27686_16_gram538 : Tree 12 := .close 7 0x90839873807387a1974087a3a371
private theorem box27686_16_gram538_checked : box27686_16_gram538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram537_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram538_run (by decide +kernel)

private def box27686_16_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram537_right.bind (run row27686Orientation.signs 16 0xa1949174a98397839832873282a1a271a9419231a3212130a273827391733271))).map Grid.toRows)
private def box27686_16_gram539_run0 : Option (Grid 12) := box27686_16_gram539_run0Rows.map Grid.ofRows
private theorem box27686_16_gram539_run0_eq : (box27686_16_gram537_right.bind (run row27686Orientation.signs 16 0xa1949174a98397839832873282a1a271a9419231a3212130a273827391733271)) = box27686_16_gram539_run0 := by decide +kernel

private theorem box27686_16_gram539_run : box27686_16_gram537_right.bind (run row27686Orientation.signs 16 0xa1949174a98397839832873282a1a271a9419231a3212130a273827391733271) = box27686_16_gram539_run0 :=
  box27686_16_gram539_run0_eq

def box27686_16_gram539 : Tree 12 := .close 16 0xa1949174a98397839832873282a1a271a9419231a3212130a273827391733271
private theorem box27686_16_gram539_checked : box27686_16_gram539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram537_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram539_run (by decide +kernel)

def box27686_16_gram537 : Tree 12 := .split 4 0xa341435154a1a471 3 7 (51741067376034) box27686_16_gram538 box27686_16_gram539
private theorem box27686_16_gram537_checked : box27686_16_gram537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram535_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram537_run box27686_16_gram537_left_eq box27686_16_gram537_right_eq box27686_16_gram538_checked box27686_16_gram539_checked

def box27686_16_gram535 : Tree 12 := .split 0 0x0 1 7 (-133808342622278) box27686_16_gram536 box27686_16_gram537
private theorem box27686_16_gram535_checked : box27686_16_gram535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram531_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram535_run box27686_16_gram535_left_eq box27686_16_gram535_right_eq box27686_16_gram536_checked box27686_16_gram537_checked

def box27686_16_gram531 : Tree 12 := .split 13 0x8273923121303210213032102130321092302130917332717031 1 10 (45318166141760) box27686_16_gram532 box27686_16_gram535
private theorem box27686_16_gram531_checked : box27686_16_gram531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram523_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram531_run box27686_16_gram531_left_eq box27686_16_gram531_right_eq box27686_16_gram532_checked box27686_16_gram535_checked

def box27686_16_gram523 : Tree 12 := .split 1 0x9741 3 7 (39803604224388) box27686_16_gram524 box27686_16_gram531
private theorem box27686_16_gram523_checked : box27686_16_gram523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram521_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram523_run box27686_16_gram523_left_eq box27686_16_gram523_right_eq box27686_16_gram524_checked box27686_16_gram531_checked

def box27686_16_gram521 : Tree 12 := .split 2 0x32102173 1 7 (-153037123871789) box27686_16_gram522 box27686_16_gram523
private theorem box27686_16_gram521_checked : box27686_16_gram521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram520_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram521_run box27686_16_gram521_left_eq box27686_16_gram521_right_eq box27686_16_gram522_checked box27686_16_gram523_checked

private def box27686_16_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram520_right.bind (run row27686Orientation.signs 2 0x321021a7))).map Grid.toRows)
private def box27686_16_gram540_run0 : Option (Grid 12) := box27686_16_gram540_run0Rows.map Grid.ofRows
private theorem box27686_16_gram540_run0_eq : (box27686_16_gram520_right.bind (run row27686Orientation.signs 2 0x321021a7)) = box27686_16_gram540_run0 := by decide +kernel

private theorem box27686_16_gram540_run : box27686_16_gram520_right.bind (run row27686Orientation.signs 2 0x321021a7) = box27686_16_gram540_run0 :=
  box27686_16_gram540_run0_eq

private def box27686_16_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram540_run0 0 0 1 7 (-153037123871789) false).map Grid.toRows)
private def box27686_16_gram540_left : Option (Grid 12) := box27686_16_gram540_leftRows.map Grid.ofRows
private theorem box27686_16_gram540_left_eq : splitChild? row27686Orientation.signs box27686_16_gram540_run0 0 0 1 7 (-153037123871789) false = box27686_16_gram540_left := by decide +kernel

private def box27686_16_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram540_run0 0 0 1 7 (-153037123871789) true).map Grid.toRows)
private def box27686_16_gram540_right : Option (Grid 12) := box27686_16_gram540_rightRows.map Grid.ofRows
private theorem box27686_16_gram540_right_eq : splitChild? row27686Orientation.signs box27686_16_gram540_run0 0 0 1 7 (-153037123871789) true = box27686_16_gram540_right := by decide +kernel

private def box27686_16_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram540_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_16_gram541_run0 : Option (Grid 12) := box27686_16_gram541_run0Rows.map Grid.ofRows
private theorem box27686_16_gram541_run0_eq : (box27686_16_gram540_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_16_gram541_run0 := by decide +kernel

private theorem box27686_16_gram541_run : box27686_16_gram540_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_16_gram541_run0 :=
  box27686_16_gram541_run0_eq

def box27686_16_gram541 : Tree 12 := .close 3 0x321021733271
private theorem box27686_16_gram541_checked : box27686_16_gram541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram540_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram541_run (by decide +kernel)

private def box27686_16_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram540_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_16_gram542_run0 : Option (Grid 12) := box27686_16_gram542_run0Rows.map Grid.ofRows
private theorem box27686_16_gram542_run0_eq : (box27686_16_gram540_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_16_gram542_run0 := by decide +kernel

private theorem box27686_16_gram542_run : box27686_16_gram540_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_16_gram542_run0 :=
  box27686_16_gram542_run0_eq

private def box27686_16_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram542_run0 0 0 3 7 (39803604224388) false).map Grid.toRows)
private def box27686_16_gram542_left : Option (Grid 12) := box27686_16_gram542_leftRows.map Grid.ofRows
private theorem box27686_16_gram542_left_eq : splitChild? row27686Orientation.signs box27686_16_gram542_run0 0 0 3 7 (39803604224388) false = box27686_16_gram542_left := by decide +kernel

private def box27686_16_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram542_run0 0 0 3 7 (39803604224388) true).map Grid.toRows)
private def box27686_16_gram542_right : Option (Grid 12) := box27686_16_gram542_rightRows.map Grid.ofRows
private theorem box27686_16_gram542_right_eq : splitChild? row27686Orientation.signs box27686_16_gram542_run0 0 0 3 7 (39803604224388) true = box27686_16_gram542_right := by decide +kernel

private def box27686_16_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram542_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_16_gram543_run0 : Option (Grid 12) := box27686_16_gram543_run0Rows.map Grid.ofRows
private theorem box27686_16_gram543_run0_eq : (box27686_16_gram542_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_16_gram543_run0 := by decide +kernel

private theorem box27686_16_gram543_run : box27686_16_gram542_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_16_gram543_run0 :=
  box27686_16_gram543_run0_eq

private def box27686_16_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram543_run0 0 0 1 10 (91492429629098) false).map Grid.toRows)
private def box27686_16_gram543_left : Option (Grid 12) := box27686_16_gram543_leftRows.map Grid.ofRows
private theorem box27686_16_gram543_left_eq : splitChild? row27686Orientation.signs box27686_16_gram543_run0 0 0 1 10 (91492429629098) false = box27686_16_gram543_left := by decide +kernel

private def box27686_16_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram543_run0 0 0 1 10 (91492429629098) true).map Grid.toRows)
private def box27686_16_gram543_right : Option (Grid 12) := box27686_16_gram543_rightRows.map Grid.ofRows
private theorem box27686_16_gram543_right_eq : splitChild? row27686Orientation.signs box27686_16_gram543_run0 0 0 1 10 (91492429629098) true = box27686_16_gram543_right := by decide +kernel

private def box27686_16_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram543_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_16_gram544_run0 : Option (Grid 12) := box27686_16_gram544_run0Rows.map Grid.ofRows
private theorem box27686_16_gram544_run0_eq : (box27686_16_gram543_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_16_gram544_run0 := by decide +kernel

private theorem box27686_16_gram544_run : box27686_16_gram543_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_16_gram544_run0 :=
  box27686_16_gram544_run0_eq

private def box27686_16_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram544_run0 0 0 1 7 (-133808342622278) false).map Grid.toRows)
private def box27686_16_gram544_left : Option (Grid 12) := box27686_16_gram544_leftRows.map Grid.ofRows
private theorem box27686_16_gram544_left_eq : splitChild? row27686Orientation.signs box27686_16_gram544_run0 0 0 1 7 (-133808342622278) false = box27686_16_gram544_left := by decide +kernel

private def box27686_16_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram544_run0 0 0 1 7 (-133808342622278) true).map Grid.toRows)
private def box27686_16_gram544_right : Option (Grid 12) := box27686_16_gram544_rightRows.map Grid.ofRows
private theorem box27686_16_gram544_right_eq : splitChild? row27686Orientation.signs box27686_16_gram544_run0 0 0 1 7 (-133808342622278) true = box27686_16_gram544_right := by decide +kernel

private def box27686_16_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram544_left.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a073a3414371435154a1a4717031))).map Grid.toRows)
private def box27686_16_gram545_run0 : Option (Grid 12) := box27686_16_gram545_run0Rows.map Grid.ofRows
private theorem box27686_16_gram545_run0_eq : (box27686_16_gram544_left.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a073a3414371435154a1a4717031)) = box27686_16_gram545_run0 := by decide +kernel

private theorem box27686_16_gram545_run : box27686_16_gram544_left.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a073a3414371435154a1a4717031) = box27686_16_gram545_run0 :=
  box27686_16_gram545_run0_eq

def box27686_16_gram545 : Tree 12 := .close 13 0x987387a19870974087a380a3a073a3414371435154a1a4717031
private theorem box27686_16_gram545_checked : box27686_16_gram545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram544_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram545_run (by decide +kernel)

private def box27686_16_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram544_right.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341403143717031))).map Grid.toRows)
private def box27686_16_gram546_run0 : Option (Grid 12) := box27686_16_gram546_run0Rows.map Grid.ofRows
private theorem box27686_16_gram546_run0_eq : (box27686_16_gram544_right.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341403143717031)) = box27686_16_gram546_run0 := by decide +kernel

private theorem box27686_16_gram546_run : box27686_16_gram544_right.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341403143717031) = box27686_16_gram546_run0 :=
  box27686_16_gram546_run0_eq

def box27686_16_gram546 : Tree 12 := .close 9 0x987387a19871974087a3a341403143717031
private theorem box27686_16_gram546_checked : box27686_16_gram546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram544_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram546_run (by decide +kernel)

def box27686_16_gram544 : Tree 12 := .split 3 0x435154a1a471 1 7 (-133808342622278) box27686_16_gram545 box27686_16_gram546
private theorem box27686_16_gram544_checked : box27686_16_gram544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram543_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram544_run box27686_16_gram544_left_eq box27686_16_gram544_right_eq box27686_16_gram545_checked box27686_16_gram546_checked

private def box27686_16_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram543_right.bind (run row27686Orientation.signs 4 0x435154a1a471a941))).map Grid.toRows)
private def box27686_16_gram547_run0 : Option (Grid 12) := box27686_16_gram547_run0Rows.map Grid.ofRows
private theorem box27686_16_gram547_run0_eq : (box27686_16_gram543_right.bind (run row27686Orientation.signs 4 0x435154a1a471a941)) = box27686_16_gram547_run0 := by decide +kernel

private theorem box27686_16_gram547_run : box27686_16_gram543_right.bind (run row27686Orientation.signs 4 0x435154a1a471a941) = box27686_16_gram547_run0 :=
  box27686_16_gram547_run0_eq

private def box27686_16_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram547_run0 0 0 1 7 (-133808342622278) false).map Grid.toRows)
private def box27686_16_gram547_left : Option (Grid 12) := box27686_16_gram547_leftRows.map Grid.ofRows
private theorem box27686_16_gram547_left_eq : splitChild? row27686Orientation.signs box27686_16_gram547_run0 0 0 1 7 (-133808342622278) false = box27686_16_gram547_left := by decide +kernel

private def box27686_16_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram547_run0 0 0 1 7 (-133808342622278) true).map Grid.toRows)
private def box27686_16_gram547_right : Option (Grid 12) := box27686_16_gram547_rightRows.map Grid.ofRows
private theorem box27686_16_gram547_right_eq : splitChild? row27686Orientation.signs box27686_16_gram547_run0 0 0 1 7 (-133808342622278) true = box27686_16_gram547_right := by decide +kernel

private def box27686_16_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram547_left.bind (run row27686Orientation.signs 32 0xa094a983a073a341a4909870974080a987a3a983907380734031a3219870a94097402130321087a3a273a07390738073a2714351a341403197402130321087a3907354714351a051a341403197402130507375a154a1a471437132717031))).map Grid.toRows)
private def box27686_16_gram548_run0 : Option (Grid 12) := box27686_16_gram548_run0Rows.map Grid.ofRows
private theorem box27686_16_gram548_run0_eq : (box27686_16_gram547_left.bind (run row27686Orientation.signs 32 0xa094a983a073a341a4909870974080a987a3a983907380734031a3219870a94097402130321087a3a273a07390738073a2714351a341403197402130321087a3907354714351a051a341403197402130507375a154a1a471437132717031)) = box27686_16_gram548_run0 := by decide +kernel

private def box27686_16_gram548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram548_run0.bind (run row27686Orientation.signs 15 0xa094a983a073a341a4909870974080a987a3a983907380734031a3219870))).map Grid.toRows)
private def box27686_16_gram548_run32 : Option (Grid 12) := box27686_16_gram548_run32Rows.map Grid.ofRows
private theorem box27686_16_gram548_run32_eq : (box27686_16_gram548_run0.bind (run row27686Orientation.signs 15 0xa094a983a073a341a4909870974080a987a3a983907380734031a3219870)) = box27686_16_gram548_run32 := by decide +kernel

private theorem box27686_16_gram548_run : box27686_16_gram547_left.bind (run row27686Orientation.signs 47 0xa094a983a073a341a4909870974080a987a3a983907380734031a3219870a94097402130321087a3a273a07390738073a2714351a341403197402130321087a3907354714351a051a341403197402130507375a154a1a471437132717031) = box27686_16_gram548_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xa094a983a073a341a4909870974080a987a3a983907380734031a3219870a94097402130321087a3a273a07390738073a2714351a341403197402130321087a3907354714351a051a341403197402130507375a154a1a471437132717031 box27686_16_gram548_run0_eq (box27686_16_gram548_run32_eq)

def box27686_16_gram548 : Tree 12 := .close 47 0xa094a983a073a341a4909870974080a987a3a983907380734031a3219870a94097402130321087a3a273a07390738073a2714351a341403197402130321087a3907354714351a051a341403197402130507375a154a1a471437132717031
private theorem box27686_16_gram548_checked : box27686_16_gram548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram547_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram548_run (by decide +kernel)

private def box27686_16_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram547_right.bind (run row27686Orientation.signs 16 0x91749783987387a19870974087a380a3a073a051a34150414031a47143717031))).map Grid.toRows)
private def box27686_16_gram549_run0 : Option (Grid 12) := box27686_16_gram549_run0Rows.map Grid.ofRows
private theorem box27686_16_gram549_run0_eq : (box27686_16_gram547_right.bind (run row27686Orientation.signs 16 0x91749783987387a19870974087a380a3a073a051a34150414031a47143717031)) = box27686_16_gram549_run0 := by decide +kernel

private theorem box27686_16_gram549_run : box27686_16_gram547_right.bind (run row27686Orientation.signs 16 0x91749783987387a19870974087a380a3a073a051a34150414031a47143717031) = box27686_16_gram549_run0 :=
  box27686_16_gram549_run0_eq

def box27686_16_gram549 : Tree 12 := .close 16 0x91749783987387a19870974087a380a3a073a051a34150414031a47143717031
private theorem box27686_16_gram549_checked : box27686_16_gram549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram547_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram549_run (by decide +kernel)

def box27686_16_gram547 : Tree 12 := .split 4 0x435154a1a471a941 1 7 (-133808342622278) box27686_16_gram548 box27686_16_gram549
private theorem box27686_16_gram547_checked : box27686_16_gram547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram543_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram547_run box27686_16_gram547_left_eq box27686_16_gram547_right_eq box27686_16_gram548_checked box27686_16_gram549_checked

def box27686_16_gram543 : Tree 12 := .split 1 0x9173 1 10 (91492429629098) box27686_16_gram544 box27686_16_gram547
private theorem box27686_16_gram543_checked : box27686_16_gram543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram542_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram543_run box27686_16_gram543_left_eq box27686_16_gram543_right_eq box27686_16_gram544_checked box27686_16_gram547_checked

private def box27686_16_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram542_right.bind (run row27686Orientation.signs 3 0x321021737031))).map Grid.toRows)
private def box27686_16_gram550_run0 : Option (Grid 12) := box27686_16_gram550_run0Rows.map Grid.ofRows
private theorem box27686_16_gram550_run0_eq : (box27686_16_gram542_right.bind (run row27686Orientation.signs 3 0x321021737031)) = box27686_16_gram550_run0 := by decide +kernel

private theorem box27686_16_gram550_run : box27686_16_gram542_right.bind (run row27686Orientation.signs 3 0x321021737031) = box27686_16_gram550_run0 :=
  box27686_16_gram550_run0_eq

private def box27686_16_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram550_run0 0 0 1 10 (91492429629098) false).map Grid.toRows)
private def box27686_16_gram550_left : Option (Grid 12) := box27686_16_gram550_leftRows.map Grid.ofRows
private theorem box27686_16_gram550_left_eq : splitChild? row27686Orientation.signs box27686_16_gram550_run0 0 0 1 10 (91492429629098) false = box27686_16_gram550_left := by decide +kernel

private def box27686_16_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram550_run0 0 0 1 10 (91492429629098) true).map Grid.toRows)
private def box27686_16_gram550_right : Option (Grid 12) := box27686_16_gram550_rightRows.map Grid.ofRows
private theorem box27686_16_gram550_right_eq : splitChild? row27686Orientation.signs box27686_16_gram550_run0 0 0 1 10 (91492429629098) true = box27686_16_gram550_right := by decide +kernel

private def box27686_16_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram550_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_16_gram551_run0 : Option (Grid 12) := box27686_16_gram551_run0Rows.map Grid.ofRows
private theorem box27686_16_gram551_run0_eq : (box27686_16_gram550_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_16_gram551_run0 := by decide +kernel

private theorem box27686_16_gram551_run : box27686_16_gram550_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_16_gram551_run0 :=
  box27686_16_gram551_run0_eq

private def box27686_16_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram551_run0 0 0 1 7 (-133808342622278) false).map Grid.toRows)
private def box27686_16_gram551_left : Option (Grid 12) := box27686_16_gram551_leftRows.map Grid.ofRows
private theorem box27686_16_gram551_left_eq : splitChild? row27686Orientation.signs box27686_16_gram551_run0 0 0 1 7 (-133808342622278) false = box27686_16_gram551_left := by decide +kernel

private def box27686_16_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram551_run0 0 0 1 7 (-133808342622278) true).map Grid.toRows)
private def box27686_16_gram551_right : Option (Grid 12) := box27686_16_gram551_rightRows.map Grid.ofRows
private theorem box27686_16_gram551_right_eq : splitChild? row27686Orientation.signs box27686_16_gram551_run0 0 0 1 7 (-133808342622278) true = box27686_16_gram551_right := by decide +kernel

private def box27686_16_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram551_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_16_gram552_run0 : Option (Grid 12) := box27686_16_gram552_run0Rows.map Grid.ofRows
private theorem box27686_16_gram552_run0_eq : (box27686_16_gram551_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_16_gram552_run0 := by decide +kernel

private theorem box27686_16_gram552_run : box27686_16_gram551_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_16_gram552_run0 :=
  box27686_16_gram552_run0_eq

def box27686_16_gram552 : Tree 12 := .close 2 0x31203271
private theorem box27686_16_gram552_checked : box27686_16_gram552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram551_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram552_run (by decide +kernel)

private def box27686_16_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram551_right.bind (run row27686Orientation.signs 8 0xa051a941a3414031507375a1a4714371))).map Grid.toRows)
private def box27686_16_gram553_run0 : Option (Grid 12) := box27686_16_gram553_run0Rows.map Grid.ofRows
private theorem box27686_16_gram553_run0_eq : (box27686_16_gram551_right.bind (run row27686Orientation.signs 8 0xa051a941a3414031507375a1a4714371)) = box27686_16_gram553_run0 := by decide +kernel

private theorem box27686_16_gram553_run : box27686_16_gram551_right.bind (run row27686Orientation.signs 8 0xa051a941a3414031507375a1a4714371) = box27686_16_gram553_run0 :=
  box27686_16_gram553_run0_eq

private def box27686_16_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram553_run0 0 0 3 7 (51741067376034) false).map Grid.toRows)
private def box27686_16_gram553_left : Option (Grid 12) := box27686_16_gram553_leftRows.map Grid.ofRows
private theorem box27686_16_gram553_left_eq : splitChild? row27686Orientation.signs box27686_16_gram553_run0 0 0 3 7 (51741067376034) false = box27686_16_gram553_left := by decide +kernel

private def box27686_16_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram553_run0 0 0 3 7 (51741067376034) true).map Grid.toRows)
private def box27686_16_gram553_right : Option (Grid 12) := box27686_16_gram553_rightRows.map Grid.ofRows
private theorem box27686_16_gram553_right_eq : splitChild? row27686Orientation.signs box27686_16_gram553_run0 0 0 3 7 (51741067376034) true = box27686_16_gram553_right := by decide +kernel

private def box27686_16_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram553_left.bind (run row27686Orientation.signs 8 0x987387a19870974087a38073a3717031))).map Grid.toRows)
private def box27686_16_gram554_run0 : Option (Grid 12) := box27686_16_gram554_run0Rows.map Grid.ofRows
private theorem box27686_16_gram554_run0_eq : (box27686_16_gram553_left.bind (run row27686Orientation.signs 8 0x987387a19870974087a38073a3717031)) = box27686_16_gram554_run0 := by decide +kernel

private theorem box27686_16_gram554_run : box27686_16_gram553_left.bind (run row27686Orientation.signs 8 0x987387a19870974087a38073a3717031) = box27686_16_gram554_run0 :=
  box27686_16_gram554_run0_eq

def box27686_16_gram554 : Tree 12 := .close 8 0x987387a19870974087a38073a3717031
private theorem box27686_16_gram554_checked : box27686_16_gram554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram553_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram554_run (by decide +kernel)

private def box27686_16_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram553_right.bind (run row27686Orientation.signs 17 0xa094a98398714031a32187a0974021303210a27391732173a0738073437132717031))).map Grid.toRows)
private def box27686_16_gram555_run0 : Option (Grid 12) := box27686_16_gram555_run0Rows.map Grid.ofRows
private theorem box27686_16_gram555_run0_eq : (box27686_16_gram553_right.bind (run row27686Orientation.signs 17 0xa094a98398714031a32187a0974021303210a27391732173a0738073437132717031)) = box27686_16_gram555_run0 := by decide +kernel

private theorem box27686_16_gram555_run : box27686_16_gram553_right.bind (run row27686Orientation.signs 17 0xa094a98398714031a32187a0974021303210a27391732173a0738073437132717031) = box27686_16_gram555_run0 :=
  box27686_16_gram555_run0_eq

def box27686_16_gram555 : Tree 12 := .close 17 0xa094a98398714031a32187a0974021303210a27391732173a0738073437132717031
private theorem box27686_16_gram555_checked : box27686_16_gram555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram553_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram555_run (by decide +kernel)

def box27686_16_gram553 : Tree 12 := .split 8 0xa051a941a3414031507375a1a4714371 3 7 (51741067376034) box27686_16_gram554 box27686_16_gram555
private theorem box27686_16_gram553_checked : box27686_16_gram553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram551_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram553_run box27686_16_gram553_left_eq box27686_16_gram553_right_eq box27686_16_gram554_checked box27686_16_gram555_checked

def box27686_16_gram551 : Tree 12 := .split 3 0x435154a1a471 1 7 (-133808342622278) box27686_16_gram552 box27686_16_gram553
private theorem box27686_16_gram551_checked : box27686_16_gram551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram550_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram551_run box27686_16_gram551_left_eq box27686_16_gram551_right_eq box27686_16_gram552_checked box27686_16_gram553_checked

private def box27686_16_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram550_right.bind (run row27686Orientation.signs 4 0xa051507375a1a941))).map Grid.toRows)
private def box27686_16_gram556_run0 : Option (Grid 12) := box27686_16_gram556_run0Rows.map Grid.ofRows
private theorem box27686_16_gram556_run0_eq : (box27686_16_gram550_right.bind (run row27686Orientation.signs 4 0xa051507375a1a941)) = box27686_16_gram556_run0 := by decide +kernel

private theorem box27686_16_gram556_run : box27686_16_gram550_right.bind (run row27686Orientation.signs 4 0xa051507375a1a941) = box27686_16_gram556_run0 :=
  box27686_16_gram556_run0_eq

private def box27686_16_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram556_run0 0 0 1 7 (-133808342622278) false).map Grid.toRows)
private def box27686_16_gram556_left : Option (Grid 12) := box27686_16_gram556_leftRows.map Grid.ofRows
private theorem box27686_16_gram556_left_eq : splitChild? row27686Orientation.signs box27686_16_gram556_run0 0 0 1 7 (-133808342622278) false = box27686_16_gram556_left := by decide +kernel

private def box27686_16_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram556_run0 0 0 1 7 (-133808342622278) true).map Grid.toRows)
private def box27686_16_gram556_right : Option (Grid 12) := box27686_16_gram556_rightRows.map Grid.ofRows
private theorem box27686_16_gram556_right_eq : splitChild? row27686Orientation.signs box27686_16_gram556_run0 0 0 1 7 (-133808342622278) true = box27686_16_gram556_right := by decide +kernel

private def box27686_16_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram556_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_16_gram557_run0 : Option (Grid 12) := box27686_16_gram557_run0Rows.map Grid.ofRows
private theorem box27686_16_gram557_run0_eq : (box27686_16_gram556_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_16_gram557_run0 := by decide +kernel

private theorem box27686_16_gram557_run : box27686_16_gram556_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_16_gram557_run0 :=
  box27686_16_gram557_run0_eq

def box27686_16_gram557 : Tree 12 := .close 2 0x31203271
private theorem box27686_16_gram557_checked : box27686_16_gram557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram556_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram557_run (by decide +kernel)

private def box27686_16_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram556_right.bind (run row27686Orientation.signs 15 0xa3414031974087a34351a341403154714351705175a154a1a47143717031))).map Grid.toRows)
private def box27686_16_gram558_run0 : Option (Grid 12) := box27686_16_gram558_run0Rows.map Grid.ofRows
private theorem box27686_16_gram558_run0_eq : (box27686_16_gram556_right.bind (run row27686Orientation.signs 15 0xa3414031974087a34351a341403154714351705175a154a1a47143717031)) = box27686_16_gram558_run0 := by decide +kernel

private theorem box27686_16_gram558_run : box27686_16_gram556_right.bind (run row27686Orientation.signs 15 0xa3414031974087a34351a341403154714351705175a154a1a47143717031) = box27686_16_gram558_run0 :=
  box27686_16_gram558_run0_eq

private def box27686_16_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram558_run0 0 0 3 7 (51741067376034) false).map Grid.toRows)
private def box27686_16_gram558_left : Option (Grid 12) := box27686_16_gram558_leftRows.map Grid.ofRows
private theorem box27686_16_gram558_left_eq : splitChild? row27686Orientation.signs box27686_16_gram558_run0 0 0 3 7 (51741067376034) false = box27686_16_gram558_left := by decide +kernel

private def box27686_16_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram558_run0 0 0 3 7 (51741067376034) true).map Grid.toRows)
private def box27686_16_gram558_right : Option (Grid 12) := box27686_16_gram558_rightRows.map Grid.ofRows
private theorem box27686_16_gram558_right_eq : splitChild? row27686Orientation.signs box27686_16_gram558_run0 0 0 3 7 (51741067376034) true = box27686_16_gram558_right := by decide +kernel

private def box27686_16_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram558_left.bind (run row27686Orientation.signs 21 0xa9809870a940983080a990a4a094a98390738073a3419870a940974087a3a07390738073a37143717031))).map Grid.toRows)
private def box27686_16_gram559_run0 : Option (Grid 12) := box27686_16_gram559_run0Rows.map Grid.ofRows
private theorem box27686_16_gram559_run0_eq : (box27686_16_gram558_left.bind (run row27686Orientation.signs 21 0xa9809870a940983080a990a4a094a98390738073a3419870a940974087a3a07390738073a37143717031)) = box27686_16_gram559_run0 := by decide +kernel

private theorem box27686_16_gram559_run : box27686_16_gram558_left.bind (run row27686Orientation.signs 21 0xa9809870a940983080a990a4a094a98390738073a3419870a940974087a3a07390738073a37143717031) = box27686_16_gram559_run0 :=
  box27686_16_gram559_run0_eq

def box27686_16_gram559 : Tree 12 := .close 21 0xa9809870a940983080a990a4a094a98390738073a3419870a940974087a3a07390738073a37143717031
private theorem box27686_16_gram559_checked : box27686_16_gram559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram558_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram559_run (by decide +kernel)

private def box27686_16_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram558_right.bind (run row27686Orientation.signs 13 0xa983984184a09870a370a94084a784939173a073807387317031))).map Grid.toRows)
private def box27686_16_gram560_run0 : Option (Grid 12) := box27686_16_gram560_run0Rows.map Grid.ofRows
private theorem box27686_16_gram560_run0_eq : (box27686_16_gram558_right.bind (run row27686Orientation.signs 13 0xa983984184a09870a370a94084a784939173a073807387317031)) = box27686_16_gram560_run0 := by decide +kernel

private theorem box27686_16_gram560_run : box27686_16_gram558_right.bind (run row27686Orientation.signs 13 0xa983984184a09870a370a94084a784939173a073807387317031) = box27686_16_gram560_run0 :=
  box27686_16_gram560_run0_eq

def box27686_16_gram560 : Tree 12 := .close 13 0xa983984184a09870a370a94084a784939173a073807387317031
private theorem box27686_16_gram560_checked : box27686_16_gram560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram558_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram560_run (by decide +kernel)

def box27686_16_gram558 : Tree 12 := .split 15 0xa3414031974087a34351a341403154714351705175a154a1a47143717031 3 7 (51741067376034) box27686_16_gram559 box27686_16_gram560
private theorem box27686_16_gram558_checked : box27686_16_gram558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram556_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram558_run box27686_16_gram558_left_eq box27686_16_gram558_right_eq box27686_16_gram559_checked box27686_16_gram560_checked

def box27686_16_gram556 : Tree 12 := .split 4 0xa051507375a1a941 1 7 (-133808342622278) box27686_16_gram557 box27686_16_gram558
private theorem box27686_16_gram556_checked : box27686_16_gram556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram550_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram556_run box27686_16_gram556_left_eq box27686_16_gram556_right_eq box27686_16_gram557_checked box27686_16_gram558_checked

def box27686_16_gram550 : Tree 12 := .split 3 0x321021737031 1 10 (91492429629098) box27686_16_gram551 box27686_16_gram556
private theorem box27686_16_gram550_checked : box27686_16_gram550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram542_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram550_run box27686_16_gram550_left_eq box27686_16_gram550_right_eq box27686_16_gram551_checked box27686_16_gram556_checked

def box27686_16_gram542 : Tree 12 := .split 1 0x9741 3 7 (39803604224388) box27686_16_gram543 box27686_16_gram550
private theorem box27686_16_gram542_checked : box27686_16_gram542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram540_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram542_run box27686_16_gram542_left_eq box27686_16_gram542_right_eq box27686_16_gram543_checked box27686_16_gram550_checked

def box27686_16_gram540 : Tree 12 := .split 2 0x321021a7 1 7 (-153037123871789) box27686_16_gram541 box27686_16_gram542
private theorem box27686_16_gram540_checked : box27686_16_gram540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram520_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram540_run box27686_16_gram540_left_eq box27686_16_gram540_right_eq box27686_16_gram541_checked box27686_16_gram542_checked

def box27686_16_gram520 : Tree 12 := .split 1 0x9173 1 10 (68405297885429) box27686_16_gram521 box27686_16_gram540
private theorem box27686_16_gram520_checked : box27686_16_gram520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram519_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram520_run box27686_16_gram520_left_eq box27686_16_gram520_right_eq box27686_16_gram521_checked box27686_16_gram540_checked

private def box27686_16_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram519_right.bind (run row27686Orientation.signs 32 0x31a7a387a18787a5879398737563974343727632713243714271423185217321632187909870974021306320321085a7827361739073807375637132703297418731523173216321532121306320321091737132732160212130312032102173327175317130))).map Grid.toRows)
private def box27686_16_gram561_run0 : Option (Grid 12) := box27686_16_gram561_run0Rows.map Grid.ofRows
private theorem box27686_16_gram561_run0_eq : (box27686_16_gram519_right.bind (run row27686Orientation.signs 32 0x31a7a387a18787a5879398737563974343727632713243714271423185217321632187909870974021306320321085a7827361739073807375637132703297418731523173216321532121306320321091737132732160212130312032102173327175317130)) = box27686_16_gram561_run0 := by decide +kernel

private def box27686_16_gram561_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram561_run0.bind (run row27686Orientation.signs 19 0x31a7a387a18787a5879398737563974343727632713243714271423185217321632187909870))).map Grid.toRows)
private def box27686_16_gram561_run32 : Option (Grid 12) := box27686_16_gram561_run32Rows.map Grid.ofRows
private theorem box27686_16_gram561_run32_eq : (box27686_16_gram561_run0.bind (run row27686Orientation.signs 19 0x31a7a387a18787a5879398737563974343727632713243714271423185217321632187909870)) = box27686_16_gram561_run32 := by decide +kernel

private theorem box27686_16_gram561_run : box27686_16_gram519_right.bind (run row27686Orientation.signs 51 0x31a7a387a18787a5879398737563974343727632713243714271423185217321632187909870974021306320321085a7827361739073807375637132703297418731523173216321532121306320321091737132732160212130312032102173327175317130) = box27686_16_gram561_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x31a7a387a18787a5879398737563974343727632713243714271423185217321632187909870974021306320321085a7827361739073807375637132703297418731523173216321532121306320321091737132732160212130312032102173327175317130 box27686_16_gram561_run0_eq (box27686_16_gram561_run32_eq)

def box27686_16_gram561 : Tree 12 := .close 51 0x31a7a387a18787a5879398737563974343727632713243714271423185217321632187909870974021306320321085a7827361739073807375637132703297418731523173216321532121306320321091737132732160212130312032102173327175317130
private theorem box27686_16_gram561_checked : box27686_16_gram561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram519_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram561_run (by decide +kernel)

def box27686_16_gram519 : Tree 12 := .split 0 0x0 3 7 (63678530527681) box27686_16_gram520 box27686_16_gram561
theorem box27686_16_gram519_checked : box27686_16_gram519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram518_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram519_run box27686_16_gram519_left_eq box27686_16_gram519_right_eq box27686_16_gram520_checked box27686_16_gram561_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
