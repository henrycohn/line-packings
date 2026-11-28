module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1248_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_22_gram1276_run0 : Option (Grid 12) := box27686_22_gram1276_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1276_run0_eq : (box27686_22_gram1248_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_22_gram1276_run0 := by decide +kernel

private theorem box27686_22_gram1276_run : box27686_22_gram1248_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_22_gram1276_run0 :=
  box27686_22_gram1276_run0_eq

private def box27686_22_gram1276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1276_run0 0 0 1 7 (-36904747009045) false).map Grid.toRows)
private def box27686_22_gram1276_left : Option (Grid 12) := box27686_22_gram1276_leftRows.map Grid.ofRows
private theorem box27686_22_gram1276_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1276_run0 0 0 1 7 (-36904747009045) false = box27686_22_gram1276_left := by decide +kernel

private def box27686_22_gram1276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1276_run0 0 0 1 7 (-36904747009045) true).map Grid.toRows)
private def box27686_22_gram1276_right : Option (Grid 12) := box27686_22_gram1276_rightRows.map Grid.ofRows
private theorem box27686_22_gram1276_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1276_run0 0 0 1 7 (-36904747009045) true = box27686_22_gram1276_right := by decide +kernel

private def box27686_22_gram1277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1276_left.bind (run row27686Orientation.signs 3 0x87a3a273a371))).map Grid.toRows)
private def box27686_22_gram1277_run0 : Option (Grid 12) := box27686_22_gram1277_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1277_run0_eq : (box27686_22_gram1276_left.bind (run row27686Orientation.signs 3 0x87a3a273a371)) = box27686_22_gram1277_run0 := by decide +kernel

private theorem box27686_22_gram1277_run : box27686_22_gram1276_left.bind (run row27686Orientation.signs 3 0x87a3a273a371) = box27686_22_gram1277_run0 :=
  box27686_22_gram1277_run0_eq

private def box27686_22_gram1277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1277_run0 0 0 1 10 (105357406632722) false).map Grid.toRows)
private def box27686_22_gram1277_left : Option (Grid 12) := box27686_22_gram1277_leftRows.map Grid.ofRows
private theorem box27686_22_gram1277_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1277_run0 0 0 1 10 (105357406632722) false = box27686_22_gram1277_left := by decide +kernel

private def box27686_22_gram1277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1277_run0 0 0 1 10 (105357406632722) true).map Grid.toRows)
private def box27686_22_gram1277_right : Option (Grid 12) := box27686_22_gram1277_rightRows.map Grid.ofRows
private theorem box27686_22_gram1277_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1277_run0 0 0 1 10 (105357406632722) true = box27686_22_gram1277_right := by decide +kernel

private def box27686_22_gram1278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1277_left.bind (run row27686Orientation.signs 3 0x43a775a1a471))).map Grid.toRows)
private def box27686_22_gram1278_run0 : Option (Grid 12) := box27686_22_gram1278_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1278_run0_eq : (box27686_22_gram1277_left.bind (run row27686Orientation.signs 3 0x43a775a1a471)) = box27686_22_gram1278_run0 := by decide +kernel

private theorem box27686_22_gram1278_run : box27686_22_gram1277_left.bind (run row27686Orientation.signs 3 0x43a775a1a471) = box27686_22_gram1278_run0 :=
  box27686_22_gram1278_run0_eq

private def box27686_22_gram1278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1278_run0 0 0 3 7 (107304197672051) false).map Grid.toRows)
private def box27686_22_gram1278_left : Option (Grid 12) := box27686_22_gram1278_leftRows.map Grid.ofRows
private theorem box27686_22_gram1278_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1278_run0 0 0 3 7 (107304197672051) false = box27686_22_gram1278_left := by decide +kernel

private def box27686_22_gram1278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1278_run0 0 0 3 7 (107304197672051) true).map Grid.toRows)
private def box27686_22_gram1278_right : Option (Grid 12) := box27686_22_gram1278_rightRows.map Grid.ofRows
private theorem box27686_22_gram1278_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1278_run0 0 0 3 7 (107304197672051) true = box27686_22_gram1278_right := by decide +kernel

private def box27686_22_gram1279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1278_left.bind (run row27686Orientation.signs 31 0x76536372765321a064726372a27142a021a097839840a27184a021a081738073765387a1a271403121a0327043a72173a0736372a072a371537143717031))).map Grid.toRows)
private def box27686_22_gram1279_run0 : Option (Grid 12) := box27686_22_gram1279_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1279_run0_eq : (box27686_22_gram1278_left.bind (run row27686Orientation.signs 31 0x76536372765321a064726372a27142a021a097839840a27184a021a081738073765387a1a271403121a0327043a72173a0736372a072a371537143717031)) = box27686_22_gram1279_run0 := by decide +kernel

private theorem box27686_22_gram1279_run : box27686_22_gram1278_left.bind (run row27686Orientation.signs 31 0x76536372765321a064726372a27142a021a097839840a27184a021a081738073765387a1a271403121a0327043a72173a0736372a072a371537143717031) = box27686_22_gram1279_run0 :=
  box27686_22_gram1279_run0_eq

private def box27686_22_gram1279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1279_run0 0 0 1 7 (-42609135311018) false).map Grid.toRows)
private def box27686_22_gram1279_left : Option (Grid 12) := box27686_22_gram1279_leftRows.map Grid.ofRows
private theorem box27686_22_gram1279_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1279_run0 0 0 1 7 (-42609135311018) false = box27686_22_gram1279_left := by decide +kernel

private def box27686_22_gram1279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1279_run0 0 0 1 7 (-42609135311018) true).map Grid.toRows)
private def box27686_22_gram1279_right : Option (Grid 12) := box27686_22_gram1279_rightRows.map Grid.ofRows
private theorem box27686_22_gram1279_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1279_run0 0 0 1 7 (-42609135311018) true = box27686_22_gram1279_right := by decide +kernel

private def box27686_22_gram1280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1279_left.bind (run row27686Orientation.signs 32 0x9084846264717621648086b960a996b861a5867382738073a6539843769296726472635287a152a15371527142719731403184a092a042a021a063703270a94042a7a67584938193a98397838173a07380737653914390436372a072607287a175a1a471a371637153714371a27132717031))).map Grid.toRows)
private def box27686_22_gram1280_run0 : Option (Grid 12) := box27686_22_gram1280_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1280_run0_eq : (box27686_22_gram1279_left.bind (run row27686Orientation.signs 32 0x9084846264717621648086b960a996b861a5867382738073a6539843769296726472635287a152a15371527142719731403184a092a042a021a063703270a94042a7a67584938193a98397838173a07380737653914390436372a072607287a175a1a471a371637153714371a27132717031)) = box27686_22_gram1280_run0 := by decide +kernel

private def box27686_22_gram1280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1280_run0.bind (run row27686Orientation.signs 25 0x9084846264717621648086b960a996b861a5867382738073a6539843769296726472635287a152a153715271427197314031))).map Grid.toRows)
private def box27686_22_gram1280_run32 : Option (Grid 12) := box27686_22_gram1280_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1280_run32_eq : (box27686_22_gram1280_run0.bind (run row27686Orientation.signs 25 0x9084846264717621648086b960a996b861a5867382738073a6539843769296726472635287a152a153715271427197314031)) = box27686_22_gram1280_run32 := by decide +kernel

private theorem box27686_22_gram1280_run : box27686_22_gram1279_left.bind (run row27686Orientation.signs 57 0x9084846264717621648086b960a996b861a5867382738073a6539843769296726472635287a152a15371527142719731403184a092a042a021a063703270a94042a7a67584938193a98397838173a07380737653914390436372a072607287a175a1a471a371637153714371a27132717031) = box27686_22_gram1280_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x9084846264717621648086b960a996b861a5867382738073a6539843769296726472635287a152a15371527142719731403184a092a042a021a063703270a94042a7a67584938193a98397838173a07380737653914390436372a072607287a175a1a471a371637153714371a27132717031 box27686_22_gram1280_run0_eq (box27686_22_gram1280_run32_eq)

def box27686_22_gram1280 : Tree 12 := .close 57 0x9084846264717621648086b960a996b861a5867382738073a6539843769296726472635287a152a15371527142719731403184a092a042a021a063703270a94042a7a67584938193a98397838173a07380737653914390436372a072607287a175a1a471a371637153714371a27132717031
private theorem box27686_22_gram1280_checked : box27686_22_gram1280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1279_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1280_run (by decide +kernel)

private def box27686_22_gram1281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1279_right.bind (run row27686Orientation.signs 32 0x98b69675867597839843763287a1957185719541854184a0637086b960a996b897838173984391437692967287a19731403184a092a03270a940864043a732a7a67584938193a983a07380736453914390436372a072607275a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_22_gram1281_run0 : Option (Grid 12) := box27686_22_gram1281_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1281_run0_eq : (box27686_22_gram1279_right.bind (run row27686Orientation.signs 32 0x98b69675867597839843763287a1957185719541854184a0637086b960a996b897838173984391437692967287a19731403184a092a03270a940864043a732a7a67584938193a983a07380736453914390436372a072607275a1a4715471a371637153714371a2717031)) = box27686_22_gram1281_run0 := by decide +kernel

private def box27686_22_gram1281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1281_run0.bind (run row27686Orientation.signs 21 0x98b69675867597839843763287a1957185719541854184a0637086b960a996b897838173984391437692))).map Grid.toRows)
private def box27686_22_gram1281_run32 : Option (Grid 12) := box27686_22_gram1281_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1281_run32_eq : (box27686_22_gram1281_run0.bind (run row27686Orientation.signs 21 0x98b69675867597839843763287a1957185719541854184a0637086b960a996b897838173984391437692)) = box27686_22_gram1281_run32 := by decide +kernel

private theorem box27686_22_gram1281_run : box27686_22_gram1279_right.bind (run row27686Orientation.signs 53 0x98b69675867597839843763287a1957185719541854184a0637086b960a996b897838173984391437692967287a19731403184a092a03270a940864043a732a7a67584938193a983a07380736453914390436372a072607275a1a4715471a371637153714371a2717031) = box27686_22_gram1281_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x98b69675867597839843763287a1957185719541854184a0637086b960a996b897838173984391437692967287a19731403184a092a03270a940864043a732a7a67584938193a983a07380736453914390436372a072607275a1a4715471a371637153714371a2717031 box27686_22_gram1281_run0_eq (box27686_22_gram1281_run32_eq)

def box27686_22_gram1281 : Tree 12 := .close 53 0x98b69675867597839843763287a1957185719541854184a0637086b960a996b897838173984391437692967287a19731403184a092a03270a940864043a732a7a67584938193a983a07380736453914390436372a072607275a1a4715471a371637153714371a2717031
private theorem box27686_22_gram1281_checked : box27686_22_gram1281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1279_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1281_run (by decide +kernel)

def box27686_22_gram1279 : Tree 12 := .split 31 0x76536372765321a064726372a27142a021a097839840a27184a021a081738073765387a1a271403121a0327043a72173a0736372a072a371537143717031 1 7 (-42609135311018) box27686_22_gram1280 box27686_22_gram1281
private theorem box27686_22_gram1279_checked : box27686_22_gram1279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1278_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1279_run box27686_22_gram1279_left_eq box27686_22_gram1279_right_eq box27686_22_gram1280_checked box27686_22_gram1281_checked

private def box27686_22_gram1282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1278_right.bind (run row27686Orientation.signs 25 0x76536472637284a042a021a09840807384a0a271403121a084903270213043a787a3a0738073a072a3715371437132717031))).map Grid.toRows)
private def box27686_22_gram1282_run0 : Option (Grid 12) := box27686_22_gram1282_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1282_run0_eq : (box27686_22_gram1278_right.bind (run row27686Orientation.signs 25 0x76536472637284a042a021a09840807384a0a271403121a084903270213043a787a3a0738073a072a3715371437132717031)) = box27686_22_gram1282_run0 := by decide +kernel

private theorem box27686_22_gram1282_run : box27686_22_gram1278_right.bind (run row27686Orientation.signs 25 0x76536472637284a042a021a09840807384a0a271403121a084903270213043a787a3a0738073a072a3715371437132717031) = box27686_22_gram1282_run0 :=
  box27686_22_gram1282_run0_eq

private def box27686_22_gram1282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1282_run0 0 0 1 7 (-42609135311018) false).map Grid.toRows)
private def box27686_22_gram1282_left : Option (Grid 12) := box27686_22_gram1282_leftRows.map Grid.ofRows
private theorem box27686_22_gram1282_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1282_run0 0 0 1 7 (-42609135311018) false = box27686_22_gram1282_left := by decide +kernel

private def box27686_22_gram1282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1282_run0 0 0 1 7 (-42609135311018) true).map Grid.toRows)
private def box27686_22_gram1282_right : Option (Grid 12) := box27686_22_gram1282_rightRows.map Grid.ofRows
private theorem box27686_22_gram1282_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1282_run0 0 0 1 7 (-42609135311018) true = box27686_22_gram1282_right := by decide +kernel

private def box27686_22_gram1283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1282_left.bind (run row27686Orientation.signs 32 0x846284a0648086b996b884938673827380736453984376929672635287a152a15471537152714271974184a092a082a021a03270a9408193a98397838173a073914390436372a072607287a175a1a471a37163714371a27132717031))).map Grid.toRows)
private def box27686_22_gram1283_run0 : Option (Grid 12) := box27686_22_gram1283_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1283_run0_eq : (box27686_22_gram1282_left.bind (run row27686Orientation.signs 32 0x846284a0648086b996b884938673827380736453984376929672635287a152a15471537152714271974184a092a082a021a03270a9408193a98397838173a073914390436372a072607287a175a1a471a37163714371a27132717031)) = box27686_22_gram1283_run0 := by decide +kernel

private def box27686_22_gram1283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1283_run0.bind (run row27686Orientation.signs 14 0x846284a0648086b996b8849386738273807364539843769296726352))).map Grid.toRows)
private def box27686_22_gram1283_run32 : Option (Grid 12) := box27686_22_gram1283_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1283_run32_eq : (box27686_22_gram1283_run0.bind (run row27686Orientation.signs 14 0x846284a0648086b996b8849386738273807364539843769296726352)) = box27686_22_gram1283_run32 := by decide +kernel

private theorem box27686_22_gram1283_run : box27686_22_gram1282_left.bind (run row27686Orientation.signs 46 0x846284a0648086b996b884938673827380736453984376929672635287a152a15471537152714271974184a092a082a021a03270a9408193a98397838173a073914390436372a072607287a175a1a471a37163714371a27132717031) = box27686_22_gram1283_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x846284a0648086b996b884938673827380736453984376929672635287a152a15471537152714271974184a092a082a021a03270a9408193a98397838173a073914390436372a072607287a175a1a471a37163714371a27132717031 box27686_22_gram1283_run0_eq (box27686_22_gram1283_run32_eq)

def box27686_22_gram1283 : Tree 12 := .close 46 0x846284a0648086b996b884938673827380736453984376929672635287a152a15471537152714271974184a092a082a021a03270a9408193a98397838173a073914390436372a072607287a175a1a471a37163714371a27132717031
private theorem box27686_22_gram1283_checked : box27686_22_gram1283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1282_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1283_run (by decide +kernel)

private def box27686_22_gram1284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1282_right.bind (run row27686Orientation.signs 32 0x84626471762182a0648086b996b880739843769296726472615287a152a1a27142719731403184a092a042a021a0a940864043a742a784938193a983a0738073645391436372a072607287a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_22_gram1284_run0 : Option (Grid 12) := box27686_22_gram1284_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1284_run0_eq : (box27686_22_gram1282_right.bind (run row27686Orientation.signs 32 0x84626471762182a0648086b996b880739843769296726472615287a152a1a27142719731403184a092a042a021a0a940864043a742a784938193a983a0738073645391436372a072607287a1a4715471a371637153714371a2717031)) = box27686_22_gram1284_run0 := by decide +kernel

private def box27686_22_gram1284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1284_run0.bind (run row27686Orientation.signs 14 0x84626471762182a0648086b996b880739843769296726472615287a1))).map Grid.toRows)
private def box27686_22_gram1284_run32 : Option (Grid 12) := box27686_22_gram1284_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1284_run32_eq : (box27686_22_gram1284_run0.bind (run row27686Orientation.signs 14 0x84626471762182a0648086b996b880739843769296726472615287a1)) = box27686_22_gram1284_run32 := by decide +kernel

private theorem box27686_22_gram1284_run : box27686_22_gram1282_right.bind (run row27686Orientation.signs 46 0x84626471762182a0648086b996b880739843769296726472615287a152a1a27142719731403184a092a042a021a0a940864043a742a784938193a983a0738073645391436372a072607287a1a4715471a371637153714371a2717031) = box27686_22_gram1284_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x84626471762182a0648086b996b880739843769296726472615287a152a1a27142719731403184a092a042a021a0a940864043a742a784938193a983a0738073645391436372a072607287a1a4715471a371637153714371a2717031 box27686_22_gram1284_run0_eq (box27686_22_gram1284_run32_eq)

def box27686_22_gram1284 : Tree 12 := .close 46 0x84626471762182a0648086b996b880739843769296726472615287a152a1a27142719731403184a092a042a021a0a940864043a742a784938193a983a0738073645391436372a072607287a1a4715471a371637153714371a2717031
private theorem box27686_22_gram1284_checked : box27686_22_gram1284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1282_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1284_run (by decide +kernel)

def box27686_22_gram1282 : Tree 12 := .split 25 0x76536472637284a042a021a09840807384a0a271403121a084903270213043a787a3a0738073a072a3715371437132717031 1 7 (-42609135311018) box27686_22_gram1283 box27686_22_gram1284
private theorem box27686_22_gram1282_checked : box27686_22_gram1282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1278_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1282_run box27686_22_gram1282_left_eq box27686_22_gram1282_right_eq box27686_22_gram1283_checked box27686_22_gram1284_checked

def box27686_22_gram1278 : Tree 12 := .split 3 0x43a775a1a471 3 7 (107304197672051) box27686_22_gram1279 box27686_22_gram1282
private theorem box27686_22_gram1278_checked : box27686_22_gram1278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1277_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1278_run box27686_22_gram1278_left_eq box27686_22_gram1278_right_eq box27686_22_gram1279_checked box27686_22_gram1282_checked

private def box27686_22_gram1285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1277_right.bind (run row27686Orientation.signs 5 0x43a787a175a154a1a471))).map Grid.toRows)
private def box27686_22_gram1285_run0 : Option (Grid 12) := box27686_22_gram1285_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1285_run0_eq : (box27686_22_gram1277_right.bind (run row27686Orientation.signs 5 0x43a787a175a154a1a471)) = box27686_22_gram1285_run0 := by decide +kernel

private theorem box27686_22_gram1285_run : box27686_22_gram1277_right.bind (run row27686Orientation.signs 5 0x43a787a175a154a1a471) = box27686_22_gram1285_run0 :=
  box27686_22_gram1285_run0_eq

private def box27686_22_gram1285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1285_run0 0 0 3 7 (107304197672051) false).map Grid.toRows)
private def box27686_22_gram1285_left : Option (Grid 12) := box27686_22_gram1285_leftRows.map Grid.ofRows
private theorem box27686_22_gram1285_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1285_run0 0 0 3 7 (107304197672051) false = box27686_22_gram1285_left := by decide +kernel

private def box27686_22_gram1285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1285_run0 0 0 3 7 (107304197672051) true).map Grid.toRows)
private def box27686_22_gram1285_right : Option (Grid 12) := box27686_22_gram1285_rightRows.map Grid.ofRows
private theorem box27686_22_gram1285_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1285_run0 0 0 3 7 (107304197672051) true = box27686_22_gram1285_right := by decide +kernel

private def box27686_22_gram1286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1285_left.bind (run row27686Orientation.signs 18 0x984084a0213084934031327043a732a7a0738073765391436372a072a371537143717031))).map Grid.toRows)
private def box27686_22_gram1286_run0 : Option (Grid 12) := box27686_22_gram1286_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1286_run0_eq : (box27686_22_gram1285_left.bind (run row27686Orientation.signs 18 0x984084a0213084934031327043a732a7a0738073765391436372a072a371537143717031)) = box27686_22_gram1286_run0 := by decide +kernel

private theorem box27686_22_gram1286_run : box27686_22_gram1285_left.bind (run row27686Orientation.signs 18 0x984084a0213084934031327043a732a7a0738073765391436372a072a371537143717031) = box27686_22_gram1286_run0 :=
  box27686_22_gram1286_run0_eq

private def box27686_22_gram1286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1286_run0 0 0 1 10 (111061794934695) false).map Grid.toRows)
private def box27686_22_gram1286_left : Option (Grid 12) := box27686_22_gram1286_leftRows.map Grid.ofRows
private theorem box27686_22_gram1286_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1286_run0 0 0 1 10 (111061794934695) false = box27686_22_gram1286_left := by decide +kernel

private def box27686_22_gram1286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1286_run0 0 0 1 10 (111061794934695) true).map Grid.toRows)
private def box27686_22_gram1286_right : Option (Grid 12) := box27686_22_gram1286_rightRows.map Grid.ofRows
private theorem box27686_22_gram1286_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1286_run0 0 0 1 10 (111061794934695) true = box27686_22_gram1286_right := by decide +kernel

private def box27686_22_gram1287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1286_left.bind (run row27686Orientation.signs 32 0x862186b996b896758675617586217621984061a576929672a6218493978385738273615252a1a271954184a092a082a021a0a94087a3a9835273a073807387a175a154a1a471a371a271))).map Grid.toRows)
private def box27686_22_gram1287_run0 : Option (Grid 12) := box27686_22_gram1287_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1287_run0_eq : (box27686_22_gram1286_left.bind (run row27686Orientation.signs 32 0x862186b996b896758675617586217621984061a576929672a6218493978385738273615252a1a271954184a092a082a021a0a94087a3a9835273a073807387a175a154a1a471a371a271)) = box27686_22_gram1287_run0 := by decide +kernel

private def box27686_22_gram1287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1287_run0.bind (run row27686Orientation.signs 5 0x862186b996b896758675))).map Grid.toRows)
private def box27686_22_gram1287_run32 : Option (Grid 12) := box27686_22_gram1287_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1287_run32_eq : (box27686_22_gram1287_run0.bind (run row27686Orientation.signs 5 0x862186b996b896758675)) = box27686_22_gram1287_run32 := by decide +kernel

private theorem box27686_22_gram1287_run : box27686_22_gram1286_left.bind (run row27686Orientation.signs 37 0x862186b996b896758675617586217621984061a576929672a6218493978385738273615252a1a271954184a092a082a021a0a94087a3a9835273a073807387a175a154a1a471a371a271) = box27686_22_gram1287_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x862186b996b896758675617586217621984061a576929672a6218493978385738273615252a1a271954184a092a082a021a0a94087a3a9835273a073807387a175a154a1a471a371a271 box27686_22_gram1287_run0_eq (box27686_22_gram1287_run32_eq)

def box27686_22_gram1287 : Tree 12 := .close 37 0x862186b996b896758675617586217621984061a576929672a6218493978385738273615252a1a271954184a092a082a021a0a94087a3a9835273a073807387a175a154a1a471a371a271
private theorem box27686_22_gram1287_checked : box27686_22_gram1287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1286_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1287_run (by decide +kernel)

private def box27686_22_gram1288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1286_right.bind (run row27686Orientation.signs 26 0x86b996b898b69675867595718621762161a5978385738273a6537653635252a153719541213032a787a35273637275a154a1a371))).map Grid.toRows)
private def box27686_22_gram1288_run0 : Option (Grid 12) := box27686_22_gram1288_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1288_run0_eq : (box27686_22_gram1286_right.bind (run row27686Orientation.signs 26 0x86b996b898b69675867595718621762161a5978385738273a6537653635252a153719541213032a787a35273637275a154a1a371)) = box27686_22_gram1288_run0 := by decide +kernel

private theorem box27686_22_gram1288_run : box27686_22_gram1286_right.bind (run row27686Orientation.signs 26 0x86b996b898b69675867595718621762161a5978385738273a6537653635252a153719541213032a787a35273637275a154a1a371) = box27686_22_gram1288_run0 :=
  box27686_22_gram1288_run0_eq

def box27686_22_gram1288 : Tree 12 := .close 26 0x86b996b898b69675867595718621762161a5978385738273a6537653635252a153719541213032a787a35273637275a154a1a371
private theorem box27686_22_gram1288_checked : box27686_22_gram1288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1286_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1288_run (by decide +kernel)

def box27686_22_gram1286 : Tree 12 := .split 18 0x984084a0213084934031327043a732a7a0738073765391436372a072a371537143717031 1 10 (111061794934695) box27686_22_gram1287 box27686_22_gram1288
private theorem box27686_22_gram1286_checked : box27686_22_gram1286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1285_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1286_run box27686_22_gram1286_left_eq box27686_22_gram1286_right_eq box27686_22_gram1287_checked box27686_22_gram1288_checked

private def box27686_22_gram1289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1285_right.bind (run row27686Orientation.signs 32 0x826186b996b8967561758621762161a5a62182a098407653615252a19571a271954184a0213063205273543140318490327043a732a7a07380739143a0726072a371537197317031))).map Grid.toRows)
private def box27686_22_gram1289_run0 : Option (Grid 12) := box27686_22_gram1289_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1289_run0_eq : (box27686_22_gram1285_right.bind (run row27686Orientation.signs 32 0x826186b996b8967561758621762161a5a62182a098407653615252a19571a271954184a0213063205273543140318490327043a732a7a07380739143a0726072a371537197317031)) = box27686_22_gram1289_run0 := by decide +kernel

private def box27686_22_gram1289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1289_run0.bind (run row27686Orientation.signs 4 0x826186b996b89675))).map Grid.toRows)
private def box27686_22_gram1289_run32 : Option (Grid 12) := box27686_22_gram1289_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1289_run32_eq : (box27686_22_gram1289_run0.bind (run row27686Orientation.signs 4 0x826186b996b89675)) = box27686_22_gram1289_run32 := by decide +kernel

private theorem box27686_22_gram1289_run : box27686_22_gram1285_right.bind (run row27686Orientation.signs 36 0x826186b996b8967561758621762161a5a62182a098407653615252a19571a271954184a0213063205273543140318490327043a732a7a07380739143a0726072a371537197317031) = box27686_22_gram1289_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x826186b996b8967561758621762161a5a62182a098407653615252a19571a271954184a0213063205273543140318490327043a732a7a07380739143a0726072a371537197317031 box27686_22_gram1289_run0_eq (box27686_22_gram1289_run32_eq)

def box27686_22_gram1289 : Tree 12 := .close 36 0x826186b996b8967561758621762161a5a62182a098407653615252a19571a271954184a0213063205273543140318490327043a732a7a07380739143a0726072a371537197317031
private theorem box27686_22_gram1289_checked : box27686_22_gram1289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1285_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1289_run (by decide +kernel)

def box27686_22_gram1285 : Tree 12 := .split 5 0x43a787a175a154a1a471 3 7 (107304197672051) box27686_22_gram1286 box27686_22_gram1289
private theorem box27686_22_gram1285_checked : box27686_22_gram1285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1277_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1285_run box27686_22_gram1285_left_eq box27686_22_gram1285_right_eq box27686_22_gram1286_checked box27686_22_gram1289_checked

def box27686_22_gram1277 : Tree 12 := .split 3 0x87a3a273a371 1 10 (105357406632722) box27686_22_gram1278 box27686_22_gram1285
private theorem box27686_22_gram1277_checked : box27686_22_gram1277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1276_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1277_run box27686_22_gram1277_left_eq box27686_22_gram1277_right_eq box27686_22_gram1278_checked box27686_22_gram1285_checked

private def box27686_22_gram1290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1276_right.bind (run row27686Orientation.signs 5 0x3270a273547143717031))).map Grid.toRows)
private def box27686_22_gram1290_run0 : Option (Grid 12) := box27686_22_gram1290_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1290_run0_eq : (box27686_22_gram1276_right.bind (run row27686Orientation.signs 5 0x3270a273547143717031)) = box27686_22_gram1290_run0 := by decide +kernel

private theorem box27686_22_gram1290_run : box27686_22_gram1276_right.bind (run row27686Orientation.signs 5 0x3270a273547143717031) = box27686_22_gram1290_run0 :=
  box27686_22_gram1290_run0_eq

private def box27686_22_gram1290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1290_run0 0 0 1 10 (105357406632722) false).map Grid.toRows)
private def box27686_22_gram1290_left : Option (Grid 12) := box27686_22_gram1290_leftRows.map Grid.ofRows
private theorem box27686_22_gram1290_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1290_run0 0 0 1 10 (105357406632722) false = box27686_22_gram1290_left := by decide +kernel

private def box27686_22_gram1290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1290_run0 0 0 1 10 (105357406632722) true).map Grid.toRows)
private def box27686_22_gram1290_right : Option (Grid 12) := box27686_22_gram1290_rightRows.map Grid.ofRows
private theorem box27686_22_gram1290_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1290_run0 0 0 1 10 (105357406632722) true = box27686_22_gram1290_right := by decide +kernel

private def box27686_22_gram1291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1290_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_22_gram1291_run0 : Option (Grid 12) := box27686_22_gram1291_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1291_run0_eq : (box27686_22_gram1290_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_22_gram1291_run0 := by decide +kernel

private theorem box27686_22_gram1291_run : box27686_22_gram1290_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_22_gram1291_run0 :=
  box27686_22_gram1291_run0_eq

private def box27686_22_gram1291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1291_run0 0 0 3 7 (107304197672051) false).map Grid.toRows)
private def box27686_22_gram1291_left : Option (Grid 12) := box27686_22_gram1291_leftRows.map Grid.ofRows
private theorem box27686_22_gram1291_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1291_run0 0 0 3 7 (107304197672051) false = box27686_22_gram1291_left := by decide +kernel

private def box27686_22_gram1291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1291_run0 0 0 3 7 (107304197672051) true).map Grid.toRows)
private def box27686_22_gram1291_right : Option (Grid 12) := box27686_22_gram1291_rightRows.map Grid.ofRows
private theorem box27686_22_gram1291_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1291_run0 0 0 3 7 (107304197672051) true = box27686_22_gram1291_right := by decide +kernel

private def box27686_22_gram1292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1291_left.bind (run row27686Orientation.signs 4 0x327032a7a3717031))).map Grid.toRows)
private def box27686_22_gram1292_run0 : Option (Grid 12) := box27686_22_gram1292_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1292_run0_eq : (box27686_22_gram1291_left.bind (run row27686Orientation.signs 4 0x327032a7a3717031)) = box27686_22_gram1292_run0 := by decide +kernel

private theorem box27686_22_gram1292_run : box27686_22_gram1291_left.bind (run row27686Orientation.signs 4 0x327032a7a3717031) = box27686_22_gram1292_run0 :=
  box27686_22_gram1292_run0_eq

private def box27686_22_gram1292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1292_run0 0 0 1 7 (-31200358707072) false).map Grid.toRows)
private def box27686_22_gram1292_left : Option (Grid 12) := box27686_22_gram1292_leftRows.map Grid.ofRows
private theorem box27686_22_gram1292_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1292_run0 0 0 1 7 (-31200358707072) false = box27686_22_gram1292_left := by decide +kernel

private def box27686_22_gram1292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1292_run0 0 0 1 7 (-31200358707072) true).map Grid.toRows)
private def box27686_22_gram1292_right : Option (Grid 12) := box27686_22_gram1292_rightRows.map Grid.ofRows
private theorem box27686_22_gram1292_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1292_run0 0 0 1 7 (-31200358707072) true = box27686_22_gram1292_right := by decide +kernel

private def box27686_22_gram1293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1292_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759753984395418621762184a061a597838573827321738073a6537653914363524371405132709830632043a787a35273a07380735073a072607287a175a1a4715471a37153717031))).map Grid.toRows)
private def box27686_22_gram1293_run0 : Option (Grid 12) := box27686_22_gram1293_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1293_run0_eq : (box27686_22_gram1292_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759753984395418621762184a061a597838573827321738073a6537653914363524371405132709830632043a787a35273a07380735073a072607287a175a1a4715471a37153717031)) = box27686_22_gram1293_run0 := by decide +kernel

private def box27686_22_gram1293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1293_run0.bind (run row27686Orientation.signs 9 0x86b996b898b6967586759753984395418621))).map Grid.toRows)
private def box27686_22_gram1293_run32 : Option (Grid 12) := box27686_22_gram1293_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1293_run32_eq : (box27686_22_gram1293_run0.bind (run row27686Orientation.signs 9 0x86b996b898b6967586759753984395418621)) = box27686_22_gram1293_run32 := by decide +kernel

private theorem box27686_22_gram1293_run : box27686_22_gram1292_left.bind (run row27686Orientation.signs 41 0x86b996b898b6967586759753984395418621762184a061a597838573827321738073a6537653914363524371405132709830632043a787a35273a07380735073a072607287a175a1a4715471a37153717031) = box27686_22_gram1293_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x86b996b898b6967586759753984395418621762184a061a597838573827321738073a6537653914363524371405132709830632043a787a35273a07380735073a072607287a175a1a4715471a37153717031 box27686_22_gram1293_run0_eq (box27686_22_gram1293_run32_eq)

def box27686_22_gram1293 : Tree 12 := .close 41 0x86b996b898b6967586759753984395418621762184a061a597838573827321738073a6537653914363524371405132709830632043a787a35273a07380735073a072607287a175a1a4715471a37153717031
private theorem box27686_22_gram1293_checked : box27686_22_gram1293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1292_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1293_run (by decide +kernel)

private def box27686_22_gram1294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1292_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597838671954176219830213021a761a58573a2738073a6537653914390436352547153713270632032a787a35273607275a1a371537143717031))).map Grid.toRows)
private def box27686_22_gram1294_run0 : Option (Grid 12) := box27686_22_gram1294_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1294_run0_eq : (box27686_22_gram1292_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597838671954176219830213021a761a58573a2738073a6537653914390436352547153713270632032a787a35273607275a1a371537143717031)) = box27686_22_gram1294_run0 := by decide +kernel

private def box27686_22_gram1294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1294_run0.bind (run row27686Orientation.signs 2 0x86b996b8))).map Grid.toRows)
private def box27686_22_gram1294_run32 : Option (Grid 12) := box27686_22_gram1294_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1294_run32_eq : (box27686_22_gram1294_run0.bind (run row27686Orientation.signs 2 0x86b996b8)) = box27686_22_gram1294_run32 := by decide +kernel

private theorem box27686_22_gram1294_run : box27686_22_gram1292_right.bind (run row27686Orientation.signs 34 0x86b996b898b69675867597838671954176219830213021a761a58573a2738073a6537653914390436352547153713270632032a787a35273607275a1a371537143717031) = box27686_22_gram1294_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x86b996b898b69675867597838671954176219830213021a761a58573a2738073a6537653914390436352547153713270632032a787a35273607275a1a371537143717031 box27686_22_gram1294_run0_eq (box27686_22_gram1294_run32_eq)

def box27686_22_gram1294 : Tree 12 := .close 34 0x86b996b898b69675867597838671954176219830213021a761a58573a2738073a6537653914390436352547153713270632032a787a35273607275a1a371537143717031
private theorem box27686_22_gram1294_checked : box27686_22_gram1294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1292_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1294_run (by decide +kernel)

def box27686_22_gram1292 : Tree 12 := .split 4 0x327032a7a3717031 1 7 (-31200358707072) box27686_22_gram1293 box27686_22_gram1294
private theorem box27686_22_gram1292_checked : box27686_22_gram1292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1291_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1292_run box27686_22_gram1292_left_eq box27686_22_gram1292_right_eq box27686_22_gram1293_checked box27686_22_gram1294_checked

private def box27686_22_gram1295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1291_right.bind (run row27686Orientation.signs 5 0x3270213032a7a3717031))).map Grid.toRows)
private def box27686_22_gram1295_run0 : Option (Grid 12) := box27686_22_gram1295_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1295_run0_eq : (box27686_22_gram1291_right.bind (run row27686Orientation.signs 5 0x3270213032a7a3717031)) = box27686_22_gram1295_run0 := by decide +kernel

private theorem box27686_22_gram1295_run : box27686_22_gram1291_right.bind (run row27686Orientation.signs 5 0x3270213032a7a3717031) = box27686_22_gram1295_run0 :=
  box27686_22_gram1295_run0_eq

private def box27686_22_gram1295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1295_run0 0 0 1 7 (-31200358707072) false).map Grid.toRows)
private def box27686_22_gram1295_left : Option (Grid 12) := box27686_22_gram1295_leftRows.map Grid.ofRows
private theorem box27686_22_gram1295_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1295_run0 0 0 1 7 (-31200358707072) false = box27686_22_gram1295_left := by decide +kernel

private def box27686_22_gram1295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1295_run0 0 0 1 7 (-31200358707072) true).map Grid.toRows)
private def box27686_22_gram1295_right : Option (Grid 12) := box27686_22_gram1295_rightRows.map Grid.ofRows
private theorem box27686_22_gram1295_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1295_run0 0 0 1 7 (-31200358707072) true = box27686_22_gram1295_right := by decide +kernel

private def box27686_22_gram1296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1295_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759753984395418541762184a02130861021a761a584939783857381738073a653914376929672635252a1547153714371a271527140519731503198a092a03270a9402130632043a732a787a3a07380735073a072607275a1a4715471a3715371a2717031))).map Grid.toRows)
private def box27686_22_gram1296_run0 : Option (Grid 12) := box27686_22_gram1296_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1296_run0_eq : (box27686_22_gram1295_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759753984395418541762184a02130861021a761a584939783857381738073a653914376929672635252a1547153714371a271527140519731503198a092a03270a9402130632043a732a787a3a07380735073a072607275a1a4715471a3715371a2717031)) = box27686_22_gram1296_run0 := by decide +kernel

private def box27686_22_gram1296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1296_run0.bind (run row27686Orientation.signs 25 0x63b996b8b39898b69675867563759753984395418541762184a02130861021a761a584939783857381738073a65391437692))).map Grid.toRows)
private def box27686_22_gram1296_run32 : Option (Grid 12) := box27686_22_gram1296_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1296_run32_eq : (box27686_22_gram1296_run0.bind (run row27686Orientation.signs 25 0x63b996b8b39898b69675867563759753984395418541762184a02130861021a761a584939783857381738073a65391437692)) = box27686_22_gram1296_run32 := by decide +kernel

private theorem box27686_22_gram1296_run : box27686_22_gram1295_left.bind (run row27686Orientation.signs 57 0x63b996b8b39898b69675867563759753984395418541762184a02130861021a761a584939783857381738073a653914376929672635252a1547153714371a271527140519731503198a092a03270a9402130632043a732a787a3a07380735073a072607275a1a4715471a3715371a2717031) = box27686_22_gram1296_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x63b996b8b39898b69675867563759753984395418541762184a02130861021a761a584939783857381738073a653914376929672635252a1547153714371a271527140519731503198a092a03270a9402130632043a732a787a3a07380735073a072607275a1a4715471a3715371a2717031 box27686_22_gram1296_run0_eq (box27686_22_gram1296_run32_eq)

def box27686_22_gram1296 : Tree 12 := .close 57 0x63b996b8b39898b69675867563759753984395418541762184a02130861021a761a584939783857381738073a653914376929672635252a1547153714371a271527140519731503198a092a03270a9402130632043a732a787a3a07380735073a072607275a1a4715471a3715371a2717031
private theorem box27686_22_gram1296_checked : box27686_22_gram1296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1295_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1296_run (by decide +kernel)

private def box27686_22_gram1297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1295_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563758671957176219830213021a761a5978385738073a6539143635252a15371a271327098302130632032a721a787a352738073607287a175a1a37153714371a2717031))).map Grid.toRows)
private def box27686_22_gram1297_run0 : Option (Grid 12) := box27686_22_gram1297_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1297_run0_eq : (box27686_22_gram1295_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563758671957176219830213021a761a5978385738073a6539143635252a15371a271327098302130632032a721a787a352738073607287a175a1a37153714371a2717031)) = box27686_22_gram1297_run0 := by decide +kernel

private def box27686_22_gram1297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1297_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b69675867563758671))).map Grid.toRows)
private def box27686_22_gram1297_run32 : Option (Grid 12) := box27686_22_gram1297_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1297_run32_eq : (box27686_22_gram1297_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b69675867563758671)) = box27686_22_gram1297_run32 := by decide +kernel

private theorem box27686_22_gram1297_run : box27686_22_gram1295_right.bind (run row27686Orientation.signs 40 0x63b996b8b39898b69675867563758671957176219830213021a761a5978385738073a6539143635252a15371a271327098302130632032a721a787a352738073607287a175a1a37153714371a2717031) = box27686_22_gram1297_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x63b996b8b39898b69675867563758671957176219830213021a761a5978385738073a6539143635252a15371a271327098302130632032a721a787a352738073607287a175a1a37153714371a2717031 box27686_22_gram1297_run0_eq (box27686_22_gram1297_run32_eq)

def box27686_22_gram1297 : Tree 12 := .close 40 0x63b996b8b39898b69675867563758671957176219830213021a761a5978385738073a6539143635252a15371a271327098302130632032a721a787a352738073607287a175a1a37153714371a2717031
private theorem box27686_22_gram1297_checked : box27686_22_gram1297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1295_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1297_run (by decide +kernel)

def box27686_22_gram1295 : Tree 12 := .split 5 0x3270213032a7a3717031 1 7 (-31200358707072) box27686_22_gram1296 box27686_22_gram1297
private theorem box27686_22_gram1295_checked : box27686_22_gram1295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1291_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1295_run box27686_22_gram1295_left_eq box27686_22_gram1295_right_eq box27686_22_gram1296_checked box27686_22_gram1297_checked

def box27686_22_gram1291 : Tree 12 := .split 1 0x75a1 3 7 (107304197672051) box27686_22_gram1292 box27686_22_gram1295
private theorem box27686_22_gram1291_checked : box27686_22_gram1291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1290_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1291_run box27686_22_gram1291_left_eq box27686_22_gram1291_right_eq box27686_22_gram1292_checked box27686_22_gram1295_checked

private def box27686_22_gram1298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1290_right.bind (run row27686Orientation.signs 21 0x21a7a27121a7a27121a7a27140519541503191435371213084a743a732a7507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_22_gram1298_run0 : Option (Grid 12) := box27686_22_gram1298_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1298_run0_eq : (box27686_22_gram1290_right.bind (run row27686Orientation.signs 21 0x21a7a27121a7a27121a7a27140519541503191435371213084a743a732a7507387a175a154a1a471a371)) = box27686_22_gram1298_run0 := by decide +kernel

private theorem box27686_22_gram1298_run : box27686_22_gram1290_right.bind (run row27686Orientation.signs 21 0x21a7a27121a7a27121a7a27140519541503191435371213084a743a732a7507387a175a154a1a471a371) = box27686_22_gram1298_run0 :=
  box27686_22_gram1298_run0_eq

private def box27686_22_gram1298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1298_run0 0 0 3 7 (107304197672051) false).map Grid.toRows)
private def box27686_22_gram1298_left : Option (Grid 12) := box27686_22_gram1298_leftRows.map Grid.ofRows
private theorem box27686_22_gram1298_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1298_run0 0 0 3 7 (107304197672051) false = box27686_22_gram1298_left := by decide +kernel

private def box27686_22_gram1298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1298_run0 0 0 3 7 (107304197672051) true).map Grid.toRows)
private def box27686_22_gram1298_right : Option (Grid 12) := box27686_22_gram1298_rightRows.map Grid.ofRows
private theorem box27686_22_gram1298_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1298_run0 0 0 3 7 (107304197672051) true = box27686_22_gram1298_right := by decide +kernel

private def box27686_22_gram1299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1298_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762198406175762184a02130632021a7807376929672615252a1a27140519231503192a03270a9409740213032a787a35273a0739753a072a371537170313270))).map Grid.toRows)
private def box27686_22_gram1299_run0 : Option (Grid 12) := box27686_22_gram1299_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1299_run0_eq : (box27686_22_gram1298_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762198406175762184a02130632021a7807376929672615252a1a27140519231503192a03270a9409740213032a787a35273a0739753a072a371537170313270)) = box27686_22_gram1299_run0 := by decide +kernel

private def box27686_22_gram1299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1299_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967563758671))).map Grid.toRows)
private def box27686_22_gram1299_run32 : Option (Grid 12) := box27686_22_gram1299_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1299_run32_eq : (box27686_22_gram1299_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967563758671)) = box27686_22_gram1299_run32 := by decide +kernel

private theorem box27686_22_gram1299_run : box27686_22_gram1298_left.bind (run row27686Orientation.signs 39 0x63b996b8b39898b6967563758671762198406175762184a02130632021a7807376929672615252a1a27140519231503192a03270a9409740213032a787a35273a0739753a072a371537170313270) = box27686_22_gram1299_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b6967563758671762198406175762184a02130632021a7807376929672615252a1a27140519231503192a03270a9409740213032a787a35273a0739753a072a371537170313270 box27686_22_gram1299_run0_eq (box27686_22_gram1299_run32_eq)

def box27686_22_gram1299 : Tree 12 := .close 39 0x63b996b8b39898b6967563758671762198406175762184a02130632021a7807376929672615252a1a27140519231503192a03270a9409740213032a787a35273a0739753a072a371537170313270
private theorem box27686_22_gram1299_checked : box27686_22_gram1299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1298_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1299_run (by decide +kernel)

private def box27686_22_gram1300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1298_right.bind (run row27686Orientation.signs 32 0x762176802130321086b996b821a798b69675617598a387a386738073a3726352703252a1a271527195417621a3216321602198402130321021a7615252a1a271527184a0a94097402130632032a787a3a073807397539143a0726072a371537143717031))).map Grid.toRows)
private def box27686_22_gram1300_run0 : Option (Grid 12) := box27686_22_gram1300_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1300_run0_eq : (box27686_22_gram1298_right.bind (run row27686Orientation.signs 32 0x762176802130321086b996b821a798b69675617598a387a386738073a3726352703252a1a271527195417621a3216321602198402130321021a7615252a1a271527184a0a94097402130632032a787a3a073807397539143a0726072a371537143717031)) = box27686_22_gram1300_run0 := by decide +kernel

private def box27686_22_gram1300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1300_run0.bind (run row27686Orientation.signs 18 0x762176802130321086b996b821a798b69675617598a387a386738073a3726352703252a1))).map Grid.toRows)
private def box27686_22_gram1300_run32 : Option (Grid 12) := box27686_22_gram1300_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1300_run32_eq : (box27686_22_gram1300_run0.bind (run row27686Orientation.signs 18 0x762176802130321086b996b821a798b69675617598a387a386738073a3726352703252a1)) = box27686_22_gram1300_run32 := by decide +kernel

private theorem box27686_22_gram1300_run : box27686_22_gram1298_right.bind (run row27686Orientation.signs 50 0x762176802130321086b996b821a798b69675617598a387a386738073a3726352703252a1a271527195417621a3216321602198402130321021a7615252a1a271527184a0a94097402130632032a787a3a073807397539143a0726072a371537143717031) = box27686_22_gram1300_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x762176802130321086b996b821a798b69675617598a387a386738073a3726352703252a1a271527195417621a3216321602198402130321021a7615252a1a271527184a0a94097402130632032a787a3a073807397539143a0726072a371537143717031 box27686_22_gram1300_run0_eq (box27686_22_gram1300_run32_eq)

def box27686_22_gram1300 : Tree 12 := .close 50 0x762176802130321086b996b821a798b69675617598a387a386738073a3726352703252a1a271527195417621a3216321602198402130321021a7615252a1a271527184a0a94097402130632032a787a3a073807397539143a0726072a371537143717031
private theorem box27686_22_gram1300_checked : box27686_22_gram1300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1298_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1300_run (by decide +kernel)

def box27686_22_gram1298 : Tree 12 := .split 21 0x21a7a27121a7a27121a7a27140519541503191435371213084a743a732a7507387a175a154a1a471a371 3 7 (107304197672051) box27686_22_gram1299 box27686_22_gram1300
private theorem box27686_22_gram1298_checked : box27686_22_gram1298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1290_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1298_run box27686_22_gram1298_left_eq box27686_22_gram1298_right_eq box27686_22_gram1299_checked box27686_22_gram1300_checked

def box27686_22_gram1290 : Tree 12 := .split 5 0x3270a273547143717031 1 10 (105357406632722) box27686_22_gram1291 box27686_22_gram1298
private theorem box27686_22_gram1290_checked : box27686_22_gram1290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1276_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1290_run box27686_22_gram1290_left_eq box27686_22_gram1290_right_eq box27686_22_gram1291_checked box27686_22_gram1298_checked

def box27686_22_gram1276 : Tree 12 := .split 3 0x923032707031 1 7 (-36904747009045) box27686_22_gram1277 box27686_22_gram1290
theorem box27686_22_gram1276_checked : box27686_22_gram1276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1248_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1276_run box27686_22_gram1276_left_eq box27686_22_gram1276_right_eq box27686_22_gram1277_checked box27686_22_gram1290_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
