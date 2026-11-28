module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_21_gram276_run : box27686_21_gram275_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram275_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram275_left

private def box27686_21_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram275_left 0 0 3 7 (-5726427362695) false).map Grid.toRows)
private def box27686_21_gram276_left : Option (Grid 12) := box27686_21_gram276_leftRows.map Grid.ofRows
private theorem box27686_21_gram276_left_eq : splitChild? row27686Orientation.signs box27686_21_gram275_left 0 0 3 7 (-5726427362695) false = box27686_21_gram276_left := by decide +kernel

private def box27686_21_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram275_left 0 0 3 7 (-5726427362695) true).map Grid.toRows)
private def box27686_21_gram276_right : Option (Grid 12) := box27686_21_gram276_rightRows.map Grid.ofRows
private theorem box27686_21_gram276_right_eq : splitChild? row27686Orientation.signs box27686_21_gram275_left 0 0 3 7 (-5726427362695) true = box27686_21_gram276_right := by decide +kernel

private theorem box27686_21_gram277_run : box27686_21_gram276_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram276_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram276_left

private def box27686_21_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram276_left 0 0 1 7 (-93538505663266) false).map Grid.toRows)
private def box27686_21_gram277_left : Option (Grid 12) := box27686_21_gram277_leftRows.map Grid.ofRows
private theorem box27686_21_gram277_left_eq : splitChild? row27686Orientation.signs box27686_21_gram276_left 0 0 1 7 (-93538505663266) false = box27686_21_gram277_left := by decide +kernel

private def box27686_21_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram276_left 0 0 1 7 (-93538505663266) true).map Grid.toRows)
private def box27686_21_gram277_right : Option (Grid 12) := box27686_21_gram277_rightRows.map Grid.ofRows
private theorem box27686_21_gram277_right_eq : splitChild? row27686Orientation.signs box27686_21_gram276_left 0 0 1 7 (-93538505663266) true = box27686_21_gram277_right := by decide +kernel

private def box27686_21_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram277_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_21_gram278_run0 : Option (Grid 12) := box27686_21_gram278_run0Rows.map Grid.ofRows
private theorem box27686_21_gram278_run0_eq : (box27686_21_gram277_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_21_gram278_run0 := by decide +kernel

private theorem box27686_21_gram278_run : box27686_21_gram277_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_21_gram278_run0 :=
  box27686_21_gram278_run0_eq

private def box27686_21_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram278_run0 0 0 1 10 (47813236682661) false).map Grid.toRows)
private def box27686_21_gram278_left : Option (Grid 12) := box27686_21_gram278_leftRows.map Grid.ofRows
private theorem box27686_21_gram278_left_eq : splitChild? row27686Orientation.signs box27686_21_gram278_run0 0 0 1 10 (47813236682661) false = box27686_21_gram278_left := by decide +kernel

private def box27686_21_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram278_run0 0 0 1 10 (47813236682661) true).map Grid.toRows)
private def box27686_21_gram278_right : Option (Grid 12) := box27686_21_gram278_rightRows.map Grid.ofRows
private theorem box27686_21_gram278_right_eq : splitChild? row27686Orientation.signs box27686_21_gram278_run0 0 0 1 10 (47813236682661) true = box27686_21_gram278_right := by decide +kernel

private def box27686_21_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram278_left.bind (run row27686Orientation.signs 17 0x8741849098109174849397838173807387a1983084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_21_gram279_run0 : Option (Grid 12) := box27686_21_gram279_run0Rows.map Grid.ofRows
private theorem box27686_21_gram279_run0_eq : (box27686_21_gram278_left.bind (run row27686Orientation.signs 17 0x8741849098109174849397838173807387a1983084a78173807387a187a3a471a371)) = box27686_21_gram279_run0 := by decide +kernel

private theorem box27686_21_gram279_run : box27686_21_gram278_left.bind (run row27686Orientation.signs 17 0x8741849098109174849397838173807387a1983084a78173807387a187a3a471a371) = box27686_21_gram279_run0 :=
  box27686_21_gram279_run0_eq

def box27686_21_gram279 : Tree 12 := .close 17 0x8741849098109174849397838173807387a1983084a78173807387a187a3a471a371
private theorem box27686_21_gram279_checked : box27686_21_gram279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram278_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram279_run (by decide +kernel)

private def box27686_21_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram278_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_21_gram280_run0 : Option (Grid 12) := box27686_21_gram280_run0Rows.map Grid.ofRows
private theorem box27686_21_gram280_run0_eq : (box27686_21_gram278_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371)) = box27686_21_gram280_run0 := by decide +kernel

private theorem box27686_21_gram280_run : box27686_21_gram278_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371) = box27686_21_gram280_run0 :=
  box27686_21_gram280_run0_eq

def box27686_21_gram280 : Tree 12 := .close 13 0x8174849398108073914387a14371437587a375a154a1a471a371
private theorem box27686_21_gram280_checked : box27686_21_gram280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram278_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram280_run (by decide +kernel)

def box27686_21_gram278 : Tree 12 := .split 1 0x7031 1 10 (47813236682661) box27686_21_gram279 box27686_21_gram280
private theorem box27686_21_gram278_checked : box27686_21_gram278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram277_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram278_run box27686_21_gram278_left_eq box27686_21_gram278_right_eq box27686_21_gram279_checked box27686_21_gram280_checked

private def box27686_21_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram277_right.bind (run row27686Orientation.signs 28 0xa18771848174849387a143718741718481748493984098108073914387a184714371817387a14381847184a7817387a187a3a471a3717031))).map Grid.toRows)
private def box27686_21_gram281_run0 : Option (Grid 12) := box27686_21_gram281_run0Rows.map Grid.ofRows
private theorem box27686_21_gram281_run0_eq : (box27686_21_gram277_right.bind (run row27686Orientation.signs 28 0xa18771848174849387a143718741718481748493984098108073914387a184714371817387a14381847184a7817387a187a3a471a3717031)) = box27686_21_gram281_run0 := by decide +kernel

private theorem box27686_21_gram281_run : box27686_21_gram277_right.bind (run row27686Orientation.signs 28 0xa18771848174849387a143718741718481748493984098108073914387a184714371817387a14381847184a7817387a187a3a471a3717031) = box27686_21_gram281_run0 :=
  box27686_21_gram281_run0_eq

def box27686_21_gram281 : Tree 12 := .close 28 0xa18771848174849387a143718741718481748493984098108073914387a184714371817387a14381847184a7817387a187a3a471a3717031
private theorem box27686_21_gram281_checked : box27686_21_gram281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram277_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram281_run (by decide +kernel)

def box27686_21_gram277 : Tree 12 := .split 0 0x0 1 7 (-93538505663266) box27686_21_gram278 box27686_21_gram281
private theorem box27686_21_gram277_checked : box27686_21_gram277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram276_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram277_run box27686_21_gram277_left_eq box27686_21_gram277_right_eq box27686_21_gram278_checked box27686_21_gram281_checked

private theorem box27686_21_gram282_run : box27686_21_gram276_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram276_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram276_right

private def box27686_21_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram276_right 0 0 1 7 (-93538505663266) false).map Grid.toRows)
private def box27686_21_gram282_left : Option (Grid 12) := box27686_21_gram282_leftRows.map Grid.ofRows
private theorem box27686_21_gram282_left_eq : splitChild? row27686Orientation.signs box27686_21_gram276_right 0 0 1 7 (-93538505663266) false = box27686_21_gram282_left := by decide +kernel

private def box27686_21_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram276_right 0 0 1 7 (-93538505663266) true).map Grid.toRows)
private def box27686_21_gram282_right : Option (Grid 12) := box27686_21_gram282_rightRows.map Grid.ofRows
private theorem box27686_21_gram282_right_eq : splitChild? row27686Orientation.signs box27686_21_gram276_right 0 0 1 7 (-93538505663266) true = box27686_21_gram282_right := by decide +kernel

private def box27686_21_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram282_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_21_gram283_run0 : Option (Grid 12) := box27686_21_gram283_run0Rows.map Grid.ofRows
private theorem box27686_21_gram283_run0_eq : (box27686_21_gram282_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_21_gram283_run0 := by decide +kernel

private theorem box27686_21_gram283_run : box27686_21_gram282_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_21_gram283_run0 :=
  box27686_21_gram283_run0_eq

private def box27686_21_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram283_run0 0 0 1 10 (47813236682661) false).map Grid.toRows)
private def box27686_21_gram283_left : Option (Grid 12) := box27686_21_gram283_leftRows.map Grid.ofRows
private theorem box27686_21_gram283_left_eq : splitChild? row27686Orientation.signs box27686_21_gram283_run0 0 0 1 10 (47813236682661) false = box27686_21_gram283_left := by decide +kernel

private def box27686_21_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram283_run0 0 0 1 10 (47813236682661) true).map Grid.toRows)
private def box27686_21_gram283_right : Option (Grid 12) := box27686_21_gram283_rightRows.map Grid.ofRows
private theorem box27686_21_gram283_right_eq : splitChild? row27686Orientation.signs box27686_21_gram283_run0 0 0 1 10 (47813236682661) true = box27686_21_gram283_right := by decide +kernel

private def box27686_21_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram283_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_21_gram284_run0 : Option (Grid 12) := box27686_21_gram284_run0Rows.map Grid.ofRows
private theorem box27686_21_gram284_run0_eq : (box27686_21_gram283_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_21_gram284_run0 := by decide +kernel

private theorem box27686_21_gram284_run : box27686_21_gram283_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_21_gram284_run0 :=
  box27686_21_gram284_run0_eq

private def box27686_21_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram284_run0 0 0 3 7 (6139022941609) false).map Grid.toRows)
private def box27686_21_gram284_left : Option (Grid 12) := box27686_21_gram284_leftRows.map Grid.ofRows
private theorem box27686_21_gram284_left_eq : splitChild? row27686Orientation.signs box27686_21_gram284_run0 0 0 3 7 (6139022941609) false = box27686_21_gram284_left := by decide +kernel

private def box27686_21_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram284_run0 0 0 3 7 (6139022941609) true).map Grid.toRows)
private def box27686_21_gram284_right : Option (Grid 12) := box27686_21_gram284_rightRows.map Grid.ofRows
private theorem box27686_21_gram284_right_eq : splitChild? row27686Orientation.signs box27686_21_gram284_run0 0 0 3 7 (6139022941609) true = box27686_21_gram284_right := by decide +kernel

private def box27686_21_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram284_left.bind (run row27686Orientation.signs 12 0x91749783917387a1978098308173807387a187a3a3717031))).map Grid.toRows)
private def box27686_21_gram285_run0 : Option (Grid 12) := box27686_21_gram285_run0Rows.map Grid.ofRows
private theorem box27686_21_gram285_run0_eq : (box27686_21_gram284_left.bind (run row27686Orientation.signs 12 0x91749783917387a1978098308173807387a187a3a3717031)) = box27686_21_gram285_run0 := by decide +kernel

private theorem box27686_21_gram285_run : box27686_21_gram284_left.bind (run row27686Orientation.signs 12 0x91749783917387a1978098308173807387a187a3a3717031) = box27686_21_gram285_run0 :=
  box27686_21_gram285_run0_eq

def box27686_21_gram285 : Tree 12 := .close 12 0x91749783917387a1978098308173807387a187a3a3717031
private theorem box27686_21_gram285_checked : box27686_21_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram284_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram285_run (by decide +kernel)

private def box27686_21_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram284_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371))).map Grid.toRows)
private def box27686_21_gram286_run0 : Option (Grid 12) := box27686_21_gram286_run0Rows.map Grid.ofRows
private theorem box27686_21_gram286_run0_eq : (box27686_21_gram284_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371)) = box27686_21_gram286_run0 := by decide +kernel

private theorem box27686_21_gram286_run : box27686_21_gram284_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371) = box27686_21_gram286_run0 :=
  box27686_21_gram286_run0_eq

def box27686_21_gram286 : Tree 12 := .close 9 0x874184909840983084a7807387a187a3a371
private theorem box27686_21_gram286_checked : box27686_21_gram286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram284_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram286_run (by decide +kernel)

def box27686_21_gram284 : Tree 12 := .split 1 0xa471 3 7 (6139022941609) box27686_21_gram285 box27686_21_gram286
private theorem box27686_21_gram284_checked : box27686_21_gram284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram283_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram284_run box27686_21_gram284_left_eq box27686_21_gram284_right_eq box27686_21_gram285_checked box27686_21_gram286_checked

private def box27686_21_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram283_right.bind (run row27686Orientation.signs 18 0x81748493987387a197419180981081738073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_21_gram287_run0 : Option (Grid 12) := box27686_21_gram287_run0Rows.map Grid.ofRows
private theorem box27686_21_gram287_run0_eq : (box27686_21_gram283_right.bind (run row27686Orientation.signs 18 0x81748493987387a197419180981081738073914387a14371437587a375a154a1a471a371)) = box27686_21_gram287_run0 := by decide +kernel

private theorem box27686_21_gram287_run : box27686_21_gram283_right.bind (run row27686Orientation.signs 18 0x81748493987387a197419180981081738073914387a14371437587a375a154a1a471a371) = box27686_21_gram287_run0 :=
  box27686_21_gram287_run0_eq

def box27686_21_gram287 : Tree 12 := .close 18 0x81748493987387a197419180981081738073914387a14371437587a375a154a1a471a371
private theorem box27686_21_gram287_checked : box27686_21_gram287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram283_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram287_run (by decide +kernel)

def box27686_21_gram283 : Tree 12 := .split 2 0x84717031 1 10 (47813236682661) box27686_21_gram284 box27686_21_gram287
private theorem box27686_21_gram283_checked : box27686_21_gram283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram282_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram283_run box27686_21_gram283_left_eq box27686_21_gram283_right_eq box27686_21_gram284_checked box27686_21_gram287_checked

private def box27686_21_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram282_right.bind (run row27686Orientation.signs 4 0x87a38471a3717031))).map Grid.toRows)
private def box27686_21_gram288_run0 : Option (Grid 12) := box27686_21_gram288_run0Rows.map Grid.ofRows
private theorem box27686_21_gram288_run0_eq : (box27686_21_gram282_right.bind (run row27686Orientation.signs 4 0x87a38471a3717031)) = box27686_21_gram288_run0 := by decide +kernel

private theorem box27686_21_gram288_run : box27686_21_gram282_right.bind (run row27686Orientation.signs 4 0x87a38471a3717031) = box27686_21_gram288_run0 :=
  box27686_21_gram288_run0_eq

private def box27686_21_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram288_run0 0 0 1 10 (47813236682661) false).map Grid.toRows)
private def box27686_21_gram288_left : Option (Grid 12) := box27686_21_gram288_leftRows.map Grid.ofRows
private theorem box27686_21_gram288_left_eq : splitChild? row27686Orientation.signs box27686_21_gram288_run0 0 0 1 10 (47813236682661) false = box27686_21_gram288_left := by decide +kernel

private def box27686_21_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram288_run0 0 0 1 10 (47813236682661) true).map Grid.toRows)
private def box27686_21_gram288_right : Option (Grid 12) := box27686_21_gram288_rightRows.map Grid.ofRows
private theorem box27686_21_gram288_right_eq : splitChild? row27686Orientation.signs box27686_21_gram288_run0 0 0 1 10 (47813236682661) true = box27686_21_gram288_right := by decide +kernel

private def box27686_21_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram288_left.bind (run row27686Orientation.signs 14 0x9810809491749783807387a184719840983084a78173807387a1a471))).map Grid.toRows)
private def box27686_21_gram289_run0 : Option (Grid 12) := box27686_21_gram289_run0Rows.map Grid.ofRows
private theorem box27686_21_gram289_run0_eq : (box27686_21_gram288_left.bind (run row27686Orientation.signs 14 0x9810809491749783807387a184719840983084a78173807387a1a471)) = box27686_21_gram289_run0 := by decide +kernel

private theorem box27686_21_gram289_run : box27686_21_gram288_left.bind (run row27686Orientation.signs 14 0x9810809491749783807387a184719840983084a78173807387a1a471) = box27686_21_gram289_run0 :=
  box27686_21_gram289_run0_eq

def box27686_21_gram289 : Tree 12 := .close 14 0x9810809491749783807387a184719840983084a78173807387a1a471
private theorem box27686_21_gram289_checked : box27686_21_gram289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram288_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram289_run (by decide +kernel)

private def box27686_21_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram288_right.bind (run row27686Orientation.signs 19 0xa981a971973181909180981091749783807387a1974191809840983084a78173807387a1a471))).map Grid.toRows)
private def box27686_21_gram290_run0 : Option (Grid 12) := box27686_21_gram290_run0Rows.map Grid.ofRows
private theorem box27686_21_gram290_run0_eq : (box27686_21_gram288_right.bind (run row27686Orientation.signs 19 0xa981a971973181909180981091749783807387a1974191809840983084a78173807387a1a471)) = box27686_21_gram290_run0 := by decide +kernel

private theorem box27686_21_gram290_run : box27686_21_gram288_right.bind (run row27686Orientation.signs 19 0xa981a971973181909180981091749783807387a1974191809840983084a78173807387a1a471) = box27686_21_gram290_run0 :=
  box27686_21_gram290_run0_eq

def box27686_21_gram290 : Tree 12 := .close 19 0xa981a971973181909180981091749783807387a1974191809840983084a78173807387a1a471
private theorem box27686_21_gram290_checked : box27686_21_gram290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram288_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram290_run (by decide +kernel)

def box27686_21_gram288 : Tree 12 := .split 4 0x87a38471a3717031 1 10 (47813236682661) box27686_21_gram289 box27686_21_gram290
private theorem box27686_21_gram288_checked : box27686_21_gram288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram282_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram288_run box27686_21_gram288_left_eq box27686_21_gram288_right_eq box27686_21_gram289_checked box27686_21_gram290_checked

def box27686_21_gram282 : Tree 12 := .split 0 0x0 1 7 (-93538505663266) box27686_21_gram283 box27686_21_gram288
private theorem box27686_21_gram282_checked : box27686_21_gram282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram276_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram282_run box27686_21_gram282_left_eq box27686_21_gram282_right_eq box27686_21_gram283_checked box27686_21_gram288_checked

def box27686_21_gram276 : Tree 12 := .split 0 0x0 3 7 (-5726427362695) box27686_21_gram277 box27686_21_gram282
theorem box27686_21_gram276_checked : box27686_21_gram276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram275_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram276_run box27686_21_gram276_left_eq box27686_21_gram276_right_eq box27686_21_gram277_checked box27686_21_gram282_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
