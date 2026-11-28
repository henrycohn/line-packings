module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

/-! # Gram checks for row 30328 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_14_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram109_right.bind (run row30328Orientation.signs 3 0x65b775a665a7))).map Grid.toRows)
private def box30328_14_gram297_run0 : Option (Grid 12) := box30328_14_gram297_run0Rows.map Grid.ofRows
private theorem box30328_14_gram297_run0_eq : (box30328_14_gram109_right.bind (run row30328Orientation.signs 3 0x65b775a665a7)) = box30328_14_gram297_run0 := by decide +kernel

private theorem box30328_14_gram297_run : box30328_14_gram109_right.bind (run row30328Orientation.signs 3 0x65b775a665a7) = box30328_14_gram297_run0 :=
  box30328_14_gram297_run0_eq

private def box30328_14_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram297_run0 0 0 0 5 (160205639698576) false).map Grid.toRows)
private def box30328_14_gram297_left : Option (Grid 12) := box30328_14_gram297_leftRows.map Grid.ofRows
private theorem box30328_14_gram297_left_eq : splitChild? row30328Orientation.signs box30328_14_gram297_run0 0 0 0 5 (160205639698576) false = box30328_14_gram297_left := by decide +kernel

private def box30328_14_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram297_run0 0 0 0 5 (160205639698576) true).map Grid.toRows)
private def box30328_14_gram297_right : Option (Grid 12) := box30328_14_gram297_rightRows.map Grid.ofRows
private theorem box30328_14_gram297_right_eq : splitChild? row30328Orientation.signs box30328_14_gram297_run0 0 0 0 5 (160205639698576) true = box30328_14_gram297_right := by decide +kernel

private def box30328_14_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram297_left.bind (run row30328Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box30328_14_gram298_run0 : Option (Grid 12) := box30328_14_gram298_run0Rows.map Grid.ofRows
private theorem box30328_14_gram298_run0_eq : (box30328_14_gram297_left.bind (run row30328Orientation.signs 2 0x60522150)) = box30328_14_gram298_run0 := by decide +kernel

private theorem box30328_14_gram298_run : box30328_14_gram297_left.bind (run row30328Orientation.signs 2 0x60522150) = box30328_14_gram298_run0 :=
  box30328_14_gram298_run0_eq

private def box30328_14_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram298_run0 0 0 0 7 (67671052081285) false).map Grid.toRows)
private def box30328_14_gram298_left : Option (Grid 12) := box30328_14_gram298_leftRows.map Grid.ofRows
private theorem box30328_14_gram298_left_eq : splitChild? row30328Orientation.signs box30328_14_gram298_run0 0 0 0 7 (67671052081285) false = box30328_14_gram298_left := by decide +kernel

private def box30328_14_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram298_run0 0 0 0 7 (67671052081285) true).map Grid.toRows)
private def box30328_14_gram298_right : Option (Grid 12) := box30328_14_gram298_rightRows.map Grid.ofRows
private theorem box30328_14_gram298_right_eq : splitChild? row30328Orientation.signs box30328_14_gram298_run0 0 0 0 7 (67671052081285) true = box30328_14_gram298_right := by decide +kernel

private def box30328_14_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram298_left.bind (run row30328Orientation.signs 1 0x7650))).map Grid.toRows)
private def box30328_14_gram299_run0 : Option (Grid 12) := box30328_14_gram299_run0Rows.map Grid.ofRows
private theorem box30328_14_gram299_run0_eq : (box30328_14_gram298_left.bind (run row30328Orientation.signs 1 0x7650)) = box30328_14_gram299_run0 := by decide +kernel

private theorem box30328_14_gram299_run : box30328_14_gram298_left.bind (run row30328Orientation.signs 1 0x7650) = box30328_14_gram299_run0 :=
  box30328_14_gram299_run0_eq

def box30328_14_gram299 : Tree 12 := .close 1 0x7650
private theorem box30328_14_gram299_checked : box30328_14_gram299.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram298_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram299_run (by decide +kernel)

private def box30328_14_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram298_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_14_gram300_run0 : Option (Grid 12) := box30328_14_gram300_run0Rows.map Grid.ofRows
private theorem box30328_14_gram300_run0_eq : (box30328_14_gram298_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_14_gram300_run0 := by decide +kernel

private theorem box30328_14_gram300_run : box30328_14_gram298_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_14_gram300_run0 :=
  box30328_14_gram300_run0_eq

private def box30328_14_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram300_run0 0 0 5 7 (-79312008655667) false).map Grid.toRows)
private def box30328_14_gram300_left : Option (Grid 12) := box30328_14_gram300_leftRows.map Grid.ofRows
private theorem box30328_14_gram300_left_eq : splitChild? row30328Orientation.signs box30328_14_gram300_run0 0 0 5 7 (-79312008655667) false = box30328_14_gram300_left := by decide +kernel

private def box30328_14_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram300_run0 0 0 5 7 (-79312008655667) true).map Grid.toRows)
private def box30328_14_gram300_right : Option (Grid 12) := box30328_14_gram300_rightRows.map Grid.ofRows
private theorem box30328_14_gram300_right_eq : splitChild? row30328Orientation.signs box30328_14_gram300_run0 0 0 5 7 (-79312008655667) true = box30328_14_gram300_right := by decide +kernel

private def box30328_14_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram300_left.bind (run row30328Orientation.signs 18 0x70656572765272a06570a051a120a076a6b5a0626052657072b5605265b7b2a6a6b5ba75))).map Grid.toRows)
private def box30328_14_gram301_run0 : Option (Grid 12) := box30328_14_gram301_run0Rows.map Grid.ofRows
private theorem box30328_14_gram301_run0_eq : (box30328_14_gram300_left.bind (run row30328Orientation.signs 18 0x70656572765272a06570a051a120a076a6b5a0626052657072b5605265b7b2a6a6b5ba75)) = box30328_14_gram301_run0 := by decide +kernel

private theorem box30328_14_gram301_run : box30328_14_gram300_left.bind (run row30328Orientation.signs 18 0x70656572765272a06570a051a120a076a6b5a0626052657072b5605265b7b2a6a6b5ba75) = box30328_14_gram301_run0 :=
  box30328_14_gram301_run0_eq

def box30328_14_gram301 : Tree 12 := .close 18 0x70656572765272a06570a051a120a076a6b5a0626052657072b5605265b7b2a6a6b5ba75
private theorem box30328_14_gram301_checked : box30328_14_gram301.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram300_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram301_run (by decide +kernel)

private def box30328_14_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram300_right.bind (run row30328Orientation.signs 4 0x7065605265707650))).map Grid.toRows)
private def box30328_14_gram302_run0 : Option (Grid 12) := box30328_14_gram302_run0Rows.map Grid.ofRows
private theorem box30328_14_gram302_run0_eq : (box30328_14_gram300_right.bind (run row30328Orientation.signs 4 0x7065605265707650)) = box30328_14_gram302_run0 := by decide +kernel

private theorem box30328_14_gram302_run : box30328_14_gram300_right.bind (run row30328Orientation.signs 4 0x7065605265707650) = box30328_14_gram302_run0 :=
  box30328_14_gram302_run0_eq

def box30328_14_gram302 : Tree 12 := .close 4 0x7065605265707650
private theorem box30328_14_gram302_checked : box30328_14_gram302.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram300_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram302_run (by decide +kernel)

def box30328_14_gram300 : Tree 12 := .split 1 0xa073 5 7 (-79312008655667) box30328_14_gram301 box30328_14_gram302
private theorem box30328_14_gram300_checked : box30328_14_gram300.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram298_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram300_run box30328_14_gram300_left_eq box30328_14_gram300_right_eq box30328_14_gram301_checked box30328_14_gram302_checked

def box30328_14_gram298 : Tree 12 := .split 2 0x60522150 0 7 (67671052081285) box30328_14_gram299 box30328_14_gram300
private theorem box30328_14_gram298_checked : box30328_14_gram298.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram297_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram298_run box30328_14_gram298_left_eq box30328_14_gram298_right_eq box30328_14_gram299_checked box30328_14_gram300_checked

private def box30328_14_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram297_right.bind (run row30328Orientation.signs 2 0xa0526052))).map Grid.toRows)
private def box30328_14_gram303_run0 : Option (Grid 12) := box30328_14_gram303_run0Rows.map Grid.ofRows
private theorem box30328_14_gram303_run0_eq : (box30328_14_gram297_right.bind (run row30328Orientation.signs 2 0xa0526052)) = box30328_14_gram303_run0 := by decide +kernel

private theorem box30328_14_gram303_run : box30328_14_gram297_right.bind (run row30328Orientation.signs 2 0xa0526052) = box30328_14_gram303_run0 :=
  box30328_14_gram303_run0_eq

private def box30328_14_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram303_run0 0 0 0 7 (67499614214712) false).map Grid.toRows)
private def box30328_14_gram303_left : Option (Grid 12) := box30328_14_gram303_leftRows.map Grid.ofRows
private theorem box30328_14_gram303_left_eq : splitChild? row30328Orientation.signs box30328_14_gram303_run0 0 0 0 7 (67499614214712) false = box30328_14_gram303_left := by decide +kernel

private def box30328_14_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram303_run0 0 0 0 7 (67499614214712) true).map Grid.toRows)
private def box30328_14_gram303_right : Option (Grid 12) := box30328_14_gram303_rightRows.map Grid.ofRows
private theorem box30328_14_gram303_right_eq : splitChild? row30328Orientation.signs box30328_14_gram303_run0 0 0 0 7 (67499614214712) true = box30328_14_gram303_right := by decide +kernel

private theorem box30328_14_gram304_run : box30328_14_gram303_left.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram303_left :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram303_left

private def box30328_14_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram303_left 0 0 5 7 (-79312008655667) false).map Grid.toRows)
private def box30328_14_gram304_left : Option (Grid 12) := box30328_14_gram304_leftRows.map Grid.ofRows
private theorem box30328_14_gram304_left_eq : splitChild? row30328Orientation.signs box30328_14_gram303_left 0 0 5 7 (-79312008655667) false = box30328_14_gram304_left := by decide +kernel

private def box30328_14_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram303_left 0 0 5 7 (-79312008655667) true).map Grid.toRows)
private def box30328_14_gram304_right : Option (Grid 12) := box30328_14_gram304_rightRows.map Grid.ofRows
private theorem box30328_14_gram304_right_eq : splitChild? row30328Orientation.signs box30328_14_gram303_left 0 0 5 7 (-79312008655667) true = box30328_14_gram304_right := by decide +kernel

private def box30328_14_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram304_left.bind (run row30328Orientation.signs 16 0x60526570652072b5605265706520b2a660526570605265706052a6b765b7ba75))).map Grid.toRows)
private def box30328_14_gram305_run0 : Option (Grid 12) := box30328_14_gram305_run0Rows.map Grid.ofRows
private theorem box30328_14_gram305_run0_eq : (box30328_14_gram304_left.bind (run row30328Orientation.signs 16 0x60526570652072b5605265706520b2a660526570605265706052a6b765b7ba75)) = box30328_14_gram305_run0 := by decide +kernel

private theorem box30328_14_gram305_run : box30328_14_gram304_left.bind (run row30328Orientation.signs 16 0x60526570652072b5605265706520b2a660526570605265706052a6b765b7ba75) = box30328_14_gram305_run0 :=
  box30328_14_gram305_run0_eq

private def box30328_14_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram305_run0 0 0 0 5 (183382146069542) false).map Grid.toRows)
private def box30328_14_gram305_left : Option (Grid 12) := box30328_14_gram305_leftRows.map Grid.ofRows
private theorem box30328_14_gram305_left_eq : splitChild? row30328Orientation.signs box30328_14_gram305_run0 0 0 0 5 (183382146069542) false = box30328_14_gram305_left := by decide +kernel

private def box30328_14_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram305_run0 0 0 0 5 (183382146069542) true).map Grid.toRows)
private def box30328_14_gram305_right : Option (Grid 12) := box30328_14_gram305_rightRows.map Grid.ofRows
private theorem box30328_14_gram305_right_eq : splitChild? row30328Orientation.signs box30328_14_gram305_run0 0 0 0 5 (183382146069542) true = box30328_14_gram305_right := by decide +kernel

private def box30328_14_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram305_left.bind (run row30328Orientation.signs 6 0x706550626570756076506520))).map Grid.toRows)
private def box30328_14_gram306_run0 : Option (Grid 12) := box30328_14_gram306_run0Rows.map Grid.ofRows
private theorem box30328_14_gram306_run0_eq : (box30328_14_gram305_left.bind (run row30328Orientation.signs 6 0x706550626570756076506520)) = box30328_14_gram306_run0 := by decide +kernel

private theorem box30328_14_gram306_run : box30328_14_gram305_left.bind (run row30328Orientation.signs 6 0x706550626570756076506520) = box30328_14_gram306_run0 :=
  box30328_14_gram306_run0_eq

def box30328_14_gram306 : Tree 12 := .close 6 0x706550626570756076506520
private theorem box30328_14_gram306_checked : box30328_14_gram306.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram305_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram306_run (by decide +kernel)

private def box30328_14_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram305_right.bind (run row30328Orientation.signs 24 0x2075706565725072756272a0a05172507265a1657065657061707560652071206120a076a6b571a5a152605221506520))).map Grid.toRows)
private def box30328_14_gram307_run0 : Option (Grid 12) := box30328_14_gram307_run0Rows.map Grid.ofRows
private theorem box30328_14_gram307_run0_eq : (box30328_14_gram305_right.bind (run row30328Orientation.signs 24 0x2075706565725072756272a0a05172507265a1657065657061707560652071206120a076a6b571a5a152605221506520)) = box30328_14_gram307_run0 := by decide +kernel

private theorem box30328_14_gram307_run : box30328_14_gram305_right.bind (run row30328Orientation.signs 24 0x2075706565725072756272a0a05172507265a1657065657061707560652071206120a076a6b571a5a152605221506520) = box30328_14_gram307_run0 :=
  box30328_14_gram307_run0_eq

def box30328_14_gram307 : Tree 12 := .close 24 0x2075706565725072756272a0a05172507265a1657065657061707560652071206120a076a6b571a5a152605221506520
private theorem box30328_14_gram307_checked : box30328_14_gram307.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram305_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram307_run (by decide +kernel)

def box30328_14_gram305 : Tree 12 := .split 16 0x60526570652072b5605265706520b2a660526570605265706052a6b765b7ba75 0 5 (183382146069542) box30328_14_gram306 box30328_14_gram307
private theorem box30328_14_gram305_checked : box30328_14_gram305.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram304_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram305_run box30328_14_gram305_left_eq box30328_14_gram305_right_eq box30328_14_gram306_checked box30328_14_gram307_checked

private def box30328_14_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram304_right.bind (run row30328Orientation.signs 3 0x706550626570))).map Grid.toRows)
private def box30328_14_gram308_run0 : Option (Grid 12) := box30328_14_gram308_run0Rows.map Grid.ofRows
private theorem box30328_14_gram308_run0_eq : (box30328_14_gram304_right.bind (run row30328Orientation.signs 3 0x706550626570)) = box30328_14_gram308_run0 := by decide +kernel

private theorem box30328_14_gram308_run : box30328_14_gram304_right.bind (run row30328Orientation.signs 3 0x706550626570) = box30328_14_gram308_run0 :=
  box30328_14_gram308_run0_eq

def box30328_14_gram308 : Tree 12 := .close 3 0x706550626570
private theorem box30328_14_gram308_checked : box30328_14_gram308.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram304_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram308_run (by decide +kernel)

def box30328_14_gram304 : Tree 12 := .split 0 0x0 5 7 (-79312008655667) box30328_14_gram305 box30328_14_gram308
private theorem box30328_14_gram304_checked : box30328_14_gram304.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram303_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram304_run box30328_14_gram304_left_eq box30328_14_gram304_right_eq box30328_14_gram305_checked box30328_14_gram308_checked

private def box30328_14_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram303_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_14_gram309_run0 : Option (Grid 12) := box30328_14_gram309_run0Rows.map Grid.ofRows
private theorem box30328_14_gram309_run0_eq : (box30328_14_gram303_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_14_gram309_run0 := by decide +kernel

private theorem box30328_14_gram309_run : box30328_14_gram303_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_14_gram309_run0 :=
  box30328_14_gram309_run0_eq

private def box30328_14_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram309_run0 0 0 5 7 (-79312008655667) false).map Grid.toRows)
private def box30328_14_gram309_left : Option (Grid 12) := box30328_14_gram309_leftRows.map Grid.ofRows
private theorem box30328_14_gram309_left_eq : splitChild? row30328Orientation.signs box30328_14_gram309_run0 0 0 5 7 (-79312008655667) false = box30328_14_gram309_left := by decide +kernel

private def box30328_14_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram309_run0 0 0 5 7 (-79312008655667) true).map Grid.toRows)
private def box30328_14_gram309_right : Option (Grid 12) := box30328_14_gram309_rightRows.map Grid.ofRows
private theorem box30328_14_gram309_right_eq : splitChild? row30328Orientation.signs box30328_14_gram309_run0 0 0 5 7 (-79312008655667) true = box30328_14_gram309_right := by decide +kernel

private def box30328_14_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram309_left.bind (run row30328Orientation.signs 6 0x72b5b2a6a6b765b787b5ba75))).map Grid.toRows)
private def box30328_14_gram310_run0 : Option (Grid 12) := box30328_14_gram310_run0Rows.map Grid.ofRows
private theorem box30328_14_gram310_run0_eq : (box30328_14_gram309_left.bind (run row30328Orientation.signs 6 0x72b5b2a6a6b765b787b5ba75)) = box30328_14_gram310_run0 := by decide +kernel

private theorem box30328_14_gram310_run : box30328_14_gram309_left.bind (run row30328Orientation.signs 6 0x72b5b2a6a6b765b787b5ba75) = box30328_14_gram310_run0 :=
  box30328_14_gram310_run0_eq

private def box30328_14_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram310_run0 0 0 0 5 (183382146069542) false).map Grid.toRows)
private def box30328_14_gram310_left : Option (Grid 12) := box30328_14_gram310_leftRows.map Grid.ofRows
private theorem box30328_14_gram310_left_eq : splitChild? row30328Orientation.signs box30328_14_gram310_run0 0 0 0 5 (183382146069542) false = box30328_14_gram310_left := by decide +kernel

private def box30328_14_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram310_run0 0 0 0 5 (183382146069542) true).map Grid.toRows)
private def box30328_14_gram310_right : Option (Grid 12) := box30328_14_gram310_rightRows.map Grid.ofRows
private theorem box30328_14_gram310_right_eq : splitChild? row30328Orientation.signs box30328_14_gram310_run0 0 0 0 5 (183382146069542) true = box30328_14_gram310_right := by decide +kernel

private def box30328_14_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram310_left.bind (run row30328Orientation.signs 3 0xb05260522150))).map Grid.toRows)
private def box30328_14_gram311_run0 : Option (Grid 12) := box30328_14_gram311_run0Rows.map Grid.ofRows
private theorem box30328_14_gram311_run0_eq : (box30328_14_gram310_left.bind (run row30328Orientation.signs 3 0xb05260522150)) = box30328_14_gram311_run0 := by decide +kernel

private theorem box30328_14_gram311_run : box30328_14_gram310_left.bind (run row30328Orientation.signs 3 0xb05260522150) = box30328_14_gram311_run0 :=
  box30328_14_gram311_run0_eq

private def box30328_14_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram311_run0 0 0 0 7 (90676120585678) false).map Grid.toRows)
private def box30328_14_gram311_left : Option (Grid 12) := box30328_14_gram311_leftRows.map Grid.ofRows
private theorem box30328_14_gram311_left_eq : splitChild? row30328Orientation.signs box30328_14_gram311_run0 0 0 0 7 (90676120585678) false = box30328_14_gram311_left := by decide +kernel

private def box30328_14_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram311_run0 0 0 0 7 (90676120585678) true).map Grid.toRows)
private def box30328_14_gram311_right : Option (Grid 12) := box30328_14_gram311_rightRows.map Grid.ofRows
private theorem box30328_14_gram311_right_eq : splitChild? row30328Orientation.signs box30328_14_gram311_run0 0 0 0 7 (90676120585678) true = box30328_14_gram311_right := by decide +kernel

private def box30328_14_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram311_left.bind (run row30328Orientation.signs 20 0x715075207120721072a670a6a6b571a572656052a0516570756076506520a120a076a6b560526570))).map Grid.toRows)
private def box30328_14_gram312_run0 : Option (Grid 12) := box30328_14_gram312_run0Rows.map Grid.ofRows
private theorem box30328_14_gram312_run0_eq : (box30328_14_gram311_left.bind (run row30328Orientation.signs 20 0x715075207120721072a670a6a6b571a572656052a0516570756076506520a120a076a6b560526570)) = box30328_14_gram312_run0 := by decide +kernel

private theorem box30328_14_gram312_run : box30328_14_gram311_left.bind (run row30328Orientation.signs 20 0x715075207120721072a670a6a6b571a572656052a0516570756076506520a120a076a6b560526570) = box30328_14_gram312_run0 :=
  box30328_14_gram312_run0_eq

def box30328_14_gram312 : Tree 12 := .close 20 0x715075207120721072a670a6a6b571a572656052a0516570756076506520a120a076a6b560526570
private theorem box30328_14_gram312_checked : box30328_14_gram312.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram311_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram312_run (by decide +kernel)

private def box30328_14_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram311_right.bind (run row30328Orientation.signs 9 0x80528230327082b672a08670b0a7a0738073))).map Grid.toRows)
private def box30328_14_gram313_run0 : Option (Grid 12) := box30328_14_gram313_run0Rows.map Grid.ofRows
private theorem box30328_14_gram313_run0_eq : (box30328_14_gram311_right.bind (run row30328Orientation.signs 9 0x80528230327082b672a08670b0a7a0738073)) = box30328_14_gram313_run0 := by decide +kernel

private theorem box30328_14_gram313_run : box30328_14_gram311_right.bind (run row30328Orientation.signs 9 0x80528230327082b672a08670b0a7a0738073) = box30328_14_gram313_run0 :=
  box30328_14_gram313_run0_eq

private def box30328_14_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram313_run0 0 0 5 7 (-99278425087901) false).map Grid.toRows)
private def box30328_14_gram313_left : Option (Grid 12) := box30328_14_gram313_leftRows.map Grid.ofRows
private theorem box30328_14_gram313_left_eq : splitChild? row30328Orientation.signs box30328_14_gram313_run0 0 0 5 7 (-99278425087901) false = box30328_14_gram313_left := by decide +kernel

private def box30328_14_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram313_run0 0 0 5 7 (-99278425087901) true).map Grid.toRows)
private def box30328_14_gram313_right : Option (Grid 12) := box30328_14_gram313_rightRows.map Grid.ofRows
private theorem box30328_14_gram313_right_eq : splitChild? row30328Orientation.signs box30328_14_gram313_run0 0 0 5 7 (-99278425087901) true = box30328_14_gram313_right := by decide +kernel

private def box30328_14_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram313_left.bind (run row30328Orientation.signs 32 0x82767285867582758763726332a063708730763063b8a3b782b6b376a072805282a086706370873082b6b2a6a2b580736372a0728052605282a072a063b8a8b7a6b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba75))).map Grid.toRows)
private def box30328_14_gram314_run0 : Option (Grid 12) := box30328_14_gram314_run0Rows.map Grid.ofRows
private theorem box30328_14_gram314_run0_eq : (box30328_14_gram313_left.bind (run row30328Orientation.signs 32 0x82767285867582758763726332a063708730763063b8a3b782b6b376a072805282a086706370873082b6b2a6a2b580736372a0728052605282a072a063b8a8b7a6b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba75)) = box30328_14_gram314_run0 := by decide +kernel

private def box30328_14_gram314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram314_run0.bind (run row30328Orientation.signs 12 0x82767285867582758763726332a063708730763063b8a3b7))).map Grid.toRows)
private def box30328_14_gram314_run32 : Option (Grid 12) := box30328_14_gram314_run32Rows.map Grid.ofRows
private theorem box30328_14_gram314_run32_eq : (box30328_14_gram314_run0.bind (run row30328Orientation.signs 12 0x82767285867582758763726332a063708730763063b8a3b7)) = box30328_14_gram314_run32 := by decide +kernel

private theorem box30328_14_gram314_run : box30328_14_gram313_left.bind (run row30328Orientation.signs 44 0x82767285867582758763726332a063708730763063b8a3b782b6b376a072805282a086706370873082b6b2a6a2b580736372a0728052605282a072a063b8a8b7a6b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba75) = box30328_14_gram314_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x82767285867582758763726332a063708730763063b8a3b782b6b376a072805282a086706370873082b6b2a6a2b580736372a0728052605282a072a063b8a8b7a6b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba75 box30328_14_gram314_run0_eq (box30328_14_gram314_run32_eq)

def box30328_14_gram314 : Tree 12 := .close 44 0x82767285867582758763726332a063708730763063b8a3b782b6b376a072805282a086706370873082b6b2a6a2b580736372a0728052605282a072a063b8a8b7a6b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba75
private theorem box30328_14_gram314_checked : box30328_14_gram314.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram313_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram314_run (by decide +kernel)

private def box30328_14_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram313_right.bind (run row30328Orientation.signs 9 0x76808670873080b68675b065657260526570))).map Grid.toRows)
private def box30328_14_gram315_run0 : Option (Grid 12) := box30328_14_gram315_run0Rows.map Grid.ofRows
private theorem box30328_14_gram315_run0_eq : (box30328_14_gram313_right.bind (run row30328Orientation.signs 9 0x76808670873080b68675b065657260526570)) = box30328_14_gram315_run0 := by decide +kernel

private theorem box30328_14_gram315_run : box30328_14_gram313_right.bind (run row30328Orientation.signs 9 0x76808670873080b68675b065657260526570) = box30328_14_gram315_run0 :=
  box30328_14_gram315_run0_eq

def box30328_14_gram315 : Tree 12 := .close 9 0x76808670873080b68675b065657260526570
private theorem box30328_14_gram315_checked : box30328_14_gram315.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram313_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram315_run (by decide +kernel)

def box30328_14_gram313 : Tree 12 := .split 9 0x80528230327082b672a08670b0a7a0738073 5 7 (-99278425087901) box30328_14_gram314 box30328_14_gram315
private theorem box30328_14_gram313_checked : box30328_14_gram313.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram311_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram313_run box30328_14_gram313_left_eq box30328_14_gram313_right_eq box30328_14_gram314_checked box30328_14_gram315_checked

def box30328_14_gram311 : Tree 12 := .split 3 0xb05260522150 0 7 (90676120585678) box30328_14_gram312 box30328_14_gram313
private theorem box30328_14_gram311_checked : box30328_14_gram311.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram310_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram311_run box30328_14_gram311_left_eq box30328_14_gram311_right_eq box30328_14_gram312_checked box30328_14_gram313_checked

private def box30328_14_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram310_right.bind (run row30328Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box30328_14_gram316_run0 : Option (Grid 12) := box30328_14_gram316_run0Rows.map Grid.ofRows
private theorem box30328_14_gram316_run0_eq : (box30328_14_gram310_right.bind (run row30328Orientation.signs 2 0x60522150)) = box30328_14_gram316_run0 := by decide +kernel

private theorem box30328_14_gram316_run : box30328_14_gram310_right.bind (run row30328Orientation.signs 2 0x60522150) = box30328_14_gram316_run0 :=
  box30328_14_gram316_run0_eq

private def box30328_14_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram316_run0 0 0 0 7 (90676120585678) false).map Grid.toRows)
private def box30328_14_gram316_left : Option (Grid 12) := box30328_14_gram316_leftRows.map Grid.ofRows
private theorem box30328_14_gram316_left_eq : splitChild? row30328Orientation.signs box30328_14_gram316_run0 0 0 0 7 (90676120585678) false = box30328_14_gram316_left := by decide +kernel

private def box30328_14_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram316_run0 0 0 0 7 (90676120585678) true).map Grid.toRows)
private def box30328_14_gram316_right : Option (Grid 12) := box30328_14_gram316_rightRows.map Grid.ofRows
private theorem box30328_14_gram316_right_eq : splitChild? row30328Orientation.signs box30328_14_gram316_run0 0 0 0 7 (90676120585678) true = box30328_14_gram316_right := by decide +kernel

private theorem box30328_14_gram317_run : box30328_14_gram316_left.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram316_left :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram316_left

private def box30328_14_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram316_left 0 0 5 7 (-99278425087901) false).map Grid.toRows)
private def box30328_14_gram317_left : Option (Grid 12) := box30328_14_gram317_leftRows.map Grid.ofRows
private theorem box30328_14_gram317_left_eq : splitChild? row30328Orientation.signs box30328_14_gram316_left 0 0 5 7 (-99278425087901) false = box30328_14_gram317_left := by decide +kernel

private def box30328_14_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram316_left 0 0 5 7 (-99278425087901) true).map Grid.toRows)
private def box30328_14_gram317_right : Option (Grid 12) := box30328_14_gram317_rightRows.map Grid.ofRows
private theorem box30328_14_gram317_right_eq : splitChild? row30328Orientation.signs box30328_14_gram316_left 0 0 5 7 (-99278425087901) true = box30328_14_gram317_right := by decide +kernel

private def box30328_14_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram317_left.bind (run row30328Orientation.signs 19 0x605232706520b1a58765a152605272a06520a2b572b560526520605265b7b3a7b2a6a6b5ba75))).map Grid.toRows)
private def box30328_14_gram318_run0 : Option (Grid 12) := box30328_14_gram318_run0Rows.map Grid.ofRows
private theorem box30328_14_gram318_run0_eq : (box30328_14_gram317_left.bind (run row30328Orientation.signs 19 0x605232706520b1a58765a152605272a06520a2b572b560526520605265b7b3a7b2a6a6b5ba75)) = box30328_14_gram318_run0 := by decide +kernel

private theorem box30328_14_gram318_run : box30328_14_gram317_left.bind (run row30328Orientation.signs 19 0x605232706520b1a58765a152605272a06520a2b572b560526520605265b7b3a7b2a6a6b5ba75) = box30328_14_gram318_run0 :=
  box30328_14_gram318_run0_eq

private def box30328_14_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram318_run0 0 0 0 5 (194970399255025) false).map Grid.toRows)
private def box30328_14_gram318_left : Option (Grid 12) := box30328_14_gram318_leftRows.map Grid.ofRows
private theorem box30328_14_gram318_left_eq : splitChild? row30328Orientation.signs box30328_14_gram318_run0 0 0 0 5 (194970399255025) false = box30328_14_gram318_left := by decide +kernel

private def box30328_14_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram318_run0 0 0 0 5 (194970399255025) true).map Grid.toRows)
private def box30328_14_gram318_right : Option (Grid 12) := box30328_14_gram318_rightRows.map Grid.ofRows
private theorem box30328_14_gram318_right_eq : splitChild? row30328Orientation.signs box30328_14_gram318_run0 0 0 0 5 (194970399255025) true = box30328_14_gram318_right := by decide +kernel

private def box30328_14_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram318_left.bind (run row30328Orientation.signs 32 0x807380a2a832a05182a0327087307210a8b7a0b782b680b6a2b572b571a58675876580736572a372a1726072b052b27132707120721072b5b1a571a5a152b251a0512150))).map Grid.toRows)
private def box30328_14_gram319_run0 : Option (Grid 12) := box30328_14_gram319_run0Rows.map Grid.ofRows
private theorem box30328_14_gram319_run0_eq : (box30328_14_gram318_left.bind (run row30328Orientation.signs 32 0x807380a2a832a05182a0327087307210a8b7a0b782b680b6a2b572b571a58675876580736572a372a1726072b052b27132707120721072b5b1a571a5a152b251a0512150)) = box30328_14_gram319_run0 := by decide +kernel

private def box30328_14_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram319_run0.bind (run row30328Orientation.signs 2 0x807380a2))).map Grid.toRows)
private def box30328_14_gram319_run32 : Option (Grid 12) := box30328_14_gram319_run32Rows.map Grid.ofRows
private theorem box30328_14_gram319_run32_eq : (box30328_14_gram319_run0.bind (run row30328Orientation.signs 2 0x807380a2)) = box30328_14_gram319_run32 := by decide +kernel

private theorem box30328_14_gram319_run : box30328_14_gram318_left.bind (run row30328Orientation.signs 34 0x807380a2a832a05182a0327087307210a8b7a0b782b680b6a2b572b571a58675876580736572a372a1726072b052b27132707120721072b5b1a571a5a152b251a0512150) = box30328_14_gram319_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x807380a2a832a05182a0327087307210a8b7a0b782b680b6a2b572b571a58675876580736572a372a1726072b052b27132707120721072b5b1a571a5a152b251a0512150 box30328_14_gram319_run0_eq (box30328_14_gram319_run32_eq)

def box30328_14_gram319 : Tree 12 := .close 34 0x807380a2a832a05182a0327087307210a8b7a0b782b680b6a2b572b571a58675876580736572a372a1726072b052b27132707120721072b5b1a571a5a152b251a0512150
private theorem box30328_14_gram319_checked : box30328_14_gram319.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram318_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram319_run (by decide +kernel)

private def box30328_14_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram318_right.bind (run row30328Orientation.signs 32 0x70627280827087608730763063b882b6b3767285867380736073805282a08760873063b8a8b782b6876580738052a05182a08670637087306520b310a8b782b68675a1758765807380a263723172a0726072b052b251b051a05182a032708230652071207210a8b782b6a2b572b5b1a571a5867587658073a152a0526052b25121506520))).map Grid.toRows)
private def box30328_14_gram320_run0 : Option (Grid 12) := box30328_14_gram320_run0Rows.map Grid.ofRows
private theorem box30328_14_gram320_run0_eq : (box30328_14_gram318_right.bind (run row30328Orientation.signs 32 0x70627280827087608730763063b882b6b3767285867380736073805282a08760873063b8a8b782b6876580738052a05182a08670637087306520b310a8b782b68675a1758765807380a263723172a0726072b052b251b051a05182a032708230652071207210a8b782b6a2b572b5b1a571a5867587658073a152a0526052b25121506520)) = box30328_14_gram320_run0 := by decide +kernel

private def box30328_14_gram320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram320_run0.bind (run row30328Orientation.signs 32 0x70627280827087608730763063b882b6b3767285867380736073805282a08760873063b8a8b782b6876580738052a05182a08670637087306520b310a8b782b68675a175))).map Grid.toRows)
private def box30328_14_gram320_run32 : Option (Grid 12) := box30328_14_gram320_run32Rows.map Grid.ofRows
private theorem box30328_14_gram320_run32_eq : (box30328_14_gram320_run0.bind (run row30328Orientation.signs 32 0x70627280827087608730763063b882b6b3767285867380736073805282a08760873063b8a8b782b6876580738052a05182a08670637087306520b310a8b782b68675a175)) = box30328_14_gram320_run32 := by decide +kernel

private def box30328_14_gram320_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram320_run32.bind (run row30328Orientation.signs 2 0x70627280))).map Grid.toRows)
private def box30328_14_gram320_run64 : Option (Grid 12) := box30328_14_gram320_run64Rows.map Grid.ofRows
private theorem box30328_14_gram320_run64_eq : (box30328_14_gram320_run32.bind (run row30328Orientation.signs 2 0x70627280)) = box30328_14_gram320_run64 := by decide +kernel

private theorem box30328_14_gram320_run : box30328_14_gram318_right.bind (run row30328Orientation.signs 66 0x70627280827087608730763063b882b6b3767285867380736073805282a08760873063b8a8b782b6876580738052a05182a08670637087306520b310a8b782b68675a1758765807380a263723172a0726072b052b251b051a05182a032708230652071207210a8b782b6a2b572b5b1a571a5867587658073a152a0526052b25121506520) = box30328_14_gram320_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x70627280827087608730763063b882b6b3767285867380736073805282a08760873063b8a8b782b6876580738052a05182a08670637087306520b310a8b782b68675a1758765807380a263723172a0726072b052b251b051a05182a032708230652071207210a8b782b6a2b572b5b1a571a5867587658073a152a0526052b25121506520 box30328_14_gram320_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x70627280827087608730763063b882b6b3767285867380736073805282a08760873063b8a8b782b6876580738052a05182a08670637087306520b310a8b782b68675a175 box30328_14_gram320_run32_eq (box30328_14_gram320_run64_eq))

def box30328_14_gram320 : Tree 12 := .close 66 0x70627280827087608730763063b882b6b3767285867380736073805282a08760873063b8a8b782b6876580738052a05182a08670637087306520b310a8b782b68675a1758765807380a263723172a0726072b052b251b051a05182a032708230652071207210a8b782b6a2b572b5b1a571a5867587658073a152a0526052b25121506520
private theorem box30328_14_gram320_checked : box30328_14_gram320.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram318_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram320_run (by decide +kernel)

def box30328_14_gram318 : Tree 12 := .split 19 0x605232706520b1a58765a152605272a06520a2b572b560526520605265b7b3a7b2a6a6b5ba75 0 5 (194970399255025) box30328_14_gram319 box30328_14_gram320
private theorem box30328_14_gram318_checked : box30328_14_gram318.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram317_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram318_run box30328_14_gram318_left_eq box30328_14_gram318_right_eq box30328_14_gram319_checked box30328_14_gram320_checked

private def box30328_14_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram317_right.bind (run row30328Orientation.signs 23 0x60b880b6b086b0a586758073605287608730652080b6a076a6b586758073b0526052657065b765a7b2a687b5ba75))).map Grid.toRows)
private def box30328_14_gram321_run0 : Option (Grid 12) := box30328_14_gram321_run0Rows.map Grid.ofRows
private theorem box30328_14_gram321_run0_eq : (box30328_14_gram317_right.bind (run row30328Orientation.signs 23 0x60b880b6b086b0a586758073605287608730652080b6a076a6b586758073b0526052657065b765a7b2a687b5ba75)) = box30328_14_gram321_run0 := by decide +kernel

private theorem box30328_14_gram321_run : box30328_14_gram317_right.bind (run row30328Orientation.signs 23 0x60b880b6b086b0a586758073605287608730652080b6a076a6b586758073b0526052657065b765a7b2a687b5ba75) = box30328_14_gram321_run0 :=
  box30328_14_gram321_run0_eq

def box30328_14_gram321 : Tree 12 := .close 23 0x60b880b6b086b0a586758073605287608730652080b6a076a6b586758073b0526052657065b765a7b2a687b5ba75
private theorem box30328_14_gram321_checked : box30328_14_gram321.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram317_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram321_run (by decide +kernel)

def box30328_14_gram317 : Tree 12 := .split 0 0x0 5 7 (-99278425087901) box30328_14_gram318 box30328_14_gram321
private theorem box30328_14_gram317_checked : box30328_14_gram317.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram316_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram317_run box30328_14_gram317_left_eq box30328_14_gram317_right_eq box30328_14_gram318_checked box30328_14_gram321_checked

private def box30328_14_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram316_right.bind (run row30328Orientation.signs 3 0x72a0a0736520))).map Grid.toRows)
private def box30328_14_gram322_run0 : Option (Grid 12) := box30328_14_gram322_run0Rows.map Grid.ofRows
private theorem box30328_14_gram322_run0_eq : (box30328_14_gram316_right.bind (run row30328Orientation.signs 3 0x72a0a0736520)) = box30328_14_gram322_run0 := by decide +kernel

private theorem box30328_14_gram322_run : box30328_14_gram316_right.bind (run row30328Orientation.signs 3 0x72a0a0736520) = box30328_14_gram322_run0 :=
  box30328_14_gram322_run0_eq

private def box30328_14_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram322_run0 0 0 5 7 (-99278425087901) false).map Grid.toRows)
private def box30328_14_gram322_left : Option (Grid 12) := box30328_14_gram322_leftRows.map Grid.ofRows
private theorem box30328_14_gram322_left_eq : splitChild? row30328Orientation.signs box30328_14_gram322_run0 0 0 5 7 (-99278425087901) false = box30328_14_gram322_left := by decide +kernel

private def box30328_14_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram322_run0 0 0 5 7 (-99278425087901) true).map Grid.toRows)
private def box30328_14_gram322_right : Option (Grid 12) := box30328_14_gram322_rightRows.map Grid.ofRows
private theorem box30328_14_gram322_right_eq : splitChild? row30328Orientation.signs box30328_14_gram322_run0 0 0 5 7 (-99278425087901) true = box30328_14_gram322_right := by decide +kernel

private def box30328_14_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram322_left.bind (run row30328Orientation.signs 17 0x6052652060736052652063b8b376637063b8867563726052327065b7b3a772b5ba75))).map Grid.toRows)
private def box30328_14_gram323_run0 : Option (Grid 12) := box30328_14_gram323_run0Rows.map Grid.ofRows
private theorem box30328_14_gram323_run0_eq : (box30328_14_gram322_left.bind (run row30328Orientation.signs 17 0x6052652060736052652063b8b376637063b8867563726052327065b7b3a772b5ba75)) = box30328_14_gram323_run0 := by decide +kernel

private theorem box30328_14_gram323_run : box30328_14_gram322_left.bind (run row30328Orientation.signs 17 0x6052652060736052652063b8b376637063b8867563726052327065b7b3a772b5ba75) = box30328_14_gram323_run0 :=
  box30328_14_gram323_run0_eq

def box30328_14_gram323 : Tree 12 := .close 17 0x6052652060736052652063b8b376637063b8867563726052327065b7b3a772b5ba75
private theorem box30328_14_gram323_checked : box30328_14_gram323.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram322_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram323_run (by decide +kernel)

private def box30328_14_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram322_right.bind (run row30328Orientation.signs 15 0x8073805282a08760a8b782b6b2a6a076a6b586758073605265b787b5ba75))).map Grid.toRows)
private def box30328_14_gram324_run0 : Option (Grid 12) := box30328_14_gram324_run0Rows.map Grid.ofRows
private theorem box30328_14_gram324_run0_eq : (box30328_14_gram322_right.bind (run row30328Orientation.signs 15 0x8073805282a08760a8b782b6b2a6a076a6b586758073605265b787b5ba75)) = box30328_14_gram324_run0 := by decide +kernel

private theorem box30328_14_gram324_run : box30328_14_gram322_right.bind (run row30328Orientation.signs 15 0x8073805282a08760a8b782b6b2a6a076a6b586758073605265b787b5ba75) = box30328_14_gram324_run0 :=
  box30328_14_gram324_run0_eq

def box30328_14_gram324 : Tree 12 := .close 15 0x8073805282a08760a8b782b6b2a6a076a6b586758073605265b787b5ba75
private theorem box30328_14_gram324_checked : box30328_14_gram324.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram322_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram324_run (by decide +kernel)

def box30328_14_gram322 : Tree 12 := .split 3 0x72a0a0736520 5 7 (-99278425087901) box30328_14_gram323 box30328_14_gram324
private theorem box30328_14_gram322_checked : box30328_14_gram322.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram316_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram322_run box30328_14_gram322_left_eq box30328_14_gram322_right_eq box30328_14_gram323_checked box30328_14_gram324_checked

def box30328_14_gram316 : Tree 12 := .split 2 0x60522150 0 7 (90676120585678) box30328_14_gram317 box30328_14_gram322
private theorem box30328_14_gram316_checked : box30328_14_gram316.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram310_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram316_run box30328_14_gram316_left_eq box30328_14_gram316_right_eq box30328_14_gram317_checked box30328_14_gram322_checked

def box30328_14_gram310 : Tree 12 := .split 6 0x72b5b2a6a6b765b787b5ba75 0 5 (183382146069542) box30328_14_gram311 box30328_14_gram316
private theorem box30328_14_gram310_checked : box30328_14_gram310.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram309_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram310_run box30328_14_gram310_left_eq box30328_14_gram310_right_eq box30328_14_gram311_checked box30328_14_gram316_checked

private def box30328_14_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram309_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_14_gram325_run0 : Option (Grid 12) := box30328_14_gram325_run0Rows.map Grid.ofRows
private theorem box30328_14_gram325_run0_eq : (box30328_14_gram309_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_14_gram325_run0 := by decide +kernel

private theorem box30328_14_gram325_run : box30328_14_gram309_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_14_gram325_run0 :=
  box30328_14_gram325_run0_eq

def box30328_14_gram325 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_14_gram325_checked : box30328_14_gram325.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram309_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram325_run (by decide +kernel)

def box30328_14_gram309 : Tree 12 := .split 1 0xa073 5 7 (-79312008655667) box30328_14_gram310 box30328_14_gram325
private theorem box30328_14_gram309_checked : box30328_14_gram309.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram303_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram309_run box30328_14_gram309_left_eq box30328_14_gram309_right_eq box30328_14_gram310_checked box30328_14_gram325_checked

def box30328_14_gram303 : Tree 12 := .split 2 0xa0526052 0 7 (67499614214712) box30328_14_gram304 box30328_14_gram309
private theorem box30328_14_gram303_checked : box30328_14_gram303.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram297_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram303_run box30328_14_gram303_left_eq box30328_14_gram303_right_eq box30328_14_gram304_checked box30328_14_gram309_checked

def box30328_14_gram297 : Tree 12 := .split 3 0x65b775a665a7 0 5 (160205639698576) box30328_14_gram298 box30328_14_gram303
theorem box30328_14_gram297_checked : box30328_14_gram297.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram109_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram297_run box30328_14_gram297_left_eq box30328_14_gram297_right_eq box30328_14_gram298_checked box30328_14_gram303_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
