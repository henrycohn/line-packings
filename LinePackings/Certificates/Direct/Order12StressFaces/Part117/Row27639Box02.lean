module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27639 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27639_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27639Pattern row27639Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27639_2_start : Option (Grid 12) := box27639_2_startRows.map Grid.ofRows
private theorem box27639_2_start_eq : (some (angleStart row27639Pattern row27639Cuts (204526754952379, 204896190859312))) = box27639_2_start := by decide +kernel

private def box27639_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_2_start.bind (run row27639Orientation.signs 1 0x9140))).map Grid.toRows)
private def box27639_2_gram0_run0 : Option (Grid 12) := box27639_2_gram0_run0Rows.map Grid.ofRows
private theorem box27639_2_gram0_run0_eq : (box27639_2_start.bind (run row27639Orientation.signs 1 0x9140)) = box27639_2_gram0_run0 := by decide +kernel

private theorem box27639_2_gram0_run : box27639_2_start.bind (run row27639Orientation.signs 1 0x9140) = box27639_2_gram0_run0 :=
  box27639_2_gram0_run0_eq

private def box27639_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_2_gram0_run0 0 0 1 9 (123574500143394) false).map Grid.toRows)
private def box27639_2_gram0_left : Option (Grid 12) := box27639_2_gram0_leftRows.map Grid.ofRows
private theorem box27639_2_gram0_left_eq : splitChild? row27639Orientation.signs box27639_2_gram0_run0 0 0 1 9 (123574500143394) false = box27639_2_gram0_left := by decide +kernel

private def box27639_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_2_gram0_run0 0 0 1 9 (123574500143394) true).map Grid.toRows)
private def box27639_2_gram0_right : Option (Grid 12) := box27639_2_gram0_rightRows.map Grid.ofRows
private theorem box27639_2_gram0_right_eq : splitChild? row27639Orientation.signs box27639_2_gram0_run0 0 0 1 9 (123574500143394) true = box27639_2_gram0_right := by decide +kernel

private def box27639_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_2_gram0_left.bind (run row27639Orientation.signs 3 0xa19496819861))).map Grid.toRows)
private def box27639_2_gram1_run0 : Option (Grid 12) := box27639_2_gram1_run0Rows.map Grid.ofRows
private theorem box27639_2_gram1_run0_eq : (box27639_2_gram0_left.bind (run row27639Orientation.signs 3 0xa19496819861)) = box27639_2_gram1_run0 := by decide +kernel

private theorem box27639_2_gram1_run : box27639_2_gram0_left.bind (run row27639Orientation.signs 3 0xa19496819861) = box27639_2_gram1_run0 :=
  box27639_2_gram1_run0_eq

private def box27639_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_2_gram1_run0 0 0 1 11 (59725375051509) false).map Grid.toRows)
private def box27639_2_gram1_left : Option (Grid 12) := box27639_2_gram1_leftRows.map Grid.ofRows
private theorem box27639_2_gram1_left_eq : splitChild? row27639Orientation.signs box27639_2_gram1_run0 0 0 1 11 (59725375051509) false = box27639_2_gram1_left := by decide +kernel

private def box27639_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_2_gram1_run0 0 0 1 11 (59725375051509) true).map Grid.toRows)
private def box27639_2_gram1_right : Option (Grid 12) := box27639_2_gram1_rightRows.map Grid.ofRows
private theorem box27639_2_gram1_right_eq : splitChild? row27639Orientation.signs box27639_2_gram1_run0 0 0 1 11 (59725375051509) true = box27639_2_gram1_right := by decide +kernel

private def box27639_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_2_gram1_left.bind (run row27639Orientation.signs 9 0x918698b196b191b6619481939681986191b6))).map Grid.toRows)
private def box27639_2_gram2_run0 : Option (Grid 12) := box27639_2_gram2_run0Rows.map Grid.ofRows
private theorem box27639_2_gram2_run0_eq : (box27639_2_gram1_left.bind (run row27639Orientation.signs 9 0x918698b196b191b6619481939681986191b6)) = box27639_2_gram2_run0 := by decide +kernel

private theorem box27639_2_gram2_run : box27639_2_gram1_left.bind (run row27639Orientation.signs 9 0x918698b196b191b6619481939681986191b6) = box27639_2_gram2_run0 :=
  box27639_2_gram2_run0_eq

def box27639_2_gram2 : Tree 12 := .close 9 0x918698b196b191b6619481939681986191b6
private theorem box27639_2_gram2_checked : box27639_2_gram2.checkToFrom row27639Orientation.signs (fun _ => false) box27639_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box27639_2_gram2_run (by decide +kernel)

private def box27639_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_2_gram1_right.bind (run row27639Orientation.signs 11 0x65b1b18691866194819396b8918698b696b898b686b1))).map Grid.toRows)
private def box27639_2_gram3_run0 : Option (Grid 12) := box27639_2_gram3_run0Rows.map Grid.ofRows
private theorem box27639_2_gram3_run0_eq : (box27639_2_gram1_right.bind (run row27639Orientation.signs 11 0x65b1b18691866194819396b8918698b696b898b686b1)) = box27639_2_gram3_run0 := by decide +kernel

private theorem box27639_2_gram3_run : box27639_2_gram1_right.bind (run row27639Orientation.signs 11 0x65b1b18691866194819396b8918698b696b898b686b1) = box27639_2_gram3_run0 :=
  box27639_2_gram3_run0_eq

private def box27639_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_2_gram3_run0 0 0 1 9 (90181666236160) false).map Grid.toRows)
private def box27639_2_gram3_left : Option (Grid 12) := box27639_2_gram3_leftRows.map Grid.ofRows
private theorem box27639_2_gram3_left_eq : splitChild? row27639Orientation.signs box27639_2_gram3_run0 0 0 1 9 (90181666236160) false = box27639_2_gram3_left := by decide +kernel

private def box27639_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_2_gram3_run0 0 0 1 9 (90181666236160) true).map Grid.toRows)
private def box27639_2_gram3_right : Option (Grid 12) := box27639_2_gram3_rightRows.map Grid.ofRows
private theorem box27639_2_gram3_right_eq : splitChild? row27639Orientation.signs box27639_2_gram3_run0 0 0 1 9 (90181666236160) true = box27639_2_gram3_right := by decide +kernel

private def box27639_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_2_gram3_left.bind (run row27639Orientation.signs 12 0x916561848493819398b196b1869165914391968198619561))).map Grid.toRows)
private def box27639_2_gram4_run0 : Option (Grid 12) := box27639_2_gram4_run0Rows.map Grid.ofRows
private theorem box27639_2_gram4_run0_eq : (box27639_2_gram3_left.bind (run row27639Orientation.signs 12 0x916561848493819398b196b1869165914391968198619561)) = box27639_2_gram4_run0 := by decide +kernel

private theorem box27639_2_gram4_run : box27639_2_gram3_left.bind (run row27639Orientation.signs 12 0x916561848493819398b196b1869165914391968198619561) = box27639_2_gram4_run0 :=
  box27639_2_gram4_run0_eq

def box27639_2_gram4 : Tree 12 := .close 12 0x916561848493819398b196b1869165914391968198619561
private theorem box27639_2_gram4_checked : box27639_2_gram4.checkToFrom row27639Orientation.signs (fun _ => false) box27639_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box27639_2_gram4_run (by decide +kernel)

private def box27639_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_2_gram3_right.bind (run row27639Orientation.signs 31 0x952052a9a287a2959253a891926182615261534121906120321092b66094819365b1549196819861b261403154902160b186619460948193439150919031))).map Grid.toRows)
private def box27639_2_gram5_run0 : Option (Grid 12) := box27639_2_gram5_run0Rows.map Grid.ofRows
private theorem box27639_2_gram5_run0_eq : (box27639_2_gram3_right.bind (run row27639Orientation.signs 31 0x952052a9a287a2959253a891926182615261534121906120321092b66094819365b1549196819861b261403154902160b186619460948193439150919031)) = box27639_2_gram5_run0 := by decide +kernel

private theorem box27639_2_gram5_run : box27639_2_gram3_right.bind (run row27639Orientation.signs 31 0x952052a9a287a2959253a891926182615261534121906120321092b66094819365b1549196819861b261403154902160b186619460948193439150919031) = box27639_2_gram5_run0 :=
  box27639_2_gram5_run0_eq

def box27639_2_gram5 : Tree 12 := .close 31 0x952052a9a287a2959253a891926182615261534121906120321092b66094819365b1549196819861b261403154902160b186619460948193439150919031
private theorem box27639_2_gram5_checked : box27639_2_gram5.checkToFrom row27639Orientation.signs (fun _ => false) box27639_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box27639_2_gram5_run (by decide +kernel)

def box27639_2_gram3 : Tree 12 := .split 11 0x65b1b18691866194819396b8918698b696b898b686b1 1 9 (90181666236160) box27639_2_gram4 box27639_2_gram5
private theorem box27639_2_gram3_checked : box27639_2_gram3.checkToFrom row27639Orientation.signs (fun _ => false) box27639_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27639_2_gram3_run box27639_2_gram3_left_eq box27639_2_gram3_right_eq box27639_2_gram4_checked box27639_2_gram5_checked

def box27639_2_gram1 : Tree 12 := .split 3 0xa19496819861 1 11 (59725375051509) box27639_2_gram2 box27639_2_gram3
private theorem box27639_2_gram1_checked : box27639_2_gram1.checkToFrom row27639Orientation.signs (fun _ => false) box27639_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27639_2_gram1_run box27639_2_gram1_left_eq box27639_2_gram1_right_eq box27639_2_gram2_checked box27639_2_gram3_checked

private def box27639_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_2_gram0_right.bind (run row27639Orientation.signs 1 0xa195))).map Grid.toRows)
private def box27639_2_gram6_run0 : Option (Grid 12) := box27639_2_gram6_run0Rows.map Grid.ofRows
private theorem box27639_2_gram6_run0_eq : (box27639_2_gram0_right.bind (run row27639Orientation.signs 1 0xa195)) = box27639_2_gram6_run0 := by decide +kernel

private theorem box27639_2_gram6_run : box27639_2_gram0_right.bind (run row27639Orientation.signs 1 0xa195) = box27639_2_gram6_run0 :=
  box27639_2_gram6_run0_eq

private def box27639_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_2_gram6_run0 0 0 1 11 (59725375051509) false).map Grid.toRows)
private def box27639_2_gram6_left : Option (Grid 12) := box27639_2_gram6_leftRows.map Grid.ofRows
private theorem box27639_2_gram6_left_eq : splitChild? row27639Orientation.signs box27639_2_gram6_run0 0 0 1 11 (59725375051509) false = box27639_2_gram6_left := by decide +kernel

private def box27639_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_2_gram6_run0 0 0 1 11 (59725375051509) true).map Grid.toRows)
private def box27639_2_gram6_right : Option (Grid 12) := box27639_2_gram6_rightRows.map Grid.ofRows
private theorem box27639_2_gram6_right_eq : splitChild? row27639Orientation.signs box27639_2_gram6_run0 0 0 1 11 (59725375051509) true = box27639_2_gram6_right := by decide +kernel

private theorem box27639_2_gram7_run : box27639_2_gram6_left.bind (run row27639Orientation.signs 0 0x0) = box27639_2_gram6_left :=
  run_from_zero row27639Orientation.signs 0 box27639_2_gram6_left

private def box27639_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_2_gram6_left 0 0 1 9 (164235345501353) false).map Grid.toRows)
private def box27639_2_gram7_left : Option (Grid 12) := box27639_2_gram7_leftRows.map Grid.ofRows
private theorem box27639_2_gram7_left_eq : splitChild? row27639Orientation.signs box27639_2_gram6_left 0 0 1 9 (164235345501353) false = box27639_2_gram7_left := by decide +kernel

private def box27639_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_2_gram6_left 0 0 1 9 (164235345501353) true).map Grid.toRows)
private def box27639_2_gram7_right : Option (Grid 12) := box27639_2_gram7_rightRows.map Grid.ofRows
private theorem box27639_2_gram7_right_eq : splitChild? row27639Orientation.signs box27639_2_gram6_left 0 0 1 9 (164235345501353) true = box27639_2_gram7_right := by decide +kernel

private def box27639_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_2_gram7_left.bind (run row27639Orientation.signs 11 0x60212160602121606021216061946094819396819861))).map Grid.toRows)
private def box27639_2_gram8_run0 : Option (Grid 12) := box27639_2_gram8_run0Rows.map Grid.ofRows
private theorem box27639_2_gram8_run0_eq : (box27639_2_gram7_left.bind (run row27639Orientation.signs 11 0x60212160602121606021216061946094819396819861)) = box27639_2_gram8_run0 := by decide +kernel

private theorem box27639_2_gram8_run : box27639_2_gram7_left.bind (run row27639Orientation.signs 11 0x60212160602121606021216061946094819396819861) = box27639_2_gram8_run0 :=
  box27639_2_gram8_run0_eq

private def box27639_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_2_gram8_run0 0 0 1 11 (37739452487697) false).map Grid.toRows)
private def box27639_2_gram8_left : Option (Grid 12) := box27639_2_gram8_leftRows.map Grid.ofRows
private theorem box27639_2_gram8_left_eq : splitChild? row27639Orientation.signs box27639_2_gram8_run0 0 0 1 11 (37739452487697) false = box27639_2_gram8_left := by decide +kernel

private def box27639_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_2_gram8_run0 0 0 1 11 (37739452487697) true).map Grid.toRows)
private def box27639_2_gram8_right : Option (Grid 12) := box27639_2_gram8_rightRows.map Grid.ofRows
private theorem box27639_2_gram8_right_eq : splitChild? row27639Orientation.signs box27639_2_gram8_run0 0 0 1 11 (37739452487697) true = box27639_2_gram8_right := by decide +kernel

private def box27639_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_2_gram8_left.bind (run row27639Orientation.signs 1 0x86b1))).map Grid.toRows)
private def box27639_2_gram9_run0 : Option (Grid 12) := box27639_2_gram9_run0Rows.map Grid.ofRows
private theorem box27639_2_gram9_run0_eq : (box27639_2_gram8_left.bind (run row27639Orientation.signs 1 0x86b1)) = box27639_2_gram9_run0 := by decide +kernel

private theorem box27639_2_gram9_run : box27639_2_gram8_left.bind (run row27639Orientation.signs 1 0x86b1) = box27639_2_gram9_run0 :=
  box27639_2_gram9_run0_eq

private def box27639_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_2_gram9_run0 0 0 1 9 (143904922822373) false).map Grid.toRows)
private def box27639_2_gram9_left : Option (Grid 12) := box27639_2_gram9_leftRows.map Grid.ofRows
private theorem box27639_2_gram9_left_eq : splitChild? row27639Orientation.signs box27639_2_gram9_run0 0 0 1 9 (143904922822373) false = box27639_2_gram9_left := by decide +kernel

private def box27639_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_2_gram9_run0 0 0 1 9 (143904922822373) true).map Grid.toRows)
private def box27639_2_gram9_right : Option (Grid 12) := box27639_2_gram9_rightRows.map Grid.ofRows
private theorem box27639_2_gram9_right_eq : splitChild? row27639Orientation.signs box27639_2_gram9_run0 0 0 1 9 (143904922822373) true = box27639_2_gram9_right := by decide +kernel

private def box27639_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_2_gram9_left.bind (run row27639Orientation.signs 2 0x96b19681))).map Grid.toRows)
private def box27639_2_gram10_run0 : Option (Grid 12) := box27639_2_gram10_run0Rows.map Grid.ofRows
private theorem box27639_2_gram10_run0_eq : (box27639_2_gram9_left.bind (run row27639Orientation.signs 2 0x96b19681)) = box27639_2_gram10_run0 := by decide +kernel

private theorem box27639_2_gram10_run : box27639_2_gram9_left.bind (run row27639Orientation.signs 2 0x96b19681) = box27639_2_gram10_run0 :=
  box27639_2_gram10_run0_eq

def box27639_2_gram10 : Tree 12 := .close 2 0x96b19681
private theorem box27639_2_gram10_checked : box27639_2_gram10.checkToFrom row27639Orientation.signs (fun _ => false) box27639_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box27639_2_gram10_run (by decide +kernel)

private def box27639_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_2_gram9_right.bind (run row27639Orientation.signs 16 0x3061634160212160612060946381403160212160619460948193439140919031))).map Grid.toRows)
private def box27639_2_gram11_run0 : Option (Grid 12) := box27639_2_gram11_run0Rows.map Grid.ofRows
private theorem box27639_2_gram11_run0_eq : (box27639_2_gram9_right.bind (run row27639Orientation.signs 16 0x3061634160212160612060946381403160212160619460948193439140919031)) = box27639_2_gram11_run0 := by decide +kernel

private theorem box27639_2_gram11_run : box27639_2_gram9_right.bind (run row27639Orientation.signs 16 0x3061634160212160612060946381403160212160619460948193439140919031) = box27639_2_gram11_run0 :=
  box27639_2_gram11_run0_eq

def box27639_2_gram11 : Tree 12 := .close 16 0x3061634160212160612060946381403160212160619460948193439140919031
private theorem box27639_2_gram11_checked : box27639_2_gram11.checkToFrom row27639Orientation.signs (fun _ => false) box27639_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box27639_2_gram11_run (by decide +kernel)

def box27639_2_gram9 : Tree 12 := .split 1 0x86b1 1 9 (143904922822373) box27639_2_gram10 box27639_2_gram11
private theorem box27639_2_gram9_checked : box27639_2_gram9.checkToFrom row27639Orientation.signs (fun _ => false) box27639_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box27639_2_gram9_run box27639_2_gram9_left_eq box27639_2_gram9_right_eq box27639_2_gram10_checked box27639_2_gram11_checked

private def box27639_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_2_gram8_right.bind (run row27639Orientation.signs 1 0x86b1))).map Grid.toRows)
private def box27639_2_gram12_run0 : Option (Grid 12) := box27639_2_gram12_run0Rows.map Grid.ofRows
private theorem box27639_2_gram12_run0_eq : (box27639_2_gram8_right.bind (run row27639Orientation.signs 1 0x86b1)) = box27639_2_gram12_run0 := by decide +kernel

private theorem box27639_2_gram12_run : box27639_2_gram8_right.bind (run row27639Orientation.signs 1 0x86b1) = box27639_2_gram12_run0 :=
  box27639_2_gram12_run0_eq

private def box27639_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_2_gram12_run0 0 0 1 9 (143904922822373) false).map Grid.toRows)
private def box27639_2_gram12_left : Option (Grid 12) := box27639_2_gram12_leftRows.map Grid.ofRows
private theorem box27639_2_gram12_left_eq : splitChild? row27639Orientation.signs box27639_2_gram12_run0 0 0 1 9 (143904922822373) false = box27639_2_gram12_left := by decide +kernel

private def box27639_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_2_gram12_run0 0 0 1 9 (143904922822373) true).map Grid.toRows)
private def box27639_2_gram12_right : Option (Grid 12) := box27639_2_gram12_rightRows.map Grid.ofRows
private theorem box27639_2_gram12_right_eq : splitChild? row27639Orientation.signs box27639_2_gram12_run0 0 0 1 9 (143904922822373) true = box27639_2_gram12_right := by decide +kernel

private def box27639_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_2_gram12_left.bind (run row27639Orientation.signs 5 0x61206094403143919031))).map Grid.toRows)
private def box27639_2_gram13_run0 : Option (Grid 12) := box27639_2_gram13_run0Rows.map Grid.ofRows
private theorem box27639_2_gram13_run0_eq : (box27639_2_gram12_left.bind (run row27639Orientation.signs 5 0x61206094403143919031)) = box27639_2_gram13_run0 := by decide +kernel

private theorem box27639_2_gram13_run : box27639_2_gram12_left.bind (run row27639Orientation.signs 5 0x61206094403143919031) = box27639_2_gram13_run0 :=
  box27639_2_gram13_run0_eq

def box27639_2_gram13 : Tree 12 := .close 5 0x61206094403143919031
private theorem box27639_2_gram13_checked : box27639_2_gram13.checkToFrom row27639Orientation.signs (fun _ => false) box27639_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box27639_2_gram13_run (by decide +kernel)

private def box27639_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_2_gram12_right.bind (run row27639Orientation.signs 16 0x3061634160212160612060946381403160212160619460948193439140919031))).map Grid.toRows)
private def box27639_2_gram14_run0 : Option (Grid 12) := box27639_2_gram14_run0Rows.map Grid.ofRows
private theorem box27639_2_gram14_run0_eq : (box27639_2_gram12_right.bind (run row27639Orientation.signs 16 0x3061634160212160612060946381403160212160619460948193439140919031)) = box27639_2_gram14_run0 := by decide +kernel

private theorem box27639_2_gram14_run : box27639_2_gram12_right.bind (run row27639Orientation.signs 16 0x3061634160212160612060946381403160212160619460948193439140919031) = box27639_2_gram14_run0 :=
  box27639_2_gram14_run0_eq

def box27639_2_gram14 : Tree 12 := .close 16 0x3061634160212160612060946381403160212160619460948193439140919031
private theorem box27639_2_gram14_checked : box27639_2_gram14.checkToFrom row27639Orientation.signs (fun _ => false) box27639_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box27639_2_gram14_run (by decide +kernel)

def box27639_2_gram12 : Tree 12 := .split 1 0x86b1 1 9 (143904922822373) box27639_2_gram13 box27639_2_gram14
private theorem box27639_2_gram12_checked : box27639_2_gram12.checkToFrom row27639Orientation.signs (fun _ => false) box27639_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box27639_2_gram12_run box27639_2_gram12_left_eq box27639_2_gram12_right_eq box27639_2_gram13_checked box27639_2_gram14_checked

def box27639_2_gram8 : Tree 12 := .split 11 0x60212160602121606021216061946094819396819861 1 11 (37739452487697) box27639_2_gram9 box27639_2_gram12
private theorem box27639_2_gram8_checked : box27639_2_gram8.checkToFrom row27639Orientation.signs (fun _ => false) box27639_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box27639_2_gram8_run box27639_2_gram8_left_eq box27639_2_gram8_right_eq box27639_2_gram9_checked box27639_2_gram12_checked

private def box27639_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_2_gram7_right.bind (run row27639Orientation.signs 2 0x98b196b1))).map Grid.toRows)
private def box27639_2_gram15_run0 : Option (Grid 12) := box27639_2_gram15_run0Rows.map Grid.ofRows
private theorem box27639_2_gram15_run0_eq : (box27639_2_gram7_right.bind (run row27639Orientation.signs 2 0x98b196b1)) = box27639_2_gram15_run0 := by decide +kernel

private theorem box27639_2_gram15_run : box27639_2_gram7_right.bind (run row27639Orientation.signs 2 0x98b196b1) = box27639_2_gram15_run0 :=
  box27639_2_gram15_run0_eq

private def box27639_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_2_gram15_run0 0 0 1 11 (37739452487697) false).map Grid.toRows)
private def box27639_2_gram15_left : Option (Grid 12) := box27639_2_gram15_leftRows.map Grid.ofRows
private theorem box27639_2_gram15_left_eq : splitChild? row27639Orientation.signs box27639_2_gram15_run0 0 0 1 11 (37739452487697) false = box27639_2_gram15_left := by decide +kernel

private def box27639_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_2_gram15_run0 0 0 1 11 (37739452487697) true).map Grid.toRows)
private def box27639_2_gram15_right : Option (Grid 12) := box27639_2_gram15_rightRows.map Grid.ofRows
private theorem box27639_2_gram15_right_eq : splitChild? row27639Orientation.signs box27639_2_gram15_run0 0 0 1 11 (37739452487697) true = box27639_2_gram15_right := by decide +kernel

private theorem box27639_2_gram16_run : box27639_2_gram15_left.bind (run row27639Orientation.signs 0 0x0) = box27639_2_gram15_left :=
  run_from_zero row27639Orientation.signs 0 box27639_2_gram15_left

private def box27639_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_2_gram15_left 0 0 1 9 (184565768180332) false).map Grid.toRows)
private def box27639_2_gram16_left : Option (Grid 12) := box27639_2_gram16_leftRows.map Grid.ofRows
private theorem box27639_2_gram16_left_eq : splitChild? row27639Orientation.signs box27639_2_gram15_left 0 0 1 9 (184565768180332) false = box27639_2_gram16_left := by decide +kernel

private def box27639_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_2_gram15_left 0 0 1 9 (184565768180332) true).map Grid.toRows)
private def box27639_2_gram16_right : Option (Grid 12) := box27639_2_gram16_rightRows.map Grid.ofRows
private theorem box27639_2_gram16_right_eq : splitChild? row27639Orientation.signs box27639_2_gram15_left 0 0 1 9 (184565768180332) true = box27639_2_gram16_right := by decide +kernel

private def box27639_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_2_gram16_left.bind (run row27639Orientation.signs 32 0x84938043a092a062a290a94092303210a28792b6a062b2618261b3416021a290216092303210a28792b6b4618461b2618261a651a841602121606120609486b165b18461a05140316021439021606120609486b180b1403160212160a19561946094849381934391b09150919031))).map Grid.toRows)
private def box27639_2_gram17_run0 : Option (Grid 12) := box27639_2_gram17_run0Rows.map Grid.ofRows
private theorem box27639_2_gram17_run0_eq : (box27639_2_gram16_left.bind (run row27639Orientation.signs 32 0x84938043a092a062a290a94092303210a28792b6a062b2618261b3416021a290216092303210a28792b6b4618461b2618261a651a841602121606120609486b165b18461a05140316021439021606120609486b180b1403160212160a19561946094849381934391b09150919031)) = box27639_2_gram17_run0 := by decide +kernel

private def box27639_2_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_2_gram17_run0.bind (run row27639Orientation.signs 23 0x84938043a092a062a290a94092303210a28792b6a062b2618261b3416021a290216092303210a28792b6b4618461))).map Grid.toRows)
private def box27639_2_gram17_run32 : Option (Grid 12) := box27639_2_gram17_run32Rows.map Grid.ofRows
private theorem box27639_2_gram17_run32_eq : (box27639_2_gram17_run0.bind (run row27639Orientation.signs 23 0x84938043a092a062a290a94092303210a28792b6a062b2618261b3416021a290216092303210a28792b6b4618461)) = box27639_2_gram17_run32 := by decide +kernel

private theorem box27639_2_gram17_run : box27639_2_gram16_left.bind (run row27639Orientation.signs 55 0x84938043a092a062a290a94092303210a28792b6a062b2618261b3416021a290216092303210a28792b6b4618461b2618261a651a841602121606120609486b165b18461a05140316021439021606120609486b180b1403160212160a19561946094849381934391b09150919031) = box27639_2_gram17_run32 :=
  run_from_eq row27639Orientation.signs 32 23 0x84938043a092a062a290a94092303210a28792b6a062b2618261b3416021a290216092303210a28792b6b4618461b2618261a651a841602121606120609486b165b18461a05140316021439021606120609486b180b1403160212160a19561946094849381934391b09150919031 box27639_2_gram17_run0_eq (box27639_2_gram17_run32_eq)

private def box27639_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_2_gram17_run32 0 0 1 11 (26746491205791) false).map Grid.toRows)
private def box27639_2_gram17_left : Option (Grid 12) := box27639_2_gram17_leftRows.map Grid.ofRows
private theorem box27639_2_gram17_left_eq : splitChild? row27639Orientation.signs box27639_2_gram17_run32 0 0 1 11 (26746491205791) false = box27639_2_gram17_left := by decide +kernel

private def box27639_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_2_gram17_run32 0 0 1 11 (26746491205791) true).map Grid.toRows)
private def box27639_2_gram17_right : Option (Grid 12) := box27639_2_gram17_rightRows.map Grid.ofRows
private theorem box27639_2_gram17_right_eq : splitChild? row27639Orientation.signs box27639_2_gram17_run32 0 0 1 11 (26746491205791) true = box27639_2_gram17_right := by decide +kernel

private def box27639_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_2_gram17_left.bind (run row27639Orientation.signs 32 0xa95292a05290a920a28792b6a0959283a06282b132b1b26182615261a651b3416021a290a940a8402130b2103210a287a095b094a09286b195b165b182b132b1b461b261b431b3212160a940))).map Grid.toRows)
private def box27639_2_gram18_run0 : Option (Grid 12) := box27639_2_gram18_run0Rows.map Grid.ofRows
private theorem box27639_2_gram18_run0_eq : (box27639_2_gram17_left.bind (run row27639Orientation.signs 32 0xa95292a05290a920a28792b6a0959283a06282b132b1b26182615261a651b3416021a290a940a8402130b2103210a287a095b094a09286b195b165b182b132b1b461b261b431b3212160a940)) = box27639_2_gram18_run0 := by decide +kernel

private def box27639_2_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_2_gram18_run0.bind (run row27639Orientation.signs 6 0xa95292a05290a920a28792b6))).map Grid.toRows)
private def box27639_2_gram18_run32 : Option (Grid 12) := box27639_2_gram18_run32Rows.map Grid.ofRows
private theorem box27639_2_gram18_run32_eq : (box27639_2_gram18_run0.bind (run row27639Orientation.signs 6 0xa95292a05290a920a28792b6)) = box27639_2_gram18_run32 := by decide +kernel

private theorem box27639_2_gram18_run : box27639_2_gram17_left.bind (run row27639Orientation.signs 38 0xa95292a05290a920a28792b6a0959283a06282b132b1b26182615261a651b3416021a290a940a8402130b2103210a287a095b094a09286b195b165b182b132b1b461b261b431b3212160a940) = box27639_2_gram18_run32 :=
  run_from_eq row27639Orientation.signs 32 6 0xa95292a05290a920a28792b6a0959283a06282b132b1b26182615261a651b3416021a290a940a8402130b2103210a287a095b094a09286b195b165b182b132b1b461b261b431b3212160a940 box27639_2_gram18_run0_eq (box27639_2_gram18_run32_eq)

def box27639_2_gram18 : Tree 12 := .close 38 0xa95292a05290a920a28792b6a0959283a06282b132b1b26182615261a651b3416021a290a940a8402130b2103210a287a095b094a09286b195b165b182b132b1b461b261b431b3212160a940
private theorem box27639_2_gram18_checked : box27639_2_gram18.checkToFrom row27639Orientation.signs (fun _ => false) box27639_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box27639_2_gram18_run (by decide +kernel)

private def box27639_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_2_gram17_right.bind (run row27639Orientation.signs 23 0xa287a8b5a2959265ba9285b18561b261826152619231a940213052a992b652b6a09595b165b132b1b261b341a290))).map Grid.toRows)
private def box27639_2_gram19_run0 : Option (Grid 12) := box27639_2_gram19_run0Rows.map Grid.ofRows
private theorem box27639_2_gram19_run0_eq : (box27639_2_gram17_right.bind (run row27639Orientation.signs 23 0xa287a8b5a2959265ba9285b18561b261826152619231a940213052a992b652b6a09595b165b132b1b261b341a290)) = box27639_2_gram19_run0 := by decide +kernel

private theorem box27639_2_gram19_run : box27639_2_gram17_right.bind (run row27639Orientation.signs 23 0xa287a8b5a2959265ba9285b18561b261826152619231a940213052a992b652b6a09595b165b132b1b261b341a290) = box27639_2_gram19_run0 :=
  box27639_2_gram19_run0_eq

def box27639_2_gram19 : Tree 12 := .close 23 0xa287a8b5a2959265ba9285b18561b261826152619231a940213052a992b652b6a09595b165b132b1b261b341a290
private theorem box27639_2_gram19_checked : box27639_2_gram19.checkToFrom row27639Orientation.signs (fun _ => false) box27639_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box27639_2_gram19_run (by decide +kernel)

def box27639_2_gram17 : Tree 12 := .split 55 0x84938043a092a062a290a94092303210a28792b6a062b2618261b3416021a290216092303210a28792b6b4618461b2618261a651a841602121606120609486b165b18461a05140316021439021606120609486b180b1403160212160a19561946094849381934391b09150919031 1 11 (26746491205791) box27639_2_gram18 box27639_2_gram19
private theorem box27639_2_gram17_checked : box27639_2_gram17.checkToFrom row27639Orientation.signs (fun _ => false) box27639_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box27639_2_gram17_run box27639_2_gram17_left_eq box27639_2_gram17_right_eq box27639_2_gram18_checked box27639_2_gram19_checked

private def box27639_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_2_gram16_right.bind (run row27639Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27639_2_gram20_run0 : Option (Grid 12) := box27639_2_gram20_run0Rows.map Grid.ofRows
private theorem box27639_2_gram20_run0_eq : (box27639_2_gram16_right.bind (run row27639Orientation.signs 1 0x9051)) = box27639_2_gram20_run0 := by decide +kernel

private theorem box27639_2_gram20_run : box27639_2_gram16_right.bind (run row27639Orientation.signs 1 0x9051) = box27639_2_gram20_run0 :=
  box27639_2_gram20_run0_eq

def box27639_2_gram20 : Tree 12 := .close 1 0x9051
private theorem box27639_2_gram20_checked : box27639_2_gram20.checkToFrom row27639Orientation.signs (fun _ => false) box27639_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box27639_2_gram20_run (by decide +kernel)

def box27639_2_gram16 : Tree 12 := .split 0 0x0 1 9 (184565768180332) box27639_2_gram17 box27639_2_gram20
private theorem box27639_2_gram16_checked : box27639_2_gram16.checkToFrom row27639Orientation.signs (fun _ => false) box27639_2_gram15_left = true :=
  Tree.checkToFrom_split_eq box27639_2_gram16_run box27639_2_gram16_left_eq box27639_2_gram16_right_eq box27639_2_gram17_checked box27639_2_gram20_checked

private def box27639_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_2_gram15_right.bind (run row27639Orientation.signs 1 0xb091))).map Grid.toRows)
private def box27639_2_gram21_run0 : Option (Grid 12) := box27639_2_gram21_run0Rows.map Grid.ofRows
private theorem box27639_2_gram21_run0_eq : (box27639_2_gram15_right.bind (run row27639Orientation.signs 1 0xb091)) = box27639_2_gram21_run0 := by decide +kernel

private theorem box27639_2_gram21_run : box27639_2_gram15_right.bind (run row27639Orientation.signs 1 0xb091) = box27639_2_gram21_run0 :=
  box27639_2_gram21_run0_eq

def box27639_2_gram21 : Tree 12 := .close 1 0xb091
private theorem box27639_2_gram21_checked : box27639_2_gram21.checkToFrom row27639Orientation.signs (fun _ => false) box27639_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box27639_2_gram21_run (by decide +kernel)

def box27639_2_gram15 : Tree 12 := .split 2 0x98b196b1 1 11 (37739452487697) box27639_2_gram16 box27639_2_gram21
private theorem box27639_2_gram15_checked : box27639_2_gram15.checkToFrom row27639Orientation.signs (fun _ => false) box27639_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box27639_2_gram15_run box27639_2_gram15_left_eq box27639_2_gram15_right_eq box27639_2_gram16_checked box27639_2_gram21_checked

def box27639_2_gram7 : Tree 12 := .split 0 0x0 1 9 (164235345501353) box27639_2_gram8 box27639_2_gram15
private theorem box27639_2_gram7_checked : box27639_2_gram7.checkToFrom row27639Orientation.signs (fun _ => false) box27639_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box27639_2_gram7_run box27639_2_gram7_left_eq box27639_2_gram7_right_eq box27639_2_gram8_checked box27639_2_gram15_checked

private def box27639_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_2_gram6_right.bind (run row27639Orientation.signs 15 0x6021216061946021216091b898b66194819396b891b8609498b196b186b1))).map Grid.toRows)
private def box27639_2_gram22_run0 : Option (Grid 12) := box27639_2_gram22_run0Rows.map Grid.ofRows
private theorem box27639_2_gram22_run0_eq : (box27639_2_gram6_right.bind (run row27639Orientation.signs 15 0x6021216061946021216091b898b66194819396b891b8609498b196b186b1)) = box27639_2_gram22_run0 := by decide +kernel

private theorem box27639_2_gram22_run : box27639_2_gram6_right.bind (run row27639Orientation.signs 15 0x6021216061946021216091b898b66194819396b891b8609498b196b186b1) = box27639_2_gram22_run0 :=
  box27639_2_gram22_run0_eq

private def box27639_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_2_gram22_run0 0 0 1 9 (155521400924402) false).map Grid.toRows)
private def box27639_2_gram22_left : Option (Grid 12) := box27639_2_gram22_leftRows.map Grid.ofRows
private theorem box27639_2_gram22_left_eq : splitChild? row27639Orientation.signs box27639_2_gram22_run0 0 0 1 9 (155521400924402) false = box27639_2_gram22_left := by decide +kernel

private def box27639_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_2_gram22_run0 0 0 1 9 (155521400924402) true).map Grid.toRows)
private def box27639_2_gram22_right : Option (Grid 12) := box27639_2_gram22_rightRows.map Grid.ofRows
private theorem box27639_2_gram22_right_eq : splitChild? row27639Orientation.signs box27639_2_gram22_run0 0 0 1 9 (155521400924402) true = box27639_2_gram22_right := by decide +kernel

private def box27639_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_2_gram22_left.bind (run row27639Orientation.signs 32 0x10b99164619363523291926152612190321052a9a28792b66395a295925365b1b26182615261a8412160321092b6b186928365b163818461b2618261602121606120321060948491403160212160b18661946094849381934391903160212160))).map Grid.toRows)
private def box27639_2_gram23_run0 : Option (Grid 12) := box27639_2_gram23_run0Rows.map Grid.ofRows
private theorem box27639_2_gram23_run0_eq : (box27639_2_gram22_left.bind (run row27639Orientation.signs 32 0x10b99164619363523291926152612190321052a9a28792b66395a295925365b1b26182615261a8412160321092b6b186928365b163818461b2618261602121606120321060948491403160212160b18661946094849381934391903160212160)) = box27639_2_gram23_run0 := by decide +kernel

private def box27639_2_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_2_gram23_run0.bind (run row27639Orientation.signs 16 0x10b99164619363523291926152612190321052a9a28792b66395a295925365b1))).map Grid.toRows)
private def box27639_2_gram23_run32 : Option (Grid 12) := box27639_2_gram23_run32Rows.map Grid.ofRows
private theorem box27639_2_gram23_run32_eq : (box27639_2_gram23_run0.bind (run row27639Orientation.signs 16 0x10b99164619363523291926152612190321052a9a28792b66395a295925365b1)) = box27639_2_gram23_run32 := by decide +kernel

private theorem box27639_2_gram23_run : box27639_2_gram22_left.bind (run row27639Orientation.signs 48 0x10b99164619363523291926152612190321052a9a28792b66395a295925365b1b26182615261a8412160321092b6b186928365b163818461b2618261602121606120321060948491403160212160b18661946094849381934391903160212160) = box27639_2_gram23_run32 :=
  run_from_eq row27639Orientation.signs 32 16 0x10b99164619363523291926152612190321052a9a28792b66395a295925365b1b26182615261a8412160321092b6b186928365b163818461b2618261602121606120321060948491403160212160b18661946094849381934391903160212160 box27639_2_gram23_run0_eq (box27639_2_gram23_run32_eq)

def box27639_2_gram23 : Tree 12 := .close 48 0x10b99164619363523291926152612190321052a9a28792b66395a295925365b1b26182615261a8412160321092b6b186928365b163818461b2618261602121606120321060948491403160212160b18661946094849381934391903160212160
private theorem box27639_2_gram23_checked : box27639_2_gram23.checkToFrom row27639Orientation.signs (fun _ => false) box27639_2_gram22_left = true :=
  Tree.checkToFrom_close_eq box27639_2_gram23_run (by decide +kernel)

private def box27639_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_2_gram22_right.bind (run row27639Orientation.signs 1 0xb091))).map Grid.toRows)
private def box27639_2_gram24_run0 : Option (Grid 12) := box27639_2_gram24_run0Rows.map Grid.ofRows
private theorem box27639_2_gram24_run0_eq : (box27639_2_gram22_right.bind (run row27639Orientation.signs 1 0xb091)) = box27639_2_gram24_run0 := by decide +kernel

private theorem box27639_2_gram24_run : box27639_2_gram22_right.bind (run row27639Orientation.signs 1 0xb091) = box27639_2_gram24_run0 :=
  box27639_2_gram24_run0_eq

def box27639_2_gram24 : Tree 12 := .close 1 0xb091
private theorem box27639_2_gram24_checked : box27639_2_gram24.checkToFrom row27639Orientation.signs (fun _ => false) box27639_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box27639_2_gram24_run (by decide +kernel)

def box27639_2_gram22 : Tree 12 := .split 15 0x6021216061946021216091b898b66194819396b891b8609498b196b186b1 1 9 (155521400924402) box27639_2_gram23 box27639_2_gram24
private theorem box27639_2_gram22_checked : box27639_2_gram22.checkToFrom row27639Orientation.signs (fun _ => false) box27639_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box27639_2_gram22_run box27639_2_gram22_left_eq box27639_2_gram22_right_eq box27639_2_gram23_checked box27639_2_gram24_checked

def box27639_2_gram6 : Tree 12 := .split 1 0xa195 1 11 (59725375051509) box27639_2_gram7 box27639_2_gram22
private theorem box27639_2_gram6_checked : box27639_2_gram6.checkToFrom row27639Orientation.signs (fun _ => false) box27639_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27639_2_gram6_run box27639_2_gram6_left_eq box27639_2_gram6_right_eq box27639_2_gram7_checked box27639_2_gram22_checked

def box27639_2_gram0 : Tree 12 := .split 1 0x9140 1 9 (123574500143394) box27639_2_gram1 box27639_2_gram6
private theorem box27639_2_gram0_checked : box27639_2_gram0.checkToFrom row27639Orientation.signs (fun _ => false) box27639_2_start = true :=
  Tree.checkToFrom_split_eq box27639_2_gram0_run box27639_2_gram0_left_eq box27639_2_gram0_right_eq box27639_2_gram1_checked box27639_2_gram6_checked

def box27639_2 : CoherenceTree 12 := .box box27639_2_gram0

theorem box27639_2_checked : box27639_2.withAngles row27639Pattern row27639Orientation.signs row27639Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27639Pattern) (s := row27639Orientation.signs) (cuts := row27639Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27639_2_gram0)
    box27639_2_start_eq box27639_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
