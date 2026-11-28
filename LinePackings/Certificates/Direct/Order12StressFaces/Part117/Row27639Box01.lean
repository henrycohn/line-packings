module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27639 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27639_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27639Pattern row27639Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27639_1_start : Option (Grid 12) := box27639_1_startRows.map Grid.ofRows
private theorem box27639_1_start_eq : (some (angleStart row27639Pattern row27639Cuts (204157319045446, 204526754952379))) = box27639_1_start := by decide +kernel

private theorem box27639_1_gram0_run : box27639_1_start.bind (run row27639Orientation.signs 0 0x0) = box27639_1_start :=
  run_from_zero row27639Orientation.signs 0 box27639_1_start

private def box27639_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_1_start 0 0 1 9 (123017388743602) false).map Grid.toRows)
private def box27639_1_gram0_left : Option (Grid 12) := box27639_1_gram0_leftRows.map Grid.ofRows
private theorem box27639_1_gram0_left_eq : splitChild? row27639Orientation.signs box27639_1_start 0 0 1 9 (123017388743602) false = box27639_1_gram0_left := by decide +kernel

private def box27639_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_1_start 0 0 1 9 (123017388743602) true).map Grid.toRows)
private def box27639_1_gram0_right : Option (Grid 12) := box27639_1_gram0_rightRows.map Grid.ofRows
private theorem box27639_1_gram0_right_eq : splitChild? row27639Orientation.signs box27639_1_start 0 0 1 9 (123017388743602) true = box27639_1_gram0_right := by decide +kernel

private def box27639_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_1_gram0_left.bind (run row27639Orientation.signs 3 0xa19496819861))).map Grid.toRows)
private def box27639_1_gram1_run0 : Option (Grid 12) := box27639_1_gram1_run0Rows.map Grid.ofRows
private theorem box27639_1_gram1_run0_eq : (box27639_1_gram0_left.bind (run row27639Orientation.signs 3 0xa19496819861)) = box27639_1_gram1_run0 := by decide +kernel

private theorem box27639_1_gram1_run : box27639_1_gram0_left.bind (run row27639Orientation.signs 3 0xa19496819861) = box27639_1_gram1_run0 :=
  box27639_1_gram1_run0_eq

private def box27639_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_1_gram1_run0 0 0 1 11 (59832780975204) false).map Grid.toRows)
private def box27639_1_gram1_left : Option (Grid 12) := box27639_1_gram1_leftRows.map Grid.ofRows
private theorem box27639_1_gram1_left_eq : splitChild? row27639Orientation.signs box27639_1_gram1_run0 0 0 1 11 (59832780975204) false = box27639_1_gram1_left := by decide +kernel

private def box27639_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_1_gram1_run0 0 0 1 11 (59832780975204) true).map Grid.toRows)
private def box27639_1_gram1_right : Option (Grid 12) := box27639_1_gram1_rightRows.map Grid.ofRows
private theorem box27639_1_gram1_right_eq : splitChild? row27639Orientation.signs box27639_1_gram1_run0 0 0 1 11 (59832780975204) true = box27639_1_gram1_right := by decide +kernel

private def box27639_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_1_gram1_left.bind (run row27639Orientation.signs 4 0x918698b196b191b6))).map Grid.toRows)
private def box27639_1_gram2_run0 : Option (Grid 12) := box27639_1_gram2_run0Rows.map Grid.ofRows
private theorem box27639_1_gram2_run0_eq : (box27639_1_gram1_left.bind (run row27639Orientation.signs 4 0x918698b196b191b6)) = box27639_1_gram2_run0 := by decide +kernel

private theorem box27639_1_gram2_run : box27639_1_gram1_left.bind (run row27639Orientation.signs 4 0x918698b196b191b6) = box27639_1_gram2_run0 :=
  box27639_1_gram2_run0_eq

def box27639_1_gram2 : Tree 12 := .close 4 0x918698b196b191b6
private theorem box27639_1_gram2_checked : box27639_1_gram2.checkToFrom row27639Orientation.signs (fun _ => false) box27639_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box27639_1_gram2_run (by decide +kernel)

private def box27639_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_1_gram1_right.bind (run row27639Orientation.signs 6 0x916565b196b898b6b18686b1))).map Grid.toRows)
private def box27639_1_gram3_run0 : Option (Grid 12) := box27639_1_gram3_run0Rows.map Grid.ofRows
private theorem box27639_1_gram3_run0_eq : (box27639_1_gram1_right.bind (run row27639Orientation.signs 6 0x916565b196b898b6b18686b1)) = box27639_1_gram3_run0 := by decide +kernel

private theorem box27639_1_gram3_run : box27639_1_gram1_right.bind (run row27639Orientation.signs 6 0x916565b196b898b6b18686b1) = box27639_1_gram3_run0 :=
  box27639_1_gram3_run0_eq

private def box27639_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_1_gram3_run0 0 0 1 9 (88285807919471) false).map Grid.toRows)
private def box27639_1_gram3_left : Option (Grid 12) := box27639_1_gram3_leftRows.map Grid.ofRows
private theorem box27639_1_gram3_left_eq : splitChild? row27639Orientation.signs box27639_1_gram3_run0 0 0 1 9 (88285807919471) false = box27639_1_gram3_left := by decide +kernel

private def box27639_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_1_gram3_run0 0 0 1 9 (88285807919471) true).map Grid.toRows)
private def box27639_1_gram3_right : Option (Grid 12) := box27639_1_gram3_rightRows.map Grid.ofRows
private theorem box27639_1_gram3_right_eq : splitChild? row27639Orientation.signs box27639_1_gram3_run0 0 0 1 9 (88285807919471) true = box27639_1_gram3_right := by decide +kernel

private def box27639_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_1_gram3_left.bind (run row27639Orientation.signs 10 0x6195916561848493869165914391968198619561))).map Grid.toRows)
private def box27639_1_gram4_run0 : Option (Grid 12) := box27639_1_gram4_run0Rows.map Grid.ofRows
private theorem box27639_1_gram4_run0_eq : (box27639_1_gram3_left.bind (run row27639Orientation.signs 10 0x6195916561848493869165914391968198619561)) = box27639_1_gram4_run0 := by decide +kernel

private theorem box27639_1_gram4_run : box27639_1_gram3_left.bind (run row27639Orientation.signs 10 0x6195916561848493869165914391968198619561) = box27639_1_gram4_run0 :=
  box27639_1_gram4_run0_eq

def box27639_1_gram4 : Tree 12 := .close 10 0x6195916561848493869165914391968198619561
private theorem box27639_1_gram4_checked : box27639_1_gram4.checkToFrom row27639Orientation.signs (fun _ => false) box27639_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box27639_1_gram4_run (by decide +kernel)

private def box27639_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_1_gram3_right.bind (run row27639Orientation.signs 32 0x652052a9a287a295925365b1a89192618261526150615341602121906120321092b6b186619460948193549196819861b261403154902160619460948193439150919031))).map Grid.toRows)
private def box27639_1_gram5_run0 : Option (Grid 12) := box27639_1_gram5_run0Rows.map Grid.ofRows
private theorem box27639_1_gram5_run0_eq : (box27639_1_gram3_right.bind (run row27639Orientation.signs 32 0x652052a9a287a295925365b1a89192618261526150615341602121906120321092b6b186619460948193549196819861b261403154902160619460948193439150919031)) = box27639_1_gram5_run0 := by decide +kernel

private def box27639_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_1_gram5_run0.bind (run row27639Orientation.signs 2 0x652052a9))).map Grid.toRows)
private def box27639_1_gram5_run32 : Option (Grid 12) := box27639_1_gram5_run32Rows.map Grid.ofRows
private theorem box27639_1_gram5_run32_eq : (box27639_1_gram5_run0.bind (run row27639Orientation.signs 2 0x652052a9)) = box27639_1_gram5_run32 := by decide +kernel

private theorem box27639_1_gram5_run : box27639_1_gram3_right.bind (run row27639Orientation.signs 34 0x652052a9a287a295925365b1a89192618261526150615341602121906120321092b6b186619460948193549196819861b261403154902160619460948193439150919031) = box27639_1_gram5_run32 :=
  run_from_eq row27639Orientation.signs 32 2 0x652052a9a287a295925365b1a89192618261526150615341602121906120321092b6b186619460948193549196819861b261403154902160619460948193439150919031 box27639_1_gram5_run0_eq (box27639_1_gram5_run32_eq)

def box27639_1_gram5 : Tree 12 := .close 34 0x652052a9a287a295925365b1a89192618261526150615341602121906120321092b6b186619460948193549196819861b261403154902160619460948193439150919031
private theorem box27639_1_gram5_checked : box27639_1_gram5.checkToFrom row27639Orientation.signs (fun _ => false) box27639_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box27639_1_gram5_run (by decide +kernel)

def box27639_1_gram3 : Tree 12 := .split 6 0x916565b196b898b6b18686b1 1 9 (88285807919471) box27639_1_gram4 box27639_1_gram5
private theorem box27639_1_gram3_checked : box27639_1_gram3.checkToFrom row27639Orientation.signs (fun _ => false) box27639_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27639_1_gram3_run box27639_1_gram3_left_eq box27639_1_gram3_right_eq box27639_1_gram4_checked box27639_1_gram5_checked

def box27639_1_gram1 : Tree 12 := .split 3 0xa19496819861 1 11 (59832780975204) box27639_1_gram2 box27639_1_gram3
private theorem box27639_1_gram1_checked : box27639_1_gram1.checkToFrom row27639Orientation.signs (fun _ => false) box27639_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27639_1_gram1_run box27639_1_gram1_left_eq box27639_1_gram1_right_eq box27639_1_gram2_checked box27639_1_gram3_checked

private def box27639_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_1_gram0_right.bind (run row27639Orientation.signs 1 0xa195))).map Grid.toRows)
private def box27639_1_gram6_run0 : Option (Grid 12) := box27639_1_gram6_run0Rows.map Grid.ofRows
private theorem box27639_1_gram6_run0_eq : (box27639_1_gram0_right.bind (run row27639Orientation.signs 1 0xa195)) = box27639_1_gram6_run0 := by decide +kernel

private theorem box27639_1_gram6_run : box27639_1_gram0_right.bind (run row27639Orientation.signs 1 0xa195) = box27639_1_gram6_run0 :=
  box27639_1_gram6_run0_eq

private def box27639_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_1_gram6_run0 0 0 1 11 (59832780975204) false).map Grid.toRows)
private def box27639_1_gram6_left : Option (Grid 12) := box27639_1_gram6_leftRows.map Grid.ofRows
private theorem box27639_1_gram6_left_eq : splitChild? row27639Orientation.signs box27639_1_gram6_run0 0 0 1 11 (59832780975204) false = box27639_1_gram6_left := by decide +kernel

private def box27639_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_1_gram6_run0 0 0 1 11 (59832780975204) true).map Grid.toRows)
private def box27639_1_gram6_right : Option (Grid 12) := box27639_1_gram6_rightRows.map Grid.ofRows
private theorem box27639_1_gram6_right_eq : splitChild? row27639Orientation.signs box27639_1_gram6_run0 0 0 1 11 (59832780975204) true = box27639_1_gram6_right := by decide +kernel

private theorem box27639_1_gram7_run : box27639_1_gram6_left.bind (run row27639Orientation.signs 0 0x0) = box27639_1_gram6_left :=
  run_from_zero row27639Orientation.signs 0 box27639_1_gram6_left

private def box27639_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_1_gram6_left 0 0 1 9 (163772071847990) false).map Grid.toRows)
private def box27639_1_gram7_left : Option (Grid 12) := box27639_1_gram7_leftRows.map Grid.ofRows
private theorem box27639_1_gram7_left_eq : splitChild? row27639Orientation.signs box27639_1_gram6_left 0 0 1 9 (163772071847990) false = box27639_1_gram7_left := by decide +kernel

private def box27639_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_1_gram6_left 0 0 1 9 (163772071847990) true).map Grid.toRows)
private def box27639_1_gram7_right : Option (Grid 12) := box27639_1_gram7_rightRows.map Grid.ofRows
private theorem box27639_1_gram7_right_eq : splitChild? row27639Orientation.signs box27639_1_gram6_left 0 0 1 9 (163772071847990) true = box27639_1_gram7_right := by decide +kernel

private def box27639_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_1_gram7_left.bind (run row27639Orientation.signs 10 0x2160602121606021216061946094968198619031))).map Grid.toRows)
private def box27639_1_gram8_run0 : Option (Grid 12) := box27639_1_gram8_run0Rows.map Grid.ofRows
private theorem box27639_1_gram8_run0_eq : (box27639_1_gram7_left.bind (run row27639Orientation.signs 10 0x2160602121606021216061946094968198619031)) = box27639_1_gram8_run0 := by decide +kernel

private theorem box27639_1_gram8_run : box27639_1_gram7_left.bind (run row27639Orientation.signs 10 0x2160602121606021216061946094968198619031) = box27639_1_gram8_run0 :=
  box27639_1_gram8_run0_eq

private def box27639_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_1_gram8_run0 0 0 1 11 (37256757602422) false).map Grid.toRows)
private def box27639_1_gram8_left : Option (Grid 12) := box27639_1_gram8_leftRows.map Grid.ofRows
private theorem box27639_1_gram8_left_eq : splitChild? row27639Orientation.signs box27639_1_gram8_run0 0 0 1 11 (37256757602422) false = box27639_1_gram8_left := by decide +kernel

private def box27639_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_1_gram8_run0 0 0 1 11 (37256757602422) true).map Grid.toRows)
private def box27639_1_gram8_right : Option (Grid 12) := box27639_1_gram8_rightRows.map Grid.ofRows
private theorem box27639_1_gram8_right_eq : splitChild? row27639Orientation.signs box27639_1_gram8_run0 0 0 1 11 (37256757602422) true = box27639_1_gram8_right := by decide +kernel

private def box27639_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_1_gram8_left.bind (run row27639Orientation.signs 1 0x86b1))).map Grid.toRows)
private def box27639_1_gram9_run0 : Option (Grid 12) := box27639_1_gram9_run0Rows.map Grid.ofRows
private theorem box27639_1_gram9_run0_eq : (box27639_1_gram8_left.bind (run row27639Orientation.signs 1 0x86b1)) = box27639_1_gram9_run0 := by decide +kernel

private theorem box27639_1_gram9_run : box27639_1_gram8_left.bind (run row27639Orientation.signs 1 0x86b1) = box27639_1_gram9_run0 :=
  box27639_1_gram9_run0_eq

private def box27639_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_1_gram9_run0 0 0 1 9 (143394730295796) false).map Grid.toRows)
private def box27639_1_gram9_left : Option (Grid 12) := box27639_1_gram9_leftRows.map Grid.ofRows
private theorem box27639_1_gram9_left_eq : splitChild? row27639Orientation.signs box27639_1_gram9_run0 0 0 1 9 (143394730295796) false = box27639_1_gram9_left := by decide +kernel

private def box27639_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_1_gram9_run0 0 0 1 9 (143394730295796) true).map Grid.toRows)
private def box27639_1_gram9_right : Option (Grid 12) := box27639_1_gram9_rightRows.map Grid.ofRows
private theorem box27639_1_gram9_right_eq : splitChild? row27639Orientation.signs box27639_1_gram9_run0 0 0 1 9 (143394730295796) true = box27639_1_gram9_right := by decide +kernel

private def box27639_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_1_gram9_left.bind (run row27639Orientation.signs 3 0x96b196819861))).map Grid.toRows)
private def box27639_1_gram10_run0 : Option (Grid 12) := box27639_1_gram10_run0Rows.map Grid.ofRows
private theorem box27639_1_gram10_run0_eq : (box27639_1_gram9_left.bind (run row27639Orientation.signs 3 0x96b196819861)) = box27639_1_gram10_run0 := by decide +kernel

private theorem box27639_1_gram10_run : box27639_1_gram9_left.bind (run row27639Orientation.signs 3 0x96b196819861) = box27639_1_gram10_run0 :=
  box27639_1_gram10_run0_eq

def box27639_1_gram10 : Tree 12 := .close 3 0x96b196819861
private theorem box27639_1_gram10_checked : box27639_1_gram10.checkToFrom row27639Orientation.signs (fun _ => false) box27639_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box27639_1_gram10_run (by decide +kernel)

private def box27639_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_1_gram9_right.bind (run row27639Orientation.signs 11 0x30616341602121606120609463814031819343919031))).map Grid.toRows)
private def box27639_1_gram11_run0 : Option (Grid 12) := box27639_1_gram11_run0Rows.map Grid.ofRows
private theorem box27639_1_gram11_run0_eq : (box27639_1_gram9_right.bind (run row27639Orientation.signs 11 0x30616341602121606120609463814031819343919031)) = box27639_1_gram11_run0 := by decide +kernel

private theorem box27639_1_gram11_run : box27639_1_gram9_right.bind (run row27639Orientation.signs 11 0x30616341602121606120609463814031819343919031) = box27639_1_gram11_run0 :=
  box27639_1_gram11_run0_eq

def box27639_1_gram11 : Tree 12 := .close 11 0x30616341602121606120609463814031819343919031
private theorem box27639_1_gram11_checked : box27639_1_gram11.checkToFrom row27639Orientation.signs (fun _ => false) box27639_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box27639_1_gram11_run (by decide +kernel)

def box27639_1_gram9 : Tree 12 := .split 1 0x86b1 1 9 (143394730295796) box27639_1_gram10 box27639_1_gram11
private theorem box27639_1_gram9_checked : box27639_1_gram9.checkToFrom row27639Orientation.signs (fun _ => false) box27639_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box27639_1_gram9_run box27639_1_gram9_left_eq box27639_1_gram9_right_eq box27639_1_gram10_checked box27639_1_gram11_checked

private def box27639_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_1_gram8_right.bind (run row27639Orientation.signs 6 0x846192b686b165b1b2613210))).map Grid.toRows)
private def box27639_1_gram12_run0 : Option (Grid 12) := box27639_1_gram12_run0Rows.map Grid.ofRows
private theorem box27639_1_gram12_run0_eq : (box27639_1_gram8_right.bind (run row27639Orientation.signs 6 0x846192b686b165b1b2613210)) = box27639_1_gram12_run0 := by decide +kernel

private theorem box27639_1_gram12_run : box27639_1_gram8_right.bind (run row27639Orientation.signs 6 0x846192b686b165b1b2613210) = box27639_1_gram12_run0 :=
  box27639_1_gram12_run0_eq

private def box27639_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_1_gram12_run0 0 0 1 9 (143394730295796) false).map Grid.toRows)
private def box27639_1_gram12_left : Option (Grid 12) := box27639_1_gram12_leftRows.map Grid.ofRows
private theorem box27639_1_gram12_left_eq : splitChild? row27639Orientation.signs box27639_1_gram12_run0 0 0 1 9 (143394730295796) false = box27639_1_gram12_left := by decide +kernel

private def box27639_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_1_gram12_run0 0 0 1 9 (143394730295796) true).map Grid.toRows)
private def box27639_1_gram12_right : Option (Grid 12) := box27639_1_gram12_rightRows.map Grid.ofRows
private theorem box27639_1_gram12_right_eq : splitChild? row27639Orientation.signs box27639_1_gram12_run0 0 0 1 9 (143394730295796) true = box27639_1_gram12_right := by decide +kernel

private def box27639_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_1_gram12_left.bind (run row27639Orientation.signs 22 0x52a9a287526365b163916381926182615261a841923121909230612060948493819343914091968198619031))).map Grid.toRows)
private def box27639_1_gram13_run0 : Option (Grid 12) := box27639_1_gram13_run0Rows.map Grid.ofRows
private theorem box27639_1_gram13_run0_eq : (box27639_1_gram12_left.bind (run row27639Orientation.signs 22 0x52a9a287526365b163916381926182615261a841923121909230612060948493819343914091968198619031)) = box27639_1_gram13_run0 := by decide +kernel

private theorem box27639_1_gram13_run : box27639_1_gram12_left.bind (run row27639Orientation.signs 22 0x52a9a287526365b163916381926182615261a841923121909230612060948493819343914091968198619031) = box27639_1_gram13_run0 :=
  box27639_1_gram13_run0_eq

def box27639_1_gram13 : Tree 12 := .close 22 0x52a9a287526365b163916381926182615261a841923121909230612060948493819343914091968198619031
private theorem box27639_1_gram13_checked : box27639_1_gram13.checkToFrom row27639Orientation.signs (fun _ => false) box27639_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box27639_1_gram13_run (by decide +kernel)

private def box27639_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_1_gram12_right.bind (run row27639Orientation.signs 11 0x30616341602121606120609463814031819343919031))).map Grid.toRows)
private def box27639_1_gram14_run0 : Option (Grid 12) := box27639_1_gram14_run0Rows.map Grid.ofRows
private theorem box27639_1_gram14_run0_eq : (box27639_1_gram12_right.bind (run row27639Orientation.signs 11 0x30616341602121606120609463814031819343919031)) = box27639_1_gram14_run0 := by decide +kernel

private theorem box27639_1_gram14_run : box27639_1_gram12_right.bind (run row27639Orientation.signs 11 0x30616341602121606120609463814031819343919031) = box27639_1_gram14_run0 :=
  box27639_1_gram14_run0_eq

def box27639_1_gram14 : Tree 12 := .close 11 0x30616341602121606120609463814031819343919031
private theorem box27639_1_gram14_checked : box27639_1_gram14.checkToFrom row27639Orientation.signs (fun _ => false) box27639_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box27639_1_gram14_run (by decide +kernel)

def box27639_1_gram12 : Tree 12 := .split 6 0x846192b686b165b1b2613210 1 9 (143394730295796) box27639_1_gram13 box27639_1_gram14
private theorem box27639_1_gram12_checked : box27639_1_gram12.checkToFrom row27639Orientation.signs (fun _ => false) box27639_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box27639_1_gram12_run box27639_1_gram12_left_eq box27639_1_gram12_right_eq box27639_1_gram13_checked box27639_1_gram14_checked

def box27639_1_gram8 : Tree 12 := .split 10 0x2160602121606021216061946094968198619031 1 11 (37256757602422) box27639_1_gram9 box27639_1_gram12
private theorem box27639_1_gram8_checked : box27639_1_gram8.checkToFrom row27639Orientation.signs (fun _ => false) box27639_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box27639_1_gram8_run box27639_1_gram8_left_eq box27639_1_gram8_right_eq box27639_1_gram9_checked box27639_1_gram12_checked

private def box27639_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_1_gram7_right.bind (run row27639Orientation.signs 10 0xa34121605210a195609498b196b1439150919031))).map Grid.toRows)
private def box27639_1_gram15_run0 : Option (Grid 12) := box27639_1_gram15_run0Rows.map Grid.ofRows
private theorem box27639_1_gram15_run0_eq : (box27639_1_gram7_right.bind (run row27639Orientation.signs 10 0xa34121605210a195609498b196b1439150919031)) = box27639_1_gram15_run0 := by decide +kernel

private theorem box27639_1_gram15_run : box27639_1_gram7_right.bind (run row27639Orientation.signs 10 0xa34121605210a195609498b196b1439150919031) = box27639_1_gram15_run0 :=
  box27639_1_gram15_run0_eq

private def box27639_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_1_gram15_run0 0 0 1 11 (37256757602422) false).map Grid.toRows)
private def box27639_1_gram15_left : Option (Grid 12) := box27639_1_gram15_leftRows.map Grid.ofRows
private theorem box27639_1_gram15_left_eq : splitChild? row27639Orientation.signs box27639_1_gram15_run0 0 0 1 11 (37256757602422) false = box27639_1_gram15_left := by decide +kernel

private def box27639_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_1_gram15_run0 0 0 1 11 (37256757602422) true).map Grid.toRows)
private def box27639_1_gram15_right : Option (Grid 12) := box27639_1_gram15_rightRows.map Grid.ofRows
private theorem box27639_1_gram15_right_eq : splitChild? row27639Orientation.signs box27639_1_gram15_run0 0 0 1 11 (37256757602422) true = box27639_1_gram15_right := by decide +kernel

private theorem box27639_1_gram16_run : box27639_1_gram15_left.bind (run row27639Orientation.signs 0 0x0) = box27639_1_gram15_left :=
  run_from_zero row27639Orientation.signs 0 box27639_1_gram15_left

private def box27639_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_1_gram15_left 0 0 1 9 (184149413400184) false).map Grid.toRows)
private def box27639_1_gram16_left : Option (Grid 12) := box27639_1_gram16_leftRows.map Grid.ofRows
private theorem box27639_1_gram16_left_eq : splitChild? row27639Orientation.signs box27639_1_gram15_left 0 0 1 9 (184149413400184) false = box27639_1_gram16_left := by decide +kernel

private def box27639_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_1_gram15_left 0 0 1 9 (184149413400184) true).map Grid.toRows)
private def box27639_1_gram16_right : Option (Grid 12) := box27639_1_gram16_rightRows.map Grid.ofRows
private theorem box27639_1_gram16_right_eq : splitChild? row27639Orientation.signs box27639_1_gram15_left 0 0 1 9 (184149413400184) true = box27639_1_gram16_right := by decide +kernel

private def box27639_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_1_gram16_left.bind (run row27639Orientation.signs 32 0x86a4a683a8638463a643a382a872635282613261a390a2905290a94021306320321052a950a982a7a28792b6a3953295a0959253a092b2618261526192316021a290a9402130321052a9a09532659283a09265b12160321052a982a7a28732659283a8416021a2902160a9409230321052a982a7a28792b6a09532658493a092b26182615261a841634160214390a2902160a94092306120321052a9a28792b660948493a09286b165b163818461b2618261a8414031602143902160a940923061203210a28792b660948493a092a06286b18461b2618261a651a8414031602143902160923061203210a28792b66094849386b165b18461b2618261a841403160214390216061206094849386b1846140316021439021606120609486b1a051403160212160619460948193439140919031))).map Grid.toRows)
private def box27639_1_gram17_run0 : Option (Grid 12) := box27639_1_gram17_run0Rows.map Grid.ofRows
private theorem box27639_1_gram17_run0_eq : (box27639_1_gram16_left.bind (run row27639Orientation.signs 32 0x86a4a683a8638463a643a382a872635282613261a390a2905290a94021306320321052a950a982a7a28792b6a3953295a0959253a092b2618261526192316021a290a9402130321052a9a09532659283a09265b12160321052a982a7a28732659283a8416021a2902160a9409230321052a982a7a28792b6a09532658493a092b26182615261a841634160214390a2902160a94092306120321052a9a28792b660948493a09286b165b163818461b2618261a8414031602143902160a940923061203210a28792b660948493a092a06286b18461b2618261a651a8414031602143902160923061203210a28792b66094849386b165b18461b2618261a841403160214390216061206094849386b1846140316021439021606120609486b1a051403160212160619460948193439140919031)) = box27639_1_gram17_run0 := by decide +kernel

private def box27639_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_1_gram17_run0.bind (run row27639Orientation.signs 32 0x86a4a683a8638463a643a382a872635282613261a390a2905290a94021306320321052a950a982a7a28792b6a3953295a0959253a092b2618261526192316021a290a9402130321052a9a09532659283a09265b12160321052a982a7a28732659283a8416021a2902160a9409230321052a982a7a28792b6a09532658493a092b26182615261a841634160214390a2902160a94092306120321052a9a28792b660948493a09286b165b163818461b2618261a8414031602143902160a940923061203210a28792b660948493a092a06286b18461b2618261a651a8414031602143902160923061203210a28792b660948493))).map Grid.toRows)
private def box27639_1_gram17_run32 : Option (Grid 12) := box27639_1_gram17_run32Rows.map Grid.ofRows
private theorem box27639_1_gram17_run32_eq : (box27639_1_gram17_run0.bind (run row27639Orientation.signs 32 0x86a4a683a8638463a643a382a872635282613261a390a2905290a94021306320321052a950a982a7a28792b6a3953295a0959253a092b2618261526192316021a290a9402130321052a9a09532659283a09265b12160321052a982a7a28732659283a8416021a2902160a9409230321052a982a7a28792b6a09532658493a092b26182615261a841634160214390a2902160a94092306120321052a9a28792b660948493a09286b165b163818461b2618261a8414031602143902160a940923061203210a28792b660948493a092a06286b18461b2618261a651a8414031602143902160923061203210a28792b660948493)) = box27639_1_gram17_run32 := by decide +kernel

private def box27639_1_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_1_gram17_run32.bind (run row27639Orientation.signs 32 0x86a4a683a8638463a643a382a872635282613261a390a2905290a94021306320321052a950a982a7a28792b6a3953295a0959253a092b2618261526192316021a290a9402130321052a9a09532659283a09265b12160321052a982a7a28732659283a8416021a2902160a9409230321052a982a7a28792b6a09532658493a092b26182615261a841634160214390a2902160a94092306120321052a9a28792b660948493a09286b165b163818461b2618261))).map Grid.toRows)
private def box27639_1_gram17_run64 : Option (Grid 12) := box27639_1_gram17_run64Rows.map Grid.ofRows
private theorem box27639_1_gram17_run64_eq : (box27639_1_gram17_run32.bind (run row27639Orientation.signs 32 0x86a4a683a8638463a643a382a872635282613261a390a2905290a94021306320321052a950a982a7a28792b6a3953295a0959253a092b2618261526192316021a290a9402130321052a9a09532659283a09265b12160321052a982a7a28732659283a8416021a2902160a9409230321052a982a7a28792b6a09532658493a092b26182615261a841634160214390a2902160a94092306120321052a9a28792b660948493a09286b165b163818461b2618261)) = box27639_1_gram17_run64 := by decide +kernel

private def box27639_1_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_1_gram17_run64.bind (run row27639Orientation.signs 32 0x86a4a683a8638463a643a382a872635282613261a390a2905290a94021306320321052a950a982a7a28792b6a3953295a0959253a092b2618261526192316021a290a9402130321052a9a09532659283a09265b12160321052a982a7a28732659283a8416021a2902160a9409230321052a9))).map Grid.toRows)
private def box27639_1_gram17_run96 : Option (Grid 12) := box27639_1_gram17_run96Rows.map Grid.ofRows
private theorem box27639_1_gram17_run96_eq : (box27639_1_gram17_run64.bind (run row27639Orientation.signs 32 0x86a4a683a8638463a643a382a872635282613261a390a2905290a94021306320321052a950a982a7a28792b6a3953295a0959253a092b2618261526192316021a290a9402130321052a9a09532659283a09265b12160321052a982a7a28732659283a8416021a2902160a9409230321052a9)) = box27639_1_gram17_run96 := by decide +kernel

private def box27639_1_gram17_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_1_gram17_run96.bind (run row27639Orientation.signs 25 0x86a4a683a8638463a643a382a872635282613261a390a2905290a94021306320321052a950a982a7a28792b6a3953295a095))).map Grid.toRows)
private def box27639_1_gram17_run128 : Option (Grid 12) := box27639_1_gram17_run128Rows.map Grid.ofRows
private theorem box27639_1_gram17_run128_eq : (box27639_1_gram17_run96.bind (run row27639Orientation.signs 25 0x86a4a683a8638463a643a382a872635282613261a390a2905290a94021306320321052a950a982a7a28792b6a3953295a095)) = box27639_1_gram17_run128 := by decide +kernel

private theorem box27639_1_gram17_run : box27639_1_gram16_left.bind (run row27639Orientation.signs 153 0x86a4a683a8638463a643a382a872635282613261a390a2905290a94021306320321052a950a982a7a28792b6a3953295a0959253a092b2618261526192316021a290a9402130321052a9a09532659283a09265b12160321052a982a7a28732659283a8416021a2902160a9409230321052a982a7a28792b6a09532658493a092b26182615261a841634160214390a2902160a94092306120321052a9a28792b660948493a09286b165b163818461b2618261a8414031602143902160a940923061203210a28792b660948493a092a06286b18461b2618261a651a8414031602143902160923061203210a28792b66094849386b165b18461b2618261a841403160214390216061206094849386b1846140316021439021606120609486b1a051403160212160619460948193439140919031) = box27639_1_gram17_run128 :=
  run_from_eq row27639Orientation.signs 32 121 0x86a4a683a8638463a643a382a872635282613261a390a2905290a94021306320321052a950a982a7a28792b6a3953295a0959253a092b2618261526192316021a290a9402130321052a9a09532659283a09265b12160321052a982a7a28732659283a8416021a2902160a9409230321052a982a7a28792b6a09532658493a092b26182615261a841634160214390a2902160a94092306120321052a9a28792b660948493a09286b165b163818461b2618261a8414031602143902160a940923061203210a28792b660948493a092a06286b18461b2618261a651a8414031602143902160923061203210a28792b66094849386b165b18461b2618261a841403160214390216061206094849386b1846140316021439021606120609486b1a051403160212160619460948193439140919031 box27639_1_gram17_run0_eq (run_from_eq row27639Orientation.signs 32 89 0x86a4a683a8638463a643a382a872635282613261a390a2905290a94021306320321052a950a982a7a28792b6a3953295a0959253a092b2618261526192316021a290a9402130321052a9a09532659283a09265b12160321052a982a7a28732659283a8416021a2902160a9409230321052a982a7a28792b6a09532658493a092b26182615261a841634160214390a2902160a94092306120321052a9a28792b660948493a09286b165b163818461b2618261a8414031602143902160a940923061203210a28792b660948493a092a06286b18461b2618261a651a8414031602143902160923061203210a28792b660948493 box27639_1_gram17_run32_eq (run_from_eq row27639Orientation.signs 32 57 0x86a4a683a8638463a643a382a872635282613261a390a2905290a94021306320321052a950a982a7a28792b6a3953295a0959253a092b2618261526192316021a290a9402130321052a9a09532659283a09265b12160321052a982a7a28732659283a8416021a2902160a9409230321052a982a7a28792b6a09532658493a092b26182615261a841634160214390a2902160a94092306120321052a9a28792b660948493a09286b165b163818461b2618261 box27639_1_gram17_run64_eq (run_from_eq row27639Orientation.signs 32 25 0x86a4a683a8638463a643a382a872635282613261a390a2905290a94021306320321052a950a982a7a28792b6a3953295a0959253a092b2618261526192316021a290a9402130321052a9a09532659283a09265b12160321052a982a7a28732659283a8416021a2902160a9409230321052a9 box27639_1_gram17_run96_eq (box27639_1_gram17_run128_eq))))

def box27639_1_gram17 : Tree 12 := .close 153 0x86a4a683a8638463a643a382a872635282613261a390a2905290a94021306320321052a950a982a7a28792b6a3953295a0959253a092b2618261526192316021a290a9402130321052a9a09532659283a09265b12160321052a982a7a28732659283a8416021a2902160a9409230321052a982a7a28792b6a09532658493a092b26182615261a841634160214390a2902160a94092306120321052a9a28792b660948493a09286b165b163818461b2618261a8414031602143902160a940923061203210a28792b660948493a092a06286b18461b2618261a651a8414031602143902160923061203210a28792b66094849386b165b18461b2618261a841403160214390216061206094849386b1846140316021439021606120609486b1a051403160212160619460948193439140919031
private theorem box27639_1_gram17_checked : box27639_1_gram17.checkToFrom row27639Orientation.signs (fun _ => false) box27639_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box27639_1_gram17_run (by decide +kernel)

private def box27639_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_1_gram16_right.bind (run row27639Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27639_1_gram18_run0 : Option (Grid 12) := box27639_1_gram18_run0Rows.map Grid.ofRows
private theorem box27639_1_gram18_run0_eq : (box27639_1_gram16_right.bind (run row27639Orientation.signs 1 0x9051)) = box27639_1_gram18_run0 := by decide +kernel

private theorem box27639_1_gram18_run : box27639_1_gram16_right.bind (run row27639Orientation.signs 1 0x9051) = box27639_1_gram18_run0 :=
  box27639_1_gram18_run0_eq

def box27639_1_gram18 : Tree 12 := .close 1 0x9051
private theorem box27639_1_gram18_checked : box27639_1_gram18.checkToFrom row27639Orientation.signs (fun _ => false) box27639_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box27639_1_gram18_run (by decide +kernel)

def box27639_1_gram16 : Tree 12 := .split 0 0x0 1 9 (184149413400184) box27639_1_gram17 box27639_1_gram18
private theorem box27639_1_gram16_checked : box27639_1_gram16.checkToFrom row27639Orientation.signs (fun _ => false) box27639_1_gram15_left = true :=
  Tree.checkToFrom_split_eq box27639_1_gram16_run box27639_1_gram16_left_eq box27639_1_gram16_right_eq box27639_1_gram17_checked box27639_1_gram18_checked

private def box27639_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_1_gram15_right.bind (run row27639Orientation.signs 32 0x9152913252b1b261526132619231632121306320321092b663953295b261526192312130321032955261216092b696b165b1b26160212160619496b160212160b210619496b195b1b0916310))).map Grid.toRows)
private def box27639_1_gram19_run0 : Option (Grid 12) := box27639_1_gram19_run0Rows.map Grid.ofRows
private theorem box27639_1_gram19_run0_eq : (box27639_1_gram15_right.bind (run row27639Orientation.signs 32 0x9152913252b1b261526132619231632121306320321092b663953295b261526192312130321032955261216092b696b165b1b26160212160619496b160212160b210619496b195b1b0916310)) = box27639_1_gram19_run0 := by decide +kernel

private def box27639_1_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_1_gram19_run0.bind (run row27639Orientation.signs 6 0x9152913252b1b26152613261))).map Grid.toRows)
private def box27639_1_gram19_run32 : Option (Grid 12) := box27639_1_gram19_run32Rows.map Grid.ofRows
private theorem box27639_1_gram19_run32_eq : (box27639_1_gram19_run0.bind (run row27639Orientation.signs 6 0x9152913252b1b26152613261)) = box27639_1_gram19_run32 := by decide +kernel

private theorem box27639_1_gram19_run : box27639_1_gram15_right.bind (run row27639Orientation.signs 38 0x9152913252b1b261526132619231632121306320321092b663953295b261526192312130321032955261216092b696b165b1b26160212160619496b160212160b210619496b195b1b0916310) = box27639_1_gram19_run32 :=
  run_from_eq row27639Orientation.signs 32 6 0x9152913252b1b261526132619231632121306320321092b663953295b261526192312130321032955261216092b696b165b1b26160212160619496b160212160b210619496b195b1b0916310 box27639_1_gram19_run0_eq (box27639_1_gram19_run32_eq)

def box27639_1_gram19 : Tree 12 := .close 38 0x9152913252b1b261526132619231632121306320321092b663953295b261526192312130321032955261216092b696b165b1b26160212160619496b160212160b210619496b195b1b0916310
private theorem box27639_1_gram19_checked : box27639_1_gram19.checkToFrom row27639Orientation.signs (fun _ => false) box27639_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box27639_1_gram19_run (by decide +kernel)

def box27639_1_gram15 : Tree 12 := .split 10 0xa34121605210a195609498b196b1439150919031 1 11 (37256757602422) box27639_1_gram16 box27639_1_gram19
private theorem box27639_1_gram15_checked : box27639_1_gram15.checkToFrom row27639Orientation.signs (fun _ => false) box27639_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box27639_1_gram15_run box27639_1_gram15_left_eq box27639_1_gram15_right_eq box27639_1_gram16_checked box27639_1_gram19_checked

def box27639_1_gram7 : Tree 12 := .split 0 0x0 1 9 (163772071847990) box27639_1_gram8 box27639_1_gram15
private theorem box27639_1_gram7_checked : box27639_1_gram7.checkToFrom row27639Orientation.signs (fun _ => false) box27639_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box27639_1_gram7_run box27639_1_gram7_left_eq box27639_1_gram7_right_eq box27639_1_gram8_checked box27639_1_gram15_checked

private def box27639_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_1_gram6_right.bind (run row27639Orientation.signs 19 0x6194819391b661946021216091b661946021216091b661946021216091b6609498b196b186b1))).map Grid.toRows)
private def box27639_1_gram20_run0 : Option (Grid 12) := box27639_1_gram20_run0Rows.map Grid.ofRows
private theorem box27639_1_gram20_run0_eq : (box27639_1_gram6_right.bind (run row27639Orientation.signs 19 0x6194819391b661946021216091b661946021216091b661946021216091b6609498b196b186b1)) = box27639_1_gram20_run0 := by decide +kernel

private theorem box27639_1_gram20_run : box27639_1_gram6_right.bind (run row27639Orientation.signs 19 0x6194819391b661946021216091b661946021216091b661946021216091b6609498b196b186b1) = box27639_1_gram20_run0 :=
  box27639_1_gram20_run0_eq

private def box27639_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_1_gram20_run0 0 0 1 9 (156262080702997) false).map Grid.toRows)
private def box27639_1_gram20_left : Option (Grid 12) := box27639_1_gram20_leftRows.map Grid.ofRows
private theorem box27639_1_gram20_left_eq : splitChild? row27639Orientation.signs box27639_1_gram20_run0 0 0 1 9 (156262080702997) false = box27639_1_gram20_left := by decide +kernel

private def box27639_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_1_gram20_run0 0 0 1 9 (156262080702997) true).map Grid.toRows)
private def box27639_1_gram20_right : Option (Grid 12) := box27639_1_gram20_rightRows.map Grid.ofRows
private theorem box27639_1_gram20_right_eq : splitChild? row27639Orientation.signs box27639_1_gram20_run0 0 0 1 9 (156262080702997) true = box27639_1_gram20_right := by decide +kernel

private def box27639_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_1_gram20_left.bind (run row27639Orientation.signs 32 0x32103265216552a9a28792b66395a2959253b26182615261a841216032103295928365b18491926182615261602121606120321096b898b692b6b18661946094819365b163818461b26140316021216096b898b6b186619460948493439196819861903160212160))).map Grid.toRows)
private def box27639_1_gram21_run0 : Option (Grid 12) := box27639_1_gram21_run0Rows.map Grid.ofRows
private theorem box27639_1_gram21_run0_eq : (box27639_1_gram20_left.bind (run row27639Orientation.signs 32 0x32103265216552a9a28792b66395a2959253b26182615261a841216032103295928365b18491926182615261602121606120321096b898b692b6b18661946094819365b163818461b26140316021216096b898b6b186619460948493439196819861903160212160)) = box27639_1_gram21_run0 := by decide +kernel

private def box27639_1_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_1_gram21_run0.bind (run row27639Orientation.signs 20 0x32103265216552a9a28792b66395a2959253b26182615261a841216032103295928365b184919261))).map Grid.toRows)
private def box27639_1_gram21_run32 : Option (Grid 12) := box27639_1_gram21_run32Rows.map Grid.ofRows
private theorem box27639_1_gram21_run32_eq : (box27639_1_gram21_run0.bind (run row27639Orientation.signs 20 0x32103265216552a9a28792b66395a2959253b26182615261a841216032103295928365b184919261)) = box27639_1_gram21_run32 := by decide +kernel

private theorem box27639_1_gram21_run : box27639_1_gram20_left.bind (run row27639Orientation.signs 52 0x32103265216552a9a28792b66395a2959253b26182615261a841216032103295928365b18491926182615261602121606120321096b898b692b6b18661946094819365b163818461b26140316021216096b898b6b186619460948493439196819861903160212160) = box27639_1_gram21_run32 :=
  run_from_eq row27639Orientation.signs 32 20 0x32103265216552a9a28792b66395a2959253b26182615261a841216032103295928365b18491926182615261602121606120321096b898b692b6b18661946094819365b163818461b26140316021216096b898b6b186619460948493439196819861903160212160 box27639_1_gram21_run0_eq (box27639_1_gram21_run32_eq)

def box27639_1_gram21 : Tree 12 := .close 52 0x32103265216552a9a28792b66395a2959253b26182615261a841216032103295928365b18491926182615261602121606120321096b898b692b6b18661946094819365b163818461b26140316021216096b898b6b186619460948493439196819861903160212160
private theorem box27639_1_gram21_checked : box27639_1_gram21.checkToFrom row27639Orientation.signs (fun _ => false) box27639_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box27639_1_gram21_run (by decide +kernel)

private def box27639_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_1_gram20_right.bind (run row27639Orientation.signs 1 0xb091))).map Grid.toRows)
private def box27639_1_gram22_run0 : Option (Grid 12) := box27639_1_gram22_run0Rows.map Grid.ofRows
private theorem box27639_1_gram22_run0_eq : (box27639_1_gram20_right.bind (run row27639Orientation.signs 1 0xb091)) = box27639_1_gram22_run0 := by decide +kernel

private theorem box27639_1_gram22_run : box27639_1_gram20_right.bind (run row27639Orientation.signs 1 0xb091) = box27639_1_gram22_run0 :=
  box27639_1_gram22_run0_eq

def box27639_1_gram22 : Tree 12 := .close 1 0xb091
private theorem box27639_1_gram22_checked : box27639_1_gram22.checkToFrom row27639Orientation.signs (fun _ => false) box27639_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box27639_1_gram22_run (by decide +kernel)

def box27639_1_gram20 : Tree 12 := .split 19 0x6194819391b661946021216091b661946021216091b661946021216091b6609498b196b186b1 1 9 (156262080702997) box27639_1_gram21 box27639_1_gram22
private theorem box27639_1_gram20_checked : box27639_1_gram20.checkToFrom row27639Orientation.signs (fun _ => false) box27639_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box27639_1_gram20_run box27639_1_gram20_left_eq box27639_1_gram20_right_eq box27639_1_gram21_checked box27639_1_gram22_checked

def box27639_1_gram6 : Tree 12 := .split 1 0xa195 1 11 (59832780975204) box27639_1_gram7 box27639_1_gram20
private theorem box27639_1_gram6_checked : box27639_1_gram6.checkToFrom row27639Orientation.signs (fun _ => false) box27639_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27639_1_gram6_run box27639_1_gram6_left_eq box27639_1_gram6_right_eq box27639_1_gram7_checked box27639_1_gram20_checked

def box27639_1_gram0 : Tree 12 := .split 0 0x0 1 9 (123017388743602) box27639_1_gram1 box27639_1_gram6
private theorem box27639_1_gram0_checked : box27639_1_gram0.checkToFrom row27639Orientation.signs (fun _ => false) box27639_1_start = true :=
  Tree.checkToFrom_split_eq box27639_1_gram0_run box27639_1_gram0_left_eq box27639_1_gram0_right_eq box27639_1_gram1_checked box27639_1_gram6_checked

def box27639_1 : CoherenceTree 12 := .box box27639_1_gram0

theorem box27639_1_checked : box27639_1.withAngles row27639Pattern row27639Orientation.signs row27639Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27639Pattern) (s := row27639Orientation.signs) (cuts := row27639Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27639_1_gram0)
    box27639_1_start_eq box27639_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
