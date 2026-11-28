module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27639 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27639_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27639Pattern row27639Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27639_4_start : Option (Grid 12) := box27639_4_startRows.map Grid.ofRows
private theorem box27639_4_start_eq : (some (angleStart row27639Pattern row27639Cuts (205265626766245, 205635062673177))) = box27639_4_start := by decide +kernel

private def box27639_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_start.bind (run row27639Orientation.signs 2 0x86b19140))).map Grid.toRows)
private def box27639_4_gram0_run0 : Option (Grid 12) := box27639_4_gram0_run0Rows.map Grid.ofRows
private theorem box27639_4_gram0_run0_eq : (box27639_4_start.bind (run row27639Orientation.signs 2 0x86b19140)) = box27639_4_gram0_run0 := by decide +kernel

private theorem box27639_4_gram0_run : box27639_4_start.bind (run row27639Orientation.signs 2 0x86b19140) = box27639_4_gram0_run0 :=
  box27639_4_gram0_run0_eq

private def box27639_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_4_gram0_run0 0 0 1 9 (124692501956672) false).map Grid.toRows)
private def box27639_4_gram0_left : Option (Grid 12) := box27639_4_gram0_leftRows.map Grid.ofRows
private theorem box27639_4_gram0_left_eq : splitChild? row27639Orientation.signs box27639_4_gram0_run0 0 0 1 9 (124692501956672) false = box27639_4_gram0_left := by decide +kernel

private def box27639_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_4_gram0_run0 0 0 1 9 (124692501956672) true).map Grid.toRows)
private def box27639_4_gram0_right : Option (Grid 12) := box27639_4_gram0_rightRows.map Grid.ofRows
private theorem box27639_4_gram0_right_eq : splitChild? row27639Orientation.signs box27639_4_gram0_run0 0 0 1 9 (124692501956672) true = box27639_4_gram0_right := by decide +kernel

private def box27639_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram0_left.bind (run row27639Orientation.signs 3 0xa19496819861))).map Grid.toRows)
private def box27639_4_gram1_run0 : Option (Grid 12) := box27639_4_gram1_run0Rows.map Grid.ofRows
private theorem box27639_4_gram1_run0_eq : (box27639_4_gram0_left.bind (run row27639Orientation.signs 3 0xa19496819861)) = box27639_4_gram1_run0 := by decide +kernel

private theorem box27639_4_gram1_run : box27639_4_gram0_left.bind (run row27639Orientation.signs 3 0xa19496819861) = box27639_4_gram1_run0 :=
  box27639_4_gram1_run0_eq

private def box27639_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_4_gram1_run0 0 0 1 11 (59477511443320) false).map Grid.toRows)
private def box27639_4_gram1_left : Option (Grid 12) := box27639_4_gram1_leftRows.map Grid.ofRows
private theorem box27639_4_gram1_left_eq : splitChild? row27639Orientation.signs box27639_4_gram1_run0 0 0 1 11 (59477511443320) false = box27639_4_gram1_left := by decide +kernel

private def box27639_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_4_gram1_run0 0 0 1 11 (59477511443320) true).map Grid.toRows)
private def box27639_4_gram1_right : Option (Grid 12) := box27639_4_gram1_rightRows.map Grid.ofRows
private theorem box27639_4_gram1_right_eq : splitChild? row27639Orientation.signs box27639_4_gram1_run0 0 0 1 11 (59477511443320) true = box27639_4_gram1_right := by decide +kernel

private def box27639_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram1_left.bind (run row27639Orientation.signs 32 0x918698b196b191b6619481939681986191b6619481939681986191b6619481939681986191b6619481939681986191b661948193968191b6619491b69681986191b6))).map Grid.toRows)
private def box27639_4_gram2_run0 : Option (Grid 12) := box27639_4_gram2_run0Rows.map Grid.ofRows
private theorem box27639_4_gram2_run0_eq : (box27639_4_gram1_left.bind (run row27639Orientation.signs 32 0x918698b196b191b6619481939681986191b6619481939681986191b6619481939681986191b6619481939681986191b661948193968191b6619491b69681986191b6)) = box27639_4_gram2_run0 := by decide +kernel

private def box27639_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram2_run0.bind (run row27639Orientation.signs 1 0x9186))).map Grid.toRows)
private def box27639_4_gram2_run32 : Option (Grid 12) := box27639_4_gram2_run32Rows.map Grid.ofRows
private theorem box27639_4_gram2_run32_eq : (box27639_4_gram2_run0.bind (run row27639Orientation.signs 1 0x9186)) = box27639_4_gram2_run32 := by decide +kernel

private theorem box27639_4_gram2_run : box27639_4_gram1_left.bind (run row27639Orientation.signs 33 0x918698b196b191b6619481939681986191b6619481939681986191b6619481939681986191b6619481939681986191b661948193968191b6619491b69681986191b6) = box27639_4_gram2_run32 :=
  run_from_eq row27639Orientation.signs 32 1 0x918698b196b191b6619481939681986191b6619481939681986191b6619481939681986191b6619481939681986191b661948193968191b6619491b69681986191b6 box27639_4_gram2_run0_eq (box27639_4_gram2_run32_eq)

def box27639_4_gram2 : Tree 12 := .close 33 0x918698b196b191b6619481939681986191b6619481939681986191b6619481939681986191b6619481939681986191b661948193968191b6619491b69681986191b6
private theorem box27639_4_gram2_checked : box27639_4_gram2.checkToFrom row27639Orientation.signs (fun _ => false) box27639_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box27639_4_gram2_run (by decide +kernel)

private def box27639_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram1_right.bind (run row27639Orientation.signs 9 0x65b1b186918661948193918696b898b686b1))).map Grid.toRows)
private def box27639_4_gram3_run0 : Option (Grid 12) := box27639_4_gram3_run0Rows.map Grid.ofRows
private theorem box27639_4_gram3_run0_eq : (box27639_4_gram1_right.bind (run row27639Orientation.signs 9 0x65b1b186918661948193918696b898b686b1)) = box27639_4_gram3_run0 := by decide +kernel

private theorem box27639_4_gram3_run : box27639_4_gram1_right.bind (run row27639Orientation.signs 9 0x65b1b186918661948193918696b898b686b1) = box27639_4_gram3_run0 :=
  box27639_4_gram3_run0_eq

private def box27639_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_4_gram3_run0 0 0 1 9 (94229360456435) false).map Grid.toRows)
private def box27639_4_gram3_left : Option (Grid 12) := box27639_4_gram3_leftRows.map Grid.ofRows
private theorem box27639_4_gram3_left_eq : splitChild? row27639Orientation.signs box27639_4_gram3_run0 0 0 1 9 (94229360456435) false = box27639_4_gram3_left := by decide +kernel

private def box27639_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_4_gram3_run0 0 0 1 9 (94229360456435) true).map Grid.toRows)
private def box27639_4_gram3_right : Option (Grid 12) := box27639_4_gram3_rightRows.map Grid.ofRows
private theorem box27639_4_gram3_right_eq : splitChild? row27639Orientation.signs box27639_4_gram3_run0 0 0 1 9 (94229360456435) true = box27639_4_gram3_right := by decide +kernel

private def box27639_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram3_left.bind (run row27639Orientation.signs 7 0x9165619496b16591968198619561))).map Grid.toRows)
private def box27639_4_gram4_run0 : Option (Grid 12) := box27639_4_gram4_run0Rows.map Grid.ofRows
private theorem box27639_4_gram4_run0_eq : (box27639_4_gram3_left.bind (run row27639Orientation.signs 7 0x9165619496b16591968198619561)) = box27639_4_gram4_run0 := by decide +kernel

private theorem box27639_4_gram4_run : box27639_4_gram3_left.bind (run row27639Orientation.signs 7 0x9165619496b16591968198619561) = box27639_4_gram4_run0 :=
  box27639_4_gram4_run0_eq

def box27639_4_gram4 : Tree 12 := .close 7 0x9165619496b16591968198619561
private theorem box27639_4_gram4_checked : box27639_4_gram4.checkToFrom row27639Orientation.signs (fun _ => false) box27639_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box27639_4_gram4_run (by decide +kernel)

private def box27639_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram3_right.bind (run row27639Orientation.signs 32 0xa920a287a295a09550919261826152615061a051a841923121906120321092b660948493819350b19681b0819861b261b06140312160b186619460948193439180919031))).map Grid.toRows)
private def box27639_4_gram5_run0 : Option (Grid 12) := box27639_4_gram5_run0Rows.map Grid.ofRows
private theorem box27639_4_gram5_run0_eq : (box27639_4_gram3_right.bind (run row27639Orientation.signs 32 0xa920a287a295a09550919261826152615061a051a841923121906120321092b660948493819350b19681b0819861b261b06140312160b186619460948193439180919031)) = box27639_4_gram5_run0 := by decide +kernel

private def box27639_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram5_run0.bind (run row27639Orientation.signs 2 0xa920a287))).map Grid.toRows)
private def box27639_4_gram5_run32 : Option (Grid 12) := box27639_4_gram5_run32Rows.map Grid.ofRows
private theorem box27639_4_gram5_run32_eq : (box27639_4_gram5_run0.bind (run row27639Orientation.signs 2 0xa920a287)) = box27639_4_gram5_run32 := by decide +kernel

private theorem box27639_4_gram5_run : box27639_4_gram3_right.bind (run row27639Orientation.signs 34 0xa920a287a295a09550919261826152615061a051a841923121906120321092b660948493819350b19681b0819861b261b06140312160b186619460948193439180919031) = box27639_4_gram5_run32 :=
  run_from_eq row27639Orientation.signs 32 2 0xa920a287a295a09550919261826152615061a051a841923121906120321092b660948493819350b19681b0819861b261b06140312160b186619460948193439180919031 box27639_4_gram5_run0_eq (box27639_4_gram5_run32_eq)

def box27639_4_gram5 : Tree 12 := .close 34 0xa920a287a295a09550919261826152615061a051a841923121906120321092b660948493819350b19681b0819861b261b06140312160b186619460948193439180919031
private theorem box27639_4_gram5_checked : box27639_4_gram5.checkToFrom row27639Orientation.signs (fun _ => false) box27639_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box27639_4_gram5_run (by decide +kernel)

def box27639_4_gram3 : Tree 12 := .split 9 0x65b1b186918661948193918696b898b686b1 1 9 (94229360456435) box27639_4_gram4 box27639_4_gram5
private theorem box27639_4_gram3_checked : box27639_4_gram3.checkToFrom row27639Orientation.signs (fun _ => false) box27639_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27639_4_gram3_run box27639_4_gram3_left_eq box27639_4_gram3_right_eq box27639_4_gram4_checked box27639_4_gram5_checked

def box27639_4_gram1 : Tree 12 := .split 3 0xa19496819861 1 11 (59477511443320) box27639_4_gram2 box27639_4_gram3
private theorem box27639_4_gram1_checked : box27639_4_gram1.checkToFrom row27639Orientation.signs (fun _ => false) box27639_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27639_4_gram1_run box27639_4_gram1_left_eq box27639_4_gram1_right_eq box27639_4_gram2_checked box27639_4_gram3_checked

private def box27639_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram0_right.bind (run row27639Orientation.signs 1 0xa195))).map Grid.toRows)
private def box27639_4_gram6_run0 : Option (Grid 12) := box27639_4_gram6_run0Rows.map Grid.ofRows
private theorem box27639_4_gram6_run0_eq : (box27639_4_gram0_right.bind (run row27639Orientation.signs 1 0xa195)) = box27639_4_gram6_run0 := by decide +kernel

private theorem box27639_4_gram6_run : box27639_4_gram0_right.bind (run row27639Orientation.signs 1 0xa195) = box27639_4_gram6_run0 :=
  box27639_4_gram6_run0_eq

private def box27639_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_4_gram6_run0 0 0 1 11 (59477511443320) false).map Grid.toRows)
private def box27639_4_gram6_left : Option (Grid 12) := box27639_4_gram6_leftRows.map Grid.ofRows
private theorem box27639_4_gram6_left_eq : splitChild? row27639Orientation.signs box27639_4_gram6_run0 0 0 1 11 (59477511443320) false = box27639_4_gram6_left := by decide +kernel

private def box27639_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_4_gram6_run0 0 0 1 11 (59477511443320) true).map Grid.toRows)
private def box27639_4_gram6_right : Option (Grid 12) := box27639_4_gram6_rightRows.map Grid.ofRows
private theorem box27639_4_gram6_right_eq : splitChild? row27639Orientation.signs box27639_4_gram6_run0 0 0 1 11 (59477511443320) true = box27639_4_gram6_right := by decide +kernel

private theorem box27639_4_gram7_run : box27639_4_gram6_left.bind (run row27639Orientation.signs 0 0x0) = box27639_4_gram6_left :=
  run_from_zero row27639Orientation.signs 0 box27639_4_gram6_left

private def box27639_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_4_gram6_left 0 0 1 9 (165163782314924) false).map Grid.toRows)
private def box27639_4_gram7_left : Option (Grid 12) := box27639_4_gram7_leftRows.map Grid.ofRows
private theorem box27639_4_gram7_left_eq : splitChild? row27639Orientation.signs box27639_4_gram6_left 0 0 1 9 (165163782314924) false = box27639_4_gram7_left := by decide +kernel

private def box27639_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_4_gram6_left 0 0 1 9 (165163782314924) true).map Grid.toRows)
private def box27639_4_gram7_right : Option (Grid 12) := box27639_4_gram7_rightRows.map Grid.ofRows
private theorem box27639_4_gram7_right_eq : splitChild? row27639Orientation.signs box27639_4_gram6_left 0 0 1 9 (165163782314924) true = box27639_4_gram7_right := by decide +kernel

private def box27639_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram7_left.bind (run row27639Orientation.signs 10 0x6021216061946094819396819861819398619031))).map Grid.toRows)
private def box27639_4_gram8_run0 : Option (Grid 12) := box27639_4_gram8_run0Rows.map Grid.ofRows
private theorem box27639_4_gram8_run0_eq : (box27639_4_gram7_left.bind (run row27639Orientation.signs 10 0x6021216061946094819396819861819398619031)) = box27639_4_gram8_run0 := by decide +kernel

private theorem box27639_4_gram8_run : box27639_4_gram7_left.bind (run row27639Orientation.signs 10 0x6021216061946094819396819861819398619031) = box27639_4_gram8_run0 :=
  box27639_4_gram8_run0_eq

private def box27639_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_4_gram8_run0 0 0 1 11 (38691225685615) false).map Grid.toRows)
private def box27639_4_gram8_left : Option (Grid 12) := box27639_4_gram8_leftRows.map Grid.ofRows
private theorem box27639_4_gram8_left_eq : splitChild? row27639Orientation.signs box27639_4_gram8_run0 0 0 1 11 (38691225685615) false = box27639_4_gram8_left := by decide +kernel

private def box27639_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_4_gram8_run0 0 0 1 11 (38691225685615) true).map Grid.toRows)
private def box27639_4_gram8_right : Option (Grid 12) := box27639_4_gram8_rightRows.map Grid.ofRows
private theorem box27639_4_gram8_right_eq : splitChild? row27639Orientation.signs box27639_4_gram8_run0 0 0 1 11 (38691225685615) true = box27639_4_gram8_right := by decide +kernel

private def box27639_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram8_left.bind (run row27639Orientation.signs 1 0x86b1))).map Grid.toRows)
private def box27639_4_gram9_run0 : Option (Grid 12) := box27639_4_gram9_run0Rows.map Grid.ofRows
private theorem box27639_4_gram9_run0_eq : (box27639_4_gram8_left.bind (run row27639Orientation.signs 1 0x86b1)) = box27639_4_gram9_run0 := by decide +kernel

private theorem box27639_4_gram9_run : box27639_4_gram8_left.bind (run row27639Orientation.signs 1 0x86b1) = box27639_4_gram9_run0 :=
  box27639_4_gram9_run0_eq

private def box27639_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_4_gram9_run0 0 0 1 9 (144928142135798) false).map Grid.toRows)
private def box27639_4_gram9_left : Option (Grid 12) := box27639_4_gram9_leftRows.map Grid.ofRows
private theorem box27639_4_gram9_left_eq : splitChild? row27639Orientation.signs box27639_4_gram9_run0 0 0 1 9 (144928142135798) false = box27639_4_gram9_left := by decide +kernel

private def box27639_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_4_gram9_run0 0 0 1 9 (144928142135798) true).map Grid.toRows)
private def box27639_4_gram9_right : Option (Grid 12) := box27639_4_gram9_rightRows.map Grid.ofRows
private theorem box27639_4_gram9_right_eq : splitChild? row27639Orientation.signs box27639_4_gram9_run0 0 0 1 9 (144928142135798) true = box27639_4_gram9_right := by decide +kernel

private def box27639_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram9_left.bind (run row27639Orientation.signs 3 0x96b196819861))).map Grid.toRows)
private def box27639_4_gram10_run0 : Option (Grid 12) := box27639_4_gram10_run0Rows.map Grid.ofRows
private theorem box27639_4_gram10_run0_eq : (box27639_4_gram9_left.bind (run row27639Orientation.signs 3 0x96b196819861)) = box27639_4_gram10_run0 := by decide +kernel

private theorem box27639_4_gram10_run : box27639_4_gram9_left.bind (run row27639Orientation.signs 3 0x96b196819861) = box27639_4_gram10_run0 :=
  box27639_4_gram10_run0_eq

def box27639_4_gram10 : Tree 12 := .close 3 0x96b196819861
private theorem box27639_4_gram10_checked : box27639_4_gram10.checkToFrom row27639Orientation.signs (fun _ => false) box27639_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box27639_4_gram10_run (by decide +kernel)

private def box27639_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram9_right.bind (run row27639Orientation.signs 15 0x40b9b461b061602121606120609440316021216061946094439140919031))).map Grid.toRows)
private def box27639_4_gram11_run0 : Option (Grid 12) := box27639_4_gram11_run0Rows.map Grid.ofRows
private theorem box27639_4_gram11_run0_eq : (box27639_4_gram9_right.bind (run row27639Orientation.signs 15 0x40b9b461b061602121606120609440316021216061946094439140919031)) = box27639_4_gram11_run0 := by decide +kernel

private theorem box27639_4_gram11_run : box27639_4_gram9_right.bind (run row27639Orientation.signs 15 0x40b9b461b061602121606120609440316021216061946094439140919031) = box27639_4_gram11_run0 :=
  box27639_4_gram11_run0_eq

def box27639_4_gram11 : Tree 12 := .close 15 0x40b9b461b061602121606120609440316021216061946094439140919031
private theorem box27639_4_gram11_checked : box27639_4_gram11.checkToFrom row27639Orientation.signs (fun _ => false) box27639_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box27639_4_gram11_run (by decide +kernel)

def box27639_4_gram9 : Tree 12 := .split 1 0x86b1 1 9 (144928142135798) box27639_4_gram10 box27639_4_gram11
private theorem box27639_4_gram9_checked : box27639_4_gram9.checkToFrom row27639Orientation.signs (fun _ => false) box27639_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box27639_4_gram9_run box27639_4_gram9_left_eq box27639_4_gram9_right_eq box27639_4_gram10_checked box27639_4_gram11_checked

private def box27639_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram8_right.bind (run row27639Orientation.signs 4 0x846186b165b13210))).map Grid.toRows)
private def box27639_4_gram12_run0 : Option (Grid 12) := box27639_4_gram12_run0Rows.map Grid.ofRows
private theorem box27639_4_gram12_run0_eq : (box27639_4_gram8_right.bind (run row27639Orientation.signs 4 0x846186b165b13210)) = box27639_4_gram12_run0 := by decide +kernel

private theorem box27639_4_gram12_run : box27639_4_gram8_right.bind (run row27639Orientation.signs 4 0x846186b165b13210) = box27639_4_gram12_run0 :=
  box27639_4_gram12_run0_eq

private def box27639_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_4_gram12_run0 0 0 1 9 (144928142135798) false).map Grid.toRows)
private def box27639_4_gram12_left : Option (Grid 12) := box27639_4_gram12_leftRows.map Grid.ofRows
private theorem box27639_4_gram12_left_eq : splitChild? row27639Orientation.signs box27639_4_gram12_run0 0 0 1 9 (144928142135798) false = box27639_4_gram12_left := by decide +kernel

private def box27639_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_4_gram12_run0 0 0 1 9 (144928142135798) true).map Grid.toRows)
private def box27639_4_gram12_right : Option (Grid 12) := box27639_4_gram12_rightRows.map Grid.ofRows
private theorem box27639_4_gram12_right_eq : splitChild? row27639Orientation.signs box27639_4_gram12_run0 0 0 1 9 (144928142135798) true = box27639_4_gram12_right := by decide +kernel

private def box27639_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram12_left.bind (run row27639Orientation.signs 5 0x61206094403143919031))).map Grid.toRows)
private def box27639_4_gram13_run0 : Option (Grid 12) := box27639_4_gram13_run0Rows.map Grid.ofRows
private theorem box27639_4_gram13_run0_eq : (box27639_4_gram12_left.bind (run row27639Orientation.signs 5 0x61206094403143919031)) = box27639_4_gram13_run0 := by decide +kernel

private theorem box27639_4_gram13_run : box27639_4_gram12_left.bind (run row27639Orientation.signs 5 0x61206094403143919031) = box27639_4_gram13_run0 :=
  box27639_4_gram13_run0_eq

def box27639_4_gram13 : Tree 12 := .close 5 0x61206094403143919031
private theorem box27639_4_gram13_checked : box27639_4_gram13.checkToFrom row27639Orientation.signs (fun _ => false) box27639_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box27639_4_gram13_run (by decide +kernel)

private def box27639_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram12_right.bind (run row27639Orientation.signs 32 0xa194a9529261526196419631923121306120321052a9a28792b63265609465b16381b26182615261a8414031216092305210a195639461946094849381934391509140919031))).map Grid.toRows)
private def box27639_4_gram14_run0 : Option (Grid 12) := box27639_4_gram14_run0Rows.map Grid.ofRows
private theorem box27639_4_gram14_run0_eq : (box27639_4_gram12_right.bind (run row27639Orientation.signs 32 0xa194a9529261526196419631923121306120321052a9a28792b63265609465b16381b26182615261a8414031216092305210a195639461946094849381934391509140919031)) = box27639_4_gram14_run0 := by decide +kernel

private def box27639_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram14_run0.bind (run row27639Orientation.signs 3 0xa194a9529261))).map Grid.toRows)
private def box27639_4_gram14_run32 : Option (Grid 12) := box27639_4_gram14_run32Rows.map Grid.ofRows
private theorem box27639_4_gram14_run32_eq : (box27639_4_gram14_run0.bind (run row27639Orientation.signs 3 0xa194a9529261)) = box27639_4_gram14_run32 := by decide +kernel

private theorem box27639_4_gram14_run : box27639_4_gram12_right.bind (run row27639Orientation.signs 35 0xa194a9529261526196419631923121306120321052a9a28792b63265609465b16381b26182615261a8414031216092305210a195639461946094849381934391509140919031) = box27639_4_gram14_run32 :=
  run_from_eq row27639Orientation.signs 32 3 0xa194a9529261526196419631923121306120321052a9a28792b63265609465b16381b26182615261a8414031216092305210a195639461946094849381934391509140919031 box27639_4_gram14_run0_eq (box27639_4_gram14_run32_eq)

def box27639_4_gram14 : Tree 12 := .close 35 0xa194a9529261526196419631923121306120321052a9a28792b63265609465b16381b26182615261a8414031216092305210a195639461946094849381934391509140919031
private theorem box27639_4_gram14_checked : box27639_4_gram14.checkToFrom row27639Orientation.signs (fun _ => false) box27639_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box27639_4_gram14_run (by decide +kernel)

def box27639_4_gram12 : Tree 12 := .split 4 0x846186b165b13210 1 9 (144928142135798) box27639_4_gram13 box27639_4_gram14
private theorem box27639_4_gram12_checked : box27639_4_gram12.checkToFrom row27639Orientation.signs (fun _ => false) box27639_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box27639_4_gram12_run box27639_4_gram12_left_eq box27639_4_gram12_right_eq box27639_4_gram13_checked box27639_4_gram14_checked

def box27639_4_gram8 : Tree 12 := .split 10 0x6021216061946094819396819861819398619031 1 11 (38691225685615) box27639_4_gram9 box27639_4_gram12
private theorem box27639_4_gram8_checked : box27639_4_gram8.checkToFrom row27639Orientation.signs (fun _ => false) box27639_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box27639_4_gram8_run box27639_4_gram8_left_eq box27639_4_gram8_right_eq box27639_4_gram9_checked box27639_4_gram12_checked

private def box27639_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram7_right.bind (run row27639Orientation.signs 4 0xa34198b196b14391))).map Grid.toRows)
private def box27639_4_gram15_run0 : Option (Grid 12) := box27639_4_gram15_run0Rows.map Grid.ofRows
private theorem box27639_4_gram15_run0_eq : (box27639_4_gram7_right.bind (run row27639Orientation.signs 4 0xa34198b196b14391)) = box27639_4_gram15_run0 := by decide +kernel

private theorem box27639_4_gram15_run : box27639_4_gram7_right.bind (run row27639Orientation.signs 4 0xa34198b196b14391) = box27639_4_gram15_run0 :=
  box27639_4_gram15_run0_eq

private def box27639_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_4_gram15_run0 0 0 1 11 (38691225685615) false).map Grid.toRows)
private def box27639_4_gram15_left : Option (Grid 12) := box27639_4_gram15_leftRows.map Grid.ofRows
private theorem box27639_4_gram15_left_eq : splitChild? row27639Orientation.signs box27639_4_gram15_run0 0 0 1 11 (38691225685615) false = box27639_4_gram15_left := by decide +kernel

private def box27639_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_4_gram15_run0 0 0 1 11 (38691225685615) true).map Grid.toRows)
private def box27639_4_gram15_right : Option (Grid 12) := box27639_4_gram15_rightRows.map Grid.ofRows
private theorem box27639_4_gram15_right_eq : splitChild? row27639Orientation.signs box27639_4_gram15_run0 0 0 1 11 (38691225685615) true = box27639_4_gram15_right := by decide +kernel

private theorem box27639_4_gram16_run : box27639_4_gram15_left.bind (run row27639Orientation.signs 0 0x0) = box27639_4_gram15_left :=
  run_from_zero row27639Orientation.signs 0 box27639_4_gram15_left

private def box27639_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_4_gram15_left 0 0 1 9 (185399422494050) false).map Grid.toRows)
private def box27639_4_gram16_left : Option (Grid 12) := box27639_4_gram16_leftRows.map Grid.ofRows
private theorem box27639_4_gram16_left_eq : splitChild? row27639Orientation.signs box27639_4_gram15_left 0 0 1 9 (185399422494050) false = box27639_4_gram16_left := by decide +kernel

private def box27639_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_4_gram15_left 0 0 1 9 (185399422494050) true).map Grid.toRows)
private def box27639_4_gram16_right : Option (Grid 12) := box27639_4_gram16_rightRows.map Grid.ofRows
private theorem box27639_4_gram16_right_eq : splitChild? row27639Orientation.signs box27639_4_gram15_left 0 0 1 9 (185399422494050) true = box27639_4_gram16_right := by decide +kernel

private def box27639_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram16_left.bind (run row27639Orientation.signs 25 0x602121606021216061206094804380b18461a051534140316021216052106394619460948493819354914391b09150919031))).map Grid.toRows)
private def box27639_4_gram17_run0 : Option (Grid 12) := box27639_4_gram17_run0Rows.map Grid.ofRows
private theorem box27639_4_gram17_run0_eq : (box27639_4_gram16_left.bind (run row27639Orientation.signs 25 0x602121606021216061206094804380b18461a051534140316021216052106394619460948493819354914391b09150919031)) = box27639_4_gram17_run0 := by decide +kernel

private theorem box27639_4_gram17_run : box27639_4_gram16_left.bind (run row27639Orientation.signs 25 0x602121606021216061206094804380b18461a051534140316021216052106394619460948493819354914391b09150919031) = box27639_4_gram17_run0 :=
  box27639_4_gram17_run0_eq

private def box27639_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_4_gram17_run0 0 0 1 11 (28298082806762) false).map Grid.toRows)
private def box27639_4_gram17_left : Option (Grid 12) := box27639_4_gram17_leftRows.map Grid.ofRows
private theorem box27639_4_gram17_left_eq : splitChild? row27639Orientation.signs box27639_4_gram17_run0 0 0 1 11 (28298082806762) false = box27639_4_gram17_left := by decide +kernel

private def box27639_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_4_gram17_run0 0 0 1 11 (28298082806762) true).map Grid.toRows)
private def box27639_4_gram17_right : Option (Grid 12) := box27639_4_gram17_rightRows.map Grid.ofRows
private theorem box27639_4_gram17_right_eq : splitChild? row27639Orientation.signs box27639_4_gram17_run0 0 0 1 11 (28298082806762) true = box27639_4_gram17_right := by decide +kernel

private def box27639_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram17_left.bind (run row27639Orientation.signs 32 0xa863a643a6b2a382a872635282b1b2613261a290529021306320321063b952a9a28792b6a3953295b261826152619231b3212130321032b1b2612130321092b632b1b261a84192302130321032b18461b261b34121b0a195a09586b195b165b1b461b261b051))).map Grid.toRows)
private def box27639_4_gram18_run0 : Option (Grid 12) := box27639_4_gram18_run0Rows.map Grid.ofRows
private theorem box27639_4_gram18_run0_eq : (box27639_4_gram17_left.bind (run row27639Orientation.signs 32 0xa863a643a6b2a382a872635282b1b2613261a290529021306320321063b952a9a28792b6a3953295b261826152619231b3212130321032b1b2612130321092b632b1b261a84192302130321032b18461b261b34121b0a195a09586b195b165b1b461b261b051)) = box27639_4_gram18_run0 := by decide +kernel

private def box27639_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram18_run0.bind (run row27639Orientation.signs 19 0xa863a643a6b2a382a872635282b1b2613261a290529021306320321063b952a9a28792b6a395))).map Grid.toRows)
private def box27639_4_gram18_run32 : Option (Grid 12) := box27639_4_gram18_run32Rows.map Grid.ofRows
private theorem box27639_4_gram18_run32_eq : (box27639_4_gram18_run0.bind (run row27639Orientation.signs 19 0xa863a643a6b2a382a872635282b1b2613261a290529021306320321063b952a9a28792b6a395)) = box27639_4_gram18_run32 := by decide +kernel

private theorem box27639_4_gram18_run : box27639_4_gram17_left.bind (run row27639Orientation.signs 51 0xa863a643a6b2a382a872635282b1b2613261a290529021306320321063b952a9a28792b6a3953295b261826152619231b3212130321032b1b2612130321092b632b1b261a84192302130321032b18461b261b34121b0a195a09586b195b165b1b461b261b051) = box27639_4_gram18_run32 :=
  run_from_eq row27639Orientation.signs 32 19 0xa863a643a6b2a382a872635282b1b2613261a290529021306320321063b952a9a28792b6a3953295b261826152619231b3212130321032b1b2612130321092b632b1b261a84192302130321032b18461b261b34121b0a195a09586b195b165b1b461b261b051 box27639_4_gram18_run0_eq (box27639_4_gram18_run32_eq)

def box27639_4_gram18 : Tree 12 := .close 51 0xa863a643a6b2a382a872635282b1b2613261a290529021306320321063b952a9a28792b6a3953295b261826152619231b3212130321032b1b2612130321092b632b1b261a84192302130321032b18461b261b34121b0a195a09586b195b165b1b461b261b051
private theorem box27639_4_gram18_checked : box27639_4_gram18.checkToFrom row27639Orientation.signs (fun _ => false) box27639_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box27639_4_gram18_run (by decide +kernel)

private def box27639_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram17_right.bind (run row27639Orientation.signs 32 0x82a3a283a863a643a3b2a872ba5282b152b1b261526132616321a290924042302130a28792b63265638182615261ba51a051a841b3418490b2103210a3956395a195a095809398b196b186b195b165b184b1b091b461b2612160))).map Grid.toRows)
private def box27639_4_gram19_run0 : Option (Grid 12) := box27639_4_gram19_run0Rows.map Grid.ofRows
private theorem box27639_4_gram19_run0_eq : (box27639_4_gram17_right.bind (run row27639Orientation.signs 32 0x82a3a283a863a643a3b2a872ba5282b152b1b261526132616321a290924042302130a28792b63265638182615261ba51a051a841b3418490b2103210a3956395a195a095809398b196b186b195b165b184b1b091b461b2612160)) = box27639_4_gram19_run0 := by decide +kernel

private def box27639_4_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram19_run0.bind (run row27639Orientation.signs 13 0x82a3a283a863a643a3b2a872ba5282b152b1b261526132616321))).map Grid.toRows)
private def box27639_4_gram19_run32 : Option (Grid 12) := box27639_4_gram19_run32Rows.map Grid.ofRows
private theorem box27639_4_gram19_run32_eq : (box27639_4_gram19_run0.bind (run row27639Orientation.signs 13 0x82a3a283a863a643a3b2a872ba5282b152b1b261526132616321)) = box27639_4_gram19_run32 := by decide +kernel

private theorem box27639_4_gram19_run : box27639_4_gram17_right.bind (run row27639Orientation.signs 45 0x82a3a283a863a643a3b2a872ba5282b152b1b261526132616321a290924042302130a28792b63265638182615261ba51a051a841b3418490b2103210a3956395a195a095809398b196b186b195b165b184b1b091b461b2612160) = box27639_4_gram19_run32 :=
  run_from_eq row27639Orientation.signs 32 13 0x82a3a283a863a643a3b2a872ba5282b152b1b261526132616321a290924042302130a28792b63265638182615261ba51a051a841b3418490b2103210a3956395a195a095809398b196b186b195b165b184b1b091b461b2612160 box27639_4_gram19_run0_eq (box27639_4_gram19_run32_eq)

def box27639_4_gram19 : Tree 12 := .close 45 0x82a3a283a863a643a3b2a872ba5282b152b1b261526132616321a290924042302130a28792b63265638182615261ba51a051a841b3418490b2103210a3956395a195a095809398b196b186b195b165b184b1b091b461b2612160
private theorem box27639_4_gram19_checked : box27639_4_gram19.checkToFrom row27639Orientation.signs (fun _ => false) box27639_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box27639_4_gram19_run (by decide +kernel)

def box27639_4_gram17 : Tree 12 := .split 25 0x602121606021216061206094804380b18461a051534140316021216052106394619460948493819354914391b09150919031 1 11 (28298082806762) box27639_4_gram18 box27639_4_gram19
private theorem box27639_4_gram17_checked : box27639_4_gram17.checkToFrom row27639Orientation.signs (fun _ => false) box27639_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box27639_4_gram17_run box27639_4_gram17_left_eq box27639_4_gram17_right_eq box27639_4_gram18_checked box27639_4_gram19_checked

private def box27639_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram16_right.bind (run row27639Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27639_4_gram20_run0 : Option (Grid 12) := box27639_4_gram20_run0Rows.map Grid.ofRows
private theorem box27639_4_gram20_run0_eq : (box27639_4_gram16_right.bind (run row27639Orientation.signs 1 0x9051)) = box27639_4_gram20_run0 := by decide +kernel

private theorem box27639_4_gram20_run : box27639_4_gram16_right.bind (run row27639Orientation.signs 1 0x9051) = box27639_4_gram20_run0 :=
  box27639_4_gram20_run0_eq

def box27639_4_gram20 : Tree 12 := .close 1 0x9051
private theorem box27639_4_gram20_checked : box27639_4_gram20.checkToFrom row27639Orientation.signs (fun _ => false) box27639_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box27639_4_gram20_run (by decide +kernel)

def box27639_4_gram16 : Tree 12 := .split 0 0x0 1 9 (185399422494050) box27639_4_gram17 box27639_4_gram20
private theorem box27639_4_gram16_checked : box27639_4_gram16.checkToFrom row27639Orientation.signs (fun _ => false) box27639_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box27639_4_gram16_run box27639_4_gram16_left_eq box27639_4_gram16_right_eq box27639_4_gram17_checked box27639_4_gram20_checked

private def box27639_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram15_right.bind (run row27639Orientation.signs 1 0xb091))).map Grid.toRows)
private def box27639_4_gram21_run0 : Option (Grid 12) := box27639_4_gram21_run0Rows.map Grid.ofRows
private theorem box27639_4_gram21_run0_eq : (box27639_4_gram15_right.bind (run row27639Orientation.signs 1 0xb091)) = box27639_4_gram21_run0 := by decide +kernel

private theorem box27639_4_gram21_run : box27639_4_gram15_right.bind (run row27639Orientation.signs 1 0xb091) = box27639_4_gram21_run0 :=
  box27639_4_gram21_run0_eq

def box27639_4_gram21 : Tree 12 := .close 1 0xb091
private theorem box27639_4_gram21_checked : box27639_4_gram21.checkToFrom row27639Orientation.signs (fun _ => false) box27639_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box27639_4_gram21_run (by decide +kernel)

def box27639_4_gram15 : Tree 12 := .split 4 0xa34198b196b14391 1 11 (38691225685615) box27639_4_gram16 box27639_4_gram21
private theorem box27639_4_gram15_checked : box27639_4_gram15.checkToFrom row27639Orientation.signs (fun _ => false) box27639_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box27639_4_gram15_run box27639_4_gram15_left_eq box27639_4_gram15_right_eq box27639_4_gram16_checked box27639_4_gram21_checked

def box27639_4_gram7 : Tree 12 := .split 0 0x0 1 9 (165163782314924) box27639_4_gram8 box27639_4_gram15
private theorem box27639_4_gram7_checked : box27639_4_gram7.checkToFrom row27639Orientation.signs (fun _ => false) box27639_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box27639_4_gram7_run box27639_4_gram7_left_eq box27639_4_gram7_right_eq box27639_4_gram8_checked box27639_4_gram15_checked

private def box27639_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram6_right.bind (run row27639Orientation.signs 8 0x619496b891b898b6609498b196b186b1))).map Grid.toRows)
private def box27639_4_gram22_run0 : Option (Grid 12) := box27639_4_gram22_run0Rows.map Grid.ofRows
private theorem box27639_4_gram22_run0_eq : (box27639_4_gram6_right.bind (run row27639Orientation.signs 8 0x619496b891b898b6609498b196b186b1)) = box27639_4_gram22_run0 := by decide +kernel

private theorem box27639_4_gram22_run : box27639_4_gram6_right.bind (run row27639Orientation.signs 8 0x619496b891b898b6609498b196b186b1) = box27639_4_gram22_run0 :=
  box27639_4_gram22_run0_eq

private def box27639_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_4_gram22_run0 0 0 1 9 (154686955390865) false).map Grid.toRows)
private def box27639_4_gram22_left : Option (Grid 12) := box27639_4_gram22_leftRows.map Grid.ofRows
private theorem box27639_4_gram22_left_eq : splitChild? row27639Orientation.signs box27639_4_gram22_run0 0 0 1 9 (154686955390865) false = box27639_4_gram22_left := by decide +kernel

private def box27639_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_4_gram22_run0 0 0 1 9 (154686955390865) true).map Grid.toRows)
private def box27639_4_gram22_right : Option (Grid 12) := box27639_4_gram22_rightRows.map Grid.ofRows
private theorem box27639_4_gram22_right_eq : splitChild? row27639Orientation.signs box27639_4_gram22_run0 0 0 1 9 (154686955390865) true = box27639_4_gram22_right := by decide +kernel

private def box27639_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram22_left.bind (run row27639Orientation.signs 32 0x3210326521655261219052a9a28792b6a295925365b16391b26182615261a84121606120321092b66094928365b184918461b26182614031602121603210b186639461946094849381934391903160212160))).map Grid.toRows)
private def box27639_4_gram23_run0 : Option (Grid 12) := box27639_4_gram23_run0Rows.map Grid.ofRows
private theorem box27639_4_gram23_run0_eq : (box27639_4_gram22_left.bind (run row27639Orientation.signs 32 0x3210326521655261219052a9a28792b6a295925365b16391b26182615261a84121606120321092b66094928365b184918461b26182614031602121603210b186639461946094849381934391903160212160)) = box27639_4_gram23_run0 := by decide +kernel

private def box27639_4_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram23_run0.bind (run row27639Orientation.signs 9 0x3210326521655261219052a9a28792b6a295))).map Grid.toRows)
private def box27639_4_gram23_run32 : Option (Grid 12) := box27639_4_gram23_run32Rows.map Grid.ofRows
private theorem box27639_4_gram23_run32_eq : (box27639_4_gram23_run0.bind (run row27639Orientation.signs 9 0x3210326521655261219052a9a28792b6a295)) = box27639_4_gram23_run32 := by decide +kernel

private theorem box27639_4_gram23_run : box27639_4_gram22_left.bind (run row27639Orientation.signs 41 0x3210326521655261219052a9a28792b6a295925365b16391b26182615261a84121606120321092b66094928365b184918461b26182614031602121603210b186639461946094849381934391903160212160) = box27639_4_gram23_run32 :=
  run_from_eq row27639Orientation.signs 32 9 0x3210326521655261219052a9a28792b6a295925365b16391b26182615261a84121606120321092b66094928365b184918461b26182614031602121603210b186639461946094849381934391903160212160 box27639_4_gram23_run0_eq (box27639_4_gram23_run32_eq)

def box27639_4_gram23 : Tree 12 := .close 41 0x3210326521655261219052a9a28792b6a295925365b16391b26182615261a84121606120321092b66094928365b184918461b26182614031602121603210b186639461946094849381934391903160212160
private theorem box27639_4_gram23_checked : box27639_4_gram23.checkToFrom row27639Orientation.signs (fun _ => false) box27639_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box27639_4_gram23_run (by decide +kernel)

private def box27639_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_4_gram22_right.bind (run row27639Orientation.signs 1 0xb091))).map Grid.toRows)
private def box27639_4_gram24_run0 : Option (Grid 12) := box27639_4_gram24_run0Rows.map Grid.ofRows
private theorem box27639_4_gram24_run0_eq : (box27639_4_gram22_right.bind (run row27639Orientation.signs 1 0xb091)) = box27639_4_gram24_run0 := by decide +kernel

private theorem box27639_4_gram24_run : box27639_4_gram22_right.bind (run row27639Orientation.signs 1 0xb091) = box27639_4_gram24_run0 :=
  box27639_4_gram24_run0_eq

def box27639_4_gram24 : Tree 12 := .close 1 0xb091
private theorem box27639_4_gram24_checked : box27639_4_gram24.checkToFrom row27639Orientation.signs (fun _ => false) box27639_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box27639_4_gram24_run (by decide +kernel)

def box27639_4_gram22 : Tree 12 := .split 8 0x619496b891b898b6609498b196b186b1 1 9 (154686955390865) box27639_4_gram23 box27639_4_gram24
private theorem box27639_4_gram22_checked : box27639_4_gram22.checkToFrom row27639Orientation.signs (fun _ => false) box27639_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box27639_4_gram22_run box27639_4_gram22_left_eq box27639_4_gram22_right_eq box27639_4_gram23_checked box27639_4_gram24_checked

def box27639_4_gram6 : Tree 12 := .split 1 0xa195 1 11 (59477511443320) box27639_4_gram7 box27639_4_gram22
private theorem box27639_4_gram6_checked : box27639_4_gram6.checkToFrom row27639Orientation.signs (fun _ => false) box27639_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27639_4_gram6_run box27639_4_gram6_left_eq box27639_4_gram6_right_eq box27639_4_gram7_checked box27639_4_gram22_checked

def box27639_4_gram0 : Tree 12 := .split 2 0x86b19140 1 9 (124692501956672) box27639_4_gram1 box27639_4_gram6
private theorem box27639_4_gram0_checked : box27639_4_gram0.checkToFrom row27639Orientation.signs (fun _ => false) box27639_4_start = true :=
  Tree.checkToFrom_split_eq box27639_4_gram0_run box27639_4_gram0_left_eq box27639_4_gram0_right_eq box27639_4_gram1_checked box27639_4_gram6_checked

def box27639_4 : CoherenceTree 12 := .box box27639_4_gram0

theorem box27639_4_checked : box27639_4.withAngles row27639Pattern row27639Orientation.signs row27639Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27639Pattern) (s := row27639Orientation.signs) (cuts := row27639Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27639_4_gram0)
    box27639_4_start_eq box27639_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
