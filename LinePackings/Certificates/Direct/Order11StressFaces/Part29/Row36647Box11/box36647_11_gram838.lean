module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_11_gram838_run : box36647_11_gram632_right.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram632_right :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram632_right

private def box36647_11_gram838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram632_right 0 0 5 6 (99565591750783) false).map Grid.toRows)
private def box36647_11_gram838_left : Option (Grid 11) := box36647_11_gram838_leftRows.map Grid.ofRows
private theorem box36647_11_gram838_left_eq : splitChild? row36647Orientation.signs box36647_11_gram632_right 0 0 5 6 (99565591750783) false = box36647_11_gram838_left := by decide +kernel

private def box36647_11_gram838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram632_right 0 0 5 6 (99565591750783) true).map Grid.toRows)
private def box36647_11_gram838_right : Option (Grid 11) := box36647_11_gram838_rightRows.map Grid.ofRows
private theorem box36647_11_gram838_right_eq : splitChild? row36647Orientation.signs box36647_11_gram632_right 0 0 5 6 (99565591750783) true = box36647_11_gram838_right := by decide +kernel

private def box36647_11_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram838_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_11_gram839_run0 : Option (Grid 11) := box36647_11_gram839_run0Rows.map Grid.ofRows
private theorem box36647_11_gram839_run0_eq : (box36647_11_gram838_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_11_gram839_run0 := by decide +kernel

private theorem box36647_11_gram839_run : box36647_11_gram838_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_11_gram839_run0 :=
  box36647_11_gram839_run0_eq

private def box36647_11_gram839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram839_run0 0 0 4 5 (149470853236539) false).map Grid.toRows)
private def box36647_11_gram839_left : Option (Grid 11) := box36647_11_gram839_leftRows.map Grid.ofRows
private theorem box36647_11_gram839_left_eq : splitChild? row36647Orientation.signs box36647_11_gram839_run0 0 0 4 5 (149470853236539) false = box36647_11_gram839_left := by decide +kernel

private def box36647_11_gram839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram839_run0 0 0 4 5 (149470853236539) true).map Grid.toRows)
private def box36647_11_gram839_right : Option (Grid 11) := box36647_11_gram839_rightRows.map Grid.ofRows
private theorem box36647_11_gram839_right_eq : splitChild? row36647Orientation.signs box36647_11_gram839_run0 0 0 4 5 (149470853236539) true = box36647_11_gram839_right := by decide +kernel

private def box36647_11_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram839_left.bind (run row36647Orientation.signs 3 0x21a661949154))).map Grid.toRows)
private def box36647_11_gram840_run0 : Option (Grid 11) := box36647_11_gram840_run0Rows.map Grid.ofRows
private theorem box36647_11_gram840_run0_eq : (box36647_11_gram839_left.bind (run row36647Orientation.signs 3 0x21a661949154)) = box36647_11_gram840_run0 := by decide +kernel

private theorem box36647_11_gram840_run : box36647_11_gram839_left.bind (run row36647Orientation.signs 3 0x21a661949154) = box36647_11_gram840_run0 :=
  box36647_11_gram840_run0_eq

private def box36647_11_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram840_run0 0 0 4 6 (-49660330265027) false).map Grid.toRows)
private def box36647_11_gram840_left : Option (Grid 11) := box36647_11_gram840_leftRows.map Grid.ofRows
private theorem box36647_11_gram840_left_eq : splitChild? row36647Orientation.signs box36647_11_gram840_run0 0 0 4 6 (-49660330265027) false = box36647_11_gram840_left := by decide +kernel

private def box36647_11_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram840_run0 0 0 4 6 (-49660330265027) true).map Grid.toRows)
private def box36647_11_gram840_right : Option (Grid 11) := box36647_11_gram840_rightRows.map Grid.ofRows
private theorem box36647_11_gram840_right_eq : splitChild? row36647Orientation.signs box36647_11_gram840_run0 0 0 4 6 (-49660330265027) true = box36647_11_gram840_right := by decide +kernel

private def box36647_11_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram840_left.bind (run row36647Orientation.signs 8 0x654154a661949154a46254626452615265424251654121a661a5a2656542425142a621a66194))).map Grid.toRows)
private def box36647_11_gram841_run0 : Option (Grid 11) := box36647_11_gram841_run0Rows.map Grid.ofRows
private theorem box36647_11_gram841_run0_eq : (box36647_11_gram840_left.bind (run row36647Orientation.signs 8 0x654154a661949154a46254626452615265424251654121a661a5a2656542425142a621a66194)) = box36647_11_gram841_run0 := by decide +kernel

private def box36647_11_gram841_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram841_run0.bind (run row36647Orientation.signs 8 0x654154a661949154a462546264526152654242516541))).map Grid.toRows)
private def box36647_11_gram841_run8 : Option (Grid 11) := box36647_11_gram841_run8Rows.map Grid.ofRows
private theorem box36647_11_gram841_run8_eq : (box36647_11_gram841_run0.bind (run row36647Orientation.signs 8 0x654154a661949154a462546264526152654242516541)) = box36647_11_gram841_run8 := by decide +kernel

private def box36647_11_gram841_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram841_run8.bind (run row36647Orientation.signs 3 0x654154a66194))).map Grid.toRows)
private def box36647_11_gram841_run16 : Option (Grid 11) := box36647_11_gram841_run16Rows.map Grid.ofRows
private theorem box36647_11_gram841_run16_eq : (box36647_11_gram841_run8.bind (run row36647Orientation.signs 3 0x654154a66194)) = box36647_11_gram841_run16 := by decide +kernel

private theorem box36647_11_gram841_run : box36647_11_gram840_left.bind (run row36647Orientation.signs 19 0x654154a661949154a46254626452615265424251654121a661a5a2656542425142a621a66194) = box36647_11_gram841_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x654154a661949154a46254626452615265424251654121a661a5a2656542425142a621a66194 box36647_11_gram841_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x654154a661949154a462546264526152654242516541 box36647_11_gram841_run8_eq (box36647_11_gram841_run16_eq))

def box36647_11_gram841 : Tree 11 := .close 19 0x654154a661949154a46254626452615265424251654121a661a5a2656542425142a621a66194
private theorem box36647_11_gram841_checked : box36647_11_gram841.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram840_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram841_run (by decide +kernel)

private def box36647_11_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram840_right.bind (run row36647Orientation.signs 4 0x6451619461526541))).map Grid.toRows)
private def box36647_11_gram842_run0 : Option (Grid 11) := box36647_11_gram842_run0Rows.map Grid.ofRows
private theorem box36647_11_gram842_run0_eq : (box36647_11_gram840_right.bind (run row36647Orientation.signs 4 0x6451619461526541)) = box36647_11_gram842_run0 := by decide +kernel

private theorem box36647_11_gram842_run : box36647_11_gram840_right.bind (run row36647Orientation.signs 4 0x6451619461526541) = box36647_11_gram842_run0 :=
  box36647_11_gram842_run0_eq

def box36647_11_gram842 : Tree 11 := .close 4 0x6451619461526541
private theorem box36647_11_gram842_checked : box36647_11_gram842.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram840_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram842_run (by decide +kernel)

def box36647_11_gram840 : Tree 11 := .split 3 0x21a661949154 4 6 (-49660330265027) box36647_11_gram841 box36647_11_gram842
private theorem box36647_11_gram840_checked : box36647_11_gram840.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram839_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram840_run box36647_11_gram840_left_eq box36647_11_gram840_right_eq box36647_11_gram841_checked box36647_11_gram842_checked

private def box36647_11_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram839_right.bind (run row36647Orientation.signs 8 0x9154425195412150504191544051954150414051504142a6a45140515041))).map Grid.toRows)
private def box36647_11_gram843_run0 : Option (Grid 11) := box36647_11_gram843_run0Rows.map Grid.ofRows
private theorem box36647_11_gram843_run0_eq : (box36647_11_gram839_right.bind (run row36647Orientation.signs 8 0x9154425195412150504191544051954150414051504142a6a45140515041)) = box36647_11_gram843_run0 := by decide +kernel

private def box36647_11_gram843_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram843_run0.bind (run row36647Orientation.signs 7 0x9154425195412150504191544051))).map Grid.toRows)
private def box36647_11_gram843_run8 : Option (Grid 11) := box36647_11_gram843_run8Rows.map Grid.ofRows
private theorem box36647_11_gram843_run8_eq : (box36647_11_gram843_run0.bind (run row36647Orientation.signs 7 0x9154425195412150504191544051)) = box36647_11_gram843_run8 := by decide +kernel

private theorem box36647_11_gram843_run : box36647_11_gram839_right.bind (run row36647Orientation.signs 15 0x9154425195412150504191544051954150414051504142a6a45140515041) = box36647_11_gram843_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x9154425195412150504191544051954150414051504142a6a45140515041 box36647_11_gram843_run0_eq (box36647_11_gram843_run8_eq)

private def box36647_11_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram843_run8 0 0 4 6 (-49660330265027) false).map Grid.toRows)
private def box36647_11_gram843_left : Option (Grid 11) := box36647_11_gram843_leftRows.map Grid.ofRows
private theorem box36647_11_gram843_left_eq : splitChild? row36647Orientation.signs box36647_11_gram843_run8 0 0 4 6 (-49660330265027) false = box36647_11_gram843_left := by decide +kernel

private def box36647_11_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram843_run8 0 0 4 6 (-49660330265027) true).map Grid.toRows)
private def box36647_11_gram843_right : Option (Grid 11) := box36647_11_gram843_rightRows.map Grid.ofRows
private theorem box36647_11_gram843_right_eq : splitChild? row36647Orientation.signs box36647_11_gram843_run8 0 0 4 6 (-49660330265027) true = box36647_11_gram843_right := by decide +kernel

private def box36647_11_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram843_left.bind (run row36647Orientation.signs 2 0x42a66194))).map Grid.toRows)
private def box36647_11_gram844_run0 : Option (Grid 11) := box36647_11_gram844_run0Rows.map Grid.ofRows
private theorem box36647_11_gram844_run0_eq : (box36647_11_gram843_left.bind (run row36647Orientation.signs 2 0x42a66194)) = box36647_11_gram844_run0 := by decide +kernel

private theorem box36647_11_gram844_run : box36647_11_gram843_left.bind (run row36647Orientation.signs 2 0x42a66194) = box36647_11_gram844_run0 :=
  box36647_11_gram844_run0_eq

private def box36647_11_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram844_run0 0 0 5 6 (49660330265026) false).map Grid.toRows)
private def box36647_11_gram844_left : Option (Grid 11) := box36647_11_gram844_leftRows.map Grid.ofRows
private theorem box36647_11_gram844_left_eq : splitChild? row36647Orientation.signs box36647_11_gram844_run0 0 0 5 6 (49660330265026) false = box36647_11_gram844_left := by decide +kernel

private def box36647_11_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram844_run0 0 0 5 6 (49660330265026) true).map Grid.toRows)
private def box36647_11_gram844_right : Option (Grid 11) := box36647_11_gram844_rightRows.map Grid.ofRows
private theorem box36647_11_gram844_right_eq : splitChild? row36647Orientation.signs box36647_11_gram844_run0 0 0 5 6 (49660330265026) true = box36647_11_gram844_right := by decide +kernel

private def box36647_11_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram844_left.bind (run row36647Orientation.signs 7 0x61949164915461545461654161a5))).map Grid.toRows)
private def box36647_11_gram845_run0 : Option (Grid 11) := box36647_11_gram845_run0Rows.map Grid.ofRows
private theorem box36647_11_gram845_run0_eq : (box36647_11_gram844_left.bind (run row36647Orientation.signs 7 0x61949164915461545461654161a5)) = box36647_11_gram845_run0 := by decide +kernel

private theorem box36647_11_gram845_run : box36647_11_gram844_left.bind (run row36647Orientation.signs 7 0x61949164915461545461654161a5) = box36647_11_gram845_run0 :=
  box36647_11_gram845_run0_eq

def box36647_11_gram845 : Tree 11 := .close 7 0x61949164915461545461654161a5
private theorem box36647_11_gram845_checked : box36647_11_gram845.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram844_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram845_run (by decide +kernel)

private def box36647_11_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram844_right.bind (run row36647Orientation.signs 1 0x6152))).map Grid.toRows)
private def box36647_11_gram846_run0 : Option (Grid 11) := box36647_11_gram846_run0Rows.map Grid.ofRows
private theorem box36647_11_gram846_run0_eq : (box36647_11_gram844_right.bind (run row36647Orientation.signs 1 0x6152)) = box36647_11_gram846_run0 := by decide +kernel

private theorem box36647_11_gram846_run : box36647_11_gram844_right.bind (run row36647Orientation.signs 1 0x6152) = box36647_11_gram846_run0 :=
  box36647_11_gram846_run0_eq

private def box36647_11_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram846_run0 0 0 4 5 (174423483979417) false).map Grid.toRows)
private def box36647_11_gram846_left : Option (Grid 11) := box36647_11_gram846_leftRows.map Grid.ofRows
private theorem box36647_11_gram846_left_eq : splitChild? row36647Orientation.signs box36647_11_gram846_run0 0 0 4 5 (174423483979417) false = box36647_11_gram846_left := by decide +kernel

private def box36647_11_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram846_run0 0 0 4 5 (174423483979417) true).map Grid.toRows)
private def box36647_11_gram846_right : Option (Grid 11) := box36647_11_gram846_rightRows.map Grid.ofRows
private theorem box36647_11_gram846_right_eq : splitChild? row36647Orientation.signs box36647_11_gram846_run0 0 0 4 5 (174423483979417) true = box36647_11_gram846_right := by decide +kernel

private def box36647_11_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram846_left.bind (run row36647Orientation.signs 3 0x645265424251))).map Grid.toRows)
private def box36647_11_gram847_run0 : Option (Grid 11) := box36647_11_gram847_run0Rows.map Grid.ofRows
private theorem box36647_11_gram847_run0_eq : (box36647_11_gram846_left.bind (run row36647Orientation.signs 3 0x645265424251)) = box36647_11_gram847_run0 := by decide +kernel

private theorem box36647_11_gram847_run : box36647_11_gram846_left.bind (run row36647Orientation.signs 3 0x645265424251) = box36647_11_gram847_run0 :=
  box36647_11_gram847_run0_eq

def box36647_11_gram847 : Tree 11 := .close 3 0x645265424251
private theorem box36647_11_gram847_checked : box36647_11_gram847.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram846_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram847_run (by decide +kernel)

private def box36647_11_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram846_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541))).map Grid.toRows)
private def box36647_11_gram848_run0 : Option (Grid 11) := box36647_11_gram848_run0Rows.map Grid.ofRows
private theorem box36647_11_gram848_run0_eq : (box36647_11_gram846_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541)) = box36647_11_gram848_run0 := by decide +kernel

private theorem box36647_11_gram848_run : box36647_11_gram846_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541) = box36647_11_gram848_run0 :=
  box36647_11_gram848_run0_eq

def box36647_11_gram848 : Tree 11 := .close 6 0x41a661a461949154a4519541
private theorem box36647_11_gram848_checked : box36647_11_gram848.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram846_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram848_run (by decide +kernel)

def box36647_11_gram846 : Tree 11 := .split 1 0x6152 4 5 (174423483979417) box36647_11_gram847 box36647_11_gram848
private theorem box36647_11_gram846_checked : box36647_11_gram846.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram844_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram846_run box36647_11_gram846_left_eq box36647_11_gram846_right_eq box36647_11_gram847_checked box36647_11_gram848_checked

def box36647_11_gram844 : Tree 11 := .split 2 0x42a66194 5 6 (49660330265026) box36647_11_gram845 box36647_11_gram846
private theorem box36647_11_gram844_checked : box36647_11_gram844.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram843_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram844_run box36647_11_gram844_left_eq box36647_11_gram844_right_eq box36647_11_gram845_checked box36647_11_gram846_checked

private def box36647_11_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram843_right.bind (run row36647Orientation.signs 8 0x546264526542425154a642a665a4a462))).map Grid.toRows)
private def box36647_11_gram849_run0 : Option (Grid 11) := box36647_11_gram849_run0Rows.map Grid.ofRows
private theorem box36647_11_gram849_run0_eq : (box36647_11_gram843_right.bind (run row36647Orientation.signs 8 0x546264526542425154a642a665a4a462)) = box36647_11_gram849_run0 := by decide +kernel

private theorem box36647_11_gram849_run : box36647_11_gram843_right.bind (run row36647Orientation.signs 8 0x546264526542425154a642a665a4a462) = box36647_11_gram849_run0 :=
  box36647_11_gram849_run0_eq

def box36647_11_gram849 : Tree 11 := .close 8 0x546264526542425154a642a665a4a462
private theorem box36647_11_gram849_checked : box36647_11_gram849.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram843_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram849_run (by decide +kernel)

def box36647_11_gram843 : Tree 11 := .split 15 0x9154425195412150504191544051954150414051504142a6a45140515041 4 6 (-49660330265027) box36647_11_gram844 box36647_11_gram849
private theorem box36647_11_gram843_checked : box36647_11_gram843.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram839_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram843_run box36647_11_gram843_left_eq box36647_11_gram843_right_eq box36647_11_gram844_checked box36647_11_gram849_checked

def box36647_11_gram839 : Tree 11 := .split 2 0x61a5a265 4 5 (149470853236539) box36647_11_gram840 box36647_11_gram843
private theorem box36647_11_gram839_checked : box36647_11_gram839.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram838_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram839_run box36647_11_gram839_left_eq box36647_11_gram839_right_eq box36647_11_gram840_checked box36647_11_gram843_checked

private theorem box36647_11_gram850_run : box36647_11_gram838_right.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram838_right :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram838_right

private def box36647_11_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram838_right 0 0 4 5 (149470853236539) false).map Grid.toRows)
private def box36647_11_gram850_left : Option (Grid 11) := box36647_11_gram850_leftRows.map Grid.ofRows
private theorem box36647_11_gram850_left_eq : splitChild? row36647Orientation.signs box36647_11_gram838_right 0 0 4 5 (149470853236539) false = box36647_11_gram850_left := by decide +kernel

private def box36647_11_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram838_right 0 0 4 5 (149470853236539) true).map Grid.toRows)
private def box36647_11_gram850_right : Option (Grid 11) := box36647_11_gram850_rightRows.map Grid.ofRows
private theorem box36647_11_gram850_right_eq : splitChild? row36647Orientation.signs box36647_11_gram838_right 0 0 4 5 (149470853236539) true = box36647_11_gram850_right := by decide +kernel

private theorem box36647_11_gram851_run : box36647_11_gram850_left.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram850_left :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram850_left

private def box36647_11_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram850_left 0 0 4 6 (-49660330265027) false).map Grid.toRows)
private def box36647_11_gram851_left : Option (Grid 11) := box36647_11_gram851_leftRows.map Grid.ofRows
private theorem box36647_11_gram851_left_eq : splitChild? row36647Orientation.signs box36647_11_gram850_left 0 0 4 6 (-49660330265027) false = box36647_11_gram851_left := by decide +kernel

private def box36647_11_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram850_left 0 0 4 6 (-49660330265027) true).map Grid.toRows)
private def box36647_11_gram851_right : Option (Grid 11) := box36647_11_gram851_rightRows.map Grid.ofRows
private theorem box36647_11_gram851_right_eq : splitChild? row36647Orientation.signs box36647_11_gram850_left 0 0 4 6 (-49660330265027) true = box36647_11_gram851_right := by decide +kernel

private def box36647_11_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram851_left.bind (run row36647Orientation.signs 1 0x9564))).map Grid.toRows)
private def box36647_11_gram852_run0 : Option (Grid 11) := box36647_11_gram852_run0Rows.map Grid.ofRows
private theorem box36647_11_gram852_run0_eq : (box36647_11_gram851_left.bind (run row36647Orientation.signs 1 0x9564)) = box36647_11_gram852_run0 := by decide +kernel

private theorem box36647_11_gram852_run : box36647_11_gram851_left.bind (run row36647Orientation.signs 1 0x9564) = box36647_11_gram852_run0 :=
  box36647_11_gram852_run0_eq

private def box36647_11_gram852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram852_run0 0 0 5 6 (149470853236539) false).map Grid.toRows)
private def box36647_11_gram852_left : Option (Grid 11) := box36647_11_gram852_leftRows.map Grid.ofRows
private theorem box36647_11_gram852_left_eq : splitChild? row36647Orientation.signs box36647_11_gram852_run0 0 0 5 6 (149470853236539) false = box36647_11_gram852_left := by decide +kernel

private def box36647_11_gram852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram852_run0 0 0 5 6 (149470853236539) true).map Grid.toRows)
private def box36647_11_gram852_right : Option (Grid 11) := box36647_11_gram852_rightRows.map Grid.ofRows
private theorem box36647_11_gram852_right_eq : splitChild? row36647Orientation.signs box36647_11_gram852_run0 0 0 5 6 (149470853236539) true = box36647_11_gram852_right := by decide +kernel

private def box36647_11_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram852_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265))).map Grid.toRows)
private def box36647_11_gram853_run0 : Option (Grid 11) := box36647_11_gram853_run0Rows.map Grid.ofRows
private theorem box36647_11_gram853_run0_eq : (box36647_11_gram852_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265)) = box36647_11_gram853_run0 := by decide +kernel

private theorem box36647_11_gram853_run : box36647_11_gram852_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265) = box36647_11_gram853_run0 :=
  box36647_11_gram853_run0_eq

private def box36647_11_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram853_run0 0 0 4 5 (124518222493661) false).map Grid.toRows)
private def box36647_11_gram853_left : Option (Grid 11) := box36647_11_gram853_leftRows.map Grid.ofRows
private theorem box36647_11_gram853_left_eq : splitChild? row36647Orientation.signs box36647_11_gram853_run0 0 0 4 5 (124518222493661) false = box36647_11_gram853_left := by decide +kernel

private def box36647_11_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram853_run0 0 0 4 5 (124518222493661) true).map Grid.toRows)
private def box36647_11_gram853_right : Option (Grid 11) := box36647_11_gram853_rightRows.map Grid.ofRows
private theorem box36647_11_gram853_right_eq : splitChild? row36647Orientation.signs box36647_11_gram853_run0 0 0 4 5 (124518222493661) true = box36647_11_gram853_right := by decide +kernel

private def box36647_11_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram853_left.bind (run row36647Orientation.signs 8 0x64526542425142a621a66194915464524251))).map Grid.toRows)
private def box36647_11_gram854_run0 : Option (Grid 11) := box36647_11_gram854_run0Rows.map Grid.ofRows
private theorem box36647_11_gram854_run0_eq : (box36647_11_gram853_left.bind (run row36647Orientation.signs 8 0x64526542425142a621a66194915464524251)) = box36647_11_gram854_run0 := by decide +kernel

private def box36647_11_gram854_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram854_run0.bind (run row36647Orientation.signs 1 0x6452))).map Grid.toRows)
private def box36647_11_gram854_run8 : Option (Grid 11) := box36647_11_gram854_run8Rows.map Grid.ofRows
private theorem box36647_11_gram854_run8_eq : (box36647_11_gram854_run0.bind (run row36647Orientation.signs 1 0x6452)) = box36647_11_gram854_run8 := by decide +kernel

private theorem box36647_11_gram854_run : box36647_11_gram853_left.bind (run row36647Orientation.signs 9 0x64526542425142a621a66194915464524251) = box36647_11_gram854_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x64526542425142a621a66194915464524251 box36647_11_gram854_run0_eq (box36647_11_gram854_run8_eq)

def box36647_11_gram854 : Tree 11 := .close 9 0x64526542425142a621a66194915464524251
private theorem box36647_11_gram854_checked : box36647_11_gram854.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram853_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram854_run (by decide +kernel)

private def box36647_11_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram853_right.bind (run row36647Orientation.signs 8 0xa1646154a462645261526542425142a621a661949154a451))).map Grid.toRows)
private def box36647_11_gram855_run0 : Option (Grid 11) := box36647_11_gram855_run0Rows.map Grid.ofRows
private theorem box36647_11_gram855_run0_eq : (box36647_11_gram853_right.bind (run row36647Orientation.signs 8 0xa1646154a462645261526542425142a621a661949154a451)) = box36647_11_gram855_run0 := by decide +kernel

private def box36647_11_gram855_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram855_run0.bind (run row36647Orientation.signs 4 0xa1646154a4626452))).map Grid.toRows)
private def box36647_11_gram855_run8 : Option (Grid 11) := box36647_11_gram855_run8Rows.map Grid.ofRows
private theorem box36647_11_gram855_run8_eq : (box36647_11_gram855_run0.bind (run row36647Orientation.signs 4 0xa1646154a4626452)) = box36647_11_gram855_run8 := by decide +kernel

private theorem box36647_11_gram855_run : box36647_11_gram853_right.bind (run row36647Orientation.signs 12 0xa1646154a462645261526542425142a621a661949154a451) = box36647_11_gram855_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0xa1646154a462645261526542425142a621a661949154a451 box36647_11_gram855_run0_eq (box36647_11_gram855_run8_eq)

def box36647_11_gram855 : Tree 11 := .close 12 0xa1646154a462645261526542425142a621a661949154a451
private theorem box36647_11_gram855_checked : box36647_11_gram855.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram853_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram855_run (by decide +kernel)

def box36647_11_gram853 : Tree 11 := .split 4 0x615242a621a5a265 4 5 (124518222493661) box36647_11_gram854 box36647_11_gram855
private theorem box36647_11_gram853_checked : box36647_11_gram853.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram852_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram853_run box36647_11_gram853_left_eq box36647_11_gram853_right_eq box36647_11_gram854_checked box36647_11_gram855_checked

private def box36647_11_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram852_right.bind (run row36647Orientation.signs 8 0x425121505062605250626052506260524296927650627652))).map Grid.toRows)
private def box36647_11_gram856_run0 : Option (Grid 11) := box36647_11_gram856_run0Rows.map Grid.ofRows
private theorem box36647_11_gram856_run0_eq : (box36647_11_gram852_right.bind (run row36647Orientation.signs 8 0x425121505062605250626052506260524296927650627652)) = box36647_11_gram856_run0 := by decide +kernel

private def box36647_11_gram856_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram856_run0.bind (run row36647Orientation.signs 4 0x4251215050626052))).map Grid.toRows)
private def box36647_11_gram856_run8 : Option (Grid 11) := box36647_11_gram856_run8Rows.map Grid.ofRows
private theorem box36647_11_gram856_run8_eq : (box36647_11_gram856_run0.bind (run row36647Orientation.signs 4 0x4251215050626052)) = box36647_11_gram856_run8 := by decide +kernel

private theorem box36647_11_gram856_run : box36647_11_gram852_right.bind (run row36647Orientation.signs 12 0x425121505062605250626052506260524296927650627652) = box36647_11_gram856_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x425121505062605250626052506260524296927650627652 box36647_11_gram856_run0_eq (box36647_11_gram856_run8_eq)

private def box36647_11_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram856_run8 0 0 5 6 (174423483979417) false).map Grid.toRows)
private def box36647_11_gram856_left : Option (Grid 11) := box36647_11_gram856_leftRows.map Grid.ofRows
private theorem box36647_11_gram856_left_eq : splitChild? row36647Orientation.signs box36647_11_gram856_run8 0 0 5 6 (174423483979417) false = box36647_11_gram856_left := by decide +kernel

private def box36647_11_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram856_run8 0 0 5 6 (174423483979417) true).map Grid.toRows)
private def box36647_11_gram856_right : Option (Grid 11) := box36647_11_gram856_rightRows.map Grid.ofRows
private theorem box36647_11_gram856_right_eq : splitChild? row36647Orientation.signs box36647_11_gram856_run8 0 0 5 6 (174423483979417) true = box36647_11_gram856_right := by decide +kernel

private def box36647_11_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram856_left.bind (run row36647Orientation.signs 8 0x425142762176769461747264715471a2647274626152425142a621a5a265))).map Grid.toRows)
private def box36647_11_gram857_run0 : Option (Grid 11) := box36647_11_gram857_run0Rows.map Grid.ofRows
private theorem box36647_11_gram857_run0_eq : (box36647_11_gram856_left.bind (run row36647Orientation.signs 8 0x425142762176769461747264715471a2647274626152425142a621a5a265)) = box36647_11_gram857_run0 := by decide +kernel

private def box36647_11_gram857_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram857_run0.bind (run row36647Orientation.signs 7 0x4251427621767694617472647154))).map Grid.toRows)
private def box36647_11_gram857_run8 : Option (Grid 11) := box36647_11_gram857_run8Rows.map Grid.ofRows
private theorem box36647_11_gram857_run8_eq : (box36647_11_gram857_run0.bind (run row36647Orientation.signs 7 0x4251427621767694617472647154)) = box36647_11_gram857_run8 := by decide +kernel

private theorem box36647_11_gram857_run : box36647_11_gram856_left.bind (run row36647Orientation.signs 15 0x425142762176769461747264715471a2647274626152425142a621a5a265) = box36647_11_gram857_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x425142762176769461747264715471a2647274626152425142a621a5a265 box36647_11_gram857_run0_eq (box36647_11_gram857_run8_eq)

def box36647_11_gram857 : Tree 11 := .close 15 0x425142762176769461747264715471a2647274626152425142a621a5a265
private theorem box36647_11_gram857_checked : box36647_11_gram857.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram856_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram857_run (by decide +kernel)

private def box36647_11_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram856_right.bind (run row36647Orientation.signs 8 0x76424251427621a5a265647274627652))).map Grid.toRows)
private def box36647_11_gram858_run0 : Option (Grid 11) := box36647_11_gram858_run0Rows.map Grid.ofRows
private theorem box36647_11_gram858_run0_eq : (box36647_11_gram856_right.bind (run row36647Orientation.signs 8 0x76424251427621a5a265647274627652)) = box36647_11_gram858_run0 := by decide +kernel

private theorem box36647_11_gram858_run : box36647_11_gram856_right.bind (run row36647Orientation.signs 8 0x76424251427621a5a265647274627652) = box36647_11_gram858_run0 :=
  box36647_11_gram858_run0_eq

def box36647_11_gram858 : Tree 11 := .close 8 0x76424251427621a5a265647274627652
private theorem box36647_11_gram858_checked : box36647_11_gram858.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram856_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram858_run (by decide +kernel)

def box36647_11_gram856 : Tree 11 := .split 12 0x425121505062605250626052506260524296927650627652 5 6 (174423483979417) box36647_11_gram857 box36647_11_gram858
private theorem box36647_11_gram856_checked : box36647_11_gram856.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram852_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram856_run box36647_11_gram856_left_eq box36647_11_gram856_right_eq box36647_11_gram857_checked box36647_11_gram858_checked

def box36647_11_gram852 : Tree 11 := .split 1 0x9564 5 6 (149470853236539) box36647_11_gram853 box36647_11_gram856
private theorem box36647_11_gram852_checked : box36647_11_gram852.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram851_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram852_run box36647_11_gram852_left_eq box36647_11_gram852_right_eq box36647_11_gram853_checked box36647_11_gram856_checked

private theorem box36647_11_gram859_run : box36647_11_gram851_right.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram851_right :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram851_right

private def box36647_11_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram851_right 0 0 5 6 (149470853236539) false).map Grid.toRows)
private def box36647_11_gram859_left : Option (Grid 11) := box36647_11_gram859_leftRows.map Grid.ofRows
private theorem box36647_11_gram859_left_eq : splitChild? row36647Orientation.signs box36647_11_gram851_right 0 0 5 6 (149470853236539) false = box36647_11_gram859_left := by decide +kernel

private def box36647_11_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram851_right 0 0 5 6 (149470853236539) true).map Grid.toRows)
private def box36647_11_gram859_right : Option (Grid 11) := box36647_11_gram859_rightRows.map Grid.ofRows
private theorem box36647_11_gram859_right_eq : splitChild? row36647Orientation.signs box36647_11_gram851_right 0 0 5 6 (149470853236539) true = box36647_11_gram859_right := by decide +kernel

private def box36647_11_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram859_left.bind (run row36647Orientation.signs 6 0x64526542425142a621a5a265))).map Grid.toRows)
private def box36647_11_gram860_run0 : Option (Grid 11) := box36647_11_gram860_run0Rows.map Grid.ofRows
private theorem box36647_11_gram860_run0_eq : (box36647_11_gram859_left.bind (run row36647Orientation.signs 6 0x64526542425142a621a5a265)) = box36647_11_gram860_run0 := by decide +kernel

private theorem box36647_11_gram860_run : box36647_11_gram859_left.bind (run row36647Orientation.signs 6 0x64526542425142a621a5a265) = box36647_11_gram860_run0 :=
  box36647_11_gram860_run0_eq

def box36647_11_gram860 : Tree 11 := .close 6 0x64526542425142a621a5a265
private theorem box36647_11_gram860_checked : box36647_11_gram860.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram859_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram860_run (by decide +kernel)

private def box36647_11_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram859_right.bind (run row36647Orientation.signs 8 0x429692764276746276424251429621a5a2657652))).map Grid.toRows)
private def box36647_11_gram861_run0 : Option (Grid 11) := box36647_11_gram861_run0Rows.map Grid.ofRows
private theorem box36647_11_gram861_run0_eq : (box36647_11_gram859_right.bind (run row36647Orientation.signs 8 0x429692764276746276424251429621a5a2657652)) = box36647_11_gram861_run0 := by decide +kernel

private def box36647_11_gram861_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram861_run0.bind (run row36647Orientation.signs 2 0x42969276))).map Grid.toRows)
private def box36647_11_gram861_run8 : Option (Grid 11) := box36647_11_gram861_run8Rows.map Grid.ofRows
private theorem box36647_11_gram861_run8_eq : (box36647_11_gram861_run0.bind (run row36647Orientation.signs 2 0x42969276)) = box36647_11_gram861_run8 := by decide +kernel

private theorem box36647_11_gram861_run : box36647_11_gram859_right.bind (run row36647Orientation.signs 10 0x429692764276746276424251429621a5a2657652) = box36647_11_gram861_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x429692764276746276424251429621a5a2657652 box36647_11_gram861_run0_eq (box36647_11_gram861_run8_eq)

def box36647_11_gram861 : Tree 11 := .close 10 0x429692764276746276424251429621a5a2657652
private theorem box36647_11_gram861_checked : box36647_11_gram861.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram859_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram861_run (by decide +kernel)

def box36647_11_gram859 : Tree 11 := .split 0 0x0 5 6 (149470853236539) box36647_11_gram860 box36647_11_gram861
private theorem box36647_11_gram859_checked : box36647_11_gram859.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram851_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram859_run box36647_11_gram859_left_eq box36647_11_gram859_right_eq box36647_11_gram860_checked box36647_11_gram861_checked

def box36647_11_gram851 : Tree 11 := .split 0 0x0 4 6 (-49660330265027) box36647_11_gram852 box36647_11_gram859
private theorem box36647_11_gram851_checked : box36647_11_gram851.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram850_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram851_run box36647_11_gram851_left_eq box36647_11_gram851_right_eq box36647_11_gram852_checked box36647_11_gram859_checked

private def box36647_11_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram850_right.bind (run row36647Orientation.signs 8 0x4251215050414051504140515041a4514051))).map Grid.toRows)
private def box36647_11_gram862_run0 : Option (Grid 11) := box36647_11_gram862_run0Rows.map Grid.ofRows
private theorem box36647_11_gram862_run0_eq : (box36647_11_gram850_right.bind (run row36647Orientation.signs 8 0x4251215050414051504140515041a4514051)) = box36647_11_gram862_run0 := by decide +kernel

private def box36647_11_gram862_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram862_run0.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_11_gram862_run8 : Option (Grid 11) := box36647_11_gram862_run8Rows.map Grid.ofRows
private theorem box36647_11_gram862_run8_eq : (box36647_11_gram862_run0.bind (run row36647Orientation.signs 1 0x4251)) = box36647_11_gram862_run8 := by decide +kernel

private theorem box36647_11_gram862_run : box36647_11_gram850_right.bind (run row36647Orientation.signs 9 0x4251215050414051504140515041a4514051) = box36647_11_gram862_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x4251215050414051504140515041a4514051 box36647_11_gram862_run0_eq (box36647_11_gram862_run8_eq)

private def box36647_11_gram862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram862_run8 0 0 4 6 (-49660330265027) false).map Grid.toRows)
private def box36647_11_gram862_left : Option (Grid 11) := box36647_11_gram862_leftRows.map Grid.ofRows
private theorem box36647_11_gram862_left_eq : splitChild? row36647Orientation.signs box36647_11_gram862_run8 0 0 4 6 (-49660330265027) false = box36647_11_gram862_left := by decide +kernel

private def box36647_11_gram862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram862_run8 0 0 4 6 (-49660330265027) true).map Grid.toRows)
private def box36647_11_gram862_right : Option (Grid 11) := box36647_11_gram862_rightRows.map Grid.ofRows
private theorem box36647_11_gram862_right_eq : splitChild? row36647Orientation.signs box36647_11_gram862_run8 0 0 4 6 (-49660330265027) true = box36647_11_gram862_right := by decide +kernel

private def box36647_11_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram862_left.bind (run row36647Orientation.signs 2 0xa9649564))).map Grid.toRows)
private def box36647_11_gram863_run0 : Option (Grid 11) := box36647_11_gram863_run0Rows.map Grid.ofRows
private theorem box36647_11_gram863_run0_eq : (box36647_11_gram862_left.bind (run row36647Orientation.signs 2 0xa9649564)) = box36647_11_gram863_run0 := by decide +kernel

private theorem box36647_11_gram863_run : box36647_11_gram862_left.bind (run row36647Orientation.signs 2 0xa9649564) = box36647_11_gram863_run0 :=
  box36647_11_gram863_run0_eq

private def box36647_11_gram863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram863_run0 0 0 5 6 (149470853236539) false).map Grid.toRows)
private def box36647_11_gram863_left : Option (Grid 11) := box36647_11_gram863_leftRows.map Grid.ofRows
private theorem box36647_11_gram863_left_eq : splitChild? row36647Orientation.signs box36647_11_gram863_run0 0 0 5 6 (149470853236539) false = box36647_11_gram863_left := by decide +kernel

private def box36647_11_gram863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram863_run0 0 0 5 6 (149470853236539) true).map Grid.toRows)
private def box36647_11_gram863_right : Option (Grid 11) := box36647_11_gram863_rightRows.map Grid.ofRows
private theorem box36647_11_gram863_right_eq : splitChild? row36647Orientation.signs box36647_11_gram863_run0 0 0 5 6 (149470853236539) true = box36647_11_gram863_right := by decide +kernel

private def box36647_11_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram863_left.bind (run row36647Orientation.signs 3 0x42a6a2656152))).map Grid.toRows)
private def box36647_11_gram864_run0 : Option (Grid 11) := box36647_11_gram864_run0Rows.map Grid.ofRows
private theorem box36647_11_gram864_run0_eq : (box36647_11_gram863_left.bind (run row36647Orientation.signs 3 0x42a6a2656152)) = box36647_11_gram864_run0 := by decide +kernel

private theorem box36647_11_gram864_run : box36647_11_gram863_left.bind (run row36647Orientation.signs 3 0x42a6a2656152) = box36647_11_gram864_run0 :=
  box36647_11_gram864_run0_eq

private def box36647_11_gram864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram864_run0 0 0 4 5 (174423483979417) false).map Grid.toRows)
private def box36647_11_gram864_left : Option (Grid 11) := box36647_11_gram864_leftRows.map Grid.ofRows
private theorem box36647_11_gram864_left_eq : splitChild? row36647Orientation.signs box36647_11_gram864_run0 0 0 4 5 (174423483979417) false = box36647_11_gram864_left := by decide +kernel

private def box36647_11_gram864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram864_run0 0 0 4 5 (174423483979417) true).map Grid.toRows)
private def box36647_11_gram864_right : Option (Grid 11) := box36647_11_gram864_rightRows.map Grid.ofRows
private theorem box36647_11_gram864_right_eq : splitChild? row36647Orientation.signs box36647_11_gram864_run0 0 0 4 5 (174423483979417) true = box36647_11_gram864_right := by decide +kernel

private def box36647_11_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram864_left.bind (run row36647Orientation.signs 8 0xa164a4626152425121a9a96191a461949154))).map Grid.toRows)
private def box36647_11_gram865_run0 : Option (Grid 11) := box36647_11_gram865_run0Rows.map Grid.ofRows
private theorem box36647_11_gram865_run0_eq : (box36647_11_gram864_left.bind (run row36647Orientation.signs 8 0xa164a4626152425121a9a96191a461949154)) = box36647_11_gram865_run0 := by decide +kernel

private def box36647_11_gram865_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram865_run0.bind (run row36647Orientation.signs 1 0xa164))).map Grid.toRows)
private def box36647_11_gram865_run8 : Option (Grid 11) := box36647_11_gram865_run8Rows.map Grid.ofRows
private theorem box36647_11_gram865_run8_eq : (box36647_11_gram865_run0.bind (run row36647Orientation.signs 1 0xa164)) = box36647_11_gram865_run8 := by decide +kernel

private theorem box36647_11_gram865_run : box36647_11_gram864_left.bind (run row36647Orientation.signs 9 0xa164a4626152425121a9a96191a461949154) = box36647_11_gram865_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa164a4626152425121a9a96191a461949154 box36647_11_gram865_run0_eq (box36647_11_gram865_run8_eq)

def box36647_11_gram865 : Tree 11 := .close 9 0xa164a4626152425121a9a96191a461949154
private theorem box36647_11_gram865_checked : box36647_11_gram865.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram864_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram865_run (by decide +kernel)

private def box36647_11_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram864_right.bind (run row36647Orientation.signs 7 0x615221a661a461949154a4519541))).map Grid.toRows)
private def box36647_11_gram866_run0 : Option (Grid 11) := box36647_11_gram866_run0Rows.map Grid.ofRows
private theorem box36647_11_gram866_run0_eq : (box36647_11_gram864_right.bind (run row36647Orientation.signs 7 0x615221a661a461949154a4519541)) = box36647_11_gram866_run0 := by decide +kernel

private theorem box36647_11_gram866_run : box36647_11_gram864_right.bind (run row36647Orientation.signs 7 0x615221a661a461949154a4519541) = box36647_11_gram866_run0 :=
  box36647_11_gram866_run0_eq

def box36647_11_gram866 : Tree 11 := .close 7 0x615221a661a461949154a4519541
private theorem box36647_11_gram866_checked : box36647_11_gram866.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram864_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram866_run (by decide +kernel)

def box36647_11_gram864 : Tree 11 := .split 3 0x42a6a2656152 4 5 (174423483979417) box36647_11_gram865 box36647_11_gram866
private theorem box36647_11_gram864_checked : box36647_11_gram864.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram863_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram864_run box36647_11_gram864_left_eq box36647_11_gram864_right_eq box36647_11_gram865_checked box36647_11_gram866_checked

private def box36647_11_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram863_right.bind (run row36647Orientation.signs 6 0x427642a57465a26576526152))).map Grid.toRows)
private def box36647_11_gram867_run0 : Option (Grid 11) := box36647_11_gram867_run0Rows.map Grid.ofRows
private theorem box36647_11_gram867_run0_eq : (box36647_11_gram863_right.bind (run row36647Orientation.signs 6 0x427642a57465a26576526152)) = box36647_11_gram867_run0 := by decide +kernel

private theorem box36647_11_gram867_run : box36647_11_gram863_right.bind (run row36647Orientation.signs 6 0x427642a57465a26576526152) = box36647_11_gram867_run0 :=
  box36647_11_gram867_run0_eq

private def box36647_11_gram867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram867_run0 0 0 4 5 (174423483979417) false).map Grid.toRows)
private def box36647_11_gram867_left : Option (Grid 11) := box36647_11_gram867_leftRows.map Grid.ofRows
private theorem box36647_11_gram867_left_eq : splitChild? row36647Orientation.signs box36647_11_gram867_run0 0 0 4 5 (174423483979417) false = box36647_11_gram867_left := by decide +kernel

private def box36647_11_gram867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram867_run0 0 0 4 5 (174423483979417) true).map Grid.toRows)
private def box36647_11_gram867_right : Option (Grid 11) := box36647_11_gram867_rightRows.map Grid.ofRows
private theorem box36647_11_gram867_right_eq : splitChild? row36647Orientation.signs box36647_11_gram867_run0 0 0 4 5 (174423483979417) true = box36647_11_gram867_right := by decide +kernel

private def box36647_11_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram867_left.bind (run row36647Orientation.signs 6 0x647274627642425121a44251))).map Grid.toRows)
private def box36647_11_gram868_run0 : Option (Grid 11) := box36647_11_gram868_run0Rows.map Grid.ofRows
private theorem box36647_11_gram868_run0_eq : (box36647_11_gram867_left.bind (run row36647Orientation.signs 6 0x647274627642425121a44251)) = box36647_11_gram868_run0 := by decide +kernel

private theorem box36647_11_gram868_run : box36647_11_gram867_left.bind (run row36647Orientation.signs 6 0x647274627642425121a44251) = box36647_11_gram868_run0 :=
  box36647_11_gram868_run0_eq

def box36647_11_gram868 : Tree 11 := .close 6 0x647274627642425121a44251
private theorem box36647_11_gram868_checked : box36647_11_gram868.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram867_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram868_run (by decide +kernel)

private def box36647_11_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram867_right.bind (run row36647Orientation.signs 8 0xa46242a1a24142a5216561a421a461949154a4519541))).map Grid.toRows)
private def box36647_11_gram869_run0 : Option (Grid 11) := box36647_11_gram869_run0Rows.map Grid.ofRows
private theorem box36647_11_gram869_run0_eq : (box36647_11_gram867_right.bind (run row36647Orientation.signs 8 0xa46242a1a24142a5216561a421a461949154a4519541)) = box36647_11_gram869_run0 := by decide +kernel

private def box36647_11_gram869_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram869_run0.bind (run row36647Orientation.signs 3 0xa46242a1a241))).map Grid.toRows)
private def box36647_11_gram869_run8 : Option (Grid 11) := box36647_11_gram869_run8Rows.map Grid.ofRows
private theorem box36647_11_gram869_run8_eq : (box36647_11_gram869_run0.bind (run row36647Orientation.signs 3 0xa46242a1a241)) = box36647_11_gram869_run8 := by decide +kernel

private theorem box36647_11_gram869_run : box36647_11_gram867_right.bind (run row36647Orientation.signs 11 0xa46242a1a24142a5216561a421a461949154a4519541) = box36647_11_gram869_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0xa46242a1a24142a5216561a421a461949154a4519541 box36647_11_gram869_run0_eq (box36647_11_gram869_run8_eq)

def box36647_11_gram869 : Tree 11 := .close 11 0xa46242a1a24142a5216561a421a461949154a4519541
private theorem box36647_11_gram869_checked : box36647_11_gram869.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram867_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram869_run (by decide +kernel)

def box36647_11_gram867 : Tree 11 := .split 6 0x427642a57465a26576526152 4 5 (174423483979417) box36647_11_gram868 box36647_11_gram869
private theorem box36647_11_gram867_checked : box36647_11_gram867.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram863_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram867_run box36647_11_gram867_left_eq box36647_11_gram867_right_eq box36647_11_gram868_checked box36647_11_gram869_checked

def box36647_11_gram863 : Tree 11 := .split 2 0xa9649564 5 6 (149470853236539) box36647_11_gram864 box36647_11_gram867
private theorem box36647_11_gram863_checked : box36647_11_gram863.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram862_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram863_run box36647_11_gram863_left_eq box36647_11_gram863_right_eq box36647_11_gram864_checked box36647_11_gram867_checked

private def box36647_11_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram862_right.bind (run row36647Orientation.signs 8 0x61949154954191549541915495419564))).map Grid.toRows)
private def box36647_11_gram870_run0 : Option (Grid 11) := box36647_11_gram870_run0Rows.map Grid.ofRows
private theorem box36647_11_gram870_run0_eq : (box36647_11_gram862_right.bind (run row36647Orientation.signs 8 0x61949154954191549541915495419564)) = box36647_11_gram870_run0 := by decide +kernel

private theorem box36647_11_gram870_run : box36647_11_gram862_right.bind (run row36647Orientation.signs 8 0x61949154954191549541915495419564) = box36647_11_gram870_run0 :=
  box36647_11_gram870_run0_eq

private def box36647_11_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram870_run0 0 0 5 6 (149470853236539) false).map Grid.toRows)
private def box36647_11_gram870_left : Option (Grid 11) := box36647_11_gram870_leftRows.map Grid.ofRows
private theorem box36647_11_gram870_left_eq : splitChild? row36647Orientation.signs box36647_11_gram870_run0 0 0 5 6 (149470853236539) false = box36647_11_gram870_left := by decide +kernel

private def box36647_11_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram870_run0 0 0 5 6 (149470853236539) true).map Grid.toRows)
private def box36647_11_gram870_right : Option (Grid 11) := box36647_11_gram870_rightRows.map Grid.ofRows
private theorem box36647_11_gram870_right_eq : splitChild? row36647Orientation.signs box36647_11_gram870_run0 0 0 5 6 (149470853236539) true = box36647_11_gram870_right := by decide +kernel

private def box36647_11_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram870_left.bind (run row36647Orientation.signs 8 0x21a5a26521a4a264a164645261526542a46142a6a2656152))).map Grid.toRows)
private def box36647_11_gram871_run0 : Option (Grid 11) := box36647_11_gram871_run0Rows.map Grid.ofRows
private theorem box36647_11_gram871_run0_eq : (box36647_11_gram870_left.bind (run row36647Orientation.signs 8 0x21a5a26521a4a264a164645261526542a46142a6a2656152)) = box36647_11_gram871_run0 := by decide +kernel

private def box36647_11_gram871_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram871_run0.bind (run row36647Orientation.signs 4 0x21a5a26521a4a264))).map Grid.toRows)
private def box36647_11_gram871_run8 : Option (Grid 11) := box36647_11_gram871_run8Rows.map Grid.ofRows
private theorem box36647_11_gram871_run8_eq : (box36647_11_gram871_run0.bind (run row36647Orientation.signs 4 0x21a5a26521a4a264)) = box36647_11_gram871_run8 := by decide +kernel

private theorem box36647_11_gram871_run : box36647_11_gram870_left.bind (run row36647Orientation.signs 12 0x21a5a26521a4a264a164645261526542a46142a6a2656152) = box36647_11_gram871_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x21a5a26521a4a264a164645261526542a46142a6a2656152 box36647_11_gram871_run0_eq (box36647_11_gram871_run8_eq)

def box36647_11_gram871 : Tree 11 := .close 12 0x21a5a26521a4a264a164645261526542a46142a6a2656152
private theorem box36647_11_gram871_checked : box36647_11_gram871.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram870_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram871_run (by decide +kernel)

private def box36647_11_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram870_right.bind (run row36647Orientation.signs 8 0x647274627642425142a521a4a26442a5a2657652))).map Grid.toRows)
private def box36647_11_gram872_run0 : Option (Grid 11) := box36647_11_gram872_run0Rows.map Grid.ofRows
private theorem box36647_11_gram872_run0_eq : (box36647_11_gram870_right.bind (run row36647Orientation.signs 8 0x647274627642425142a521a4a26442a5a2657652)) = box36647_11_gram872_run0 := by decide +kernel

private def box36647_11_gram872_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram872_run0.bind (run row36647Orientation.signs 2 0x64727462))).map Grid.toRows)
private def box36647_11_gram872_run8 : Option (Grid 11) := box36647_11_gram872_run8Rows.map Grid.ofRows
private theorem box36647_11_gram872_run8_eq : (box36647_11_gram872_run0.bind (run row36647Orientation.signs 2 0x64727462)) = box36647_11_gram872_run8 := by decide +kernel

private theorem box36647_11_gram872_run : box36647_11_gram870_right.bind (run row36647Orientation.signs 10 0x647274627642425142a521a4a26442a5a2657652) = box36647_11_gram872_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x647274627642425142a521a4a26442a5a2657652 box36647_11_gram872_run0_eq (box36647_11_gram872_run8_eq)

def box36647_11_gram872 : Tree 11 := .close 10 0x647274627642425142a521a4a26442a5a2657652
private theorem box36647_11_gram872_checked : box36647_11_gram872.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram870_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram872_run (by decide +kernel)

def box36647_11_gram870 : Tree 11 := .split 8 0x61949154954191549541915495419564 5 6 (149470853236539) box36647_11_gram871 box36647_11_gram872
private theorem box36647_11_gram870_checked : box36647_11_gram870.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram862_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram870_run box36647_11_gram870_left_eq box36647_11_gram870_right_eq box36647_11_gram871_checked box36647_11_gram872_checked

def box36647_11_gram862 : Tree 11 := .split 9 0x4251215050414051504140515041a4514051 4 6 (-49660330265027) box36647_11_gram863 box36647_11_gram870
private theorem box36647_11_gram862_checked : box36647_11_gram862.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram850_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram862_run box36647_11_gram862_left_eq box36647_11_gram862_right_eq box36647_11_gram863_checked box36647_11_gram870_checked

def box36647_11_gram850 : Tree 11 := .split 0 0x0 4 5 (149470853236539) box36647_11_gram851 box36647_11_gram862
private theorem box36647_11_gram850_checked : box36647_11_gram850.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram838_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram850_run box36647_11_gram850_left_eq box36647_11_gram850_right_eq box36647_11_gram851_checked box36647_11_gram862_checked

def box36647_11_gram838 : Tree 11 := .split 0 0x0 5 6 (99565591750783) box36647_11_gram839 box36647_11_gram850
theorem box36647_11_gram838_checked : box36647_11_gram838.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram632_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram838_run box36647_11_gram838_left_eq box36647_11_gram838_right_eq box36647_11_gram839_checked box36647_11_gram850_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
