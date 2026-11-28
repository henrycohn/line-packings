module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30251 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30251_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30251Pattern row30251Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box30251_9_start : Option (Grid 12) := box30251_9_startRows.map Grid.ofRows
private theorem box30251_9_start_eq : (some (angleStart row30251Pattern row30251Cuts (207112806300908, 207482242207841))) = box30251_9_start := by decide +kernel

private def box30251_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_start.bind (run row30251Orientation.signs 5 0xa65265828265658276b8))).map Grid.toRows)
private def box30251_9_gram0_run0 : Option (Grid 12) := box30251_9_gram0_run0Rows.map Grid.ofRows
private theorem box30251_9_gram0_run0_eq : (box30251_9_start.bind (run row30251Orientation.signs 5 0xa65265828265658276b8)) = box30251_9_gram0_run0 := by decide +kernel

private theorem box30251_9_gram0_run : box30251_9_start.bind (run row30251Orientation.signs 5 0xa65265828265658276b8) = box30251_9_gram0_run0 :=
  box30251_9_gram0_run0_eq

private def box30251_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram0_run0 0 0 3 5 (-115399824534878) false).map Grid.toRows)
private def box30251_9_gram0_left : Option (Grid 12) := box30251_9_gram0_leftRows.map Grid.ofRows
private theorem box30251_9_gram0_left_eq : splitChild? row30251Orientation.signs box30251_9_gram0_run0 0 0 3 5 (-115399824534878) false = box30251_9_gram0_left := by decide +kernel

private def box30251_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram0_run0 0 0 3 5 (-115399824534878) true).map Grid.toRows)
private def box30251_9_gram0_right : Option (Grid 12) := box30251_9_gram0_rightRows.map Grid.ofRows
private theorem box30251_9_gram0_right_eq : splitChild? row30251Orientation.signs box30251_9_gram0_run0 0 0 3 5 (-115399824534878) true = box30251_9_gram0_right := by decide +kernel

private def box30251_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram0_left.bind (run row30251Orientation.signs 13 0x3165536161206053a65253616531612031855063615321536053))).map Grid.toRows)
private def box30251_9_gram1_run0 : Option (Grid 12) := box30251_9_gram1_run0Rows.map Grid.ofRows
private theorem box30251_9_gram1_run0_eq : (box30251_9_gram0_left.bind (run row30251Orientation.signs 13 0x3165536161206053a65253616531612031855063615321536053)) = box30251_9_gram1_run0 := by decide +kernel

private theorem box30251_9_gram1_run : box30251_9_gram0_left.bind (run row30251Orientation.signs 13 0x3165536161206053a65253616531612031855063615321536053) = box30251_9_gram1_run0 :=
  box30251_9_gram1_run0_eq

private def box30251_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram1_run0 0 0 3 10 (-115399824534878) false).map Grid.toRows)
private def box30251_9_gram1_left : Option (Grid 12) := box30251_9_gram1_leftRows.map Grid.ofRows
private theorem box30251_9_gram1_left_eq : splitChild? row30251Orientation.signs box30251_9_gram1_run0 0 0 3 10 (-115399824534878) false = box30251_9_gram1_left := by decide +kernel

private def box30251_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram1_run0 0 0 3 10 (-115399824534878) true).map Grid.toRows)
private def box30251_9_gram1_right : Option (Grid 12) := box30251_9_gram1_rightRows.map Grid.ofRows
private theorem box30251_9_gram1_right_eq : splitChild? row30251Orientation.signs box30251_9_gram1_run0 0 0 3 10 (-115399824534878) true = box30251_9_gram1_right := by decide +kernel

private theorem box30251_9_gram2_run : box30251_9_gram1_left.bind (run row30251Orientation.signs 0 0x0) = box30251_9_gram1_left :=
  run_from_zero row30251Orientation.signs 0 box30251_9_gram1_left

private def box30251_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram1_left 0 0 0 5 (83434596718199) false).map Grid.toRows)
private def box30251_9_gram2_left : Option (Grid 12) := box30251_9_gram2_leftRows.map Grid.ofRows
private theorem box30251_9_gram2_left_eq : splitChild? row30251Orientation.signs box30251_9_gram1_left 0 0 0 5 (83434596718199) false = box30251_9_gram2_left := by decide +kernel

private def box30251_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram1_left 0 0 0 5 (83434596718199) true).map Grid.toRows)
private def box30251_9_gram2_right : Option (Grid 12) := box30251_9_gram2_rightRows.map Grid.ofRows
private theorem box30251_9_gram2_right_eq : splitChild? row30251Orientation.signs box30251_9_gram1_left 0 0 0 5 (83434596718199) true = box30251_9_gram2_right := by decide +kernel

private def box30251_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram2_left.bind (run row30251Orientation.signs 12 0xa6525361653171306120316560536531502121507530a052))).map Grid.toRows)
private def box30251_9_gram3_run0 : Option (Grid 12) := box30251_9_gram3_run0Rows.map Grid.ofRows
private theorem box30251_9_gram3_run0_eq : (box30251_9_gram2_left.bind (run row30251Orientation.signs 12 0xa6525361653171306120316560536531502121507530a052)) = box30251_9_gram3_run0 := by decide +kernel

private theorem box30251_9_gram3_run : box30251_9_gram2_left.bind (run row30251Orientation.signs 12 0xa6525361653171306120316560536531502121507530a052) = box30251_9_gram3_run0 :=
  box30251_9_gram3_run0_eq

private def box30251_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram3_run0 0 0 3 10 (-161441033371360) false).map Grid.toRows)
private def box30251_9_gram3_left : Option (Grid 12) := box30251_9_gram3_leftRows.map Grid.ofRows
private theorem box30251_9_gram3_left_eq : splitChild? row30251Orientation.signs box30251_9_gram3_run0 0 0 3 10 (-161441033371360) false = box30251_9_gram3_left := by decide +kernel

private def box30251_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram3_run0 0 0 3 10 (-161441033371360) true).map Grid.toRows)
private def box30251_9_gram3_right : Option (Grid 12) := box30251_9_gram3_rightRows.map Grid.ofRows
private theorem box30251_9_gram3_right_eq : splitChild? row30251Orientation.signs box30251_9_gram3_run0 0 0 3 10 (-161441033371360) true = box30251_9_gram3_right := by decide +kernel

private def box30251_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram3_left.bind (run row30251Orientation.signs 24 0x10a5a165a065506360a2a062a651a051653131a5a165a186a6737681a651a18671a5a67387537650a18675a3a873a673))).map Grid.toRows)
private def box30251_9_gram4_run0 : Option (Grid 12) := box30251_9_gram4_run0Rows.map Grid.ofRows
private theorem box30251_9_gram4_run0_eq : (box30251_9_gram3_left.bind (run row30251Orientation.signs 24 0x10a5a165a065506360a2a062a651a051653131a5a165a186a6737681a651a18671a5a67387537650a18675a3a873a673)) = box30251_9_gram4_run0 := by decide +kernel

private theorem box30251_9_gram4_run : box30251_9_gram3_left.bind (run row30251Orientation.signs 24 0x10a5a165a065506360a2a062a651a051653131a5a165a186a6737681a651a18671a5a67387537650a18675a3a873a673) = box30251_9_gram4_run0 :=
  box30251_9_gram4_run0_eq

def box30251_9_gram4 : Tree 12 := .close 24 0x10a5a165a065506360a2a062a651a051653131a5a165a186a6737681a651a18671a5a67387537650a18675a3a873a673
private theorem box30251_9_gram4_checked : box30251_9_gram4.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box30251_9_gram4_run (by decide +kernel)

private def box30251_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram3_right.bind (run row30251Orientation.signs 13 0xa062603232a6a673a063a651a0517650a18632a575a3a673a853))).map Grid.toRows)
private def box30251_9_gram5_run0 : Option (Grid 12) := box30251_9_gram5_run0Rows.map Grid.ofRows
private theorem box30251_9_gram5_run0_eq : (box30251_9_gram3_right.bind (run row30251Orientation.signs 13 0xa062603232a6a673a063a651a0517650a18632a575a3a673a853)) = box30251_9_gram5_run0 := by decide +kernel

private theorem box30251_9_gram5_run : box30251_9_gram3_right.bind (run row30251Orientation.signs 13 0xa062603232a6a673a063a651a0517650a18632a575a3a673a853) = box30251_9_gram5_run0 :=
  box30251_9_gram5_run0_eq

def box30251_9_gram5 : Tree 12 := .close 13 0xa062603232a6a673a063a651a0517650a18632a575a3a673a853
private theorem box30251_9_gram5_checked : box30251_9_gram5.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box30251_9_gram5_run (by decide +kernel)

def box30251_9_gram3 : Tree 12 := .split 12 0xa6525361653171306120316560536531502121507530a052 3 10 (-161441033371360) box30251_9_gram4 box30251_9_gram5
private theorem box30251_9_gram3_checked : box30251_9_gram3.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box30251_9_gram3_run box30251_9_gram3_left_eq box30251_9_gram3_right_eq box30251_9_gram4_checked box30251_9_gram5_checked

private def box30251_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram2_right.bind (run row30251Orientation.signs 2 0x53a77530))).map Grid.toRows)
private def box30251_9_gram6_run0 : Option (Grid 12) := box30251_9_gram6_run0Rows.map Grid.ofRows
private theorem box30251_9_gram6_run0_eq : (box30251_9_gram2_right.bind (run row30251Orientation.signs 2 0x53a77530)) = box30251_9_gram6_run0 := by decide +kernel

private theorem box30251_9_gram6_run : box30251_9_gram2_right.bind (run row30251Orientation.signs 2 0x53a77530) = box30251_9_gram6_run0 :=
  box30251_9_gram6_run0_eq

def box30251_9_gram6 : Tree 12 := .close 2 0x53a77530
private theorem box30251_9_gram6_checked : box30251_9_gram6.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box30251_9_gram6_run (by decide +kernel)

def box30251_9_gram2 : Tree 12 := .split 0 0x0 0 5 (83434596718199) box30251_9_gram3 box30251_9_gram6
private theorem box30251_9_gram2_checked : box30251_9_gram2.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box30251_9_gram2_run box30251_9_gram2_left_eq box30251_9_gram2_right_eq box30251_9_gram3_checked box30251_9_gram6_checked

private def box30251_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram1_right.bind (run row30251Orientation.signs 31 0x31a661a5a6737681a651653171306120a18671a5a365316575a3a8538753a653a35260325361a6516531326031606120a186a853a852a352603232a5a653))).map Grid.toRows)
private def box30251_9_gram7_run0 : Option (Grid 12) := box30251_9_gram7_run0Rows.map Grid.ofRows
private theorem box30251_9_gram7_run0_eq : (box30251_9_gram1_right.bind (run row30251Orientation.signs 31 0x31a661a5a6737681a651653171306120a18671a5a365316575a3a8538753a653a35260325361a6516531326031606120a186a853a852a352603232a5a653)) = box30251_9_gram7_run0 := by decide +kernel

private theorem box30251_9_gram7_run : box30251_9_gram1_right.bind (run row30251Orientation.signs 31 0x31a661a5a6737681a651653171306120a18671a5a365316575a3a8538753a653a35260325361a6516531326031606120a186a853a852a352603232a5a653) = box30251_9_gram7_run0 :=
  box30251_9_gram7_run0_eq

def box30251_9_gram7 : Tree 12 := .close 31 0x31a661a5a6737681a651653171306120a18671a5a365316575a3a8538753a653a35260325361a6516531326031606120a186a853a852a352603232a5a653
private theorem box30251_9_gram7_checked : box30251_9_gram7.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box30251_9_gram7_run (by decide +kernel)

def box30251_9_gram1 : Tree 12 := .split 13 0x3165536161206053a65253616531612031855063615321536053 3 10 (-115399824534878) box30251_9_gram2 box30251_9_gram7
private theorem box30251_9_gram1_checked : box30251_9_gram1.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box30251_9_gram1_run box30251_9_gram1_left_eq box30251_9_gram1_right_eq box30251_9_gram2_checked box30251_9_gram7_checked

private theorem box30251_9_gram8_run : box30251_9_gram0_right.bind (run row30251Orientation.signs 0 0x0) = box30251_9_gram0_right :=
  run_from_zero row30251Orientation.signs 0 box30251_9_gram0_right

private def box30251_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram0_right 0 0 3 10 (-115399824534878) false).map Grid.toRows)
private def box30251_9_gram8_left : Option (Grid 12) := box30251_9_gram8_leftRows.map Grid.ofRows
private theorem box30251_9_gram8_left_eq : splitChild? row30251Orientation.signs box30251_9_gram0_right 0 0 3 10 (-115399824534878) false = box30251_9_gram8_left := by decide +kernel

private def box30251_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram0_right 0 0 3 10 (-115399824534878) true).map Grid.toRows)
private def box30251_9_gram8_right : Option (Grid 12) := box30251_9_gram8_rightRows.map Grid.ofRows
private theorem box30251_9_gram8_right_eq : splitChild? row30251Orientation.signs box30251_9_gram0_right 0 0 3 10 (-115399824534878) true = box30251_9_gram8_right := by decide +kernel

private theorem box30251_9_gram9_run : box30251_9_gram8_left.bind (run row30251Orientation.signs 0 0x0) = box30251_9_gram8_left :=
  run_from_zero row30251Orientation.signs 0 box30251_9_gram8_left

private def box30251_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram8_left 0 0 0 5 (113417175218204) false).map Grid.toRows)
private def box30251_9_gram9_left : Option (Grid 12) := box30251_9_gram9_leftRows.map Grid.ofRows
private theorem box30251_9_gram9_left_eq : splitChild? row30251Orientation.signs box30251_9_gram8_left 0 0 0 5 (113417175218204) false = box30251_9_gram9_left := by decide +kernel

private def box30251_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram8_left 0 0 0 5 (113417175218204) true).map Grid.toRows)
private def box30251_9_gram9_right : Option (Grid 12) := box30251_9_gram9_rightRows.map Grid.ofRows
private theorem box30251_9_gram9_right_eq : splitChild? row30251Orientation.signs box30251_9_gram8_left 0 0 0 5 (113417175218204) true = box30251_9_gram9_right := by decide +kernel

private theorem box30251_9_gram10_run : box30251_9_gram9_left.bind (run row30251Orientation.signs 0 0x0) = box30251_9_gram9_left :=
  run_from_zero row30251Orientation.signs 0 box30251_9_gram9_left

private def box30251_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram9_left 0 0 3 5 (-69358615698396) false).map Grid.toRows)
private def box30251_9_gram10_left : Option (Grid 12) := box30251_9_gram10_leftRows.map Grid.ofRows
private theorem box30251_9_gram10_left_eq : splitChild? row30251Orientation.signs box30251_9_gram9_left 0 0 3 5 (-69358615698396) false = box30251_9_gram10_left := by decide +kernel

private def box30251_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram9_left 0 0 3 5 (-69358615698396) true).map Grid.toRows)
private def box30251_9_gram10_right : Option (Grid 12) := box30251_9_gram10_rightRows.map Grid.ofRows
private theorem box30251_9_gram10_right_eq : splitChild? row30251Orientation.signs box30251_9_gram9_left 0 0 3 5 (-69358615698396) true = box30251_9_gram10_right := by decide +kernel

private theorem box30251_9_gram11_run : box30251_9_gram10_left.bind (run row30251Orientation.signs 0 0x0) = box30251_9_gram10_left :=
  run_from_zero row30251Orientation.signs 0 box30251_9_gram10_left

private def box30251_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram10_left 0 0 3 10 (-161441033371360) false).map Grid.toRows)
private def box30251_9_gram11_left : Option (Grid 12) := box30251_9_gram11_leftRows.map Grid.ofRows
private theorem box30251_9_gram11_left_eq : splitChild? row30251Orientation.signs box30251_9_gram10_left 0 0 3 10 (-161441033371360) false = box30251_9_gram11_left := by decide +kernel

private def box30251_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram10_left 0 0 3 10 (-161441033371360) true).map Grid.toRows)
private def box30251_9_gram11_right : Option (Grid 12) := box30251_9_gram11_rightRows.map Grid.ofRows
private theorem box30251_9_gram11_right_eq : splitChild? row30251Orientation.signs box30251_9_gram10_left 0 0 3 10 (-161441033371360) true = box30251_9_gram11_right := by decide +kernel

private def box30251_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram11_left.bind (run row30251Orientation.signs 4 0x807387a375a3a853))).map Grid.toRows)
private def box30251_9_gram12_run0 : Option (Grid 12) := box30251_9_gram12_run0Rows.map Grid.ofRows
private theorem box30251_9_gram12_run0_eq : (box30251_9_gram11_left.bind (run row30251Orientation.signs 4 0x807387a375a3a853)) = box30251_9_gram12_run0 := by decide +kernel

private theorem box30251_9_gram12_run : box30251_9_gram11_left.bind (run row30251Orientation.signs 4 0x807387a375a3a853) = box30251_9_gram12_run0 :=
  box30251_9_gram12_run0_eq

private def box30251_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram12_run0 0 0 0 5 (68367291040059) false).map Grid.toRows)
private def box30251_9_gram12_left : Option (Grid 12) := box30251_9_gram12_leftRows.map Grid.ofRows
private theorem box30251_9_gram12_left_eq : splitChild? row30251Orientation.signs box30251_9_gram12_run0 0 0 0 5 (68367291040059) false = box30251_9_gram12_left := by decide +kernel

private def box30251_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram12_run0 0 0 0 5 (68367291040059) true).map Grid.toRows)
private def box30251_9_gram12_right : Option (Grid 12) := box30251_9_gram12_rightRows.map Grid.ofRows
private theorem box30251_9_gram12_right_eq : splitChild? row30251Orientation.signs box30251_9_gram12_run0 0 0 0 5 (68367291040059) true = box30251_9_gram12_right := by decide +kernel

private def box30251_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram12_left.bind (run row30251Orientation.signs 5 0x21505021215050212150))).map Grid.toRows)
private def box30251_9_gram13_run0 : Option (Grid 12) := box30251_9_gram13_run0Rows.map Grid.ofRows
private theorem box30251_9_gram13_run0_eq : (box30251_9_gram12_left.bind (run row30251Orientation.signs 5 0x21505021215050212150)) = box30251_9_gram13_run0 := by decide +kernel

private theorem box30251_9_gram13_run : box30251_9_gram12_left.bind (run row30251Orientation.signs 5 0x21505021215050212150) = box30251_9_gram13_run0 :=
  box30251_9_gram13_run0_eq

def box30251_9_gram13 : Tree 12 := .close 5 0x21505021215050212150
private theorem box30251_9_gram13_checked : box30251_9_gram13.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box30251_9_gram13_run (by decide +kernel)

private def box30251_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram12_right.bind (run row30251Orientation.signs 4 0x7130318080532150))).map Grid.toRows)
private def box30251_9_gram14_run0 : Option (Grid 12) := box30251_9_gram14_run0Rows.map Grid.ofRows
private theorem box30251_9_gram14_run0_eq : (box30251_9_gram12_right.bind (run row30251Orientation.signs 4 0x7130318080532150)) = box30251_9_gram14_run0 := by decide +kernel

private theorem box30251_9_gram14_run : box30251_9_gram12_right.bind (run row30251Orientation.signs 4 0x7130318080532150) = box30251_9_gram14_run0 :=
  box30251_9_gram14_run0_eq

private def box30251_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram14_run0 0 0 3 5 (-92379220116637) false).map Grid.toRows)
private def box30251_9_gram14_left : Option (Grid 12) := box30251_9_gram14_leftRows.map Grid.ofRows
private theorem box30251_9_gram14_left_eq : splitChild? row30251Orientation.signs box30251_9_gram14_run0 0 0 3 5 (-92379220116637) false = box30251_9_gram14_left := by decide +kernel

private def box30251_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram14_run0 0 0 3 5 (-92379220116637) true).map Grid.toRows)
private def box30251_9_gram14_right : Option (Grid 12) := box30251_9_gram14_rightRows.map Grid.ofRows
private theorem box30251_9_gram14_right_eq : splitChild? row30251Orientation.signs box30251_9_gram14_run0 0 0 3 5 (-92379220116637) true = box30251_9_gram14_right := by decide +kernel

private def box30251_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram14_left.bind (run row30251Orientation.signs 2 0x53a77530))).map Grid.toRows)
private def box30251_9_gram15_run0 : Option (Grid 12) := box30251_9_gram15_run0Rows.map Grid.ofRows
private theorem box30251_9_gram15_run0_eq : (box30251_9_gram14_left.bind (run row30251Orientation.signs 2 0x53a77530)) = box30251_9_gram15_run0 := by decide +kernel

private theorem box30251_9_gram15_run : box30251_9_gram14_left.bind (run row30251Orientation.signs 2 0x53a77530) = box30251_9_gram15_run0 :=
  box30251_9_gram15_run0_eq

def box30251_9_gram15 : Tree 12 := .close 2 0x53a77530
private theorem box30251_9_gram15_checked : box30251_9_gram15.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box30251_9_gram15_run (by decide +kernel)

private def box30251_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram14_right.bind (run row30251Orientation.signs 32 0x817687a571a5716361536152653187a0a87087307530a0863165a083a6736573807370636053a062605276816120a186a67365736153605360527681a05171306120a186a67365736053768131807130718365738073875376813180612071a575a38073a853875380536053))).map Grid.toRows)
private def box30251_9_gram16_run0 : Option (Grid 12) := box30251_9_gram16_run0Rows.map Grid.ofRows
private theorem box30251_9_gram16_run0_eq : (box30251_9_gram14_right.bind (run row30251Orientation.signs 32 0x817687a571a5716361536152653187a0a87087307530a0863165a083a6736573807370636053a062605276816120a186a67365736153605360527681a05171306120a186a67365736053768131807130718365738073875376813180612071a575a38073a853875380536053)) = box30251_9_gram16_run0 := by decide +kernel

private def box30251_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram16_run0.bind (run row30251Orientation.signs 22 0x817687a571a5716361536152653187a0a87087307530a0863165a083a6736573807370636053a06260527681))).map Grid.toRows)
private def box30251_9_gram16_run32 : Option (Grid 12) := box30251_9_gram16_run32Rows.map Grid.ofRows
private theorem box30251_9_gram16_run32_eq : (box30251_9_gram16_run0.bind (run row30251Orientation.signs 22 0x817687a571a5716361536152653187a0a87087307530a0863165a083a6736573807370636053a06260527681)) = box30251_9_gram16_run32 := by decide +kernel

private theorem box30251_9_gram16_run : box30251_9_gram14_right.bind (run row30251Orientation.signs 54 0x817687a571a5716361536152653187a0a87087307530a0863165a083a6736573807370636053a062605276816120a186a67365736153605360527681a05171306120a186a67365736053768131807130718365738073875376813180612071a575a38073a853875380536053) = box30251_9_gram16_run32 :=
  run_from_eq row30251Orientation.signs 32 22 0x817687a571a5716361536152653187a0a87087307530a0863165a083a6736573807370636053a062605276816120a186a67365736153605360527681a05171306120a186a67365736053768131807130718365738073875376813180612071a575a38073a853875380536053 box30251_9_gram16_run0_eq (box30251_9_gram16_run32_eq)

def box30251_9_gram16 : Tree 12 := .close 54 0x817687a571a5716361536152653187a0a87087307530a0863165a083a6736573807370636053a062605276816120a186a67365736153605360527681a05171306120a186a67365736053768131807130718365738073875376813180612071a575a38073a853875380536053
private theorem box30251_9_gram16_checked : box30251_9_gram16.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box30251_9_gram16_run (by decide +kernel)

def box30251_9_gram14 : Tree 12 := .split 4 0x7130318080532150 3 5 (-92379220116637) box30251_9_gram15 box30251_9_gram16
private theorem box30251_9_gram14_checked : box30251_9_gram14.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box30251_9_gram14_run box30251_9_gram14_left_eq box30251_9_gram14_right_eq box30251_9_gram15_checked box30251_9_gram16_checked

def box30251_9_gram12 : Tree 12 := .split 4 0x807387a375a3a853 0 5 (68367291040059) box30251_9_gram13 box30251_9_gram14
private theorem box30251_9_gram12_checked : box30251_9_gram12.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box30251_9_gram12_run box30251_9_gram12_left_eq box30251_9_gram12_right_eq box30251_9_gram13_checked box30251_9_gram14_checked

private def box30251_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram11_right.bind (run row30251Orientation.signs 3 0x8073875375a3))).map Grid.toRows)
private def box30251_9_gram17_run0 : Option (Grid 12) := box30251_9_gram17_run0Rows.map Grid.ofRows
private theorem box30251_9_gram17_run0_eq : (box30251_9_gram11_right.bind (run row30251Orientation.signs 3 0x8073875375a3)) = box30251_9_gram17_run0 := by decide +kernel

private theorem box30251_9_gram17_run : box30251_9_gram11_right.bind (run row30251Orientation.signs 3 0x8073875375a3) = box30251_9_gram17_run0 :=
  box30251_9_gram17_run0_eq

private def box30251_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram17_run0 0 0 0 5 (68367291040059) false).map Grid.toRows)
private def box30251_9_gram17_left : Option (Grid 12) := box30251_9_gram17_leftRows.map Grid.ofRows
private theorem box30251_9_gram17_left_eq : splitChild? row30251Orientation.signs box30251_9_gram17_run0 0 0 0 5 (68367291040059) false = box30251_9_gram17_left := by decide +kernel

private def box30251_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram17_run0 0 0 0 5 (68367291040059) true).map Grid.toRows)
private def box30251_9_gram17_right : Option (Grid 12) := box30251_9_gram17_rightRows.map Grid.ofRows
private theorem box30251_9_gram17_right_eq : splitChild? row30251Orientation.signs box30251_9_gram17_run0 0 0 0 5 (68367291040059) true = box30251_9_gram17_right := by decide +kernel

private def box30251_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram17_left.bind (run row30251Orientation.signs 5 0x21505021215050212150))).map Grid.toRows)
private def box30251_9_gram18_run0 : Option (Grid 12) := box30251_9_gram18_run0Rows.map Grid.ofRows
private theorem box30251_9_gram18_run0_eq : (box30251_9_gram17_left.bind (run row30251Orientation.signs 5 0x21505021215050212150)) = box30251_9_gram18_run0 := by decide +kernel

private theorem box30251_9_gram18_run : box30251_9_gram17_left.bind (run row30251Orientation.signs 5 0x21505021215050212150) = box30251_9_gram18_run0 :=
  box30251_9_gram18_run0_eq

def box30251_9_gram18 : Tree 12 := .close 5 0x21505021215050212150
private theorem box30251_9_gram18_checked : box30251_9_gram18.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box30251_9_gram18_run (by decide +kernel)

private def box30251_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram17_right.bind (run row30251Orientation.signs 9 0xa67376817130718331806120805360532150))).map Grid.toRows)
private def box30251_9_gram19_run0 : Option (Grid 12) := box30251_9_gram19_run0Rows.map Grid.ofRows
private theorem box30251_9_gram19_run0_eq : (box30251_9_gram17_right.bind (run row30251Orientation.signs 9 0xa67376817130718331806120805360532150)) = box30251_9_gram19_run0 := by decide +kernel

private theorem box30251_9_gram19_run : box30251_9_gram17_right.bind (run row30251Orientation.signs 9 0xa67376817130718331806120805360532150) = box30251_9_gram19_run0 :=
  box30251_9_gram19_run0_eq

private def box30251_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram19_run0 0 0 3 5 (-92379220116637) false).map Grid.toRows)
private def box30251_9_gram19_left : Option (Grid 12) := box30251_9_gram19_leftRows.map Grid.ofRows
private theorem box30251_9_gram19_left_eq : splitChild? row30251Orientation.signs box30251_9_gram19_run0 0 0 3 5 (-92379220116637) false = box30251_9_gram19_left := by decide +kernel

private def box30251_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram19_run0 0 0 3 5 (-92379220116637) true).map Grid.toRows)
private def box30251_9_gram19_right : Option (Grid 12) := box30251_9_gram19_rightRows.map Grid.ofRows
private theorem box30251_9_gram19_right_eq : splitChild? row30251Orientation.signs box30251_9_gram19_run0 0 0 3 5 (-92379220116637) true = box30251_9_gram19_right := by decide +kernel

private def box30251_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram19_left.bind (run row30251Orientation.signs 10 0x80a780a3a083a062a051a186a683a85387536053))).map Grid.toRows)
private def box30251_9_gram20_run0 : Option (Grid 12) := box30251_9_gram20_run0Rows.map Grid.ofRows
private theorem box30251_9_gram20_run0_eq : (box30251_9_gram19_left.bind (run row30251Orientation.signs 10 0x80a780a3a083a062a051a186a683a85387536053)) = box30251_9_gram20_run0 := by decide +kernel

private theorem box30251_9_gram20_run : box30251_9_gram19_left.bind (run row30251Orientation.signs 10 0x80a780a3a083a062a051a186a683a85387536053) = box30251_9_gram20_run0 :=
  box30251_9_gram20_run0_eq

def box30251_9_gram20 : Tree 12 := .close 10 0x80a780a3a083a062a051a186a683a85387536053
private theorem box30251_9_gram20_checked : box30251_9_gram20.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box30251_9_gram20_run (by decide +kernel)

private def box30251_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram19_right.bind (run row30251Orientation.signs 23 0xa680a62080a3a6736053a06260527681a051a186a083a6736573807387537681612071a575a3a853875380536053))).map Grid.toRows)
private def box30251_9_gram21_run0 : Option (Grid 12) := box30251_9_gram21_run0Rows.map Grid.ofRows
private theorem box30251_9_gram21_run0_eq : (box30251_9_gram19_right.bind (run row30251Orientation.signs 23 0xa680a62080a3a6736053a06260527681a051a186a083a6736573807387537681612071a575a3a853875380536053)) = box30251_9_gram21_run0 := by decide +kernel

private theorem box30251_9_gram21_run : box30251_9_gram19_right.bind (run row30251Orientation.signs 23 0xa680a62080a3a6736053a06260527681a051a186a083a6736573807387537681612071a575a3a853875380536053) = box30251_9_gram21_run0 :=
  box30251_9_gram21_run0_eq

def box30251_9_gram21 : Tree 12 := .close 23 0xa680a62080a3a6736053a06260527681a051a186a083a6736573807387537681612071a575a3a853875380536053
private theorem box30251_9_gram21_checked : box30251_9_gram21.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box30251_9_gram21_run (by decide +kernel)

def box30251_9_gram19 : Tree 12 := .split 9 0xa67376817130718331806120805360532150 3 5 (-92379220116637) box30251_9_gram20 box30251_9_gram21
private theorem box30251_9_gram19_checked : box30251_9_gram19.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box30251_9_gram19_run box30251_9_gram19_left_eq box30251_9_gram19_right_eq box30251_9_gram20_checked box30251_9_gram21_checked

def box30251_9_gram17 : Tree 12 := .split 3 0x8073875375a3 0 5 (68367291040059) box30251_9_gram18 box30251_9_gram19
private theorem box30251_9_gram17_checked : box30251_9_gram17.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box30251_9_gram17_run box30251_9_gram17_left_eq box30251_9_gram17_right_eq box30251_9_gram18_checked box30251_9_gram19_checked

def box30251_9_gram11 : Tree 12 := .split 0 0x0 3 10 (-161441033371360) box30251_9_gram12 box30251_9_gram17
private theorem box30251_9_gram11_checked : box30251_9_gram11.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box30251_9_gram11_run box30251_9_gram11_left_eq box30251_9_gram11_right_eq box30251_9_gram12_checked box30251_9_gram17_checked

private theorem box30251_9_gram22_run : box30251_9_gram10_right.bind (run row30251Orientation.signs 0 0x0) = box30251_9_gram10_right :=
  run_from_zero row30251Orientation.signs 0 box30251_9_gram10_right

private def box30251_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram10_right 0 0 3 10 (-161441033371360) false).map Grid.toRows)
private def box30251_9_gram22_left : Option (Grid 12) := box30251_9_gram22_leftRows.map Grid.ofRows
private theorem box30251_9_gram22_left_eq : splitChild? row30251Orientation.signs box30251_9_gram10_right 0 0 3 10 (-161441033371360) false = box30251_9_gram22_left := by decide +kernel

private def box30251_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram10_right 0 0 3 10 (-161441033371360) true).map Grid.toRows)
private def box30251_9_gram22_right : Option (Grid 12) := box30251_9_gram22_rightRows.map Grid.ofRows
private theorem box30251_9_gram22_right_eq : splitChild? row30251Orientation.signs box30251_9_gram10_right 0 0 3 10 (-161441033371360) true = box30251_9_gram22_right := by decide +kernel

private def box30251_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram22_left.bind (run row30251Orientation.signs 9 0xa1848753615331807583807384a587a3a853))).map Grid.toRows)
private def box30251_9_gram23_run0 : Option (Grid 12) := box30251_9_gram23_run0Rows.map Grid.ofRows
private theorem box30251_9_gram23_run0_eq : (box30251_9_gram22_left.bind (run row30251Orientation.signs 9 0xa1848753615331807583807384a587a3a853)) = box30251_9_gram23_run0 := by decide +kernel

private theorem box30251_9_gram23_run : box30251_9_gram22_left.bind (run row30251Orientation.signs 9 0xa1848753615331807583807384a587a3a853) = box30251_9_gram23_run0 :=
  box30251_9_gram23_run0_eq

private def box30251_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram23_run0 0 0 0 5 (68367291040059) false).map Grid.toRows)
private def box30251_9_gram23_left : Option (Grid 12) := box30251_9_gram23_leftRows.map Grid.ofRows
private theorem box30251_9_gram23_left_eq : splitChild? row30251Orientation.signs box30251_9_gram23_run0 0 0 0 5 (68367291040059) false = box30251_9_gram23_left := by decide +kernel

private def box30251_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram23_run0 0 0 0 5 (68367291040059) true).map Grid.toRows)
private def box30251_9_gram23_right : Option (Grid 12) := box30251_9_gram23_rightRows.map Grid.ofRows
private theorem box30251_9_gram23_right_eq : splitChild? row30251Orientation.signs box30251_9_gram23_run0 0 0 0 5 (68367291040059) true = box30251_9_gram23_right := by decide +kernel

private def box30251_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram23_left.bind (run row30251Orientation.signs 5 0x21505021215050212150))).map Grid.toRows)
private def box30251_9_gram24_run0 : Option (Grid 12) := box30251_9_gram24_run0Rows.map Grid.ofRows
private theorem box30251_9_gram24_run0_eq : (box30251_9_gram23_left.bind (run row30251Orientation.signs 5 0x21505021215050212150)) = box30251_9_gram24_run0 := by decide +kernel

private theorem box30251_9_gram24_run : box30251_9_gram23_left.bind (run row30251Orientation.signs 5 0x21505021215050212150) = box30251_9_gram24_run0 :=
  box30251_9_gram24_run0_eq

def box30251_9_gram24 : Tree 12 := .close 5 0x21505021215050212150
private theorem box30251_9_gram24_checked : box30251_9_gram24.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box30251_9_gram24_run (by decide +kernel)

private def box30251_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram23_right.bind (run row30251Orientation.signs 6 0x7130318032108053a0512150))).map Grid.toRows)
private def box30251_9_gram25_run0 : Option (Grid 12) := box30251_9_gram25_run0Rows.map Grid.ofRows
private theorem box30251_9_gram25_run0_eq : (box30251_9_gram23_right.bind (run row30251Orientation.signs 6 0x7130318032108053a0512150)) = box30251_9_gram25_run0 := by decide +kernel

private theorem box30251_9_gram25_run : box30251_9_gram23_right.bind (run row30251Orientation.signs 6 0x7130318032108053a0512150) = box30251_9_gram25_run0 :=
  box30251_9_gram25_run0_eq

private def box30251_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram25_run0 0 0 3 10 (-184461637789601) false).map Grid.toRows)
private def box30251_9_gram25_left : Option (Grid 12) := box30251_9_gram25_leftRows.map Grid.ofRows
private theorem box30251_9_gram25_left_eq : splitChild? row30251Orientation.signs box30251_9_gram25_run0 0 0 3 10 (-184461637789601) false = box30251_9_gram25_left := by decide +kernel

private def box30251_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram25_run0 0 0 3 10 (-184461637789601) true).map Grid.toRows)
private def box30251_9_gram25_right : Option (Grid 12) := box30251_9_gram25_rightRows.map Grid.ofRows
private theorem box30251_9_gram25_right_eq : splitChild? row30251Orientation.signs box30251_9_gram25_run0 0 0 3 10 (-184461637789601) true = box30251_9_gram25_right := by decide +kernel

private def box30251_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram25_left.bind (run row30251Orientation.signs 3 0xa084a85353a7))).map Grid.toRows)
private def box30251_9_gram26_run0 : Option (Grid 12) := box30251_9_gram26_run0Rows.map Grid.ofRows
private theorem box30251_9_gram26_run0_eq : (box30251_9_gram25_left.bind (run row30251Orientation.signs 3 0xa084a85353a7)) = box30251_9_gram26_run0 := by decide +kernel

private theorem box30251_9_gram26_run : box30251_9_gram25_left.bind (run row30251Orientation.signs 3 0xa084a85353a7) = box30251_9_gram26_run0 :=
  box30251_9_gram26_run0_eq

def box30251_9_gram26 : Tree 12 := .close 3 0xa084a85353a7
private theorem box30251_9_gram26_checked : box30251_9_gram26.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box30251_9_gram26_run (by decide +kernel)

private def box30251_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram25_right.bind (run row30251Orientation.signs 32 0x87a2a8618761865172a0768081306130a62071203120608782a680a6a08671a572856185827575a3a67365737263a06360a28062768171a087603260612053a76087a673a06360a26052768171a06120608771a572856185a18475a3a083a67365738073a853875380537681612053a7608771a587a375a3))).map Grid.toRows)
private def box30251_9_gram27_run0 : Option (Grid 12) := box30251_9_gram27_run0Rows.map Grid.ofRows
private theorem box30251_9_gram27_run0_eq : (box30251_9_gram25_right.bind (run row30251Orientation.signs 32 0x87a2a8618761865172a0768081306130a62071203120608782a680a6a08671a572856185827575a3a67365737263a06360a28062768171a087603260612053a76087a673a06360a26052768171a06120608771a572856185a18475a3a083a67365738073a853875380537681612053a7608771a587a375a3)) = box30251_9_gram27_run0 := by decide +kernel

private def box30251_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram27_run0.bind (run row30251Orientation.signs 28 0x87a2a8618761865172a0768081306130a62071203120608782a680a6a08671a572856185827575a3a67365737263a06360a28062768171a0))).map Grid.toRows)
private def box30251_9_gram27_run32 : Option (Grid 12) := box30251_9_gram27_run32Rows.map Grid.ofRows
private theorem box30251_9_gram27_run32_eq : (box30251_9_gram27_run0.bind (run row30251Orientation.signs 28 0x87a2a8618761865172a0768081306130a62071203120608782a680a6a08671a572856185827575a3a67365737263a06360a28062768171a0)) = box30251_9_gram27_run32 := by decide +kernel

private theorem box30251_9_gram27_run : box30251_9_gram25_right.bind (run row30251Orientation.signs 60 0x87a2a8618761865172a0768081306130a62071203120608782a680a6a08671a572856185827575a3a67365737263a06360a28062768171a087603260612053a76087a673a06360a26052768171a06120608771a572856185a18475a3a083a67365738073a853875380537681612053a7608771a587a375a3) = box30251_9_gram27_run32 :=
  run_from_eq row30251Orientation.signs 32 28 0x87a2a8618761865172a0768081306130a62071203120608782a680a6a08671a572856185827575a3a67365737263a06360a28062768171a087603260612053a76087a673a06360a26052768171a06120608771a572856185a18475a3a083a67365738073a853875380537681612053a7608771a587a375a3 box30251_9_gram27_run0_eq (box30251_9_gram27_run32_eq)

def box30251_9_gram27 : Tree 12 := .close 60 0x87a2a8618761865172a0768081306130a62071203120608782a680a6a08671a572856185827575a3a67365737263a06360a28062768171a087603260612053a76087a673a06360a26052768171a06120608771a572856185a18475a3a083a67365738073a853875380537681612053a7608771a587a375a3
private theorem box30251_9_gram27_checked : box30251_9_gram27.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box30251_9_gram27_run (by decide +kernel)

def box30251_9_gram25 : Tree 12 := .split 6 0x7130318032108053a0512150 3 10 (-184461637789601) box30251_9_gram26 box30251_9_gram27
private theorem box30251_9_gram25_checked : box30251_9_gram25.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box30251_9_gram25_run box30251_9_gram25_left_eq box30251_9_gram25_right_eq box30251_9_gram26_checked box30251_9_gram27_checked

def box30251_9_gram23 : Tree 12 := .split 9 0xa1848753615331807583807384a587a3a853 0 5 (68367291040059) box30251_9_gram24 box30251_9_gram25
private theorem box30251_9_gram23_checked : box30251_9_gram23.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box30251_9_gram23_run box30251_9_gram23_left_eq box30251_9_gram23_right_eq box30251_9_gram24_checked box30251_9_gram25_checked

private theorem box30251_9_gram28_run : box30251_9_gram22_right.bind (run row30251Orientation.signs 0 0x0) = box30251_9_gram22_right :=
  run_from_zero row30251Orientation.signs 0 box30251_9_gram22_right

private def box30251_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram22_right 0 0 0 5 (68367291040059) false).map Grid.toRows)
private def box30251_9_gram28_left : Option (Grid 12) := box30251_9_gram28_leftRows.map Grid.ofRows
private theorem box30251_9_gram28_left_eq : splitChild? row30251Orientation.signs box30251_9_gram22_right 0 0 0 5 (68367291040059) false = box30251_9_gram28_left := by decide +kernel

private def box30251_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram22_right 0 0 0 5 (68367291040059) true).map Grid.toRows)
private def box30251_9_gram28_right : Option (Grid 12) := box30251_9_gram28_rightRows.map Grid.ofRows
private theorem box30251_9_gram28_right_eq : splitChild? row30251Orientation.signs box30251_9_gram22_right 0 0 0 5 (68367291040059) true = box30251_9_gram28_right := by decide +kernel

private def box30251_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram28_left.bind (run row30251Orientation.signs 5 0x21505021215050212150))).map Grid.toRows)
private def box30251_9_gram29_run0 : Option (Grid 12) := box30251_9_gram29_run0Rows.map Grid.ofRows
private theorem box30251_9_gram29_run0_eq : (box30251_9_gram28_left.bind (run row30251Orientation.signs 5 0x21505021215050212150)) = box30251_9_gram29_run0 := by decide +kernel

private theorem box30251_9_gram29_run : box30251_9_gram28_left.bind (run row30251Orientation.signs 5 0x21505021215050212150) = box30251_9_gram29_run0 :=
  box30251_9_gram29_run0_eq

def box30251_9_gram29 : Tree 12 := .close 5 0x21505021215050212150
private theorem box30251_9_gram29_checked : box30251_9_gram29.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box30251_9_gram29_run (by decide +kernel)

private def box30251_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram28_right.bind (run row30251Orientation.signs 2 0x32102150))).map Grid.toRows)
private def box30251_9_gram30_run0 : Option (Grid 12) := box30251_9_gram30_run0Rows.map Grid.ofRows
private theorem box30251_9_gram30_run0_eq : (box30251_9_gram28_right.bind (run row30251Orientation.signs 2 0x32102150)) = box30251_9_gram30_run0 := by decide +kernel

private theorem box30251_9_gram30_run : box30251_9_gram28_right.bind (run row30251Orientation.signs 2 0x32102150) = box30251_9_gram30_run0 :=
  box30251_9_gram30_run0_eq

private def box30251_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram30_run0 0 0 3 5 (-46338011280155) false).map Grid.toRows)
private def box30251_9_gram30_left : Option (Grid 12) := box30251_9_gram30_leftRows.map Grid.ofRows
private theorem box30251_9_gram30_left_eq : splitChild? row30251Orientation.signs box30251_9_gram30_run0 0 0 3 5 (-46338011280155) false = box30251_9_gram30_left := by decide +kernel

private def box30251_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram30_run0 0 0 3 5 (-46338011280155) true).map Grid.toRows)
private def box30251_9_gram30_right : Option (Grid 12) := box30251_9_gram30_rightRows.map Grid.ofRows
private theorem box30251_9_gram30_right_eq : splitChild? row30251Orientation.signs box30251_9_gram30_run0 0 0 3 5 (-46338011280155) true = box30251_9_gram30_right := by decide +kernel

private def box30251_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram30_left.bind (run row30251Orientation.signs 8 0xa051713031808073875375a380536053))).map Grid.toRows)
private def box30251_9_gram31_run0 : Option (Grid 12) := box30251_9_gram31_run0Rows.map Grid.ofRows
private theorem box30251_9_gram31_run0_eq : (box30251_9_gram30_left.bind (run row30251Orientation.signs 8 0xa051713031808073875375a380536053)) = box30251_9_gram31_run0 := by decide +kernel

private theorem box30251_9_gram31_run : box30251_9_gram30_left.bind (run row30251Orientation.signs 8 0xa051713031808073875375a380536053) = box30251_9_gram31_run0 :=
  box30251_9_gram31_run0_eq

private def box30251_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram31_run0 0 0 3 10 (-138420428953119) false).map Grid.toRows)
private def box30251_9_gram31_left : Option (Grid 12) := box30251_9_gram31_leftRows.map Grid.ofRows
private theorem box30251_9_gram31_left_eq : splitChild? row30251Orientation.signs box30251_9_gram31_run0 0 0 3 10 (-138420428953119) false = box30251_9_gram31_left := by decide +kernel

private def box30251_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram31_run0 0 0 3 10 (-138420428953119) true).map Grid.toRows)
private def box30251_9_gram31_right : Option (Grid 12) := box30251_9_gram31_rightRows.map Grid.ofRows
private theorem box30251_9_gram31_right_eq : splitChild? row30251Orientation.signs box30251_9_gram31_run0 0 0 3 10 (-138420428953119) true = box30251_9_gram31_right := by decide +kernel

private def box30251_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram31_left.bind (run row30251Orientation.signs 30 0x60a5a065a083a67365738063506360a2658260527681a051a1207120612060878265a083a673657380737263875332707650725071a5728575a3a853))).map Grid.toRows)
private def box30251_9_gram32_run0 : Option (Grid 12) := box30251_9_gram32_run0Rows.map Grid.ofRows
private theorem box30251_9_gram32_run0_eq : (box30251_9_gram31_left.bind (run row30251Orientation.signs 30 0x60a5a065a083a67365738063506360a2658260527681a051a1207120612060878265a083a673657380737263875332707650725071a5728575a3a853)) = box30251_9_gram32_run0 := by decide +kernel

private theorem box30251_9_gram32_run : box30251_9_gram31_left.bind (run row30251Orientation.signs 30 0x60a5a065a083a67365738063506360a2658260527681a051a1207120612060878265a083a673657380737263875332707650725071a5728575a3a853) = box30251_9_gram32_run0 :=
  box30251_9_gram32_run0_eq

def box30251_9_gram32 : Tree 12 := .close 30 0x60a5a065a083a67365738063506360a2658260527681a051a1207120612060878265a083a673657380737263875332707650725071a5728575a3a853
private theorem box30251_9_gram32_checked : box30251_9_gram32.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box30251_9_gram32_run (by decide +kernel)

private def box30251_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram31_right.bind (run row30251Orientation.signs 10 0x30626052321031a565737650a12075a3a083a853))).map Grid.toRows)
private def box30251_9_gram33_run0 : Option (Grid 12) := box30251_9_gram33_run0Rows.map Grid.ofRows
private theorem box30251_9_gram33_run0_eq : (box30251_9_gram31_right.bind (run row30251Orientation.signs 10 0x30626052321031a565737650a12075a3a083a853)) = box30251_9_gram33_run0 := by decide +kernel

private theorem box30251_9_gram33_run : box30251_9_gram31_right.bind (run row30251Orientation.signs 10 0x30626052321031a565737650a12075a3a083a853) = box30251_9_gram33_run0 :=
  box30251_9_gram33_run0_eq

def box30251_9_gram33 : Tree 12 := .close 10 0x30626052321031a565737650a12075a3a083a853
private theorem box30251_9_gram33_checked : box30251_9_gram33.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box30251_9_gram33_run (by decide +kernel)

def box30251_9_gram31 : Tree 12 := .split 8 0xa051713031808073875375a380536053 3 10 (-138420428953119) box30251_9_gram32 box30251_9_gram33
private theorem box30251_9_gram31_checked : box30251_9_gram31.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram30_left = true :=
  Tree.checkToFrom_split_eq box30251_9_gram31_run box30251_9_gram31_left_eq box30251_9_gram31_right_eq box30251_9_gram32_checked box30251_9_gram33_checked

private def box30251_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram30_right.bind (run row30251Orientation.signs 25 0x613031206185657360a232607650a083a673806360a27650a08380636052a051a673657376b8a18475a3a853875380536053))).map Grid.toRows)
private def box30251_9_gram34_run0 : Option (Grid 12) := box30251_9_gram34_run0Rows.map Grid.ofRows
private theorem box30251_9_gram34_run0_eq : (box30251_9_gram30_right.bind (run row30251Orientation.signs 25 0x613031206185657360a232607650a083a673806360a27650a08380636052a051a673657376b8a18475a3a853875380536053)) = box30251_9_gram34_run0 := by decide +kernel

private theorem box30251_9_gram34_run : box30251_9_gram30_right.bind (run row30251Orientation.signs 25 0x613031206185657360a232607650a083a673806360a27650a08380636052a051a673657376b8a18475a3a853875380536053) = box30251_9_gram34_run0 :=
  box30251_9_gram34_run0_eq

def box30251_9_gram34 : Tree 12 := .close 25 0x613031206185657360a232607650a083a673806360a27650a08380636052a051a673657376b8a18475a3a853875380536053
private theorem box30251_9_gram34_checked : box30251_9_gram34.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box30251_9_gram34_run (by decide +kernel)

def box30251_9_gram30 : Tree 12 := .split 2 0x32102150 3 5 (-46338011280155) box30251_9_gram31 box30251_9_gram34
private theorem box30251_9_gram30_checked : box30251_9_gram30.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram28_right = true :=
  Tree.checkToFrom_split_eq box30251_9_gram30_run box30251_9_gram30_left_eq box30251_9_gram30_right_eq box30251_9_gram31_checked box30251_9_gram34_checked

def box30251_9_gram28 : Tree 12 := .split 0 0x0 0 5 (68367291040059) box30251_9_gram29 box30251_9_gram30
private theorem box30251_9_gram28_checked : box30251_9_gram28.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box30251_9_gram28_run box30251_9_gram28_left_eq box30251_9_gram28_right_eq box30251_9_gram29_checked box30251_9_gram30_checked

def box30251_9_gram22 : Tree 12 := .split 0 0x0 3 10 (-161441033371360) box30251_9_gram23 box30251_9_gram28
private theorem box30251_9_gram22_checked : box30251_9_gram22.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box30251_9_gram22_run box30251_9_gram22_left_eq box30251_9_gram22_right_eq box30251_9_gram23_checked box30251_9_gram28_checked

def box30251_9_gram10 : Tree 12 := .split 0 0x0 3 5 (-69358615698396) box30251_9_gram11 box30251_9_gram22
private theorem box30251_9_gram10_checked : box30251_9_gram10.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box30251_9_gram10_run box30251_9_gram10_left_eq box30251_9_gram10_right_eq box30251_9_gram11_checked box30251_9_gram22_checked

private def box30251_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram9_right.bind (run row30251Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30251_9_gram35_run0 : Option (Grid 12) := box30251_9_gram35_run0Rows.map Grid.ofRows
private theorem box30251_9_gram35_run0_eq : (box30251_9_gram9_right.bind (run row30251Orientation.signs 1 0x6052)) = box30251_9_gram35_run0 := by decide +kernel

private theorem box30251_9_gram35_run : box30251_9_gram9_right.bind (run row30251Orientation.signs 1 0x6052) = box30251_9_gram35_run0 :=
  box30251_9_gram35_run0_eq

private def box30251_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram35_run0 0 0 3 5 (-69358615698396) false).map Grid.toRows)
private def box30251_9_gram35_left : Option (Grid 12) := box30251_9_gram35_leftRows.map Grid.ofRows
private theorem box30251_9_gram35_left_eq : splitChild? row30251Orientation.signs box30251_9_gram35_run0 0 0 3 5 (-69358615698396) false = box30251_9_gram35_left := by decide +kernel

private def box30251_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram35_run0 0 0 3 5 (-69358615698396) true).map Grid.toRows)
private def box30251_9_gram35_right : Option (Grid 12) := box30251_9_gram35_rightRows.map Grid.ofRows
private theorem box30251_9_gram35_right_eq : splitChild? row30251Orientation.signs box30251_9_gram35_run0 0 0 3 5 (-69358615698396) true = box30251_9_gram35_right := by decide +kernel

private def box30251_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram35_left.bind (run row30251Orientation.signs 3 0x605353a77530))).map Grid.toRows)
private def box30251_9_gram36_run0 : Option (Grid 12) := box30251_9_gram36_run0Rows.map Grid.ofRows
private theorem box30251_9_gram36_run0_eq : (box30251_9_gram35_left.bind (run row30251Orientation.signs 3 0x605353a77530)) = box30251_9_gram36_run0 := by decide +kernel

private theorem box30251_9_gram36_run : box30251_9_gram35_left.bind (run row30251Orientation.signs 3 0x605353a77530) = box30251_9_gram36_run0 :=
  box30251_9_gram36_run0_eq

def box30251_9_gram36 : Tree 12 := .close 3 0x605353a77530
private theorem box30251_9_gram36_checked : box30251_9_gram36.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box30251_9_gram36_run (by decide +kernel)

private def box30251_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram35_right.bind (run row30251Orientation.signs 3 0x875380536053))).map Grid.toRows)
private def box30251_9_gram37_run0 : Option (Grid 12) := box30251_9_gram37_run0Rows.map Grid.ofRows
private theorem box30251_9_gram37_run0_eq : (box30251_9_gram35_right.bind (run row30251Orientation.signs 3 0x875380536053)) = box30251_9_gram37_run0 := by decide +kernel

private theorem box30251_9_gram37_run : box30251_9_gram35_right.bind (run row30251Orientation.signs 3 0x875380536053) = box30251_9_gram37_run0 :=
  box30251_9_gram37_run0_eq

private def box30251_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram37_run0 0 0 3 10 (-161441033371360) false).map Grid.toRows)
private def box30251_9_gram37_left : Option (Grid 12) := box30251_9_gram37_leftRows.map Grid.ofRows
private theorem box30251_9_gram37_left_eq : splitChild? row30251Orientation.signs box30251_9_gram37_run0 0 0 3 10 (-161441033371360) false = box30251_9_gram37_left := by decide +kernel

private def box30251_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram37_run0 0 0 3 10 (-161441033371360) true).map Grid.toRows)
private def box30251_9_gram37_right : Option (Grid 12) := box30251_9_gram37_rightRows.map Grid.ofRows
private theorem box30251_9_gram37_right_eq : splitChild? row30251Orientation.signs box30251_9_gram37_run0 0 0 3 10 (-161441033371360) true = box30251_9_gram37_right := by decide +kernel

private def box30251_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram37_left.bind (run row30251Orientation.signs 11 0x713061538053318053a7758371837083807387a3a853))).map Grid.toRows)
private def box30251_9_gram38_run0 : Option (Grid 12) := box30251_9_gram38_run0Rows.map Grid.ofRows
private theorem box30251_9_gram38_run0_eq : (box30251_9_gram37_left.bind (run row30251Orientation.signs 11 0x713061538053318053a7758371837083807387a3a853)) = box30251_9_gram38_run0 := by decide +kernel

private theorem box30251_9_gram38_run : box30251_9_gram37_left.bind (run row30251Orientation.signs 11 0x713061538053318053a7758371837083807387a3a853) = box30251_9_gram38_run0 :=
  box30251_9_gram38_run0_eq

private def box30251_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram38_run0 0 0 0 5 (148786202353686) false).map Grid.toRows)
private def box30251_9_gram38_left : Option (Grid 12) := box30251_9_gram38_leftRows.map Grid.ofRows
private theorem box30251_9_gram38_left_eq : splitChild? row30251Orientation.signs box30251_9_gram38_run0 0 0 0 5 (148786202353686) false = box30251_9_gram38_left := by decide +kernel

private def box30251_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram38_run0 0 0 0 5 (148786202353686) true).map Grid.toRows)
private def box30251_9_gram38_right : Option (Grid 12) := box30251_9_gram38_rightRows.map Grid.ofRows
private theorem box30251_9_gram38_right_eq : splitChild? row30251Orientation.signs box30251_9_gram38_run0 0 0 0 5 (148786202353686) true = box30251_9_gram38_right := by decide +kernel

private def box30251_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram38_left.bind (run row30251Orientation.signs 3 0x768161202150))).map Grid.toRows)
private def box30251_9_gram39_run0 : Option (Grid 12) := box30251_9_gram39_run0Rows.map Grid.ofRows
private theorem box30251_9_gram39_run0_eq : (box30251_9_gram38_left.bind (run row30251Orientation.signs 3 0x768161202150)) = box30251_9_gram39_run0 := by decide +kernel

private theorem box30251_9_gram39_run : box30251_9_gram38_left.bind (run row30251Orientation.signs 3 0x768161202150) = box30251_9_gram39_run0 :=
  box30251_9_gram39_run0_eq

private def box30251_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram39_run0 0 0 3 10 (-184461637789601) false).map Grid.toRows)
private def box30251_9_gram39_left : Option (Grid 12) := box30251_9_gram39_leftRows.map Grid.ofRows
private theorem box30251_9_gram39_left_eq : splitChild? row30251Orientation.signs box30251_9_gram39_run0 0 0 3 10 (-184461637789601) false = box30251_9_gram39_left := by decide +kernel

private def box30251_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram39_run0 0 0 3 10 (-184461637789601) true).map Grid.toRows)
private def box30251_9_gram39_right : Option (Grid 12) := box30251_9_gram39_rightRows.map Grid.ofRows
private theorem box30251_9_gram39_right_eq : splitChild? row30251Orientation.signs box30251_9_gram39_run0 0 0 3 10 (-184461637789601) true = box30251_9_gram39_right := by decide +kernel

private def box30251_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram39_left.bind (run row30251Orientation.signs 3 0xa084a85353a7))).map Grid.toRows)
private def box30251_9_gram40_run0 : Option (Grid 12) := box30251_9_gram40_run0Rows.map Grid.ofRows
private theorem box30251_9_gram40_run0_eq : (box30251_9_gram39_left.bind (run row30251Orientation.signs 3 0xa084a85353a7)) = box30251_9_gram40_run0 := by decide +kernel

private theorem box30251_9_gram40_run : box30251_9_gram39_left.bind (run row30251Orientation.signs 3 0xa084a85353a7) = box30251_9_gram40_run0 :=
  box30251_9_gram40_run0_eq

def box30251_9_gram40 : Tree 12 := .close 3 0xa084a85353a7
private theorem box30251_9_gram40_checked : box30251_9_gram40.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram39_left = true :=
  Tree.checkToFrom_close_eq box30251_9_gram40_run (by decide +kernel)

private def box30251_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram39_right.bind (run row30251Orientation.signs 22 0x807680a3a083708380737063a8537653805360a2a06276816520612053a7608771a587a375a3a083a673a853))).map Grid.toRows)
private def box30251_9_gram41_run0 : Option (Grid 12) := box30251_9_gram41_run0Rows.map Grid.ofRows
private theorem box30251_9_gram41_run0_eq : (box30251_9_gram39_right.bind (run row30251Orientation.signs 22 0x807680a3a083708380737063a8537653805360a2a06276816520612053a7608771a587a375a3a083a673a853)) = box30251_9_gram41_run0 := by decide +kernel

private theorem box30251_9_gram41_run : box30251_9_gram39_right.bind (run row30251Orientation.signs 22 0x807680a3a083708380737063a8537653805360a2a06276816520612053a7608771a587a375a3a083a673a853) = box30251_9_gram41_run0 :=
  box30251_9_gram41_run0_eq

def box30251_9_gram41 : Tree 12 := .close 22 0x807680a3a083708380737063a8537653805360a2a06276816520612053a7608771a587a375a3a083a673a853
private theorem box30251_9_gram41_checked : box30251_9_gram41.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram39_right = true :=
  Tree.checkToFrom_close_eq box30251_9_gram41_run (by decide +kernel)

def box30251_9_gram39 : Tree 12 := .split 3 0x768161202150 3 10 (-184461637789601) box30251_9_gram40 box30251_9_gram41
private theorem box30251_9_gram39_checked : box30251_9_gram39.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram38_left = true :=
  Tree.checkToFrom_split_eq box30251_9_gram39_run box30251_9_gram39_left_eq box30251_9_gram39_right_eq box30251_9_gram40_checked box30251_9_gram41_checked

private def box30251_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram38_right.bind (run row30251Orientation.signs 1 0x8150))).map Grid.toRows)
private def box30251_9_gram42_run0 : Option (Grid 12) := box30251_9_gram42_run0Rows.map Grid.ofRows
private theorem box30251_9_gram42_run0_eq : (box30251_9_gram38_right.bind (run row30251Orientation.signs 1 0x8150)) = box30251_9_gram42_run0 := by decide +kernel

private theorem box30251_9_gram42_run : box30251_9_gram38_right.bind (run row30251Orientation.signs 1 0x8150) = box30251_9_gram42_run0 :=
  box30251_9_gram42_run0_eq

def box30251_9_gram42 : Tree 12 := .close 1 0x8150
private theorem box30251_9_gram42_checked : box30251_9_gram42.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box30251_9_gram42_run (by decide +kernel)

def box30251_9_gram38 : Tree 12 := .split 11 0x713061538053318053a7758371837083807387a3a853 0 5 (148786202353686) box30251_9_gram39 box30251_9_gram42
private theorem box30251_9_gram38_checked : box30251_9_gram38.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram37_left = true :=
  Tree.checkToFrom_split_eq box30251_9_gram38_run box30251_9_gram38_left_eq box30251_9_gram38_right_eq box30251_9_gram39_checked box30251_9_gram42_checked

private def box30251_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram37_right.bind (run row30251Orientation.signs 22 0xa865a873a6738673657376537680876065208063506360536052657376808063506360526573768087a375a3))).map Grid.toRows)
private def box30251_9_gram43_run0 : Option (Grid 12) := box30251_9_gram43_run0Rows.map Grid.ofRows
private theorem box30251_9_gram43_run0_eq : (box30251_9_gram37_right.bind (run row30251Orientation.signs 22 0xa865a873a6738673657376537680876065208063506360536052657376808063506360526573768087a375a3)) = box30251_9_gram43_run0 := by decide +kernel

private theorem box30251_9_gram43_run : box30251_9_gram37_right.bind (run row30251Orientation.signs 22 0xa865a873a6738673657376537680876065208063506360536052657376808063506360526573768087a375a3) = box30251_9_gram43_run0 :=
  box30251_9_gram43_run0_eq

def box30251_9_gram43 : Tree 12 := .close 22 0xa865a873a6738673657376537680876065208063506360536052657376808063506360526573768087a375a3
private theorem box30251_9_gram43_checked : box30251_9_gram43.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box30251_9_gram43_run (by decide +kernel)

def box30251_9_gram37 : Tree 12 := .split 3 0x875380536053 3 10 (-161441033371360) box30251_9_gram38 box30251_9_gram43
private theorem box30251_9_gram37_checked : box30251_9_gram37.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram35_right = true :=
  Tree.checkToFrom_split_eq box30251_9_gram37_run box30251_9_gram37_left_eq box30251_9_gram37_right_eq box30251_9_gram38_checked box30251_9_gram43_checked

def box30251_9_gram35 : Tree 12 := .split 1 0x6052 3 5 (-69358615698396) box30251_9_gram36 box30251_9_gram37
private theorem box30251_9_gram35_checked : box30251_9_gram35.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box30251_9_gram35_run box30251_9_gram35_left_eq box30251_9_gram35_right_eq box30251_9_gram36_checked box30251_9_gram37_checked

def box30251_9_gram9 : Tree 12 := .split 0 0x0 0 5 (113417175218204) box30251_9_gram10 box30251_9_gram35
private theorem box30251_9_gram9_checked : box30251_9_gram9.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box30251_9_gram9_run box30251_9_gram9_left_eq box30251_9_gram9_right_eq box30251_9_gram10_checked box30251_9_gram35_checked

private def box30251_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram8_right.bind (run row30251Orientation.signs 2 0xa673a073))).map Grid.toRows)
private def box30251_9_gram44_run0 : Option (Grid 12) := box30251_9_gram44_run0Rows.map Grid.ofRows
private theorem box30251_9_gram44_run0_eq : (box30251_9_gram8_right.bind (run row30251Orientation.signs 2 0xa673a073)) = box30251_9_gram44_run0 := by decide +kernel

private theorem box30251_9_gram44_run : box30251_9_gram8_right.bind (run row30251Orientation.signs 2 0xa673a073) = box30251_9_gram44_run0 :=
  box30251_9_gram44_run0_eq

private def box30251_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram44_run0 0 0 0 5 (113417175218204) false).map Grid.toRows)
private def box30251_9_gram44_left : Option (Grid 12) := box30251_9_gram44_leftRows.map Grid.ofRows
private theorem box30251_9_gram44_left_eq : splitChild? row30251Orientation.signs box30251_9_gram44_run0 0 0 0 5 (113417175218204) false = box30251_9_gram44_left := by decide +kernel

private def box30251_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram44_run0 0 0 0 5 (113417175218204) true).map Grid.toRows)
private def box30251_9_gram44_right : Option (Grid 12) := box30251_9_gram44_rightRows.map Grid.ofRows
private theorem box30251_9_gram44_right_eq : splitChild? row30251Orientation.signs box30251_9_gram44_run0 0 0 0 5 (113417175218204) true = box30251_9_gram44_right := by decide +kernel

private def box30251_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram44_left.bind (run row30251Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30251_9_gram45_run0 : Option (Grid 12) := box30251_9_gram45_run0Rows.map Grid.ofRows
private theorem box30251_9_gram45_run0_eq : (box30251_9_gram44_left.bind (run row30251Orientation.signs 2 0xa0522150)) = box30251_9_gram45_run0 := by decide +kernel

private theorem box30251_9_gram45_run : box30251_9_gram44_left.bind (run row30251Orientation.signs 2 0xa0522150) = box30251_9_gram45_run0 :=
  box30251_9_gram45_run0_eq

private def box30251_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram45_run0 0 0 3 5 (-69358615698396) false).map Grid.toRows)
private def box30251_9_gram45_left : Option (Grid 12) := box30251_9_gram45_leftRows.map Grid.ofRows
private theorem box30251_9_gram45_left_eq : splitChild? row30251Orientation.signs box30251_9_gram45_run0 0 0 3 5 (-69358615698396) false = box30251_9_gram45_left := by decide +kernel

private def box30251_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram45_run0 0 0 3 5 (-69358615698396) true).map Grid.toRows)
private def box30251_9_gram45_right : Option (Grid 12) := box30251_9_gram45_rightRows.map Grid.ofRows
private theorem box30251_9_gram45_right_eq : splitChild? row30251Orientation.signs box30251_9_gram45_run0 0 0 3 5 (-69358615698396) true = box30251_9_gram45_right := by decide +kernel

private theorem box30251_9_gram46_run : box30251_9_gram45_left.bind (run row30251Orientation.signs 0 0x0) = box30251_9_gram45_left :=
  run_from_zero row30251Orientation.signs 0 box30251_9_gram45_left

private def box30251_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram45_left 0 0 3 10 (-69358615698396) false).map Grid.toRows)
private def box30251_9_gram46_left : Option (Grid 12) := box30251_9_gram46_leftRows.map Grid.ofRows
private theorem box30251_9_gram46_left_eq : splitChild? row30251Orientation.signs box30251_9_gram45_left 0 0 3 10 (-69358615698396) false = box30251_9_gram46_left := by decide +kernel

private def box30251_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram45_left 0 0 3 10 (-69358615698396) true).map Grid.toRows)
private def box30251_9_gram46_right : Option (Grid 12) := box30251_9_gram46_rightRows.map Grid.ofRows
private theorem box30251_9_gram46_right_eq : splitChild? row30251Orientation.signs box30251_9_gram45_left 0 0 3 10 (-69358615698396) true = box30251_9_gram46_right := by decide +kernel

private def box30251_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram46_left.bind (run row30251Orientation.signs 6 0xa652658282a575a3a673a853))).map Grid.toRows)
private def box30251_9_gram47_run0 : Option (Grid 12) := box30251_9_gram47_run0Rows.map Grid.ofRows
private theorem box30251_9_gram47_run0_eq : (box30251_9_gram46_left.bind (run row30251Orientation.signs 6 0xa652658282a575a3a673a853)) = box30251_9_gram47_run0 := by decide +kernel

private theorem box30251_9_gram47_run : box30251_9_gram46_left.bind (run row30251Orientation.signs 6 0xa652658282a575a3a673a853) = box30251_9_gram47_run0 :=
  box30251_9_gram47_run0_eq

private def box30251_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram47_run0 0 0 0 5 (68367291040059) false).map Grid.toRows)
private def box30251_9_gram47_left : Option (Grid 12) := box30251_9_gram47_leftRows.map Grid.ofRows
private theorem box30251_9_gram47_left_eq : splitChild? row30251Orientation.signs box30251_9_gram47_run0 0 0 0 5 (68367291040059) false = box30251_9_gram47_left := by decide +kernel

private def box30251_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram47_run0 0 0 0 5 (68367291040059) true).map Grid.toRows)
private def box30251_9_gram47_right : Option (Grid 12) := box30251_9_gram47_rightRows.map Grid.ofRows
private theorem box30251_9_gram47_right_eq : splitChild? row30251Orientation.signs box30251_9_gram47_run0 0 0 0 5 (68367291040059) true = box30251_9_gram47_right := by decide +kernel

private def box30251_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram47_left.bind (run row30251Orientation.signs 16 0xa0757583a083a8738073875387a075a0a850873080a3a053a052802150212150))).map Grid.toRows)
private def box30251_9_gram48_run0 : Option (Grid 12) := box30251_9_gram48_run0Rows.map Grid.ofRows
private theorem box30251_9_gram48_run0_eq : (box30251_9_gram47_left.bind (run row30251Orientation.signs 16 0xa0757583a083a8738073875387a075a0a850873080a3a053a052802150212150)) = box30251_9_gram48_run0 := by decide +kernel

private theorem box30251_9_gram48_run : box30251_9_gram47_left.bind (run row30251Orientation.signs 16 0xa0757583a083a8738073875387a075a0a850873080a3a053a052802150212150) = box30251_9_gram48_run0 :=
  box30251_9_gram48_run0_eq

def box30251_9_gram48 : Tree 12 := .close 16 0xa0757583a083a8738073875387a075a0a850873080a3a053a052802150212150
private theorem box30251_9_gram48_checked : box30251_9_gram48.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram47_left = true :=
  Tree.checkToFrom_close_eq box30251_9_gram48_run (by decide +kernel)

private def box30251_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram47_right.bind (run row30251Orientation.signs 5 0x80a5a051a18661206053))).map Grid.toRows)
private def box30251_9_gram49_run0 : Option (Grid 12) := box30251_9_gram49_run0Rows.map Grid.ofRows
private theorem box30251_9_gram49_run0_eq : (box30251_9_gram47_right.bind (run row30251Orientation.signs 5 0x80a5a051a18661206053)) = box30251_9_gram49_run0 := by decide +kernel

private theorem box30251_9_gram49_run : box30251_9_gram47_right.bind (run row30251Orientation.signs 5 0x80a5a051a18661206053) = box30251_9_gram49_run0 :=
  box30251_9_gram49_run0_eq

private def box30251_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram49_run0 0 0 3 5 (-92379220116637) false).map Grid.toRows)
private def box30251_9_gram49_left : Option (Grid 12) := box30251_9_gram49_leftRows.map Grid.ofRows
private theorem box30251_9_gram49_left_eq : splitChild? row30251Orientation.signs box30251_9_gram49_run0 0 0 3 5 (-92379220116637) false = box30251_9_gram49_left := by decide +kernel

private def box30251_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram49_run0 0 0 3 5 (-92379220116637) true).map Grid.toRows)
private def box30251_9_gram49_right : Option (Grid 12) := box30251_9_gram49_rightRows.map Grid.ofRows
private theorem box30251_9_gram49_right_eq : splitChild? row30251Orientation.signs box30251_9_gram49_run0 0 0 3 5 (-92379220116637) true = box30251_9_gram49_right := by decide +kernel

private def box30251_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram49_left.bind (run row30251Orientation.signs 8 0x87a0a870873080a3a0838073a8538753))).map Grid.toRows)
private def box30251_9_gram50_run0 : Option (Grid 12) := box30251_9_gram50_run0Rows.map Grid.ofRows
private theorem box30251_9_gram50_run0_eq : (box30251_9_gram49_left.bind (run row30251Orientation.signs 8 0x87a0a870873080a3a0838073a8538753)) = box30251_9_gram50_run0 := by decide +kernel

private theorem box30251_9_gram50_run : box30251_9_gram49_left.bind (run row30251Orientation.signs 8 0x87a0a870873080a3a0838073a8538753) = box30251_9_gram50_run0 :=
  box30251_9_gram50_run0_eq

def box30251_9_gram50 : Tree 12 := .close 8 0x87a0a870873080a3a0838073a8538753
private theorem box30251_9_gram50_checked : box30251_9_gram50.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram49_left = true :=
  Tree.checkToFrom_close_eq box30251_9_gram50_run (by decide +kernel)

private def box30251_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram49_right.bind (run row30251Orientation.signs 14 0x813080a731a58753a05175a08730a18675a380a3a0838073a8538753))).map Grid.toRows)
private def box30251_9_gram51_run0 : Option (Grid 12) := box30251_9_gram51_run0Rows.map Grid.ofRows
private theorem box30251_9_gram51_run0_eq : (box30251_9_gram49_right.bind (run row30251Orientation.signs 14 0x813080a731a58753a05175a08730a18675a380a3a0838073a8538753)) = box30251_9_gram51_run0 := by decide +kernel

private theorem box30251_9_gram51_run : box30251_9_gram49_right.bind (run row30251Orientation.signs 14 0x813080a731a58753a05175a08730a18675a380a3a0838073a8538753) = box30251_9_gram51_run0 :=
  box30251_9_gram51_run0_eq

def box30251_9_gram51 : Tree 12 := .close 14 0x813080a731a58753a05175a08730a18675a380a3a0838073a8538753
private theorem box30251_9_gram51_checked : box30251_9_gram51.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram49_right = true :=
  Tree.checkToFrom_close_eq box30251_9_gram51_run (by decide +kernel)

def box30251_9_gram49 : Tree 12 := .split 5 0x80a5a051a18661206053 3 5 (-92379220116637) box30251_9_gram50 box30251_9_gram51
private theorem box30251_9_gram49_checked : box30251_9_gram49.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram47_right = true :=
  Tree.checkToFrom_split_eq box30251_9_gram49_run box30251_9_gram49_left_eq box30251_9_gram49_right_eq box30251_9_gram50_checked box30251_9_gram51_checked

def box30251_9_gram47 : Tree 12 := .split 6 0xa652658282a575a3a673a853 0 5 (68367291040059) box30251_9_gram48 box30251_9_gram49
private theorem box30251_9_gram47_checked : box30251_9_gram47.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram46_left = true :=
  Tree.checkToFrom_split_eq box30251_9_gram47_run box30251_9_gram47_left_eq box30251_9_gram47_right_eq box30251_9_gram48_checked box30251_9_gram49_checked

private def box30251_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram46_right.bind (run row30251Orientation.signs 32 0xa063a620a063a6526032653131806130321031a5a2858265a186a65265318031613031a5a186613031a5a186613031a5a186a852a6523180612080a26582603282a532a575a3a073a853a653))).map Grid.toRows)
private def box30251_9_gram52_run0 : Option (Grid 12) := box30251_9_gram52_run0Rows.map Grid.ofRows
private theorem box30251_9_gram52_run0_eq : (box30251_9_gram46_right.bind (run row30251Orientation.signs 32 0xa063a620a063a6526032653131806130321031a5a2858265a186a65265318031613031a5a186613031a5a186613031a5a186a852a6523180612080a26582603282a532a575a3a073a853a653)) = box30251_9_gram52_run0 := by decide +kernel

private def box30251_9_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram52_run0.bind (run row30251Orientation.signs 6 0xa063a620a063a65260326531))).map Grid.toRows)
private def box30251_9_gram52_run32 : Option (Grid 12) := box30251_9_gram52_run32Rows.map Grid.ofRows
private theorem box30251_9_gram52_run32_eq : (box30251_9_gram52_run0.bind (run row30251Orientation.signs 6 0xa063a620a063a65260326531)) = box30251_9_gram52_run32 := by decide +kernel

private theorem box30251_9_gram52_run : box30251_9_gram46_right.bind (run row30251Orientation.signs 38 0xa063a620a063a6526032653131806130321031a5a2858265a186a65265318031613031a5a186613031a5a186613031a5a186a852a6523180612080a26582603282a532a575a3a073a853a653) = box30251_9_gram52_run32 :=
  run_from_eq row30251Orientation.signs 32 6 0xa063a620a063a6526032653131806130321031a5a2858265a186a65265318031613031a5a186613031a5a186613031a5a186a852a6523180612080a26582603282a532a575a3a073a853a653 box30251_9_gram52_run0_eq (box30251_9_gram52_run32_eq)

private def box30251_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram52_run32 0 0 0 5 (75805703194489) false).map Grid.toRows)
private def box30251_9_gram52_left : Option (Grid 12) := box30251_9_gram52_leftRows.map Grid.ofRows
private theorem box30251_9_gram52_left_eq : splitChild? row30251Orientation.signs box30251_9_gram52_run32 0 0 0 5 (75805703194489) false = box30251_9_gram52_left := by decide +kernel

private def box30251_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram52_run32 0 0 0 5 (75805703194489) true).map Grid.toRows)
private def box30251_9_gram52_right : Option (Grid 12) := box30251_9_gram52_rightRows.map Grid.ofRows
private theorem box30251_9_gram52_right_eq : splitChild? row30251Orientation.signs box30251_9_gram52_run32 0 0 0 5 (75805703194489) true = box30251_9_gram52_right := by decide +kernel

private def box30251_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram52_left.bind (run row30251Orientation.signs 4 0x10a550a2a052a250))).map Grid.toRows)
private def box30251_9_gram53_run0 : Option (Grid 12) := box30251_9_gram53_run0Rows.map Grid.ofRows
private theorem box30251_9_gram53_run0_eq : (box30251_9_gram52_left.bind (run row30251Orientation.signs 4 0x10a550a2a052a250)) = box30251_9_gram53_run0 := by decide +kernel

private theorem box30251_9_gram53_run : box30251_9_gram52_left.bind (run row30251Orientation.signs 4 0x10a550a2a052a250) = box30251_9_gram53_run0 :=
  box30251_9_gram53_run0_eq

def box30251_9_gram53 : Tree 12 := .close 4 0x10a550a2a052a250
private theorem box30251_9_gram53_checked : box30251_9_gram53.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram52_left = true :=
  Tree.checkToFrom_close_eq box30251_9_gram53_run (by decide +kernel)

private def box30251_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram52_right.bind (run row30251Orientation.signs 4 0x70a550a1a051a120))).map Grid.toRows)
private def box30251_9_gram54_run0 : Option (Grid 12) := box30251_9_gram54_run0Rows.map Grid.ofRows
private theorem box30251_9_gram54_run0_eq : (box30251_9_gram52_right.bind (run row30251Orientation.signs 4 0x70a550a1a051a120)) = box30251_9_gram54_run0 := by decide +kernel

private theorem box30251_9_gram54_run : box30251_9_gram52_right.bind (run row30251Orientation.signs 4 0x70a550a1a051a120) = box30251_9_gram54_run0 :=
  box30251_9_gram54_run0_eq

def box30251_9_gram54 : Tree 12 := .close 4 0x70a550a1a051a120
private theorem box30251_9_gram54_checked : box30251_9_gram54.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram52_right = true :=
  Tree.checkToFrom_close_eq box30251_9_gram54_run (by decide +kernel)

def box30251_9_gram52 : Tree 12 := .split 38 0xa063a620a063a6526032653131806130321031a5a2858265a186a65265318031613031a5a186613031a5a186613031a5a186a852a6523180612080a26582603282a532a575a3a073a853a653 0 5 (75805703194489) box30251_9_gram53 box30251_9_gram54
private theorem box30251_9_gram52_checked : box30251_9_gram52.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram46_right = true :=
  Tree.checkToFrom_split_eq box30251_9_gram52_run box30251_9_gram52_left_eq box30251_9_gram52_right_eq box30251_9_gram53_checked box30251_9_gram54_checked

def box30251_9_gram46 : Tree 12 := .split 0 0x0 3 10 (-69358615698396) box30251_9_gram47 box30251_9_gram52
private theorem box30251_9_gram46_checked : box30251_9_gram46.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram45_left = true :=
  Tree.checkToFrom_split_eq box30251_9_gram46_run box30251_9_gram46_left_eq box30251_9_gram46_right_eq box30251_9_gram47_checked box30251_9_gram52_checked

private def box30251_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram45_right.bind (run row30251Orientation.signs 1 0x3180))).map Grid.toRows)
private def box30251_9_gram55_run0 : Option (Grid 12) := box30251_9_gram55_run0Rows.map Grid.ofRows
private theorem box30251_9_gram55_run0_eq : (box30251_9_gram45_right.bind (run row30251Orientation.signs 1 0x3180)) = box30251_9_gram55_run0 := by decide +kernel

private theorem box30251_9_gram55_run : box30251_9_gram45_right.bind (run row30251Orientation.signs 1 0x3180) = box30251_9_gram55_run0 :=
  box30251_9_gram55_run0_eq

private def box30251_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram55_run0 0 0 3 10 (-69358615698396) false).map Grid.toRows)
private def box30251_9_gram55_left : Option (Grid 12) := box30251_9_gram55_leftRows.map Grid.ofRows
private theorem box30251_9_gram55_left_eq : splitChild? row30251Orientation.signs box30251_9_gram55_run0 0 0 3 10 (-69358615698396) false = box30251_9_gram55_left := by decide +kernel

private def box30251_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram55_run0 0 0 3 10 (-69358615698396) true).map Grid.toRows)
private def box30251_9_gram55_right : Option (Grid 12) := box30251_9_gram55_rightRows.map Grid.ofRows
private theorem box30251_9_gram55_right_eq : splitChild? row30251Orientation.signs box30251_9_gram55_run0 0 0 3 10 (-69358615698396) true = box30251_9_gram55_right := by decide +kernel

private def box30251_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram55_left.bind (run row30251Orientation.signs 1 0xa853))).map Grid.toRows)
private def box30251_9_gram56_run0 : Option (Grid 12) := box30251_9_gram56_run0Rows.map Grid.ofRows
private theorem box30251_9_gram56_run0_eq : (box30251_9_gram55_left.bind (run row30251Orientation.signs 1 0xa853)) = box30251_9_gram56_run0 := by decide +kernel

private theorem box30251_9_gram56_run : box30251_9_gram55_left.bind (run row30251Orientation.signs 1 0xa853) = box30251_9_gram56_run0 :=
  box30251_9_gram56_run0_eq

private def box30251_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram56_run0 0 0 0 5 (68367291040059) false).map Grid.toRows)
private def box30251_9_gram56_left : Option (Grid 12) := box30251_9_gram56_leftRows.map Grid.ofRows
private theorem box30251_9_gram56_left_eq : splitChild? row30251Orientation.signs box30251_9_gram56_run0 0 0 0 5 (68367291040059) false = box30251_9_gram56_left := by decide +kernel

private def box30251_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram56_run0 0 0 0 5 (68367291040059) true).map Grid.toRows)
private def box30251_9_gram56_right : Option (Grid 12) := box30251_9_gram56_rightRows.map Grid.ofRows
private theorem box30251_9_gram56_right_eq : splitChild? row30251Orientation.signs box30251_9_gram56_run0 0 0 0 5 (68367291040059) true = box30251_9_gram56_right := by decide +kernel

private def box30251_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram56_left.bind (run row30251Orientation.signs 13 0x653065206032502132a021503210a083a0538053a05250212150))).map Grid.toRows)
private def box30251_9_gram57_run0 : Option (Grid 12) := box30251_9_gram57_run0Rows.map Grid.ofRows
private theorem box30251_9_gram57_run0_eq : (box30251_9_gram56_left.bind (run row30251Orientation.signs 13 0x653065206032502132a021503210a083a0538053a05250212150)) = box30251_9_gram57_run0 := by decide +kernel

private theorem box30251_9_gram57_run : box30251_9_gram56_left.bind (run row30251Orientation.signs 13 0x653065206032502132a021503210a083a0538053a05250212150) = box30251_9_gram57_run0 :=
  box30251_9_gram57_run0_eq

def box30251_9_gram57 : Tree 12 := .close 13 0x653065206032502132a021503210a083a0538053a05250212150
private theorem box30251_9_gram57_checked : box30251_9_gram57.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram56_left = true :=
  Tree.checkToFrom_close_eq box30251_9_gram57_run (by decide +kernel)

private def box30251_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram56_right.bind (run row30251Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30251_9_gram58_run0 : Option (Grid 12) := box30251_9_gram58_run0Rows.map Grid.ofRows
private theorem box30251_9_gram58_run0_eq : (box30251_9_gram56_right.bind (run row30251Orientation.signs 1 0x2150)) = box30251_9_gram58_run0 := by decide +kernel

private theorem box30251_9_gram58_run : box30251_9_gram56_right.bind (run row30251Orientation.signs 1 0x2150) = box30251_9_gram58_run0 :=
  box30251_9_gram58_run0_eq

private def box30251_9_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram58_run0 0 0 3 5 (-46338011280155) false).map Grid.toRows)
private def box30251_9_gram58_left : Option (Grid 12) := box30251_9_gram58_leftRows.map Grid.ofRows
private theorem box30251_9_gram58_left_eq : splitChild? row30251Orientation.signs box30251_9_gram58_run0 0 0 3 5 (-46338011280155) false = box30251_9_gram58_left := by decide +kernel

private def box30251_9_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram58_run0 0 0 3 5 (-46338011280155) true).map Grid.toRows)
private def box30251_9_gram58_right : Option (Grid 12) := box30251_9_gram58_rightRows.map Grid.ofRows
private theorem box30251_9_gram58_right_eq : splitChild? row30251Orientation.signs box30251_9_gram58_run0 0 0 3 5 (-46338011280155) true = box30251_9_gram58_right := by decide +kernel

private def box30251_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram58_left.bind (run row30251Orientation.signs 20 0x80a780a3a062a652a051a186a67361537650613065206032321031a58753a12075a3a083a8538053))).map Grid.toRows)
private def box30251_9_gram59_run0 : Option (Grid 12) := box30251_9_gram59_run0Rows.map Grid.ofRows
private theorem box30251_9_gram59_run0_eq : (box30251_9_gram58_left.bind (run row30251Orientation.signs 20 0x80a780a3a062a652a051a186a67361537650613065206032321031a58753a12075a3a083a8538053)) = box30251_9_gram59_run0 := by decide +kernel

private theorem box30251_9_gram59_run : box30251_9_gram58_left.bind (run row30251Orientation.signs 20 0x80a780a3a062a652a051a186a67361537650613065206032321031a58753a12075a3a083a8538053) = box30251_9_gram59_run0 :=
  box30251_9_gram59_run0_eq

def box30251_9_gram59 : Tree 12 := .close 20 0x80a780a3a062a652a051a186a67361537650613065206032321031a58753a12075a3a083a8538053
private theorem box30251_9_gram59_checked : box30251_9_gram59.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram58_left = true :=
  Tree.checkToFrom_close_eq box30251_9_gram59_run (by decide +kernel)

private def box30251_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram58_right.bind (run row30251Orientation.signs 16 0x603232a0a06260526032321031a5a6736573a12076b875a3a083a85387538053))).map Grid.toRows)
private def box30251_9_gram60_run0 : Option (Grid 12) := box30251_9_gram60_run0Rows.map Grid.ofRows
private theorem box30251_9_gram60_run0_eq : (box30251_9_gram58_right.bind (run row30251Orientation.signs 16 0x603232a0a06260526032321031a5a6736573a12076b875a3a083a85387538053)) = box30251_9_gram60_run0 := by decide +kernel

private theorem box30251_9_gram60_run : box30251_9_gram58_right.bind (run row30251Orientation.signs 16 0x603232a0a06260526032321031a5a6736573a12076b875a3a083a85387538053) = box30251_9_gram60_run0 :=
  box30251_9_gram60_run0_eq

def box30251_9_gram60 : Tree 12 := .close 16 0x603232a0a06260526032321031a5a6736573a12076b875a3a083a85387538053
private theorem box30251_9_gram60_checked : box30251_9_gram60.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram58_right = true :=
  Tree.checkToFrom_close_eq box30251_9_gram60_run (by decide +kernel)

def box30251_9_gram58 : Tree 12 := .split 1 0x2150 3 5 (-46338011280155) box30251_9_gram59 box30251_9_gram60
private theorem box30251_9_gram58_checked : box30251_9_gram58.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram56_right = true :=
  Tree.checkToFrom_split_eq box30251_9_gram58_run box30251_9_gram58_left_eq box30251_9_gram58_right_eq box30251_9_gram59_checked box30251_9_gram60_checked

def box30251_9_gram56 : Tree 12 := .split 1 0xa853 0 5 (68367291040059) box30251_9_gram57 box30251_9_gram58
private theorem box30251_9_gram56_checked : box30251_9_gram56.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram55_left = true :=
  Tree.checkToFrom_split_eq box30251_9_gram56_run box30251_9_gram56_left_eq box30251_9_gram56_right_eq box30251_9_gram57_checked box30251_9_gram58_checked

private def box30251_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram55_right.bind (run row30251Orientation.signs 6 0x63206032321031a5a120a073))).map Grid.toRows)
private def box30251_9_gram61_run0 : Option (Grid 12) := box30251_9_gram61_run0Rows.map Grid.ofRows
private theorem box30251_9_gram61_run0_eq : (box30251_9_gram55_right.bind (run row30251Orientation.signs 6 0x63206032321031a5a120a073)) = box30251_9_gram61_run0 := by decide +kernel

private theorem box30251_9_gram61_run : box30251_9_gram55_right.bind (run row30251Orientation.signs 6 0x63206032321031a5a120a073) = box30251_9_gram61_run0 :=
  box30251_9_gram61_run0_eq

def box30251_9_gram61 : Tree 12 := .close 6 0x63206032321031a5a120a073
private theorem box30251_9_gram61_checked : box30251_9_gram61.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram55_right = true :=
  Tree.checkToFrom_close_eq box30251_9_gram61_run (by decide +kernel)

def box30251_9_gram55 : Tree 12 := .split 1 0x3180 3 10 (-69358615698396) box30251_9_gram56 box30251_9_gram61
private theorem box30251_9_gram55_checked : box30251_9_gram55.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram45_right = true :=
  Tree.checkToFrom_split_eq box30251_9_gram55_run box30251_9_gram55_left_eq box30251_9_gram55_right_eq box30251_9_gram56_checked box30251_9_gram61_checked

def box30251_9_gram45 : Tree 12 := .split 2 0xa0522150 3 5 (-69358615698396) box30251_9_gram46 box30251_9_gram55
private theorem box30251_9_gram45_checked : box30251_9_gram45.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram44_left = true :=
  Tree.checkToFrom_split_eq box30251_9_gram45_run box30251_9_gram45_left_eq box30251_9_gram45_right_eq box30251_9_gram46_checked box30251_9_gram55_checked

private def box30251_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram44_right.bind (run row30251Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30251_9_gram62_run0 : Option (Grid 12) := box30251_9_gram62_run0Rows.map Grid.ofRows
private theorem box30251_9_gram62_run0_eq : (box30251_9_gram44_right.bind (run row30251Orientation.signs 1 0x6052)) = box30251_9_gram62_run0 := by decide +kernel

private theorem box30251_9_gram62_run : box30251_9_gram44_right.bind (run row30251Orientation.signs 1 0x6052) = box30251_9_gram62_run0 :=
  box30251_9_gram62_run0_eq

private def box30251_9_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram62_run0 0 0 3 5 (-69358615698396) false).map Grid.toRows)
private def box30251_9_gram62_left : Option (Grid 12) := box30251_9_gram62_leftRows.map Grid.ofRows
private theorem box30251_9_gram62_left_eq : splitChild? row30251Orientation.signs box30251_9_gram62_run0 0 0 3 5 (-69358615698396) false = box30251_9_gram62_left := by decide +kernel

private def box30251_9_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram62_run0 0 0 3 5 (-69358615698396) true).map Grid.toRows)
private def box30251_9_gram62_right : Option (Grid 12) := box30251_9_gram62_rightRows.map Grid.ofRows
private theorem box30251_9_gram62_right_eq : splitChild? row30251Orientation.signs box30251_9_gram62_run0 0 0 3 5 (-69358615698396) true = box30251_9_gram62_right := by decide +kernel

private def box30251_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram62_left.bind (run row30251Orientation.signs 19 0xa051a063a182a8523180a62080a58265a652a051325021506520a1825062a852a853a0536053))).map Grid.toRows)
private def box30251_9_gram63_run0 : Option (Grid 12) := box30251_9_gram63_run0Rows.map Grid.ofRows
private theorem box30251_9_gram63_run0_eq : (box30251_9_gram62_left.bind (run row30251Orientation.signs 19 0xa051a063a182a8523180a62080a58265a652a051325021506520a1825062a852a853a0536053)) = box30251_9_gram63_run0 := by decide +kernel

private theorem box30251_9_gram63_run : box30251_9_gram62_left.bind (run row30251Orientation.signs 19 0xa051a063a182a8523180a62080a58265a652a051325021506520a1825062a852a853a0536053) = box30251_9_gram63_run0 :=
  box30251_9_gram63_run0_eq

private def box30251_9_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram63_run0 0 0 3 10 (-69358615698396) false).map Grid.toRows)
private def box30251_9_gram63_left : Option (Grid 12) := box30251_9_gram63_leftRows.map Grid.ofRows
private theorem box30251_9_gram63_left_eq : splitChild? row30251Orientation.signs box30251_9_gram63_run0 0 0 3 10 (-69358615698396) false = box30251_9_gram63_left := by decide +kernel

private def box30251_9_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram63_run0 0 0 3 10 (-69358615698396) true).map Grid.toRows)
private def box30251_9_gram63_right : Option (Grid 12) := box30251_9_gram63_rightRows.map Grid.ofRows
private theorem box30251_9_gram63_right_eq : splitChild? row30251Orientation.signs box30251_9_gram63_run0 0 0 3 10 (-69358615698396) true = box30251_9_gram63_right := by decide +kernel

private def box30251_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram63_left.bind (run row30251Orientation.signs 3 0x60a3a6737680))).map Grid.toRows)
private def box30251_9_gram64_run0 : Option (Grid 12) := box30251_9_gram64_run0Rows.map Grid.ofRows
private theorem box30251_9_gram64_run0_eq : (box30251_9_gram63_left.bind (run row30251Orientation.signs 3 0x60a3a6737680)) = box30251_9_gram64_run0 := by decide +kernel

private theorem box30251_9_gram64_run : box30251_9_gram63_left.bind (run row30251Orientation.signs 3 0x60a3a6737680) = box30251_9_gram64_run0 :=
  box30251_9_gram64_run0_eq

def box30251_9_gram64 : Tree 12 := .close 3 0x60a3a6737680
private theorem box30251_9_gram64_checked : box30251_9_gram64.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram63_left = true :=
  Tree.checkToFrom_close_eq box30251_9_gram64_run (by decide +kernel)

private def box30251_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram63_right.bind (run row30251Orientation.signs 7 0x10a5a063a6535062a132603232a0))).map Grid.toRows)
private def box30251_9_gram65_run0 : Option (Grid 12) := box30251_9_gram65_run0Rows.map Grid.ofRows
private theorem box30251_9_gram65_run0_eq : (box30251_9_gram63_right.bind (run row30251Orientation.signs 7 0x10a5a063a6535062a132603232a0)) = box30251_9_gram65_run0 := by decide +kernel

private theorem box30251_9_gram65_run : box30251_9_gram63_right.bind (run row30251Orientation.signs 7 0x10a5a063a6535062a132603232a0) = box30251_9_gram65_run0 :=
  box30251_9_gram65_run0_eq

def box30251_9_gram65 : Tree 12 := .close 7 0x10a5a063a6535062a132603232a0
private theorem box30251_9_gram65_checked : box30251_9_gram65.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram63_right = true :=
  Tree.checkToFrom_close_eq box30251_9_gram65_run (by decide +kernel)

def box30251_9_gram63 : Tree 12 := .split 19 0xa051a063a182a8523180a62080a58265a652a051325021506520a1825062a852a853a0536053 3 10 (-69358615698396) box30251_9_gram64 box30251_9_gram65
private theorem box30251_9_gram63_checked : box30251_9_gram63.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram62_left = true :=
  Tree.checkToFrom_split_eq box30251_9_gram63_run box30251_9_gram63_left_eq box30251_9_gram63_right_eq box30251_9_gram64_checked box30251_9_gram65_checked

private def box30251_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram62_right.bind (run row30251Orientation.signs 4 0x318076b887536053))).map Grid.toRows)
private def box30251_9_gram66_run0 : Option (Grid 12) := box30251_9_gram66_run0Rows.map Grid.ofRows
private theorem box30251_9_gram66_run0_eq : (box30251_9_gram62_right.bind (run row30251Orientation.signs 4 0x318076b887536053)) = box30251_9_gram66_run0 := by decide +kernel

private theorem box30251_9_gram66_run : box30251_9_gram62_right.bind (run row30251Orientation.signs 4 0x318076b887536053) = box30251_9_gram66_run0 :=
  box30251_9_gram66_run0_eq

private def box30251_9_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram66_run0 0 0 3 10 (-69358615698396) false).map Grid.toRows)
private def box30251_9_gram66_left : Option (Grid 12) := box30251_9_gram66_leftRows.map Grid.ofRows
private theorem box30251_9_gram66_left_eq : splitChild? row30251Orientation.signs box30251_9_gram66_run0 0 0 3 10 (-69358615698396) false = box30251_9_gram66_left := by decide +kernel

private def box30251_9_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram66_run0 0 0 3 10 (-69358615698396) true).map Grid.toRows)
private def box30251_9_gram66_right : Option (Grid 12) := box30251_9_gram66_rightRows.map Grid.ofRows
private theorem box30251_9_gram66_right_eq : splitChild? row30251Orientation.signs box30251_9_gram66_run0 0 0 3 10 (-69358615698396) true = box30251_9_gram66_right := by decide +kernel

private def box30251_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram66_left.bind (run row30251Orientation.signs 1 0xa673))).map Grid.toRows)
private def box30251_9_gram67_run0 : Option (Grid 12) := box30251_9_gram67_run0Rows.map Grid.ofRows
private theorem box30251_9_gram67_run0_eq : (box30251_9_gram66_left.bind (run row30251Orientation.signs 1 0xa673)) = box30251_9_gram67_run0 := by decide +kernel

private theorem box30251_9_gram67_run : box30251_9_gram66_left.bind (run row30251Orientation.signs 1 0xa673) = box30251_9_gram67_run0 :=
  box30251_9_gram67_run0_eq

private def box30251_9_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram67_run0 0 0 0 5 (158467059396349) false).map Grid.toRows)
private def box30251_9_gram67_left : Option (Grid 12) := box30251_9_gram67_leftRows.map Grid.ofRows
private theorem box30251_9_gram67_left_eq : splitChild? row30251Orientation.signs box30251_9_gram67_run0 0 0 0 5 (158467059396349) false = box30251_9_gram67_left := by decide +kernel

private def box30251_9_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram67_run0 0 0 0 5 (158467059396349) true).map Grid.toRows)
private def box30251_9_gram67_right : Option (Grid 12) := box30251_9_gram67_rightRows.map Grid.ofRows
private theorem box30251_9_gram67_right_eq : splitChild? row30251Orientation.signs box30251_9_gram67_run0 0 0 0 5 (158467059396349) true = box30251_9_gram67_right := by decide +kernel

private def box30251_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram67_left.bind (run row30251Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30251_9_gram68_run0 : Option (Grid 12) := box30251_9_gram68_run0Rows.map Grid.ofRows
private theorem box30251_9_gram68_run0_eq : (box30251_9_gram67_left.bind (run row30251Orientation.signs 2 0x61202150)) = box30251_9_gram68_run0 := by decide +kernel

private theorem box30251_9_gram68_run : box30251_9_gram67_left.bind (run row30251Orientation.signs 2 0x61202150) = box30251_9_gram68_run0 :=
  box30251_9_gram68_run0_eq

private def box30251_9_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram68_run0 0 0 3 5 (-46338011280155) false).map Grid.toRows)
private def box30251_9_gram68_left : Option (Grid 12) := box30251_9_gram68_leftRows.map Grid.ofRows
private theorem box30251_9_gram68_left_eq : splitChild? row30251Orientation.signs box30251_9_gram68_run0 0 0 3 5 (-46338011280155) false = box30251_9_gram68_left := by decide +kernel

private def box30251_9_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram68_run0 0 0 3 5 (-46338011280155) true).map Grid.toRows)
private def box30251_9_gram68_right : Option (Grid 12) := box30251_9_gram68_rightRows.map Grid.ofRows
private theorem box30251_9_gram68_right_eq : splitChild? row30251Orientation.signs box30251_9_gram68_run0 0 0 3 5 (-46338011280155) true = box30251_9_gram68_right := by decide +kernel

private def box30251_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram68_left.bind (run row30251Orientation.signs 13 0x813080a731a58753a182a062a051a18675a3a8536153a0536053))).map Grid.toRows)
private def box30251_9_gram69_run0 : Option (Grid 12) := box30251_9_gram69_run0Rows.map Grid.ofRows
private theorem box30251_9_gram69_run0_eq : (box30251_9_gram68_left.bind (run row30251Orientation.signs 13 0x813080a731a58753a182a062a051a18675a3a8536153a0536053)) = box30251_9_gram69_run0 := by decide +kernel

private theorem box30251_9_gram69_run : box30251_9_gram68_left.bind (run row30251Orientation.signs 13 0x813080a731a58753a182a062a051a18675a3a8536153a0536053) = box30251_9_gram69_run0 :=
  box30251_9_gram69_run0_eq

def box30251_9_gram69 : Tree 12 := .close 13 0x813080a731a58753a182a062a051a18675a3a8536153a0536053
private theorem box30251_9_gram69_checked : box30251_9_gram69.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram68_left = true :=
  Tree.checkToFrom_close_eq box30251_9_gram69_run (by decide +kernel)

private def box30251_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram68_right.bind (run row30251Orientation.signs 15 0x865186316180813031a58063a1826052618582656573768075a360838053))).map Grid.toRows)
private def box30251_9_gram70_run0 : Option (Grid 12) := box30251_9_gram70_run0Rows.map Grid.ofRows
private theorem box30251_9_gram70_run0_eq : (box30251_9_gram68_right.bind (run row30251Orientation.signs 15 0x865186316180813031a58063a1826052618582656573768075a360838053)) = box30251_9_gram70_run0 := by decide +kernel

private theorem box30251_9_gram70_run : box30251_9_gram68_right.bind (run row30251Orientation.signs 15 0x865186316180813031a58063a1826052618582656573768075a360838053) = box30251_9_gram70_run0 :=
  box30251_9_gram70_run0_eq

def box30251_9_gram70 : Tree 12 := .close 15 0x865186316180813031a58063a1826052618582656573768075a360838053
private theorem box30251_9_gram70_checked : box30251_9_gram70.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram68_right = true :=
  Tree.checkToFrom_close_eq box30251_9_gram70_run (by decide +kernel)

def box30251_9_gram68 : Tree 12 := .split 2 0x61202150 3 5 (-46338011280155) box30251_9_gram69 box30251_9_gram70
private theorem box30251_9_gram68_checked : box30251_9_gram68.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram67_left = true :=
  Tree.checkToFrom_split_eq box30251_9_gram68_run box30251_9_gram68_left_eq box30251_9_gram68_right_eq box30251_9_gram69_checked box30251_9_gram70_checked

private def box30251_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram67_right.bind (run row30251Orientation.signs 3 0x108580636052))).map Grid.toRows)
private def box30251_9_gram71_run0 : Option (Grid 12) := box30251_9_gram71_run0Rows.map Grid.ofRows
private theorem box30251_9_gram71_run0_eq : (box30251_9_gram67_right.bind (run row30251Orientation.signs 3 0x108580636052)) = box30251_9_gram71_run0 := by decide +kernel

private theorem box30251_9_gram71_run : box30251_9_gram67_right.bind (run row30251Orientation.signs 3 0x108580636052) = box30251_9_gram71_run0 :=
  box30251_9_gram71_run0_eq

def box30251_9_gram71 : Tree 12 := .close 3 0x108580636052
private theorem box30251_9_gram71_checked : box30251_9_gram71.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram67_right = true :=
  Tree.checkToFrom_close_eq box30251_9_gram71_run (by decide +kernel)

def box30251_9_gram67 : Tree 12 := .split 1 0xa673 0 5 (158467059396349) box30251_9_gram68 box30251_9_gram71
private theorem box30251_9_gram67_checked : box30251_9_gram67.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram66_left = true :=
  Tree.checkToFrom_split_eq box30251_9_gram67_run box30251_9_gram67_left_eq box30251_9_gram67_right_eq box30251_9_gram68_checked box30251_9_gram71_checked

private def box30251_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram66_right.bind (run row30251Orientation.signs 3 0xa673a073a853))).map Grid.toRows)
private def box30251_9_gram72_run0 : Option (Grid 12) := box30251_9_gram72_run0Rows.map Grid.ofRows
private theorem box30251_9_gram72_run0_eq : (box30251_9_gram66_right.bind (run row30251Orientation.signs 3 0xa673a073a853)) = box30251_9_gram72_run0 := by decide +kernel

private theorem box30251_9_gram72_run : box30251_9_gram66_right.bind (run row30251Orientation.signs 3 0xa673a073a853) = box30251_9_gram72_run0 :=
  box30251_9_gram72_run0_eq

private def box30251_9_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram72_run0 0 0 0 5 (158467059396349) false).map Grid.toRows)
private def box30251_9_gram72_left : Option (Grid 12) := box30251_9_gram72_leftRows.map Grid.ofRows
private theorem box30251_9_gram72_left_eq : splitChild? row30251Orientation.signs box30251_9_gram72_run0 0 0 0 5 (158467059396349) false = box30251_9_gram72_left := by decide +kernel

private def box30251_9_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_9_gram72_run0 0 0 0 5 (158467059396349) true).map Grid.toRows)
private def box30251_9_gram72_right : Option (Grid 12) := box30251_9_gram72_rightRows.map Grid.ofRows
private theorem box30251_9_gram72_right_eq : splitChild? row30251Orientation.signs box30251_9_gram72_run0 0 0 0 5 (158467059396349) true = box30251_9_gram72_right := by decide +kernel

private def box30251_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram72_left.bind (run row30251Orientation.signs 14 0xa063a653a652a05165205062a132603232a0a051321031a5a1822150))).map Grid.toRows)
private def box30251_9_gram73_run0 : Option (Grid 12) := box30251_9_gram73_run0Rows.map Grid.ofRows
private theorem box30251_9_gram73_run0_eq : (box30251_9_gram72_left.bind (run row30251Orientation.signs 14 0xa063a653a652a05165205062a132603232a0a051321031a5a1822150)) = box30251_9_gram73_run0 := by decide +kernel

private theorem box30251_9_gram73_run : box30251_9_gram72_left.bind (run row30251Orientation.signs 14 0xa063a653a652a05165205062a132603232a0a051321031a5a1822150) = box30251_9_gram73_run0 :=
  box30251_9_gram73_run0_eq

def box30251_9_gram73 : Tree 12 := .close 14 0xa063a653a652a05165205062a132603232a0a051321031a5a1822150
private theorem box30251_9_gram73_checked : box30251_9_gram73.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram72_left = true :=
  Tree.checkToFrom_close_eq box30251_9_gram73_run (by decide +kernel)

private def box30251_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_9_gram72_right.bind (run row30251Orientation.signs 3 0x108580636052))).map Grid.toRows)
private def box30251_9_gram74_run0 : Option (Grid 12) := box30251_9_gram74_run0Rows.map Grid.ofRows
private theorem box30251_9_gram74_run0_eq : (box30251_9_gram72_right.bind (run row30251Orientation.signs 3 0x108580636052)) = box30251_9_gram74_run0 := by decide +kernel

private theorem box30251_9_gram74_run : box30251_9_gram72_right.bind (run row30251Orientation.signs 3 0x108580636052) = box30251_9_gram74_run0 :=
  box30251_9_gram74_run0_eq

def box30251_9_gram74 : Tree 12 := .close 3 0x108580636052
private theorem box30251_9_gram74_checked : box30251_9_gram74.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram72_right = true :=
  Tree.checkToFrom_close_eq box30251_9_gram74_run (by decide +kernel)

def box30251_9_gram72 : Tree 12 := .split 3 0xa673a073a853 0 5 (158467059396349) box30251_9_gram73 box30251_9_gram74
private theorem box30251_9_gram72_checked : box30251_9_gram72.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram66_right = true :=
  Tree.checkToFrom_split_eq box30251_9_gram72_run box30251_9_gram72_left_eq box30251_9_gram72_right_eq box30251_9_gram73_checked box30251_9_gram74_checked

def box30251_9_gram66 : Tree 12 := .split 4 0x318076b887536053 3 10 (-69358615698396) box30251_9_gram67 box30251_9_gram72
private theorem box30251_9_gram66_checked : box30251_9_gram66.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram62_right = true :=
  Tree.checkToFrom_split_eq box30251_9_gram66_run box30251_9_gram66_left_eq box30251_9_gram66_right_eq box30251_9_gram67_checked box30251_9_gram72_checked

def box30251_9_gram62 : Tree 12 := .split 1 0x6052 3 5 (-69358615698396) box30251_9_gram63 box30251_9_gram66
private theorem box30251_9_gram62_checked : box30251_9_gram62.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram44_right = true :=
  Tree.checkToFrom_split_eq box30251_9_gram62_run box30251_9_gram62_left_eq box30251_9_gram62_right_eq box30251_9_gram63_checked box30251_9_gram66_checked

def box30251_9_gram44 : Tree 12 := .split 2 0xa673a073 0 5 (113417175218204) box30251_9_gram45 box30251_9_gram62
private theorem box30251_9_gram44_checked : box30251_9_gram44.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box30251_9_gram44_run box30251_9_gram44_left_eq box30251_9_gram44_right_eq box30251_9_gram45_checked box30251_9_gram62_checked

def box30251_9_gram8 : Tree 12 := .split 0 0x0 3 10 (-115399824534878) box30251_9_gram9 box30251_9_gram44
private theorem box30251_9_gram8_checked : box30251_9_gram8.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box30251_9_gram8_run box30251_9_gram8_left_eq box30251_9_gram8_right_eq box30251_9_gram9_checked box30251_9_gram44_checked

def box30251_9_gram0 : Tree 12 := .split 5 0xa65265828265658276b8 3 5 (-115399824534878) box30251_9_gram1 box30251_9_gram8
private theorem box30251_9_gram0_checked : box30251_9_gram0.checkToFrom row30251Orientation.signs (fun _ => false) box30251_9_start = true :=
  Tree.checkToFrom_split_eq box30251_9_gram0_run box30251_9_gram0_left_eq box30251_9_gram0_right_eq box30251_9_gram1_checked box30251_9_gram8_checked

def box30251_9 : CoherenceTree 12 := .box box30251_9_gram0

theorem box30251_9_checked : box30251_9.withAngles row30251Pattern row30251Orientation.signs row30251Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30251Pattern) (s := row30251Orientation.signs) (cuts := row30251Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box30251_9_gram0)
    box30251_9_start_eq box30251_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
