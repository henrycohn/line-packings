module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30251 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30251_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30251Pattern row30251Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box30251_15_start : Option (Grid 12) := box30251_15_startRows.map Grid.ofRows
private theorem box30251_15_start_eq : (some (angleStart row30251Pattern row30251Cuts (209329421742506, 209698857649439))) = box30251_15_start := by decide +kernel

private def box30251_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_start.bind (run row30251Orientation.signs 6 0x8265a6526582826565825081))).map Grid.toRows)
private def box30251_15_gram0_run0 : Option (Grid 12) := box30251_15_gram0_run0Rows.map Grid.ofRows
private theorem box30251_15_gram0_run0_eq : (box30251_15_start.bind (run row30251Orientation.signs 6 0x8265a6526582826565825081)) = box30251_15_gram0_run0 := by decide +kernel

private theorem box30251_15_gram0_run : box30251_15_start.bind (run row30251Orientation.signs 6 0x8265a6526582826565825081) = box30251_15_gram0_run0 :=
  box30251_15_gram0_run0_eq

private def box30251_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram0_run0 0 0 3 5 (-119787614801521) false).map Grid.toRows)
private def box30251_15_gram0_left : Option (Grid 12) := box30251_15_gram0_leftRows.map Grid.ofRows
private theorem box30251_15_gram0_left_eq : splitChild? row30251Orientation.signs box30251_15_gram0_run0 0 0 3 5 (-119787614801521) false = box30251_15_gram0_left := by decide +kernel

private def box30251_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram0_run0 0 0 3 5 (-119787614801521) true).map Grid.toRows)
private def box30251_15_gram0_right : Option (Grid 12) := box30251_15_gram0_rightRows.map Grid.ofRows
private theorem box30251_15_gram0_right_eq : splitChild? row30251Orientation.signs box30251_15_gram0_run0 0 0 3 5 (-119787614801521) true = box30251_15_gram0_right := by decide +kernel

private def box30251_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram0_left.bind (run row30251Orientation.signs 32 0x71a5a365a651873175317163a182a852768182618731863171a581657163a18276818261a841873186317531215071a581657163a1827681a84187318631753171a58265816531657163a182a852768182615061a841873186317531653171a5816531657163a182a8528261a841863175316531768021508265816531657163873186316531803176808165316580737163875353615061863165318031768061208165316587536053a6526531803171308165316553616531612031855083615321536053))).map Grid.toRows)
private def box30251_15_gram1_run0 : Option (Grid 12) := box30251_15_gram1_run0Rows.map Grid.ofRows
private theorem box30251_15_gram1_run0_eq : (box30251_15_gram0_left.bind (run row30251Orientation.signs 32 0x71a5a365a651873175317163a182a852768182618731863171a581657163a18276818261a841873186317531215071a581657163a1827681a84187318631753171a58265816531657163a182a852768182615061a841873186317531653171a5816531657163a182a8528261a841863175316531768021508265816531657163873186316531803176808165316580737163875353615061863165318031768061208165316587536053a6526531803171308165316553616531612031855083615321536053)) = box30251_15_gram1_run0 := by decide +kernel

private def box30251_15_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram1_run0.bind (run row30251Orientation.signs 32 0x71a5a365a651873175317163a182a852768182618731863171a581657163a18276818261a841873186317531215071a581657163a1827681a84187318631753171a58265816531657163a182a852768182615061a841873186317531653171a5816531657163a182a8528261a841863175316531768021508265816531657163873186316531))).map Grid.toRows)
private def box30251_15_gram1_run32 : Option (Grid 12) := box30251_15_gram1_run32Rows.map Grid.ofRows
private theorem box30251_15_gram1_run32_eq : (box30251_15_gram1_run0.bind (run row30251Orientation.signs 32 0x71a5a365a651873175317163a182a852768182618731863171a581657163a18276818261a841873186317531215071a581657163a1827681a84187318631753171a58265816531657163a182a852768182615061a841873186317531653171a5816531657163a182a8528261a841863175316531768021508265816531657163873186316531)) = box30251_15_gram1_run32 := by decide +kernel

private def box30251_15_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram1_run32.bind (run row30251Orientation.signs 32 0x71a5a365a651873175317163a182a852768182618731863171a581657163a18276818261a841873186317531215071a581657163a1827681a84187318631753171a582658165))).map Grid.toRows)
private def box30251_15_gram1_run64 : Option (Grid 12) := box30251_15_gram1_run64Rows.map Grid.ofRows
private theorem box30251_15_gram1_run64_eq : (box30251_15_gram1_run32.bind (run row30251Orientation.signs 32 0x71a5a365a651873175317163a182a852768182618731863171a581657163a18276818261a841873186317531215071a581657163a1827681a84187318631753171a582658165)) = box30251_15_gram1_run64 := by decide +kernel

private def box30251_15_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram1_run64.bind (run row30251Orientation.signs 3 0x71a5a365a651))).map Grid.toRows)
private def box30251_15_gram1_run96 : Option (Grid 12) := box30251_15_gram1_run96Rows.map Grid.ofRows
private theorem box30251_15_gram1_run96_eq : (box30251_15_gram1_run64.bind (run row30251Orientation.signs 3 0x71a5a365a651)) = box30251_15_gram1_run96 := by decide +kernel

private theorem box30251_15_gram1_run : box30251_15_gram0_left.bind (run row30251Orientation.signs 99 0x71a5a365a651873175317163a182a852768182618731863171a581657163a18276818261a841873186317531215071a581657163a1827681a84187318631753171a58265816531657163a182a852768182615061a841873186317531653171a5816531657163a182a8528261a841863175316531768021508265816531657163873186316531803176808165316580737163875353615061863165318031768061208165316587536053a6526531803171308165316553616531612031855083615321536053) = box30251_15_gram1_run96 :=
  run_from_eq row30251Orientation.signs 32 67 0x71a5a365a651873175317163a182a852768182618731863171a581657163a18276818261a841873186317531215071a581657163a1827681a84187318631753171a58265816531657163a182a852768182615061a841873186317531653171a5816531657163a182a8528261a841863175316531768021508265816531657163873186316531803176808165316580737163875353615061863165318031768061208165316587536053a6526531803171308165316553616531612031855083615321536053 box30251_15_gram1_run0_eq (run_from_eq row30251Orientation.signs 32 35 0x71a5a365a651873175317163a182a852768182618731863171a581657163a18276818261a841873186317531215071a581657163a1827681a84187318631753171a58265816531657163a182a852768182615061a841873186317531653171a5816531657163a182a8528261a841863175316531768021508265816531657163873186316531 box30251_15_gram1_run32_eq (run_from_eq row30251Orientation.signs 32 3 0x71a5a365a651873175317163a182a852768182618731863171a581657163a18276818261a841873186317531215071a581657163a1827681a84187318631753171a582658165 box30251_15_gram1_run64_eq (box30251_15_gram1_run96_eq)))

private def box30251_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram1_run96 0 0 3 10 (-133808919981581) false).map Grid.toRows)
private def box30251_15_gram1_left : Option (Grid 12) := box30251_15_gram1_leftRows.map Grid.ofRows
private theorem box30251_15_gram1_left_eq : splitChild? row30251Orientation.signs box30251_15_gram1_run96 0 0 3 10 (-133808919981581) false = box30251_15_gram1_left := by decide +kernel

private def box30251_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram1_run96 0 0 3 10 (-133808919981581) true).map Grid.toRows)
private def box30251_15_gram1_right : Option (Grid 12) := box30251_15_gram1_rightRows.map Grid.ofRows
private theorem box30251_15_gram1_right_eq : splitChild? row30251Orientation.signs box30251_15_gram1_run96 0 0 3 10 (-133808919981581) true = box30251_15_gram1_right := by decide +kernel

private def box30251_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram1_left.bind (run row30251Orientation.signs 6 0xa38787a5a385a865a873a673))).map Grid.toRows)
private def box30251_15_gram2_run0 : Option (Grid 12) := box30251_15_gram2_run0Rows.map Grid.ofRows
private theorem box30251_15_gram2_run0_eq : (box30251_15_gram1_left.bind (run row30251Orientation.signs 6 0xa38787a5a385a865a873a673)) = box30251_15_gram2_run0 := by decide +kernel

private theorem box30251_15_gram2_run : box30251_15_gram1_left.bind (run row30251Orientation.signs 6 0xa38787a5a385a865a873a673) = box30251_15_gram2_run0 :=
  box30251_15_gram2_run0_eq

def box30251_15_gram2 : Tree 12 := .close 6 0xa38787a5a385a865a873a673
private theorem box30251_15_gram2_checked : box30251_15_gram2.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box30251_15_gram2_run (by decide +kernel)

private def box30251_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram1_right.bind (run row30251Orientation.signs 18 0xa673a37272817261a65187317631723032a571a5a285a1658165a673a163a853a6537681))).map Grid.toRows)
private def box30251_15_gram3_run0 : Option (Grid 12) := box30251_15_gram3_run0Rows.map Grid.ofRows
private theorem box30251_15_gram3_run0_eq : (box30251_15_gram1_right.bind (run row30251Orientation.signs 18 0xa673a37272817261a65187317631723032a571a5a285a1658165a673a163a853a6537681)) = box30251_15_gram3_run0 := by decide +kernel

private theorem box30251_15_gram3_run : box30251_15_gram1_right.bind (run row30251Orientation.signs 18 0xa673a37272817261a65187317631723032a571a5a285a1658165a673a163a853a6537681) = box30251_15_gram3_run0 :=
  box30251_15_gram3_run0_eq

def box30251_15_gram3 : Tree 12 := .close 18 0xa673a37272817261a65187317631723032a571a5a285a1658165a673a163a853a6537681
private theorem box30251_15_gram3_checked : box30251_15_gram3.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box30251_15_gram3_run (by decide +kernel)

def box30251_15_gram1 : Tree 12 := .split 99 0x71a5a365a651873175317163a182a852768182618731863171a581657163a18276818261a841873186317531215071a581657163a1827681a84187318631753171a58265816531657163a182a852768182615061a841873186317531653171a5816531657163a182a8528261a841863175316531768021508265816531657163873186316531803176808165316580737163875353615061863165318031768061208165316587536053a6526531803171308165316553616531612031855083615321536053 3 10 (-133808919981581) box30251_15_gram2 box30251_15_gram3
private theorem box30251_15_gram1_checked : box30251_15_gram1.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box30251_15_gram1_run box30251_15_gram1_left_eq box30251_15_gram1_right_eq box30251_15_gram2_checked box30251_15_gram3_checked

private theorem box30251_15_gram4_run : box30251_15_gram0_right.bind (run row30251Orientation.signs 0 0x0) = box30251_15_gram0_right :=
  run_from_zero row30251Orientation.signs 0 box30251_15_gram0_right

private def box30251_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram0_right 0 0 3 10 (-119787614801521) false).map Grid.toRows)
private def box30251_15_gram4_left : Option (Grid 12) := box30251_15_gram4_leftRows.map Grid.ofRows
private theorem box30251_15_gram4_left_eq : splitChild? row30251Orientation.signs box30251_15_gram0_right 0 0 3 10 (-119787614801521) false = box30251_15_gram4_left := by decide +kernel

private def box30251_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram0_right 0 0 3 10 (-119787614801521) true).map Grid.toRows)
private def box30251_15_gram4_right : Option (Grid 12) := box30251_15_gram4_rightRows.map Grid.ofRows
private theorem box30251_15_gram4_right_eq : splitChild? row30251Orientation.signs box30251_15_gram0_right 0 0 3 10 (-119787614801521) true = box30251_15_gram4_right := by decide +kernel

private theorem box30251_15_gram5_run : box30251_15_gram4_left.bind (run row30251Orientation.signs 0 0x0) = box30251_15_gram4_left :=
  run_from_zero row30251Orientation.signs 0 box30251_15_gram4_left

private def box30251_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram4_left 0 0 0 5 (113967486704656) false).map Grid.toRows)
private def box30251_15_gram5_left : Option (Grid 12) := box30251_15_gram5_leftRows.map Grid.ofRows
private theorem box30251_15_gram5_left_eq : splitChild? row30251Orientation.signs box30251_15_gram4_left 0 0 0 5 (113967486704656) false = box30251_15_gram5_left := by decide +kernel

private def box30251_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram4_left 0 0 0 5 (113967486704656) true).map Grid.toRows)
private def box30251_15_gram5_right : Option (Grid 12) := box30251_15_gram5_rightRows.map Grid.ofRows
private theorem box30251_15_gram5_right_eq : splitChild? row30251Orientation.signs box30251_15_gram4_left 0 0 0 5 (113967486704656) true = box30251_15_gram5_right := by decide +kernel

private theorem box30251_15_gram6_run : box30251_15_gram5_left.bind (run row30251Orientation.signs 0 0x0) = box30251_15_gram5_left :=
  run_from_zero row30251Orientation.signs 0 box30251_15_gram5_left

private def box30251_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram5_left 0 0 3 5 (-74831993377562) false).map Grid.toRows)
private def box30251_15_gram6_left : Option (Grid 12) := box30251_15_gram6_leftRows.map Grid.ofRows
private theorem box30251_15_gram6_left_eq : splitChild? row30251Orientation.signs box30251_15_gram5_left 0 0 3 5 (-74831993377562) false = box30251_15_gram6_left := by decide +kernel

private def box30251_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram5_left 0 0 3 5 (-74831993377562) true).map Grid.toRows)
private def box30251_15_gram6_right : Option (Grid 12) := box30251_15_gram6_rightRows.map Grid.ofRows
private theorem box30251_15_gram6_right_eq : splitChild? row30251Orientation.signs box30251_15_gram5_left 0 0 3 5 (-74831993377562) true = box30251_15_gram6_right := by decide +kernel

private theorem box30251_15_gram7_run : box30251_15_gram6_left.bind (run row30251Orientation.signs 0 0x0) = box30251_15_gram6_left :=
  run_from_zero row30251Orientation.signs 0 box30251_15_gram6_left

private def box30251_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram6_left 0 0 3 10 (-164743236225480) false).map Grid.toRows)
private def box30251_15_gram7_left : Option (Grid 12) := box30251_15_gram7_leftRows.map Grid.ofRows
private theorem box30251_15_gram7_left_eq : splitChild? row30251Orientation.signs box30251_15_gram6_left 0 0 3 10 (-164743236225480) false = box30251_15_gram7_left := by decide +kernel

private def box30251_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram6_left 0 0 3 10 (-164743236225480) true).map Grid.toRows)
private def box30251_15_gram7_right : Option (Grid 12) := box30251_15_gram7_rightRows.map Grid.ofRows
private theorem box30251_15_gram7_right_eq : splitChild? row30251Orientation.signs box30251_15_gram6_left 0 0 3 10 (-164743236225480) true = box30251_15_gram7_right := by decide +kernel

private def box30251_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram7_left.bind (run row30251Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box30251_15_gram8_run0 : Option (Grid 12) := box30251_15_gram8_run0Rows.map Grid.ofRows
private theorem box30251_15_gram8_run0_eq : (box30251_15_gram7_left.bind (run row30251Orientation.signs 1 0x75a3)) = box30251_15_gram8_run0 := by decide +kernel

private theorem box30251_15_gram8_run : box30251_15_gram7_left.bind (run row30251Orientation.signs 1 0x75a3) = box30251_15_gram8_run0 :=
  box30251_15_gram8_run0_eq

private def box30251_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram8_run0 0 0 0 5 (71921929329129) false).map Grid.toRows)
private def box30251_15_gram8_left : Option (Grid 12) := box30251_15_gram8_leftRows.map Grid.ofRows
private theorem box30251_15_gram8_left_eq : splitChild? row30251Orientation.signs box30251_15_gram8_run0 0 0 0 5 (71921929329129) false = box30251_15_gram8_left := by decide +kernel

private def box30251_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram8_run0 0 0 0 5 (71921929329129) true).map Grid.toRows)
private def box30251_15_gram8_right : Option (Grid 12) := box30251_15_gram8_rightRows.map Grid.ofRows
private theorem box30251_15_gram8_right_eq : splitChild? row30251Orientation.signs box30251_15_gram8_run0 0 0 0 5 (71921929329129) true = box30251_15_gram8_right := by decide +kernel

private def box30251_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram8_left.bind (run row30251Orientation.signs 2 0x20512150))).map Grid.toRows)
private def box30251_15_gram9_run0 : Option (Grid 12) := box30251_15_gram9_run0Rows.map Grid.ofRows
private theorem box30251_15_gram9_run0_eq : (box30251_15_gram8_left.bind (run row30251Orientation.signs 2 0x20512150)) = box30251_15_gram9_run0 := by decide +kernel

private theorem box30251_15_gram9_run : box30251_15_gram8_left.bind (run row30251Orientation.signs 2 0x20512150) = box30251_15_gram9_run0 :=
  box30251_15_gram9_run0_eq

def box30251_15_gram9 : Tree 12 := .close 2 0x20512150
private theorem box30251_15_gram9_checked : box30251_15_gram9.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box30251_15_gram9_run (by decide +kernel)

private def box30251_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram8_right.bind (run row30251Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30251_15_gram10_run0 : Option (Grid 12) := box30251_15_gram10_run0Rows.map Grid.ofRows
private theorem box30251_15_gram10_run0_eq : (box30251_15_gram8_right.bind (run row30251Orientation.signs 1 0x2150)) = box30251_15_gram10_run0 := by decide +kernel

private theorem box30251_15_gram10_run : box30251_15_gram8_right.bind (run row30251Orientation.signs 1 0x2150) = box30251_15_gram10_run0 :=
  box30251_15_gram10_run0_eq

private def box30251_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram10_run0 0 0 3 5 (-97309804089542) false).map Grid.toRows)
private def box30251_15_gram10_left : Option (Grid 12) := box30251_15_gram10_leftRows.map Grid.ofRows
private theorem box30251_15_gram10_left_eq : splitChild? row30251Orientation.signs box30251_15_gram10_run0 0 0 3 5 (-97309804089542) false = box30251_15_gram10_left := by decide +kernel

private def box30251_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram10_run0 0 0 3 5 (-97309804089542) true).map Grid.toRows)
private def box30251_15_gram10_right : Option (Grid 12) := box30251_15_gram10_rightRows.map Grid.ofRows
private theorem box30251_15_gram10_right_eq : splitChild? row30251Orientation.signs box30251_15_gram10_run0 0 0 3 5 (-97309804089542) true = box30251_15_gram10_right := by decide +kernel

private def box30251_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram10_left.bind (run row30251Orientation.signs 2 0x53a77530))).map Grid.toRows)
private def box30251_15_gram11_run0 : Option (Grid 12) := box30251_15_gram11_run0Rows.map Grid.ofRows
private theorem box30251_15_gram11_run0_eq : (box30251_15_gram10_left.bind (run row30251Orientation.signs 2 0x53a77530)) = box30251_15_gram11_run0 := by decide +kernel

private theorem box30251_15_gram11_run : box30251_15_gram10_left.bind (run row30251Orientation.signs 2 0x53a77530) = box30251_15_gram11_run0 :=
  box30251_15_gram11_run0_eq

def box30251_15_gram11 : Tree 12 := .close 2 0x53a77530
private theorem box30251_15_gram11_checked : box30251_15_gram11.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box30251_15_gram11_run (by decide +kernel)

private def box30251_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram10_right.bind (run row30251Orientation.signs 32 0x657370636052768171306120657370636052768161206573605360527681612065736053605276816120657360527681612065736053605276816120657360537681612065736153605376816120657360537681713065737681318071307183807387533180612075a380738753615380536053))).map Grid.toRows)
private def box30251_15_gram12_run0 : Option (Grid 12) := box30251_15_gram12_run0Rows.map Grid.ofRows
private theorem box30251_15_gram12_run0_eq : (box30251_15_gram10_right.bind (run row30251Orientation.signs 32 0x657370636052768171306120657370636052768161206573605360527681612065736053605276816120657360527681612065736053605276816120657360537681612065736153605376816120657360537681713065737681318071307183807387533180612075a380738753615380536053)) = box30251_15_gram12_run0 := by decide +kernel

private def box30251_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram12_run0.bind (run row30251Orientation.signs 26 0x65737063605276817130612065737063605276816120657360536052768161206573605360527681612065736052768161206573))).map Grid.toRows)
private def box30251_15_gram12_run32 : Option (Grid 12) := box30251_15_gram12_run32Rows.map Grid.ofRows
private theorem box30251_15_gram12_run32_eq : (box30251_15_gram12_run0.bind (run row30251Orientation.signs 26 0x65737063605276817130612065737063605276816120657360536052768161206573605360527681612065736052768161206573)) = box30251_15_gram12_run32 := by decide +kernel

private theorem box30251_15_gram12_run : box30251_15_gram10_right.bind (run row30251Orientation.signs 58 0x657370636052768171306120657370636052768161206573605360527681612065736053605276816120657360527681612065736053605276816120657360537681612065736153605376816120657360537681713065737681318071307183807387533180612075a380738753615380536053) = box30251_15_gram12_run32 :=
  run_from_eq row30251Orientation.signs 32 26 0x657370636052768171306120657370636052768161206573605360527681612065736053605276816120657360527681612065736053605276816120657360537681612065736153605376816120657360537681713065737681318071307183807387533180612075a380738753615380536053 box30251_15_gram12_run0_eq (box30251_15_gram12_run32_eq)

private def box30251_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram12_run32 0 0 3 10 (-187221046937460) false).map Grid.toRows)
private def box30251_15_gram12_left : Option (Grid 12) := box30251_15_gram12_leftRows.map Grid.ofRows
private theorem box30251_15_gram12_left_eq : splitChild? row30251Orientation.signs box30251_15_gram12_run32 0 0 3 10 (-187221046937460) false = box30251_15_gram12_left := by decide +kernel

private def box30251_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram12_run32 0 0 3 10 (-187221046937460) true).map Grid.toRows)
private def box30251_15_gram12_right : Option (Grid 12) := box30251_15_gram12_rightRows.map Grid.ofRows
private theorem box30251_15_gram12_right_eq : splitChild? row30251Orientation.signs box30251_15_gram12_run32 0 0 3 10 (-187221046937460) true = box30251_15_gram12_right := by decide +kernel

private def box30251_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram12_left.bind (run row30251Orientation.signs 2 0x53a77530))).map Grid.toRows)
private def box30251_15_gram13_run0 : Option (Grid 12) := box30251_15_gram13_run0Rows.map Grid.ofRows
private theorem box30251_15_gram13_run0_eq : (box30251_15_gram12_left.bind (run row30251Orientation.signs 2 0x53a77530)) = box30251_15_gram13_run0 := by decide +kernel

private theorem box30251_15_gram13_run : box30251_15_gram12_left.bind (run row30251Orientation.signs 2 0x53a77530) = box30251_15_gram13_run0 :=
  box30251_15_gram13_run0_eq

def box30251_15_gram13 : Tree 12 := .close 2 0x53a77530
private theorem box30251_15_gram13_checked : box30251_15_gram13.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box30251_15_gram13_run (by decide +kernel)

private def box30251_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram12_right.bind (run row30251Orientation.signs 9 0x753053a775a3706360536052768175306120))).map Grid.toRows)
private def box30251_15_gram14_run0 : Option (Grid 12) := box30251_15_gram14_run0Rows.map Grid.ofRows
private theorem box30251_15_gram14_run0_eq : (box30251_15_gram12_right.bind (run row30251Orientation.signs 9 0x753053a775a3706360536052768175306120)) = box30251_15_gram14_run0 := by decide +kernel

private theorem box30251_15_gram14_run : box30251_15_gram12_right.bind (run row30251Orientation.signs 9 0x753053a775a3706360536052768175306120) = box30251_15_gram14_run0 :=
  box30251_15_gram14_run0_eq

def box30251_15_gram14 : Tree 12 := .close 9 0x753053a775a3706360536052768175306120
private theorem box30251_15_gram14_checked : box30251_15_gram14.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box30251_15_gram14_run (by decide +kernel)

def box30251_15_gram12 : Tree 12 := .split 58 0x657370636052768171306120657370636052768161206573605360527681612065736053605276816120657360527681612065736053605276816120657360537681612065736153605376816120657360537681713065737681318071307183807387533180612075a380738753615380536053 3 10 (-187221046937460) box30251_15_gram13 box30251_15_gram14
private theorem box30251_15_gram12_checked : box30251_15_gram12.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box30251_15_gram12_run box30251_15_gram12_left_eq box30251_15_gram12_right_eq box30251_15_gram13_checked box30251_15_gram14_checked

def box30251_15_gram10 : Tree 12 := .split 1 0x2150 3 5 (-97309804089542) box30251_15_gram11 box30251_15_gram12
private theorem box30251_15_gram10_checked : box30251_15_gram10.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box30251_15_gram10_run box30251_15_gram10_left_eq box30251_15_gram10_right_eq box30251_15_gram11_checked box30251_15_gram12_checked

def box30251_15_gram8 : Tree 12 := .split 1 0x75a3 0 5 (71921929329129) box30251_15_gram9 box30251_15_gram10
private theorem box30251_15_gram8_checked : box30251_15_gram8.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box30251_15_gram8_run box30251_15_gram8_left_eq box30251_15_gram8_right_eq box30251_15_gram9_checked box30251_15_gram10_checked

private def box30251_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram7_right.bind (run row30251Orientation.signs 3 0x8073875375a3))).map Grid.toRows)
private def box30251_15_gram15_run0 : Option (Grid 12) := box30251_15_gram15_run0Rows.map Grid.ofRows
private theorem box30251_15_gram15_run0_eq : (box30251_15_gram7_right.bind (run row30251Orientation.signs 3 0x8073875375a3)) = box30251_15_gram15_run0 := by decide +kernel

private theorem box30251_15_gram15_run : box30251_15_gram7_right.bind (run row30251Orientation.signs 3 0x8073875375a3) = box30251_15_gram15_run0 :=
  box30251_15_gram15_run0_eq

private def box30251_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram15_run0 0 0 0 5 (71921929329129) false).map Grid.toRows)
private def box30251_15_gram15_left : Option (Grid 12) := box30251_15_gram15_leftRows.map Grid.ofRows
private theorem box30251_15_gram15_left_eq : splitChild? row30251Orientation.signs box30251_15_gram15_run0 0 0 0 5 (71921929329129) false = box30251_15_gram15_left := by decide +kernel

private def box30251_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram15_run0 0 0 0 5 (71921929329129) true).map Grid.toRows)
private def box30251_15_gram15_right : Option (Grid 12) := box30251_15_gram15_rightRows.map Grid.ofRows
private theorem box30251_15_gram15_right_eq : splitChild? row30251Orientation.signs box30251_15_gram15_run0 0 0 0 5 (71921929329129) true = box30251_15_gram15_right := by decide +kernel

private def box30251_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram15_left.bind (run row30251Orientation.signs 2 0x20512150))).map Grid.toRows)
private def box30251_15_gram16_run0 : Option (Grid 12) := box30251_15_gram16_run0Rows.map Grid.ofRows
private theorem box30251_15_gram16_run0_eq : (box30251_15_gram15_left.bind (run row30251Orientation.signs 2 0x20512150)) = box30251_15_gram16_run0 := by decide +kernel

private theorem box30251_15_gram16_run : box30251_15_gram15_left.bind (run row30251Orientation.signs 2 0x20512150) = box30251_15_gram16_run0 :=
  box30251_15_gram16_run0_eq

def box30251_15_gram16 : Tree 12 := .close 2 0x20512150
private theorem box30251_15_gram16_checked : box30251_15_gram16.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box30251_15_gram16_run (by decide +kernel)

private def box30251_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram15_right.bind (run row30251Orientation.signs 6 0x713031806120805360532150))).map Grid.toRows)
private def box30251_15_gram17_run0 : Option (Grid 12) := box30251_15_gram17_run0Rows.map Grid.ofRows
private theorem box30251_15_gram17_run0_eq : (box30251_15_gram15_right.bind (run row30251Orientation.signs 6 0x713031806120805360532150)) = box30251_15_gram17_run0 := by decide +kernel

private theorem box30251_15_gram17_run : box30251_15_gram15_right.bind (run row30251Orientation.signs 6 0x713031806120805360532150) = box30251_15_gram17_run0 :=
  box30251_15_gram17_run0_eq

private def box30251_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram17_run0 0 0 3 5 (-97309804089542) false).map Grid.toRows)
private def box30251_15_gram17_left : Option (Grid 12) := box30251_15_gram17_leftRows.map Grid.ofRows
private theorem box30251_15_gram17_left_eq : splitChild? row30251Orientation.signs box30251_15_gram17_run0 0 0 3 5 (-97309804089542) false = box30251_15_gram17_left := by decide +kernel

private def box30251_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram17_run0 0 0 3 5 (-97309804089542) true).map Grid.toRows)
private def box30251_15_gram17_right : Option (Grid 12) := box30251_15_gram17_rightRows.map Grid.ofRows
private theorem box30251_15_gram17_right_eq : splitChild? row30251Orientation.signs box30251_15_gram17_run0 0 0 3 5 (-97309804089542) true = box30251_15_gram17_right := by decide +kernel

private def box30251_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram17_left.bind (run row30251Orientation.signs 22 0x7510718671a57163768031806120a18675a37083a6738073a8538753615380536053a6526531765075306530))).map Grid.toRows)
private def box30251_15_gram18_run0 : Option (Grid 12) := box30251_15_gram18_run0Rows.map Grid.ofRows
private theorem box30251_15_gram18_run0_eq : (box30251_15_gram17_left.bind (run row30251Orientation.signs 22 0x7510718671a57163768031806120a18675a37083a6738073a8538753615380536053a6526531765075306530)) = box30251_15_gram18_run0 := by decide +kernel

private theorem box30251_15_gram18_run : box30251_15_gram17_left.bind (run row30251Orientation.signs 22 0x7510718671a57163768031806120a18675a37083a6738073a8538753615380536053a6526531765075306530) = box30251_15_gram18_run0 :=
  box30251_15_gram18_run0_eq

def box30251_15_gram18 : Tree 12 := .close 22 0x7510718671a57163768031806120a18675a37083a6738073a8538753615380536053a6526531765075306530
private theorem box30251_15_gram18_checked : box30251_15_gram18.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box30251_15_gram18_run (by decide +kernel)

private def box30251_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram17_right.bind (run row30251Orientation.signs 24 0x87a0873070a880a780a3a0626052a67365737681a051713071838753a1823180612075a3a0838073a853875380536053))).map Grid.toRows)
private def box30251_15_gram19_run0 : Option (Grid 12) := box30251_15_gram19_run0Rows.map Grid.ofRows
private theorem box30251_15_gram19_run0_eq : (box30251_15_gram17_right.bind (run row30251Orientation.signs 24 0x87a0873070a880a780a3a0626052a67365737681a051713071838753a1823180612075a3a0838073a853875380536053)) = box30251_15_gram19_run0 := by decide +kernel

private theorem box30251_15_gram19_run : box30251_15_gram17_right.bind (run row30251Orientation.signs 24 0x87a0873070a880a780a3a0626052a67365737681a051713071838753a1823180612075a3a0838073a853875380536053) = box30251_15_gram19_run0 :=
  box30251_15_gram19_run0_eq

def box30251_15_gram19 : Tree 12 := .close 24 0x87a0873070a880a780a3a0626052a67365737681a051713071838753a1823180612075a3a0838073a853875380536053
private theorem box30251_15_gram19_checked : box30251_15_gram19.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box30251_15_gram19_run (by decide +kernel)

def box30251_15_gram17 : Tree 12 := .split 6 0x713031806120805360532150 3 5 (-97309804089542) box30251_15_gram18 box30251_15_gram19
private theorem box30251_15_gram17_checked : box30251_15_gram17.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box30251_15_gram17_run box30251_15_gram17_left_eq box30251_15_gram17_right_eq box30251_15_gram18_checked box30251_15_gram19_checked

def box30251_15_gram15 : Tree 12 := .split 3 0x8073875375a3 0 5 (71921929329129) box30251_15_gram16 box30251_15_gram17
private theorem box30251_15_gram15_checked : box30251_15_gram15.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box30251_15_gram15_run box30251_15_gram15_left_eq box30251_15_gram15_right_eq box30251_15_gram16_checked box30251_15_gram17_checked

def box30251_15_gram7 : Tree 12 := .split 0 0x0 3 10 (-164743236225480) box30251_15_gram8 box30251_15_gram15
private theorem box30251_15_gram7_checked : box30251_15_gram7.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box30251_15_gram7_run box30251_15_gram7_left_eq box30251_15_gram7_right_eq box30251_15_gram8_checked box30251_15_gram15_checked

private theorem box30251_15_gram20_run : box30251_15_gram6_right.bind (run row30251Orientation.signs 0 0x0) = box30251_15_gram6_right :=
  run_from_zero row30251Orientation.signs 0 box30251_15_gram6_right

private def box30251_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram6_right 0 0 3 10 (-164743236225480) false).map Grid.toRows)
private def box30251_15_gram20_left : Option (Grid 12) := box30251_15_gram20_leftRows.map Grid.ofRows
private theorem box30251_15_gram20_left_eq : splitChild? row30251Orientation.signs box30251_15_gram6_right 0 0 3 10 (-164743236225480) false = box30251_15_gram20_left := by decide +kernel

private def box30251_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram6_right 0 0 3 10 (-164743236225480) true).map Grid.toRows)
private def box30251_15_gram20_right : Option (Grid 12) := box30251_15_gram20_rightRows.map Grid.ofRows
private theorem box30251_15_gram20_right_eq : splitChild? row30251Orientation.signs box30251_15_gram6_right 0 0 3 10 (-164743236225480) true = box30251_15_gram20_right := by decide +kernel

private theorem box30251_15_gram21_run : box30251_15_gram20_left.bind (run row30251Orientation.signs 0 0x0) = box30251_15_gram20_left :=
  run_from_zero row30251Orientation.signs 0 box30251_15_gram20_left

private def box30251_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram20_left 0 0 0 5 (71921929329129) false).map Grid.toRows)
private def box30251_15_gram21_left : Option (Grid 12) := box30251_15_gram21_leftRows.map Grid.ofRows
private theorem box30251_15_gram21_left_eq : splitChild? row30251Orientation.signs box30251_15_gram20_left 0 0 0 5 (71921929329129) false = box30251_15_gram21_left := by decide +kernel

private def box30251_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram20_left 0 0 0 5 (71921929329129) true).map Grid.toRows)
private def box30251_15_gram21_right : Option (Grid 12) := box30251_15_gram21_rightRows.map Grid.ofRows
private theorem box30251_15_gram21_right_eq : splitChild? row30251Orientation.signs box30251_15_gram20_left 0 0 0 5 (71921929329129) true = box30251_15_gram21_right := by decide +kernel

private def box30251_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram21_left.bind (run row30251Orientation.signs 2 0x20512150))).map Grid.toRows)
private def box30251_15_gram22_run0 : Option (Grid 12) := box30251_15_gram22_run0Rows.map Grid.ofRows
private theorem box30251_15_gram22_run0_eq : (box30251_15_gram21_left.bind (run row30251Orientation.signs 2 0x20512150)) = box30251_15_gram22_run0 := by decide +kernel

private theorem box30251_15_gram22_run : box30251_15_gram21_left.bind (run row30251Orientation.signs 2 0x20512150) = box30251_15_gram22_run0 :=
  box30251_15_gram22_run0_eq

def box30251_15_gram22 : Tree 12 := .close 2 0x20512150
private theorem box30251_15_gram22_checked : box30251_15_gram22.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box30251_15_gram22_run (by decide +kernel)

private def box30251_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram21_right.bind (run row30251Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30251_15_gram23_run0 : Option (Grid 12) := box30251_15_gram23_run0Rows.map Grid.ofRows
private theorem box30251_15_gram23_run0_eq : (box30251_15_gram21_right.bind (run row30251Orientation.signs 1 0x2150)) = box30251_15_gram23_run0 := by decide +kernel

private theorem box30251_15_gram23_run : box30251_15_gram21_right.bind (run row30251Orientation.signs 1 0x2150) = box30251_15_gram23_run0 :=
  box30251_15_gram23_run0_eq

private def box30251_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram23_run0 0 0 3 5 (-52354182665582) false).map Grid.toRows)
private def box30251_15_gram23_left : Option (Grid 12) := box30251_15_gram23_leftRows.map Grid.ofRows
private theorem box30251_15_gram23_left_eq : splitChild? row30251Orientation.signs box30251_15_gram23_run0 0 0 3 5 (-52354182665582) false = box30251_15_gram23_left := by decide +kernel

private def box30251_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram23_run0 0 0 3 5 (-52354182665582) true).map Grid.toRows)
private def box30251_15_gram23_right : Option (Grid 12) := box30251_15_gram23_rightRows.map Grid.ofRows
private theorem box30251_15_gram23_right_eq : splitChild? row30251Orientation.signs box30251_15_gram23_run0 0 0 3 5 (-52354182665582) true = box30251_15_gram23_right := by decide +kernel

private def box30251_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram23_left.bind (run row30251Orientation.signs 3 0x612087536053))).map Grid.toRows)
private def box30251_15_gram24_run0 : Option (Grid 12) := box30251_15_gram24_run0Rows.map Grid.ofRows
private theorem box30251_15_gram24_run0_eq : (box30251_15_gram23_left.bind (run row30251Orientation.signs 3 0x612087536053)) = box30251_15_gram24_run0 := by decide +kernel

private theorem box30251_15_gram24_run : box30251_15_gram23_left.bind (run row30251Orientation.signs 3 0x612087536053) = box30251_15_gram24_run0 :=
  box30251_15_gram24_run0_eq

private def box30251_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram24_run0 0 0 3 10 (-187221046937460) false).map Grid.toRows)
private def box30251_15_gram24_left : Option (Grid 12) := box30251_15_gram24_leftRows.map Grid.ofRows
private theorem box30251_15_gram24_left_eq : splitChild? row30251Orientation.signs box30251_15_gram24_run0 0 0 3 10 (-187221046937460) false = box30251_15_gram24_left := by decide +kernel

private def box30251_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram24_run0 0 0 3 10 (-187221046937460) true).map Grid.toRows)
private def box30251_15_gram24_right : Option (Grid 12) := box30251_15_gram24_rightRows.map Grid.ofRows
private theorem box30251_15_gram24_right_eq : splitChild? row30251Orientation.signs box30251_15_gram24_run0 0 0 3 10 (-187221046937460) true = box30251_15_gram24_right := by decide +kernel

private def box30251_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram24_left.bind (run row30251Orientation.signs 2 0xa084a853))).map Grid.toRows)
private def box30251_15_gram25_run0 : Option (Grid 12) := box30251_15_gram25_run0Rows.map Grid.ofRows
private theorem box30251_15_gram25_run0_eq : (box30251_15_gram24_left.bind (run row30251Orientation.signs 2 0xa084a853)) = box30251_15_gram25_run0 := by decide +kernel

private theorem box30251_15_gram25_run : box30251_15_gram24_left.bind (run row30251Orientation.signs 2 0xa084a853) = box30251_15_gram25_run0 :=
  box30251_15_gram25_run0_eq

def box30251_15_gram25 : Tree 12 := .close 2 0xa084a853
private theorem box30251_15_gram25_checked : box30251_15_gram25.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box30251_15_gram25_run (by decide +kernel)

private def box30251_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram24_right.bind (run row30251Orientation.signs 16 0xa620a086a083a063605380626052a67365737681a69871a5a18487a375a3a853))).map Grid.toRows)
private def box30251_15_gram26_run0 : Option (Grid 12) := box30251_15_gram26_run0Rows.map Grid.ofRows
private theorem box30251_15_gram26_run0_eq : (box30251_15_gram24_right.bind (run row30251Orientation.signs 16 0xa620a086a083a063605380626052a67365737681a69871a5a18487a375a3a853)) = box30251_15_gram26_run0 := by decide +kernel

private theorem box30251_15_gram26_run : box30251_15_gram24_right.bind (run row30251Orientation.signs 16 0xa620a086a083a063605380626052a67365737681a69871a5a18487a375a3a853) = box30251_15_gram26_run0 :=
  box30251_15_gram26_run0_eq

def box30251_15_gram26 : Tree 12 := .close 16 0xa620a086a083a063605380626052a67365737681a69871a5a18487a375a3a853
private theorem box30251_15_gram26_checked : box30251_15_gram26.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box30251_15_gram26_run (by decide +kernel)

def box30251_15_gram24 : Tree 12 := .split 3 0x612087536053 3 10 (-187221046937460) box30251_15_gram25 box30251_15_gram26
private theorem box30251_15_gram24_checked : box30251_15_gram24.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box30251_15_gram24_run box30251_15_gram24_left_eq box30251_15_gram24_right_eq box30251_15_gram25_checked box30251_15_gram26_checked

private def box30251_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram23_right.bind (run row30251Orientation.signs 2 0xa084a853))).map Grid.toRows)
private def box30251_15_gram27_run0 : Option (Grid 12) := box30251_15_gram27_run0Rows.map Grid.ofRows
private theorem box30251_15_gram27_run0_eq : (box30251_15_gram23_right.bind (run row30251Orientation.signs 2 0xa084a853)) = box30251_15_gram27_run0 := by decide +kernel

private theorem box30251_15_gram27_run : box30251_15_gram23_right.bind (run row30251Orientation.signs 2 0xa084a853) = box30251_15_gram27_run0 :=
  box30251_15_gram27_run0_eq

def box30251_15_gram27 : Tree 12 := .close 2 0xa084a853
private theorem box30251_15_gram27_checked : box30251_15_gram27.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box30251_15_gram27_run (by decide +kernel)

def box30251_15_gram23 : Tree 12 := .split 1 0x2150 3 5 (-52354182665582) box30251_15_gram24 box30251_15_gram27
private theorem box30251_15_gram23_checked : box30251_15_gram23.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box30251_15_gram23_run box30251_15_gram23_left_eq box30251_15_gram23_right_eq box30251_15_gram24_checked box30251_15_gram27_checked

def box30251_15_gram21 : Tree 12 := .split 0 0x0 0 5 (71921929329129) box30251_15_gram22 box30251_15_gram23
private theorem box30251_15_gram21_checked : box30251_15_gram21.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box30251_15_gram21_run box30251_15_gram21_left_eq box30251_15_gram21_right_eq box30251_15_gram22_checked box30251_15_gram23_checked

private theorem box30251_15_gram28_run : box30251_15_gram20_right.bind (run row30251Orientation.signs 0 0x0) = box30251_15_gram20_right :=
  run_from_zero row30251Orientation.signs 0 box30251_15_gram20_right

private def box30251_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram20_right 0 0 0 5 (71921929329129) false).map Grid.toRows)
private def box30251_15_gram28_left : Option (Grid 12) := box30251_15_gram28_leftRows.map Grid.ofRows
private theorem box30251_15_gram28_left_eq : splitChild? row30251Orientation.signs box30251_15_gram20_right 0 0 0 5 (71921929329129) false = box30251_15_gram28_left := by decide +kernel

private def box30251_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram20_right 0 0 0 5 (71921929329129) true).map Grid.toRows)
private def box30251_15_gram28_right : Option (Grid 12) := box30251_15_gram28_rightRows.map Grid.ofRows
private theorem box30251_15_gram28_right_eq : splitChild? row30251Orientation.signs box30251_15_gram20_right 0 0 0 5 (71921929329129) true = box30251_15_gram28_right := by decide +kernel

private def box30251_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram28_left.bind (run row30251Orientation.signs 2 0x20512150))).map Grid.toRows)
private def box30251_15_gram29_run0 : Option (Grid 12) := box30251_15_gram29_run0Rows.map Grid.ofRows
private theorem box30251_15_gram29_run0_eq : (box30251_15_gram28_left.bind (run row30251Orientation.signs 2 0x20512150)) = box30251_15_gram29_run0 := by decide +kernel

private theorem box30251_15_gram29_run : box30251_15_gram28_left.bind (run row30251Orientation.signs 2 0x20512150) = box30251_15_gram29_run0 :=
  box30251_15_gram29_run0_eq

def box30251_15_gram29 : Tree 12 := .close 2 0x20512150
private theorem box30251_15_gram29_checked : box30251_15_gram29.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box30251_15_gram29_run (by decide +kernel)

private def box30251_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram28_right.bind (run row30251Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30251_15_gram30_run0 : Option (Grid 12) := box30251_15_gram30_run0Rows.map Grid.ofRows
private theorem box30251_15_gram30_run0_eq : (box30251_15_gram28_right.bind (run row30251Orientation.signs 1 0x2150)) = box30251_15_gram30_run0 := by decide +kernel

private theorem box30251_15_gram30_run : box30251_15_gram28_right.bind (run row30251Orientation.signs 1 0x2150) = box30251_15_gram30_run0 :=
  box30251_15_gram30_run0_eq

private def box30251_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram30_run0 0 0 3 5 (-52354182665582) false).map Grid.toRows)
private def box30251_15_gram30_left : Option (Grid 12) := box30251_15_gram30_leftRows.map Grid.ofRows
private theorem box30251_15_gram30_left_eq : splitChild? row30251Orientation.signs box30251_15_gram30_run0 0 0 3 5 (-52354182665582) false = box30251_15_gram30_left := by decide +kernel

private def box30251_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram30_run0 0 0 3 5 (-52354182665582) true).map Grid.toRows)
private def box30251_15_gram30_right : Option (Grid 12) := box30251_15_gram30_rightRows.map Grid.ofRows
private theorem box30251_15_gram30_right_eq : splitChild? row30251Orientation.signs box30251_15_gram30_run0 0 0 3 5 (-52354182665582) true = box30251_15_gram30_right := by decide +kernel

private def box30251_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram30_left.bind (run row30251Orientation.signs 13 0xa0513180a18480738753612076b884a575a3a853875380536053))).map Grid.toRows)
private def box30251_15_gram31_run0 : Option (Grid 12) := box30251_15_gram31_run0Rows.map Grid.ofRows
private theorem box30251_15_gram31_run0_eq : (box30251_15_gram30_left.bind (run row30251Orientation.signs 13 0xa0513180a18480738753612076b884a575a3a853875380536053)) = box30251_15_gram31_run0 := by decide +kernel

private theorem box30251_15_gram31_run : box30251_15_gram30_left.bind (run row30251Orientation.signs 13 0xa0513180a18480738753612076b884a575a3a853875380536053) = box30251_15_gram31_run0 :=
  box30251_15_gram31_run0_eq

private def box30251_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram31_run0 0 0 3 10 (-142265425513501) false).map Grid.toRows)
private def box30251_15_gram31_left : Option (Grid 12) := box30251_15_gram31_leftRows.map Grid.ofRows
private theorem box30251_15_gram31_left_eq : splitChild? row30251Orientation.signs box30251_15_gram31_run0 0 0 3 10 (-142265425513501) false = box30251_15_gram31_left := by decide +kernel

private def box30251_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram31_run0 0 0 3 10 (-142265425513501) true).map Grid.toRows)
private def box30251_15_gram31_right : Option (Grid 12) := box30251_15_gram31_rightRows.map Grid.ofRows
private theorem box30251_15_gram31_right_eq : splitChild? row30251Orientation.signs box30251_15_gram31_run0 0 0 3 10 (-142265425513501) true = box30251_15_gram31_right := by decide +kernel

private def box30251_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram31_left.bind (run row30251Orientation.signs 27 0x605360a265a0a086a6735063605360a2a062768171a0a620a184a083a6736573807387537153a062a051765084a5a18475a3a673a853))).map Grid.toRows)
private def box30251_15_gram32_run0 : Option (Grid 12) := box30251_15_gram32_run0Rows.map Grid.ofRows
private theorem box30251_15_gram32_run0_eq : (box30251_15_gram31_left.bind (run row30251Orientation.signs 27 0x605360a265a0a086a6735063605360a2a062768171a0a620a184a083a6736573807387537153a062a051765084a5a18475a3a673a853)) = box30251_15_gram32_run0 := by decide +kernel

private theorem box30251_15_gram32_run : box30251_15_gram31_left.bind (run row30251Orientation.signs 27 0x605360a265a0a086a6735063605360a2a062768171a0a620a184a083a6736573807387537153a062a051765084a5a18475a3a673a853) = box30251_15_gram32_run0 :=
  box30251_15_gram32_run0_eq

def box30251_15_gram32 : Tree 12 := .close 27 0x605360a265a0a086a6735063605360a2a062768171a0a620a184a083a6736573807387537153a062a051765084a5a18475a3a673a853
private theorem box30251_15_gram32_checked : box30251_15_gram32.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box30251_15_gram32_run (by decide +kernel)

private def box30251_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram31_right.bind (run row30251Orientation.signs 16 0xa062603232a0a620321031a5a0838073a062a051a120a69887a3a083a673a853))).map Grid.toRows)
private def box30251_15_gram33_run0 : Option (Grid 12) := box30251_15_gram33_run0Rows.map Grid.ofRows
private theorem box30251_15_gram33_run0_eq : (box30251_15_gram31_right.bind (run row30251Orientation.signs 16 0xa062603232a0a620321031a5a0838073a062a051a120a69887a3a083a673a853)) = box30251_15_gram33_run0 := by decide +kernel

private theorem box30251_15_gram33_run : box30251_15_gram31_right.bind (run row30251Orientation.signs 16 0xa062603232a0a620321031a5a0838073a062a051a120a69887a3a083a673a853) = box30251_15_gram33_run0 :=
  box30251_15_gram33_run0_eq

def box30251_15_gram33 : Tree 12 := .close 16 0xa062603232a0a620321031a5a0838073a062a051a120a69887a3a083a673a853
private theorem box30251_15_gram33_checked : box30251_15_gram33.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box30251_15_gram33_run (by decide +kernel)

def box30251_15_gram31 : Tree 12 := .split 13 0xa0513180a18480738753612076b884a575a3a853875380536053 3 10 (-142265425513501) box30251_15_gram32 box30251_15_gram33
private theorem box30251_15_gram31_checked : box30251_15_gram31.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box30251_15_gram31_run box30251_15_gram31_left_eq box30251_15_gram31_right_eq box30251_15_gram32_checked box30251_15_gram33_checked

private def box30251_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram30_right.bind (run row30251Orientation.signs 32 0x865181306130312080a66185a673657360a2a06276a075a03260a620a086a67360a2a0627650a086a0838063605365826052a0518265a184a673657376b8a69875a3a85387538053))).map Grid.toRows)
private def box30251_15_gram34_run0 : Option (Grid 12) := box30251_15_gram34_run0Rows.map Grid.ofRows
private theorem box30251_15_gram34_run0_eq : (box30251_15_gram30_right.bind (run row30251Orientation.signs 32 0x865181306130312080a66185a673657360a2a06276a075a03260a620a086a67360a2a0627650a086a0838063605365826052a0518265a184a673657376b8a69875a3a85387538053)) = box30251_15_gram34_run0 := by decide +kernel

private def box30251_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram34_run0.bind (run row30251Orientation.signs 4 0x8651813061303120))).map Grid.toRows)
private def box30251_15_gram34_run32 : Option (Grid 12) := box30251_15_gram34_run32Rows.map Grid.ofRows
private theorem box30251_15_gram34_run32_eq : (box30251_15_gram34_run0.bind (run row30251Orientation.signs 4 0x8651813061303120)) = box30251_15_gram34_run32 := by decide +kernel

private theorem box30251_15_gram34_run : box30251_15_gram30_right.bind (run row30251Orientation.signs 36 0x865181306130312080a66185a673657360a2a06276a075a03260a620a086a67360a2a0627650a086a0838063605365826052a0518265a184a673657376b8a69875a3a85387538053) = box30251_15_gram34_run32 :=
  run_from_eq row30251Orientation.signs 32 4 0x865181306130312080a66185a673657360a2a06276a075a03260a620a086a67360a2a0627650a086a0838063605365826052a0518265a184a673657376b8a69875a3a85387538053 box30251_15_gram34_run0_eq (box30251_15_gram34_run32_eq)

def box30251_15_gram34 : Tree 12 := .close 36 0x865181306130312080a66185a673657360a2a06276a075a03260a620a086a67360a2a0627650a086a0838063605365826052a0518265a184a673657376b8a69875a3a85387538053
private theorem box30251_15_gram34_checked : box30251_15_gram34.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box30251_15_gram34_run (by decide +kernel)

def box30251_15_gram30 : Tree 12 := .split 1 0x2150 3 5 (-52354182665582) box30251_15_gram31 box30251_15_gram34
private theorem box30251_15_gram30_checked : box30251_15_gram30.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box30251_15_gram30_run box30251_15_gram30_left_eq box30251_15_gram30_right_eq box30251_15_gram31_checked box30251_15_gram34_checked

def box30251_15_gram28 : Tree 12 := .split 0 0x0 0 5 (71921929329129) box30251_15_gram29 box30251_15_gram30
private theorem box30251_15_gram28_checked : box30251_15_gram28.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box30251_15_gram28_run box30251_15_gram28_left_eq box30251_15_gram28_right_eq box30251_15_gram29_checked box30251_15_gram30_checked

def box30251_15_gram20 : Tree 12 := .split 0 0x0 3 10 (-164743236225480) box30251_15_gram21 box30251_15_gram28
private theorem box30251_15_gram20_checked : box30251_15_gram20.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box30251_15_gram20_run box30251_15_gram20_left_eq box30251_15_gram20_right_eq box30251_15_gram21_checked box30251_15_gram28_checked

def box30251_15_gram6 : Tree 12 := .split 0 0x0 3 5 (-74831993377562) box30251_15_gram7 box30251_15_gram20
private theorem box30251_15_gram6_checked : box30251_15_gram6.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box30251_15_gram6_run box30251_15_gram6_left_eq box30251_15_gram6_right_eq box30251_15_gram7_checked box30251_15_gram20_checked

private def box30251_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram5_right.bind (run row30251Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30251_15_gram35_run0 : Option (Grid 12) := box30251_15_gram35_run0Rows.map Grid.ofRows
private theorem box30251_15_gram35_run0_eq : (box30251_15_gram5_right.bind (run row30251Orientation.signs 1 0x6052)) = box30251_15_gram35_run0 := by decide +kernel

private theorem box30251_15_gram35_run : box30251_15_gram5_right.bind (run row30251Orientation.signs 1 0x6052) = box30251_15_gram35_run0 :=
  box30251_15_gram35_run0_eq

private def box30251_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram35_run0 0 0 3 5 (-74831993377562) false).map Grid.toRows)
private def box30251_15_gram35_left : Option (Grid 12) := box30251_15_gram35_leftRows.map Grid.ofRows
private theorem box30251_15_gram35_left_eq : splitChild? row30251Orientation.signs box30251_15_gram35_run0 0 0 3 5 (-74831993377562) false = box30251_15_gram35_left := by decide +kernel

private def box30251_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram35_run0 0 0 3 5 (-74831993377562) true).map Grid.toRows)
private def box30251_15_gram35_right : Option (Grid 12) := box30251_15_gram35_rightRows.map Grid.ofRows
private theorem box30251_15_gram35_right_eq : splitChild? row30251Orientation.signs box30251_15_gram35_run0 0 0 3 5 (-74831993377562) true = box30251_15_gram35_right := by decide +kernel

private def box30251_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram35_left.bind (run row30251Orientation.signs 2 0x53a77530))).map Grid.toRows)
private def box30251_15_gram36_run0 : Option (Grid 12) := box30251_15_gram36_run0Rows.map Grid.ofRows
private theorem box30251_15_gram36_run0_eq : (box30251_15_gram35_left.bind (run row30251Orientation.signs 2 0x53a77530)) = box30251_15_gram36_run0 := by decide +kernel

private theorem box30251_15_gram36_run : box30251_15_gram35_left.bind (run row30251Orientation.signs 2 0x53a77530) = box30251_15_gram36_run0 :=
  box30251_15_gram36_run0_eq

def box30251_15_gram36 : Tree 12 := .close 2 0x53a77530
private theorem box30251_15_gram36_checked : box30251_15_gram36.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box30251_15_gram36_run (by decide +kernel)

private def box30251_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram35_right.bind (run row30251Orientation.signs 2 0x80536053))).map Grid.toRows)
private def box30251_15_gram37_run0 : Option (Grid 12) := box30251_15_gram37_run0Rows.map Grid.ofRows
private theorem box30251_15_gram37_run0_eq : (box30251_15_gram35_right.bind (run row30251Orientation.signs 2 0x80536053)) = box30251_15_gram37_run0 := by decide +kernel

private theorem box30251_15_gram37_run : box30251_15_gram35_right.bind (run row30251Orientation.signs 2 0x80536053) = box30251_15_gram37_run0 :=
  box30251_15_gram37_run0_eq

private def box30251_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram37_run0 0 0 3 10 (-164743236225480) false).map Grid.toRows)
private def box30251_15_gram37_left : Option (Grid 12) := box30251_15_gram37_leftRows.map Grid.ofRows
private theorem box30251_15_gram37_left_eq : splitChild? row30251Orientation.signs box30251_15_gram37_run0 0 0 3 10 (-164743236225480) false = box30251_15_gram37_left := by decide +kernel

private def box30251_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram37_run0 0 0 3 10 (-164743236225480) true).map Grid.toRows)
private def box30251_15_gram37_right : Option (Grid 12) := box30251_15_gram37_rightRows.map Grid.ofRows
private theorem box30251_15_gram37_right_eq : splitChild? row30251Orientation.signs box30251_15_gram37_run0 0 0 3 10 (-164743236225480) true = box30251_15_gram37_right := by decide +kernel

private def box30251_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram37_left.bind (run row30251Orientation.signs 3 0x807387a3a853))).map Grid.toRows)
private def box30251_15_gram38_run0 : Option (Grid 12) := box30251_15_gram38_run0Rows.map Grid.ofRows
private theorem box30251_15_gram38_run0_eq : (box30251_15_gram37_left.bind (run row30251Orientation.signs 3 0x807387a3a853)) = box30251_15_gram38_run0 := by decide +kernel

private theorem box30251_15_gram38_run : box30251_15_gram37_left.bind (run row30251Orientation.signs 3 0x807387a3a853) = box30251_15_gram38_run0 :=
  box30251_15_gram38_run0_eq

private def box30251_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram38_run0 0 0 0 5 (146673326432003) false).map Grid.toRows)
private def box30251_15_gram38_left : Option (Grid 12) := box30251_15_gram38_leftRows.map Grid.ofRows
private theorem box30251_15_gram38_left_eq : splitChild? row30251Orientation.signs box30251_15_gram38_run0 0 0 0 5 (146673326432003) false = box30251_15_gram38_left := by decide +kernel

private def box30251_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram38_run0 0 0 0 5 (146673326432003) true).map Grid.toRows)
private def box30251_15_gram38_right : Option (Grid 12) := box30251_15_gram38_rightRows.map Grid.ofRows
private theorem box30251_15_gram38_right_eq : splitChild? row30251Orientation.signs box30251_15_gram38_run0 0 0 0 5 (146673326432003) true = box30251_15_gram38_right := by decide +kernel

private theorem box30251_15_gram39_run : box30251_15_gram38_left.bind (run row30251Orientation.signs 0 0x0) = box30251_15_gram38_left :=
  run_from_zero row30251Orientation.signs 0 box30251_15_gram38_left

private def box30251_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram38_left 0 0 3 5 (-52354182665582) false).map Grid.toRows)
private def box30251_15_gram39_left : Option (Grid 12) := box30251_15_gram39_leftRows.map Grid.ofRows
private theorem box30251_15_gram39_left_eq : splitChild? row30251Orientation.signs box30251_15_gram38_left 0 0 3 5 (-52354182665582) false = box30251_15_gram39_left := by decide +kernel

private def box30251_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram38_left 0 0 3 5 (-52354182665582) true).map Grid.toRows)
private def box30251_15_gram39_right : Option (Grid 12) := box30251_15_gram39_rightRows.map Grid.ofRows
private theorem box30251_15_gram39_right_eq : splitChild? row30251Orientation.signs box30251_15_gram38_left 0 0 3 5 (-52354182665582) true = box30251_15_gram39_right := by decide +kernel

private def box30251_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram39_left.bind (run row30251Orientation.signs 2 0x53a77530))).map Grid.toRows)
private def box30251_15_gram40_run0 : Option (Grid 12) := box30251_15_gram40_run0Rows.map Grid.ofRows
private theorem box30251_15_gram40_run0_eq : (box30251_15_gram39_left.bind (run row30251Orientation.signs 2 0x53a77530)) = box30251_15_gram40_run0 := by decide +kernel

private theorem box30251_15_gram40_run : box30251_15_gram39_left.bind (run row30251Orientation.signs 2 0x53a77530) = box30251_15_gram40_run0 :=
  box30251_15_gram40_run0_eq

def box30251_15_gram40 : Tree 12 := .close 2 0x53a77530
private theorem box30251_15_gram40_checked : box30251_15_gram40.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram39_left = true :=
  Tree.checkToFrom_close_eq box30251_15_gram40_run (by decide +kernel)

private def box30251_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram39_right.bind (run row30251Orientation.signs 2 0xa084a853))).map Grid.toRows)
private def box30251_15_gram41_run0 : Option (Grid 12) := box30251_15_gram41_run0Rows.map Grid.ofRows
private theorem box30251_15_gram41_run0_eq : (box30251_15_gram39_right.bind (run row30251Orientation.signs 2 0xa084a853)) = box30251_15_gram41_run0 := by decide +kernel

private theorem box30251_15_gram41_run : box30251_15_gram39_right.bind (run row30251Orientation.signs 2 0xa084a853) = box30251_15_gram41_run0 :=
  box30251_15_gram41_run0_eq

def box30251_15_gram41 : Tree 12 := .close 2 0xa084a853
private theorem box30251_15_gram41_checked : box30251_15_gram41.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram39_right = true :=
  Tree.checkToFrom_close_eq box30251_15_gram41_run (by decide +kernel)

def box30251_15_gram39 : Tree 12 := .split 0 0x0 3 5 (-52354182665582) box30251_15_gram40 box30251_15_gram41
private theorem box30251_15_gram39_checked : box30251_15_gram39.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box30251_15_gram39_run box30251_15_gram39_left_eq box30251_15_gram39_right_eq box30251_15_gram40_checked box30251_15_gram41_checked

private def box30251_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram38_right.bind (run row30251Orientation.signs 1 0x8150))).map Grid.toRows)
private def box30251_15_gram42_run0 : Option (Grid 12) := box30251_15_gram42_run0Rows.map Grid.ofRows
private theorem box30251_15_gram42_run0_eq : (box30251_15_gram38_right.bind (run row30251Orientation.signs 1 0x8150)) = box30251_15_gram42_run0 := by decide +kernel

private theorem box30251_15_gram42_run : box30251_15_gram38_right.bind (run row30251Orientation.signs 1 0x8150) = box30251_15_gram42_run0 :=
  box30251_15_gram42_run0_eq

def box30251_15_gram42 : Tree 12 := .close 1 0x8150
private theorem box30251_15_gram42_checked : box30251_15_gram42.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box30251_15_gram42_run (by decide +kernel)

def box30251_15_gram38 : Tree 12 := .split 3 0x807387a3a853 0 5 (146673326432003) box30251_15_gram39 box30251_15_gram42
private theorem box30251_15_gram38_checked : box30251_15_gram38.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box30251_15_gram38_run box30251_15_gram38_left_eq box30251_15_gram38_right_eq box30251_15_gram39_checked box30251_15_gram42_checked

private def box30251_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram37_right.bind (run row30251Orientation.signs 6 0xa673768084a587a375a3a853))).map Grid.toRows)
private def box30251_15_gram43_run0 : Option (Grid 12) := box30251_15_gram43_run0Rows.map Grid.ofRows
private theorem box30251_15_gram43_run0_eq : (box30251_15_gram37_right.bind (run row30251Orientation.signs 6 0xa673768084a587a375a3a853)) = box30251_15_gram43_run0 := by decide +kernel

private theorem box30251_15_gram43_run : box30251_15_gram37_right.bind (run row30251Orientation.signs 6 0xa673768084a587a375a3a853) = box30251_15_gram43_run0 :=
  box30251_15_gram43_run0_eq

private def box30251_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram43_run0 0 0 0 5 (156013044080183) false).map Grid.toRows)
private def box30251_15_gram43_left : Option (Grid 12) := box30251_15_gram43_leftRows.map Grid.ofRows
private theorem box30251_15_gram43_left_eq : splitChild? row30251Orientation.signs box30251_15_gram43_run0 0 0 0 5 (156013044080183) false = box30251_15_gram43_left := by decide +kernel

private def box30251_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram43_run0 0 0 0 5 (156013044080183) true).map Grid.toRows)
private def box30251_15_gram43_right : Option (Grid 12) := box30251_15_gram43_rightRows.map Grid.ofRows
private theorem box30251_15_gram43_right_eq : splitChild? row30251Orientation.signs box30251_15_gram43_run0 0 0 0 5 (156013044080183) true = box30251_15_gram43_right := by decide +kernel

private theorem box30251_15_gram44_run : box30251_15_gram43_left.bind (run row30251Orientation.signs 0 0x0) = box30251_15_gram43_left :=
  run_from_zero row30251Orientation.signs 0 box30251_15_gram43_left

private def box30251_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram43_left 0 0 3 5 (-52354182665582) false).map Grid.toRows)
private def box30251_15_gram44_left : Option (Grid 12) := box30251_15_gram44_leftRows.map Grid.ofRows
private theorem box30251_15_gram44_left_eq : splitChild? row30251Orientation.signs box30251_15_gram43_left 0 0 3 5 (-52354182665582) false = box30251_15_gram44_left := by decide +kernel

private def box30251_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram43_left 0 0 3 5 (-52354182665582) true).map Grid.toRows)
private def box30251_15_gram44_right : Option (Grid 12) := box30251_15_gram44_rightRows.map Grid.ofRows
private theorem box30251_15_gram44_right_eq : splitChild? row30251Orientation.signs box30251_15_gram43_left 0 0 3 5 (-52354182665582) true = box30251_15_gram44_right := by decide +kernel

private def box30251_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram44_left.bind (run row30251Orientation.signs 16 0x815080a7a083807370638753a062a0517680a18475a3a8538753805360537530))).map Grid.toRows)
private def box30251_15_gram45_run0 : Option (Grid 12) := box30251_15_gram45_run0Rows.map Grid.ofRows
private theorem box30251_15_gram45_run0_eq : (box30251_15_gram44_left.bind (run row30251Orientation.signs 16 0x815080a7a083807370638753a062a0517680a18475a3a8538753805360537530)) = box30251_15_gram45_run0 := by decide +kernel

private theorem box30251_15_gram45_run : box30251_15_gram44_left.bind (run row30251Orientation.signs 16 0x815080a7a083807370638753a062a0517680a18475a3a8538753805360537530) = box30251_15_gram45_run0 :=
  box30251_15_gram45_run0_eq

def box30251_15_gram45 : Tree 12 := .close 16 0x815080a7a083807370638753a062a0517680a18475a3a8538753805360537530
private theorem box30251_15_gram45_checked : box30251_15_gram45.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box30251_15_gram45_run (by decide +kernel)

private def box30251_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram44_right.bind (run row30251Orientation.signs 6 0x60536052657376b875a38753))).map Grid.toRows)
private def box30251_15_gram46_run0 : Option (Grid 12) := box30251_15_gram46_run0Rows.map Grid.ofRows
private theorem box30251_15_gram46_run0_eq : (box30251_15_gram44_right.bind (run row30251Orientation.signs 6 0x60536052657376b875a38753)) = box30251_15_gram46_run0 := by decide +kernel

private theorem box30251_15_gram46_run : box30251_15_gram44_right.bind (run row30251Orientation.signs 6 0x60536052657376b875a38753) = box30251_15_gram46_run0 :=
  box30251_15_gram46_run0_eq

def box30251_15_gram46 : Tree 12 := .close 6 0x60536052657376b875a38753
private theorem box30251_15_gram46_checked : box30251_15_gram46.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box30251_15_gram46_run (by decide +kernel)

def box30251_15_gram44 : Tree 12 := .split 0 0x0 3 5 (-52354182665582) box30251_15_gram45 box30251_15_gram46
private theorem box30251_15_gram44_checked : box30251_15_gram44.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram43_left = true :=
  Tree.checkToFrom_split_eq box30251_15_gram44_run box30251_15_gram44_left_eq box30251_15_gram44_right_eq box30251_15_gram45_checked box30251_15_gram46_checked

private def box30251_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram43_right.bind (run row30251Orientation.signs 3 0x108580636052))).map Grid.toRows)
private def box30251_15_gram47_run0 : Option (Grid 12) := box30251_15_gram47_run0Rows.map Grid.ofRows
private theorem box30251_15_gram47_run0_eq : (box30251_15_gram43_right.bind (run row30251Orientation.signs 3 0x108580636052)) = box30251_15_gram47_run0 := by decide +kernel

private theorem box30251_15_gram47_run : box30251_15_gram43_right.bind (run row30251Orientation.signs 3 0x108580636052) = box30251_15_gram47_run0 :=
  box30251_15_gram47_run0_eq

def box30251_15_gram47 : Tree 12 := .close 3 0x108580636052
private theorem box30251_15_gram47_checked : box30251_15_gram47.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box30251_15_gram47_run (by decide +kernel)

def box30251_15_gram43 : Tree 12 := .split 6 0xa673768084a587a375a3a853 0 5 (156013044080183) box30251_15_gram44 box30251_15_gram47
private theorem box30251_15_gram43_checked : box30251_15_gram43.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box30251_15_gram43_run box30251_15_gram43_left_eq box30251_15_gram43_right_eq box30251_15_gram44_checked box30251_15_gram47_checked

def box30251_15_gram37 : Tree 12 := .split 2 0x80536053 3 10 (-164743236225480) box30251_15_gram38 box30251_15_gram43
private theorem box30251_15_gram37_checked : box30251_15_gram37.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram35_right = true :=
  Tree.checkToFrom_split_eq box30251_15_gram37_run box30251_15_gram37_left_eq box30251_15_gram37_right_eq box30251_15_gram38_checked box30251_15_gram43_checked

def box30251_15_gram35 : Tree 12 := .split 1 0x6052 3 5 (-74831993377562) box30251_15_gram36 box30251_15_gram37
private theorem box30251_15_gram35_checked : box30251_15_gram35.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box30251_15_gram35_run box30251_15_gram35_left_eq box30251_15_gram35_right_eq box30251_15_gram36_checked box30251_15_gram37_checked

def box30251_15_gram5 : Tree 12 := .split 0 0x0 0 5 (113967486704656) box30251_15_gram6 box30251_15_gram35
private theorem box30251_15_gram5_checked : box30251_15_gram5.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box30251_15_gram5_run box30251_15_gram5_left_eq box30251_15_gram5_right_eq box30251_15_gram6_checked box30251_15_gram35_checked

private theorem box30251_15_gram48_run : box30251_15_gram4_right.bind (run row30251Orientation.signs 0 0x0) = box30251_15_gram4_right :=
  run_from_zero row30251Orientation.signs 0 box30251_15_gram4_right

private def box30251_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram4_right 0 0 0 5 (113967486704656) false).map Grid.toRows)
private def box30251_15_gram48_left : Option (Grid 12) := box30251_15_gram48_leftRows.map Grid.ofRows
private theorem box30251_15_gram48_left_eq : splitChild? row30251Orientation.signs box30251_15_gram4_right 0 0 0 5 (113967486704656) false = box30251_15_gram48_left := by decide +kernel

private def box30251_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram4_right 0 0 0 5 (113967486704656) true).map Grid.toRows)
private def box30251_15_gram48_right : Option (Grid 12) := box30251_15_gram48_rightRows.map Grid.ofRows
private theorem box30251_15_gram48_right_eq : splitChild? row30251Orientation.signs box30251_15_gram4_right 0 0 0 5 (113967486704656) true = box30251_15_gram48_right := by decide +kernel

private def box30251_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram48_left.bind (run row30251Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30251_15_gram49_run0 : Option (Grid 12) := box30251_15_gram49_run0Rows.map Grid.ofRows
private theorem box30251_15_gram49_run0_eq : (box30251_15_gram48_left.bind (run row30251Orientation.signs 2 0xa0522150)) = box30251_15_gram49_run0 := by decide +kernel

private theorem box30251_15_gram49_run : box30251_15_gram48_left.bind (run row30251Orientation.signs 2 0xa0522150) = box30251_15_gram49_run0 :=
  box30251_15_gram49_run0_eq

private def box30251_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram49_run0 0 0 3 5 (-74831993377562) false).map Grid.toRows)
private def box30251_15_gram49_left : Option (Grid 12) := box30251_15_gram49_leftRows.map Grid.ofRows
private theorem box30251_15_gram49_left_eq : splitChild? row30251Orientation.signs box30251_15_gram49_run0 0 0 3 5 (-74831993377562) false = box30251_15_gram49_left := by decide +kernel

private def box30251_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram49_run0 0 0 3 5 (-74831993377562) true).map Grid.toRows)
private def box30251_15_gram49_right : Option (Grid 12) := box30251_15_gram49_rightRows.map Grid.ofRows
private theorem box30251_15_gram49_right_eq : splitChild? row30251Orientation.signs box30251_15_gram49_run0 0 0 3 5 (-74831993377562) true = box30251_15_gram49_right := by decide +kernel

private theorem box30251_15_gram50_run : box30251_15_gram49_left.bind (run row30251Orientation.signs 0 0x0) = box30251_15_gram49_left :=
  run_from_zero row30251Orientation.signs 0 box30251_15_gram49_left

private def box30251_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram49_left 0 0 3 10 (-74831993377562) false).map Grid.toRows)
private def box30251_15_gram50_left : Option (Grid 12) := box30251_15_gram50_leftRows.map Grid.ofRows
private theorem box30251_15_gram50_left_eq : splitChild? row30251Orientation.signs box30251_15_gram49_left 0 0 3 10 (-74831993377562) false = box30251_15_gram50_left := by decide +kernel

private def box30251_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram49_left 0 0 3 10 (-74831993377562) true).map Grid.toRows)
private def box30251_15_gram50_right : Option (Grid 12) := box30251_15_gram50_rightRows.map Grid.ofRows
private theorem box30251_15_gram50_right_eq : splitChild? row30251Orientation.signs box30251_15_gram49_left 0 0 3 10 (-74831993377562) true = box30251_15_gram50_right := by decide +kernel

private def box30251_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram50_left.bind (run row30251Orientation.signs 5 0x8265658282a575a3a853))).map Grid.toRows)
private def box30251_15_gram51_run0 : Option (Grid 12) := box30251_15_gram51_run0Rows.map Grid.ofRows
private theorem box30251_15_gram51_run0_eq : (box30251_15_gram50_left.bind (run row30251Orientation.signs 5 0x8265658282a575a3a853)) = box30251_15_gram51_run0 := by decide +kernel

private theorem box30251_15_gram51_run : box30251_15_gram50_left.bind (run row30251Orientation.signs 5 0x8265658282a575a3a853) = box30251_15_gram51_run0 :=
  box30251_15_gram51_run0_eq

private def box30251_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram51_run0 0 0 0 5 (71921929329129) false).map Grid.toRows)
private def box30251_15_gram51_left : Option (Grid 12) := box30251_15_gram51_leftRows.map Grid.ofRows
private theorem box30251_15_gram51_left_eq : splitChild? row30251Orientation.signs box30251_15_gram51_run0 0 0 0 5 (71921929329129) false = box30251_15_gram51_left := by decide +kernel

private def box30251_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram51_run0 0 0 0 5 (71921929329129) true).map Grid.toRows)
private def box30251_15_gram51_right : Option (Grid 12) := box30251_15_gram51_rightRows.map Grid.ofRows
private theorem box30251_15_gram51_right_eq : splitChild? row30251Orientation.signs box30251_15_gram51_run0 0 0 0 5 (71921929329129) true = box30251_15_gram51_right := by decide +kernel

private def box30251_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram51_left.bind (run row30251Orientation.signs 2 0x20512150))).map Grid.toRows)
private def box30251_15_gram52_run0 : Option (Grid 12) := box30251_15_gram52_run0Rows.map Grid.ofRows
private theorem box30251_15_gram52_run0_eq : (box30251_15_gram51_left.bind (run row30251Orientation.signs 2 0x20512150)) = box30251_15_gram52_run0 := by decide +kernel

private theorem box30251_15_gram52_run : box30251_15_gram51_left.bind (run row30251Orientation.signs 2 0x20512150) = box30251_15_gram52_run0 :=
  box30251_15_gram52_run0_eq

def box30251_15_gram52 : Tree 12 := .close 2 0x20512150
private theorem box30251_15_gram52_checked : box30251_15_gram52.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram51_left = true :=
  Tree.checkToFrom_close_eq box30251_15_gram52_run (by decide +kernel)

private def box30251_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram51_right.bind (run row30251Orientation.signs 3 0xa051a1822150))).map Grid.toRows)
private def box30251_15_gram53_run0 : Option (Grid 12) := box30251_15_gram53_run0Rows.map Grid.ofRows
private theorem box30251_15_gram53_run0_eq : (box30251_15_gram51_right.bind (run row30251Orientation.signs 3 0xa051a1822150)) = box30251_15_gram53_run0 := by decide +kernel

private theorem box30251_15_gram53_run : box30251_15_gram51_right.bind (run row30251Orientation.signs 3 0xa051a1822150) = box30251_15_gram53_run0 :=
  box30251_15_gram53_run0_eq

private def box30251_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram53_run0 0 0 3 5 (-97309804089542) false).map Grid.toRows)
private def box30251_15_gram53_left : Option (Grid 12) := box30251_15_gram53_leftRows.map Grid.ofRows
private theorem box30251_15_gram53_left_eq : splitChild? row30251Orientation.signs box30251_15_gram53_run0 0 0 3 5 (-97309804089542) false = box30251_15_gram53_left := by decide +kernel

private def box30251_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram53_run0 0 0 3 5 (-97309804089542) true).map Grid.toRows)
private def box30251_15_gram53_right : Option (Grid 12) := box30251_15_gram53_rightRows.map Grid.ofRows
private theorem box30251_15_gram53_right_eq : splitChild? row30251Orientation.signs box30251_15_gram53_run0 0 0 3 5 (-97309804089542) true = box30251_15_gram53_right := by decide +kernel

private def box30251_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram53_left.bind (run row30251Orientation.signs 17 0x70a5a0757083507387537053a05175a0a120a08780a575a3a0838073a85387537530))).map Grid.toRows)
private def box30251_15_gram54_run0 : Option (Grid 12) := box30251_15_gram54_run0Rows.map Grid.ofRows
private theorem box30251_15_gram54_run0_eq : (box30251_15_gram53_left.bind (run row30251Orientation.signs 17 0x70a5a0757083507387537053a05175a0a120a08780a575a3a0838073a85387537530)) = box30251_15_gram54_run0 := by decide +kernel

private theorem box30251_15_gram54_run : box30251_15_gram53_left.bind (run row30251Orientation.signs 17 0x70a5a0757083507387537053a05175a0a120a08780a575a3a0838073a85387537530) = box30251_15_gram54_run0 :=
  box30251_15_gram54_run0_eq

def box30251_15_gram54 : Tree 12 := .close 17 0x70a5a0757083507387537053a05175a0a120a08780a575a3a0838073a85387537530
private theorem box30251_15_gram54_checked : box30251_15_gram54.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram53_left = true :=
  Tree.checkToFrom_close_eq box30251_15_gram54_run (by decide +kernel)

private def box30251_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram53_right.bind (run row30251Orientation.signs 21 0xa062603232a0a620a083a67380738753a652a05175a07680a12032a5a0838073875380a575a3a8536053))).map Grid.toRows)
private def box30251_15_gram55_run0 : Option (Grid 12) := box30251_15_gram55_run0Rows.map Grid.ofRows
private theorem box30251_15_gram55_run0_eq : (box30251_15_gram53_right.bind (run row30251Orientation.signs 21 0xa062603232a0a620a083a67380738753a652a05175a07680a12032a5a0838073875380a575a3a8536053)) = box30251_15_gram55_run0 := by decide +kernel

private theorem box30251_15_gram55_run : box30251_15_gram53_right.bind (run row30251Orientation.signs 21 0xa062603232a0a620a083a67380738753a652a05175a07680a12032a5a0838073875380a575a3a8536053) = box30251_15_gram55_run0 :=
  box30251_15_gram55_run0_eq

def box30251_15_gram55 : Tree 12 := .close 21 0xa062603232a0a620a083a67380738753a652a05175a07680a12032a5a0838073875380a575a3a8536053
private theorem box30251_15_gram55_checked : box30251_15_gram55.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram53_right = true :=
  Tree.checkToFrom_close_eq box30251_15_gram55_run (by decide +kernel)

def box30251_15_gram53 : Tree 12 := .split 3 0xa051a1822150 3 5 (-97309804089542) box30251_15_gram54 box30251_15_gram55
private theorem box30251_15_gram53_checked : box30251_15_gram53.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram51_right = true :=
  Tree.checkToFrom_split_eq box30251_15_gram53_run box30251_15_gram53_left_eq box30251_15_gram53_right_eq box30251_15_gram54_checked box30251_15_gram55_checked

def box30251_15_gram51 : Tree 12 := .split 5 0x8265658282a575a3a853 0 5 (71921929329129) box30251_15_gram52 box30251_15_gram53
private theorem box30251_15_gram51_checked : box30251_15_gram51.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram50_left = true :=
  Tree.checkToFrom_split_eq box30251_15_gram51_run box30251_15_gram51_left_eq box30251_15_gram51_right_eq box30251_15_gram52_checked box30251_15_gram53_checked

private def box30251_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram50_right.bind (run row30251Orientation.signs 15 0x6032a18632a5a28582656582a8526120603282a532a5a285a073a853a653))).map Grid.toRows)
private def box30251_15_gram56_run0 : Option (Grid 12) := box30251_15_gram56_run0Rows.map Grid.ofRows
private theorem box30251_15_gram56_run0_eq : (box30251_15_gram50_right.bind (run row30251Orientation.signs 15 0x6032a18632a5a28582656582a8526120603282a532a5a285a073a853a653)) = box30251_15_gram56_run0 := by decide +kernel

private theorem box30251_15_gram56_run : box30251_15_gram50_right.bind (run row30251Orientation.signs 15 0x6032a18632a5a28582656582a8526120603282a532a5a285a073a853a653) = box30251_15_gram56_run0 :=
  box30251_15_gram56_run0_eq

private def box30251_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram56_run0 0 0 0 5 (71921929329129) false).map Grid.toRows)
private def box30251_15_gram56_left : Option (Grid 12) := box30251_15_gram56_leftRows.map Grid.ofRows
private theorem box30251_15_gram56_left_eq : splitChild? row30251Orientation.signs box30251_15_gram56_run0 0 0 0 5 (71921929329129) false = box30251_15_gram56_left := by decide +kernel

private def box30251_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram56_run0 0 0 0 5 (71921929329129) true).map Grid.toRows)
private def box30251_15_gram56_right : Option (Grid 12) := box30251_15_gram56_rightRows.map Grid.ofRows
private theorem box30251_15_gram56_right_eq : splitChild? row30251Orientation.signs box30251_15_gram56_run0 0 0 0 5 (71921929329129) true = box30251_15_gram56_right := by decide +kernel

private def box30251_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram56_left.bind (run row30251Orientation.signs 2 0x20512150))).map Grid.toRows)
private def box30251_15_gram57_run0 : Option (Grid 12) := box30251_15_gram57_run0Rows.map Grid.ofRows
private theorem box30251_15_gram57_run0_eq : (box30251_15_gram56_left.bind (run row30251Orientation.signs 2 0x20512150)) = box30251_15_gram57_run0 := by decide +kernel

private theorem box30251_15_gram57_run : box30251_15_gram56_left.bind (run row30251Orientation.signs 2 0x20512150) = box30251_15_gram57_run0 :=
  box30251_15_gram57_run0_eq

def box30251_15_gram57 : Tree 12 := .close 2 0x20512150
private theorem box30251_15_gram57_checked : box30251_15_gram57.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram56_left = true :=
  Tree.checkToFrom_close_eq box30251_15_gram57_run (by decide +kernel)

private def box30251_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram56_right.bind (run row30251Orientation.signs 17 0x80a770a5a86565a37583a06387a08730a630a620a285826580a38053a652a0516520))).map Grid.toRows)
private def box30251_15_gram58_run0 : Option (Grid 12) := box30251_15_gram58_run0Rows.map Grid.ofRows
private theorem box30251_15_gram58_run0_eq : (box30251_15_gram56_right.bind (run row30251Orientation.signs 17 0x80a770a5a86565a37583a06387a08730a630a620a285826580a38053a652a0516520)) = box30251_15_gram58_run0 := by decide +kernel

private theorem box30251_15_gram58_run : box30251_15_gram56_right.bind (run row30251Orientation.signs 17 0x80a770a5a86565a37583a06387a08730a630a620a285826580a38053a652a0516520) = box30251_15_gram58_run0 :=
  box30251_15_gram58_run0_eq

def box30251_15_gram58 : Tree 12 := .close 17 0x80a770a5a86565a37583a06387a08730a630a620a285826580a38053a652a0516520
private theorem box30251_15_gram58_checked : box30251_15_gram58.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram56_right = true :=
  Tree.checkToFrom_close_eq box30251_15_gram58_run (by decide +kernel)

def box30251_15_gram56 : Tree 12 := .split 15 0x6032a18632a5a28582656582a8526120603282a532a5a285a073a853a653 0 5 (71921929329129) box30251_15_gram57 box30251_15_gram58
private theorem box30251_15_gram56_checked : box30251_15_gram56.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram50_right = true :=
  Tree.checkToFrom_split_eq box30251_15_gram56_run box30251_15_gram56_left_eq box30251_15_gram56_right_eq box30251_15_gram57_checked box30251_15_gram58_checked

def box30251_15_gram50 : Tree 12 := .split 0 0x0 3 10 (-74831993377562) box30251_15_gram51 box30251_15_gram56
private theorem box30251_15_gram50_checked : box30251_15_gram50.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram49_left = true :=
  Tree.checkToFrom_split_eq box30251_15_gram50_run box30251_15_gram50_left_eq box30251_15_gram50_right_eq box30251_15_gram51_checked box30251_15_gram56_checked

private def box30251_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram49_right.bind (run row30251Orientation.signs 1 0x3180))).map Grid.toRows)
private def box30251_15_gram59_run0 : Option (Grid 12) := box30251_15_gram59_run0Rows.map Grid.ofRows
private theorem box30251_15_gram59_run0_eq : (box30251_15_gram49_right.bind (run row30251Orientation.signs 1 0x3180)) = box30251_15_gram59_run0 := by decide +kernel

private theorem box30251_15_gram59_run : box30251_15_gram49_right.bind (run row30251Orientation.signs 1 0x3180) = box30251_15_gram59_run0 :=
  box30251_15_gram59_run0_eq

private def box30251_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram59_run0 0 0 3 10 (-74831993377562) false).map Grid.toRows)
private def box30251_15_gram59_left : Option (Grid 12) := box30251_15_gram59_leftRows.map Grid.ofRows
private theorem box30251_15_gram59_left_eq : splitChild? row30251Orientation.signs box30251_15_gram59_run0 0 0 3 10 (-74831993377562) false = box30251_15_gram59_left := by decide +kernel

private def box30251_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram59_run0 0 0 3 10 (-74831993377562) true).map Grid.toRows)
private def box30251_15_gram59_right : Option (Grid 12) := box30251_15_gram59_rightRows.map Grid.ofRows
private theorem box30251_15_gram59_right_eq : splitChild? row30251Orientation.signs box30251_15_gram59_run0 0 0 3 10 (-74831993377562) true = box30251_15_gram59_right := by decide +kernel

private theorem box30251_15_gram60_run : box30251_15_gram59_left.bind (run row30251Orientation.signs 0 0x0) = box30251_15_gram59_left :=
  run_from_zero row30251Orientation.signs 0 box30251_15_gram59_left

private def box30251_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram59_left 0 0 0 5 (71921929329129) false).map Grid.toRows)
private def box30251_15_gram60_left : Option (Grid 12) := box30251_15_gram60_leftRows.map Grid.ofRows
private theorem box30251_15_gram60_left_eq : splitChild? row30251Orientation.signs box30251_15_gram59_left 0 0 0 5 (71921929329129) false = box30251_15_gram60_left := by decide +kernel

private def box30251_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram59_left 0 0 0 5 (71921929329129) true).map Grid.toRows)
private def box30251_15_gram60_right : Option (Grid 12) := box30251_15_gram60_rightRows.map Grid.ofRows
private theorem box30251_15_gram60_right_eq : splitChild? row30251Orientation.signs box30251_15_gram59_left 0 0 0 5 (71921929329129) true = box30251_15_gram60_right := by decide +kernel

private def box30251_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram60_left.bind (run row30251Orientation.signs 2 0x20512150))).map Grid.toRows)
private def box30251_15_gram61_run0 : Option (Grid 12) := box30251_15_gram61_run0Rows.map Grid.ofRows
private theorem box30251_15_gram61_run0_eq : (box30251_15_gram60_left.bind (run row30251Orientation.signs 2 0x20512150)) = box30251_15_gram61_run0 := by decide +kernel

private theorem box30251_15_gram61_run : box30251_15_gram60_left.bind (run row30251Orientation.signs 2 0x20512150) = box30251_15_gram61_run0 :=
  box30251_15_gram61_run0_eq

def box30251_15_gram61 : Tree 12 := .close 2 0x20512150
private theorem box30251_15_gram61_checked : box30251_15_gram61.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram60_left = true :=
  Tree.checkToFrom_close_eq box30251_15_gram61_run (by decide +kernel)

private def box30251_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram60_right.bind (run row30251Orientation.signs 2 0x32102150))).map Grid.toRows)
private def box30251_15_gram62_run0 : Option (Grid 12) := box30251_15_gram62_run0Rows.map Grid.ofRows
private theorem box30251_15_gram62_run0_eq : (box30251_15_gram60_right.bind (run row30251Orientation.signs 2 0x32102150)) = box30251_15_gram62_run0 := by decide +kernel

private theorem box30251_15_gram62_run : box30251_15_gram60_right.bind (run row30251Orientation.signs 2 0x32102150) = box30251_15_gram62_run0 :=
  box30251_15_gram62_run0_eq

private def box30251_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram62_run0 0 0 3 5 (-52354182665582) false).map Grid.toRows)
private def box30251_15_gram62_left : Option (Grid 12) := box30251_15_gram62_leftRows.map Grid.ofRows
private theorem box30251_15_gram62_left_eq : splitChild? row30251Orientation.signs box30251_15_gram62_run0 0 0 3 5 (-52354182665582) false = box30251_15_gram62_left := by decide +kernel

private def box30251_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram62_run0 0 0 3 5 (-52354182665582) true).map Grid.toRows)
private def box30251_15_gram62_right : Option (Grid 12) := box30251_15_gram62_rightRows.map Grid.ofRows
private theorem box30251_15_gram62_right_eq : splitChild? row30251Orientation.signs box30251_15_gram62_run0 0 0 3 5 (-52354182665582) true = box30251_15_gram62_right := by decide +kernel

private def box30251_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram62_left.bind (run row30251Orientation.signs 5 0xa18276b8a85387538053))).map Grid.toRows)
private def box30251_15_gram63_run0 : Option (Grid 12) := box30251_15_gram63_run0Rows.map Grid.ofRows
private theorem box30251_15_gram63_run0_eq : (box30251_15_gram62_left.bind (run row30251Orientation.signs 5 0xa18276b8a85387538053)) = box30251_15_gram63_run0 := by decide +kernel

private theorem box30251_15_gram63_run : box30251_15_gram62_left.bind (run row30251Orientation.signs 5 0xa18276b8a85387538053) = box30251_15_gram63_run0 :=
  box30251_15_gram63_run0_eq

private def box30251_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram63_run0 0 0 3 10 (-97309804089542) false).map Grid.toRows)
private def box30251_15_gram63_left : Option (Grid 12) := box30251_15_gram63_leftRows.map Grid.ofRows
private theorem box30251_15_gram63_left_eq : splitChild? row30251Orientation.signs box30251_15_gram63_run0 0 0 3 10 (-97309804089542) false = box30251_15_gram63_left := by decide +kernel

private def box30251_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram63_run0 0 0 3 10 (-97309804089542) true).map Grid.toRows)
private def box30251_15_gram63_right : Option (Grid 12) := box30251_15_gram63_rightRows.map Grid.ofRows
private theorem box30251_15_gram63_right_eq : splitChild? row30251Orientation.signs box30251_15_gram63_run0 0 0 3 10 (-97309804089542) true = box30251_15_gram63_right := by decide +kernel

private def box30251_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram63_left.bind (run row30251Orientation.signs 10 0x206360a2a051a120a0838073875375a3a673a853))).map Grid.toRows)
private def box30251_15_gram64_run0 : Option (Grid 12) := box30251_15_gram64_run0Rows.map Grid.ofRows
private theorem box30251_15_gram64_run0_eq : (box30251_15_gram63_left.bind (run row30251Orientation.signs 10 0x206360a2a051a120a0838073875375a3a673a853)) = box30251_15_gram64_run0 := by decide +kernel

private theorem box30251_15_gram64_run : box30251_15_gram63_left.bind (run row30251Orientation.signs 10 0x206360a2a051a120a0838073875375a3a673a853) = box30251_15_gram64_run0 :=
  box30251_15_gram64_run0_eq

def box30251_15_gram64 : Tree 12 := .close 10 0x206360a2a051a120a0838073875375a3a673a853
private theorem box30251_15_gram64_checked : box30251_15_gram64.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram63_left = true :=
  Tree.checkToFrom_close_eq box30251_15_gram64_run (by decide +kernel)

private def box30251_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram63_right.bind (run row30251Orientation.signs 11 0xa08380738753a0626032a051321031a575a3a673a853))).map Grid.toRows)
private def box30251_15_gram65_run0 : Option (Grid 12) := box30251_15_gram65_run0Rows.map Grid.ofRows
private theorem box30251_15_gram65_run0_eq : (box30251_15_gram63_right.bind (run row30251Orientation.signs 11 0xa08380738753a0626032a051321031a575a3a673a853)) = box30251_15_gram65_run0 := by decide +kernel

private theorem box30251_15_gram65_run : box30251_15_gram63_right.bind (run row30251Orientation.signs 11 0xa08380738753a0626032a051321031a575a3a673a853) = box30251_15_gram65_run0 :=
  box30251_15_gram65_run0_eq

def box30251_15_gram65 : Tree 12 := .close 11 0xa08380738753a0626032a051321031a575a3a673a853
private theorem box30251_15_gram65_checked : box30251_15_gram65.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram63_right = true :=
  Tree.checkToFrom_close_eq box30251_15_gram65_run (by decide +kernel)

def box30251_15_gram63 : Tree 12 := .split 5 0xa18276b8a85387538053 3 10 (-97309804089542) box30251_15_gram64 box30251_15_gram65
private theorem box30251_15_gram63_checked : box30251_15_gram63.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram62_left = true :=
  Tree.checkToFrom_split_eq box30251_15_gram63_run box30251_15_gram63_left_eq box30251_15_gram63_right_eq box30251_15_gram64_checked box30251_15_gram65_checked

private def box30251_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram62_right.bind (run row30251Orientation.signs 17 0x603232a0a06260526032321031a5a184a673657376b884a575a3a083a85387538053))).map Grid.toRows)
private def box30251_15_gram66_run0 : Option (Grid 12) := box30251_15_gram66_run0Rows.map Grid.ofRows
private theorem box30251_15_gram66_run0_eq : (box30251_15_gram62_right.bind (run row30251Orientation.signs 17 0x603232a0a06260526032321031a5a184a673657376b884a575a3a083a85387538053)) = box30251_15_gram66_run0 := by decide +kernel

private theorem box30251_15_gram66_run : box30251_15_gram62_right.bind (run row30251Orientation.signs 17 0x603232a0a06260526032321031a5a184a673657376b884a575a3a083a85387538053) = box30251_15_gram66_run0 :=
  box30251_15_gram66_run0_eq

def box30251_15_gram66 : Tree 12 := .close 17 0x603232a0a06260526032321031a5a184a673657376b884a575a3a083a85387538053
private theorem box30251_15_gram66_checked : box30251_15_gram66.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram62_right = true :=
  Tree.checkToFrom_close_eq box30251_15_gram66_run (by decide +kernel)

def box30251_15_gram62 : Tree 12 := .split 2 0x32102150 3 5 (-52354182665582) box30251_15_gram63 box30251_15_gram66
private theorem box30251_15_gram62_checked : box30251_15_gram62.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram60_right = true :=
  Tree.checkToFrom_split_eq box30251_15_gram62_run box30251_15_gram62_left_eq box30251_15_gram62_right_eq box30251_15_gram63_checked box30251_15_gram66_checked

def box30251_15_gram60 : Tree 12 := .split 0 0x0 0 5 (71921929329129) box30251_15_gram61 box30251_15_gram62
private theorem box30251_15_gram60_checked : box30251_15_gram60.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram59_left = true :=
  Tree.checkToFrom_split_eq box30251_15_gram60_run box30251_15_gram60_left_eq box30251_15_gram60_right_eq box30251_15_gram61_checked box30251_15_gram62_checked

private def box30251_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram59_right.bind (run row30251Orientation.signs 19 0x632032102163603221506130321031a5a132506161302130312032606032321031a5a120a073))).map Grid.toRows)
private def box30251_15_gram67_run0 : Option (Grid 12) := box30251_15_gram67_run0Rows.map Grid.ofRows
private theorem box30251_15_gram67_run0_eq : (box30251_15_gram59_right.bind (run row30251Orientation.signs 19 0x632032102163603221506130321031a5a132506161302130312032606032321031a5a120a073)) = box30251_15_gram67_run0 := by decide +kernel

private theorem box30251_15_gram67_run : box30251_15_gram59_right.bind (run row30251Orientation.signs 19 0x632032102163603221506130321031a5a132506161302130312032606032321031a5a120a073) = box30251_15_gram67_run0 :=
  box30251_15_gram67_run0_eq

def box30251_15_gram67 : Tree 12 := .close 19 0x632032102163603221506130321031a5a132506161302130312032606032321031a5a120a073
private theorem box30251_15_gram67_checked : box30251_15_gram67.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram59_right = true :=
  Tree.checkToFrom_close_eq box30251_15_gram67_run (by decide +kernel)

def box30251_15_gram59 : Tree 12 := .split 1 0x3180 3 10 (-74831993377562) box30251_15_gram60 box30251_15_gram67
private theorem box30251_15_gram59_checked : box30251_15_gram59.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram49_right = true :=
  Tree.checkToFrom_split_eq box30251_15_gram59_run box30251_15_gram59_left_eq box30251_15_gram59_right_eq box30251_15_gram60_checked box30251_15_gram67_checked

def box30251_15_gram49 : Tree 12 := .split 2 0xa0522150 3 5 (-74831993377562) box30251_15_gram50 box30251_15_gram59
private theorem box30251_15_gram49_checked : box30251_15_gram49.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram48_left = true :=
  Tree.checkToFrom_split_eq box30251_15_gram49_run box30251_15_gram49_left_eq box30251_15_gram49_right_eq box30251_15_gram50_checked box30251_15_gram59_checked

private def box30251_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram48_right.bind (run row30251Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30251_15_gram68_run0 : Option (Grid 12) := box30251_15_gram68_run0Rows.map Grid.ofRows
private theorem box30251_15_gram68_run0_eq : (box30251_15_gram48_right.bind (run row30251Orientation.signs 1 0x6052)) = box30251_15_gram68_run0 := by decide +kernel

private theorem box30251_15_gram68_run : box30251_15_gram48_right.bind (run row30251Orientation.signs 1 0x6052) = box30251_15_gram68_run0 :=
  box30251_15_gram68_run0_eq

private def box30251_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram68_run0 0 0 3 5 (-74831993377562) false).map Grid.toRows)
private def box30251_15_gram68_left : Option (Grid 12) := box30251_15_gram68_leftRows.map Grid.ofRows
private theorem box30251_15_gram68_left_eq : splitChild? row30251Orientation.signs box30251_15_gram68_run0 0 0 3 5 (-74831993377562) false = box30251_15_gram68_left := by decide +kernel

private def box30251_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram68_run0 0 0 3 5 (-74831993377562) true).map Grid.toRows)
private def box30251_15_gram68_right : Option (Grid 12) := box30251_15_gram68_rightRows.map Grid.ofRows
private theorem box30251_15_gram68_right_eq : splitChild? row30251Orientation.signs box30251_15_gram68_run0 0 0 3 5 (-74831993377562) true = box30251_15_gram68_right := by decide +kernel

private def box30251_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram68_left.bind (run row30251Orientation.signs 32 0xa673a360a630a320a673a0637681a051a620a320a120612071a57163a063a051215075307130a6203165a1825062a051215065206120a186826521535062a6527680326065206120a853a65361532153a05380536053))).map Grid.toRows)
private def box30251_15_gram69_run0 : Option (Grid 12) := box30251_15_gram69_run0Rows.map Grid.ofRows
private theorem box30251_15_gram69_run0_eq : (box30251_15_gram68_left.bind (run row30251Orientation.signs 32 0xa673a360a630a320a673a0637681a051a620a320a120612071a57163a063a051215075307130a6203165a1825062a051215065206120a186826521535062a6527680326065206120a853a65361532153a05380536053)) = box30251_15_gram69_run0 := by decide +kernel

private def box30251_15_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram69_run0.bind (run row30251Orientation.signs 11 0xa673a360a630a320a673a0637681a051a620a320a120))).map Grid.toRows)
private def box30251_15_gram69_run32 : Option (Grid 12) := box30251_15_gram69_run32Rows.map Grid.ofRows
private theorem box30251_15_gram69_run32_eq : (box30251_15_gram69_run0.bind (run row30251Orientation.signs 11 0xa673a360a630a320a673a0637681a051a620a320a120)) = box30251_15_gram69_run32 := by decide +kernel

private theorem box30251_15_gram69_run : box30251_15_gram68_left.bind (run row30251Orientation.signs 43 0xa673a360a630a320a673a0637681a051a620a320a120612071a57163a063a051215075307130a6203165a1825062a051215065206120a186826521535062a6527680326065206120a853a65361532153a05380536053) = box30251_15_gram69_run32 :=
  run_from_eq row30251Orientation.signs 32 11 0xa673a360a630a320a673a0637681a051a620a320a120612071a57163a063a051215075307130a6203165a1825062a051215065206120a186826521535062a6527680326065206120a853a65361532153a05380536053 box30251_15_gram69_run0_eq (box30251_15_gram69_run32_eq)

def box30251_15_gram69 : Tree 12 := .close 43 0xa673a360a630a320a673a0637681a051a620a320a120612071a57163a063a051215075307130a6203165a1825062a051215065206120a186826521535062a6527680326065206120a853a65361532153a05380536053
private theorem box30251_15_gram69_checked : box30251_15_gram69.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram68_left = true :=
  Tree.checkToFrom_close_eq box30251_15_gram69_run (by decide +kernel)

private def box30251_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram68_right.bind (run row30251Orientation.signs 1 0x6053))).map Grid.toRows)
private def box30251_15_gram70_run0 : Option (Grid 12) := box30251_15_gram70_run0Rows.map Grid.ofRows
private theorem box30251_15_gram70_run0_eq : (box30251_15_gram68_right.bind (run row30251Orientation.signs 1 0x6053)) = box30251_15_gram70_run0 := by decide +kernel

private theorem box30251_15_gram70_run : box30251_15_gram68_right.bind (run row30251Orientation.signs 1 0x6053) = box30251_15_gram70_run0 :=
  box30251_15_gram70_run0_eq

private def box30251_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram70_run0 0 0 3 10 (-74831993377562) false).map Grid.toRows)
private def box30251_15_gram70_left : Option (Grid 12) := box30251_15_gram70_leftRows.map Grid.ofRows
private theorem box30251_15_gram70_left_eq : splitChild? row30251Orientation.signs box30251_15_gram70_run0 0 0 3 10 (-74831993377562) false = box30251_15_gram70_left := by decide +kernel

private def box30251_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram70_run0 0 0 3 10 (-74831993377562) true).map Grid.toRows)
private def box30251_15_gram70_right : Option (Grid 12) := box30251_15_gram70_rightRows.map Grid.ofRows
private theorem box30251_15_gram70_right_eq : splitChild? row30251Orientation.signs box30251_15_gram70_run0 0 0 3 10 (-74831993377562) true = box30251_15_gram70_right := by decide +kernel

private def box30251_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram70_left.bind (run row30251Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box30251_15_gram71_run0 : Option (Grid 12) := box30251_15_gram71_run0Rows.map Grid.ofRows
private theorem box30251_15_gram71_run0_eq : (box30251_15_gram70_left.bind (run row30251Orientation.signs 1 0x75a3)) = box30251_15_gram71_run0 := by decide +kernel

private theorem box30251_15_gram71_run : box30251_15_gram70_left.bind (run row30251Orientation.signs 1 0x75a3) = box30251_15_gram71_run0 :=
  box30251_15_gram71_run0_eq

private def box30251_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram71_run0 0 0 0 5 (156013044080183) false).map Grid.toRows)
private def box30251_15_gram71_left : Option (Grid 12) := box30251_15_gram71_leftRows.map Grid.ofRows
private theorem box30251_15_gram71_left_eq : splitChild? row30251Orientation.signs box30251_15_gram71_run0 0 0 0 5 (156013044080183) false = box30251_15_gram71_left := by decide +kernel

private def box30251_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram71_run0 0 0 0 5 (156013044080183) true).map Grid.toRows)
private def box30251_15_gram71_right : Option (Grid 12) := box30251_15_gram71_rightRows.map Grid.ofRows
private theorem box30251_15_gram71_right_eq : splitChild? row30251Orientation.signs box30251_15_gram71_run0 0 0 0 5 (156013044080183) true = box30251_15_gram71_right := by decide +kernel

private theorem box30251_15_gram72_run : box30251_15_gram71_left.bind (run row30251Orientation.signs 0 0x0) = box30251_15_gram71_left :=
  run_from_zero row30251Orientation.signs 0 box30251_15_gram71_left

private def box30251_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram71_left 0 0 3 5 (-52354182665582) false).map Grid.toRows)
private def box30251_15_gram72_left : Option (Grid 12) := box30251_15_gram72_leftRows.map Grid.ofRows
private theorem box30251_15_gram72_left_eq : splitChild? row30251Orientation.signs box30251_15_gram71_left 0 0 3 5 (-52354182665582) false = box30251_15_gram72_left := by decide +kernel

private def box30251_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram71_left 0 0 3 5 (-52354182665582) true).map Grid.toRows)
private def box30251_15_gram72_right : Option (Grid 12) := box30251_15_gram72_rightRows.map Grid.ofRows
private theorem box30251_15_gram72_right_eq : splitChild? row30251Orientation.signs box30251_15_gram71_left 0 0 3 5 (-52354182665582) true = box30251_15_gram72_right := by decide +kernel

private def box30251_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram72_left.bind (run row30251Orientation.signs 14 0xa0838063a0626052a051a6736573a182768075a3a853875380536053))).map Grid.toRows)
private def box30251_15_gram73_run0 : Option (Grid 12) := box30251_15_gram73_run0Rows.map Grid.ofRows
private theorem box30251_15_gram73_run0_eq : (box30251_15_gram72_left.bind (run row30251Orientation.signs 14 0xa0838063a0626052a051a6736573a182768075a3a853875380536053)) = box30251_15_gram73_run0 := by decide +kernel

private theorem box30251_15_gram73_run : box30251_15_gram72_left.bind (run row30251Orientation.signs 14 0xa0838063a0626052a051a6736573a182768075a3a853875380536053) = box30251_15_gram73_run0 :=
  box30251_15_gram73_run0_eq

def box30251_15_gram73 : Tree 12 := .close 14 0xa0838063a0626052a051a6736573a182768075a3a853875380536053
private theorem box30251_15_gram73_checked : box30251_15_gram73.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram72_left = true :=
  Tree.checkToFrom_close_eq box30251_15_gram73_run (by decide +kernel)

private def box30251_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram72_right.bind (run row30251Orientation.signs 16 0xa630a620a0838063a0626052a051a184a673657376b884a575a3a85387538053))).map Grid.toRows)
private def box30251_15_gram74_run0 : Option (Grid 12) := box30251_15_gram74_run0Rows.map Grid.ofRows
private theorem box30251_15_gram74_run0_eq : (box30251_15_gram72_right.bind (run row30251Orientation.signs 16 0xa630a620a0838063a0626052a051a184a673657376b884a575a3a85387538053)) = box30251_15_gram74_run0 := by decide +kernel

private theorem box30251_15_gram74_run : box30251_15_gram72_right.bind (run row30251Orientation.signs 16 0xa630a620a0838063a0626052a051a184a673657376b884a575a3a85387538053) = box30251_15_gram74_run0 :=
  box30251_15_gram74_run0_eq

def box30251_15_gram74 : Tree 12 := .close 16 0xa630a620a0838063a0626052a051a184a673657376b884a575a3a85387538053
private theorem box30251_15_gram74_checked : box30251_15_gram74.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram72_right = true :=
  Tree.checkToFrom_close_eq box30251_15_gram74_run (by decide +kernel)

def box30251_15_gram72 : Tree 12 := .split 0 0x0 3 5 (-52354182665582) box30251_15_gram73 box30251_15_gram74
private theorem box30251_15_gram72_checked : box30251_15_gram72.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram71_left = true :=
  Tree.checkToFrom_split_eq box30251_15_gram72_run box30251_15_gram72_left_eq box30251_15_gram72_right_eq box30251_15_gram73_checked box30251_15_gram74_checked

private def box30251_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram71_right.bind (run row30251Orientation.signs 3 0x108580636052))).map Grid.toRows)
private def box30251_15_gram75_run0 : Option (Grid 12) := box30251_15_gram75_run0Rows.map Grid.ofRows
private theorem box30251_15_gram75_run0_eq : (box30251_15_gram71_right.bind (run row30251Orientation.signs 3 0x108580636052)) = box30251_15_gram75_run0 := by decide +kernel

private theorem box30251_15_gram75_run : box30251_15_gram71_right.bind (run row30251Orientation.signs 3 0x108580636052) = box30251_15_gram75_run0 :=
  box30251_15_gram75_run0_eq

def box30251_15_gram75 : Tree 12 := .close 3 0x108580636052
private theorem box30251_15_gram75_checked : box30251_15_gram75.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box30251_15_gram75_run (by decide +kernel)

def box30251_15_gram71 : Tree 12 := .split 1 0x75a3 0 5 (156013044080183) box30251_15_gram72 box30251_15_gram75
private theorem box30251_15_gram71_checked : box30251_15_gram71.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram70_left = true :=
  Tree.checkToFrom_split_eq box30251_15_gram71_run box30251_15_gram71_left_eq box30251_15_gram71_right_eq box30251_15_gram72_checked box30251_15_gram75_checked

private def box30251_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram70_right.bind (run row30251Orientation.signs 2 0xa673a853))).map Grid.toRows)
private def box30251_15_gram76_run0 : Option (Grid 12) := box30251_15_gram76_run0Rows.map Grid.ofRows
private theorem box30251_15_gram76_run0_eq : (box30251_15_gram70_right.bind (run row30251Orientation.signs 2 0xa673a853)) = box30251_15_gram76_run0 := by decide +kernel

private theorem box30251_15_gram76_run : box30251_15_gram70_right.bind (run row30251Orientation.signs 2 0xa673a853) = box30251_15_gram76_run0 :=
  box30251_15_gram76_run0_eq

private def box30251_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram76_run0 0 0 0 5 (156013044080183) false).map Grid.toRows)
private def box30251_15_gram76_left : Option (Grid 12) := box30251_15_gram76_leftRows.map Grid.ofRows
private theorem box30251_15_gram76_left_eq : splitChild? row30251Orientation.signs box30251_15_gram76_run0 0 0 0 5 (156013044080183) false = box30251_15_gram76_left := by decide +kernel

private def box30251_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram76_run0 0 0 0 5 (156013044080183) true).map Grid.toRows)
private def box30251_15_gram76_right : Option (Grid 12) := box30251_15_gram76_rightRows.map Grid.ofRows
private theorem box30251_15_gram76_right_eq : splitChild? row30251Orientation.signs box30251_15_gram76_run0 0 0 0 5 (156013044080183) true = box30251_15_gram76_right := by decide +kernel

private def box30251_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram76_left.bind (run row30251Orientation.signs 4 0xa0516120a1822150))).map Grid.toRows)
private def box30251_15_gram77_run0 : Option (Grid 12) := box30251_15_gram77_run0Rows.map Grid.ofRows
private theorem box30251_15_gram77_run0_eq : (box30251_15_gram76_left.bind (run row30251Orientation.signs 4 0xa0516120a1822150)) = box30251_15_gram77_run0 := by decide +kernel

private theorem box30251_15_gram77_run : box30251_15_gram76_left.bind (run row30251Orientation.signs 4 0xa0516120a1822150) = box30251_15_gram77_run0 :=
  box30251_15_gram77_run0_eq

private def box30251_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram77_run0 0 0 3 5 (-52354182665582) false).map Grid.toRows)
private def box30251_15_gram77_left : Option (Grid 12) := box30251_15_gram77_leftRows.map Grid.ofRows
private theorem box30251_15_gram77_left_eq : splitChild? row30251Orientation.signs box30251_15_gram77_run0 0 0 3 5 (-52354182665582) false = box30251_15_gram77_left := by decide +kernel

private def box30251_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_15_gram77_run0 0 0 3 5 (-52354182665582) true).map Grid.toRows)
private def box30251_15_gram77_right : Option (Grid 12) := box30251_15_gram77_rightRows.map Grid.ofRows
private theorem box30251_15_gram77_right_eq : splitChild? row30251Orientation.signs box30251_15_gram77_run0 0 0 3 5 (-52354182665582) true = box30251_15_gram77_right := by decide +kernel

private def box30251_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram77_left.bind (run row30251Orientation.signs 22 0x6032326132a06130321031a5a2858265a063a182a652a05131806520a18682a580a5a853a6536153a0536053))).map Grid.toRows)
private def box30251_15_gram78_run0 : Option (Grid 12) := box30251_15_gram78_run0Rows.map Grid.ofRows
private theorem box30251_15_gram78_run0_eq : (box30251_15_gram77_left.bind (run row30251Orientation.signs 22 0x6032326132a06130321031a5a2858265a063a182a652a05131806520a18682a580a5a853a6536153a0536053)) = box30251_15_gram78_run0 := by decide +kernel

private theorem box30251_15_gram78_run : box30251_15_gram77_left.bind (run row30251Orientation.signs 22 0x6032326132a06130321031a5a2858265a063a182a652a05131806520a18682a580a5a853a6536153a0536053) = box30251_15_gram78_run0 :=
  box30251_15_gram78_run0_eq

def box30251_15_gram78 : Tree 12 := .close 22 0x6032326132a06130321031a5a2858265a063a182a652a05131806520a18682a580a5a853a6536153a0536053
private theorem box30251_15_gram78_checked : box30251_15_gram78.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram77_left = true :=
  Tree.checkToFrom_close_eq box30251_15_gram78_run (by decide +kernel)

private def box30251_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram77_right.bind (run row30251Orientation.signs 25 0x6320321031a52185826560a3a163a6536153a652a051863165318130613031a5a132603232a03180321031a5a083a8538053))).map Grid.toRows)
private def box30251_15_gram79_run0 : Option (Grid 12) := box30251_15_gram79_run0Rows.map Grid.ofRows
private theorem box30251_15_gram79_run0_eq : (box30251_15_gram77_right.bind (run row30251Orientation.signs 25 0x6320321031a52185826560a3a163a6536153a652a051863165318130613031a5a132603232a03180321031a5a083a8538053)) = box30251_15_gram79_run0 := by decide +kernel

private theorem box30251_15_gram79_run : box30251_15_gram77_right.bind (run row30251Orientation.signs 25 0x6320321031a52185826560a3a163a6536153a652a051863165318130613031a5a132603232a03180321031a5a083a8538053) = box30251_15_gram79_run0 :=
  box30251_15_gram79_run0_eq

def box30251_15_gram79 : Tree 12 := .close 25 0x6320321031a52185826560a3a163a6536153a652a051863165318130613031a5a132603232a03180321031a5a083a8538053
private theorem box30251_15_gram79_checked : box30251_15_gram79.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram77_right = true :=
  Tree.checkToFrom_close_eq box30251_15_gram79_run (by decide +kernel)

def box30251_15_gram77 : Tree 12 := .split 4 0xa0516120a1822150 3 5 (-52354182665582) box30251_15_gram78 box30251_15_gram79
private theorem box30251_15_gram77_checked : box30251_15_gram77.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram76_left = true :=
  Tree.checkToFrom_split_eq box30251_15_gram77_run box30251_15_gram77_left_eq box30251_15_gram77_right_eq box30251_15_gram78_checked box30251_15_gram79_checked

private def box30251_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_15_gram76_right.bind (run row30251Orientation.signs 3 0x108580636052))).map Grid.toRows)
private def box30251_15_gram80_run0 : Option (Grid 12) := box30251_15_gram80_run0Rows.map Grid.ofRows
private theorem box30251_15_gram80_run0_eq : (box30251_15_gram76_right.bind (run row30251Orientation.signs 3 0x108580636052)) = box30251_15_gram80_run0 := by decide +kernel

private theorem box30251_15_gram80_run : box30251_15_gram76_right.bind (run row30251Orientation.signs 3 0x108580636052) = box30251_15_gram80_run0 :=
  box30251_15_gram80_run0_eq

def box30251_15_gram80 : Tree 12 := .close 3 0x108580636052
private theorem box30251_15_gram80_checked : box30251_15_gram80.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram76_right = true :=
  Tree.checkToFrom_close_eq box30251_15_gram80_run (by decide +kernel)

def box30251_15_gram76 : Tree 12 := .split 2 0xa673a853 0 5 (156013044080183) box30251_15_gram77 box30251_15_gram80
private theorem box30251_15_gram76_checked : box30251_15_gram76.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram70_right = true :=
  Tree.checkToFrom_split_eq box30251_15_gram76_run box30251_15_gram76_left_eq box30251_15_gram76_right_eq box30251_15_gram77_checked box30251_15_gram80_checked

def box30251_15_gram70 : Tree 12 := .split 1 0x6053 3 10 (-74831993377562) box30251_15_gram71 box30251_15_gram76
private theorem box30251_15_gram70_checked : box30251_15_gram70.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram68_right = true :=
  Tree.checkToFrom_split_eq box30251_15_gram70_run box30251_15_gram70_left_eq box30251_15_gram70_right_eq box30251_15_gram71_checked box30251_15_gram76_checked

def box30251_15_gram68 : Tree 12 := .split 1 0x6052 3 5 (-74831993377562) box30251_15_gram69 box30251_15_gram70
private theorem box30251_15_gram68_checked : box30251_15_gram68.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram48_right = true :=
  Tree.checkToFrom_split_eq box30251_15_gram68_run box30251_15_gram68_left_eq box30251_15_gram68_right_eq box30251_15_gram69_checked box30251_15_gram70_checked

def box30251_15_gram48 : Tree 12 := .split 0 0x0 0 5 (113967486704656) box30251_15_gram49 box30251_15_gram68
private theorem box30251_15_gram48_checked : box30251_15_gram48.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box30251_15_gram48_run box30251_15_gram48_left_eq box30251_15_gram48_right_eq box30251_15_gram49_checked box30251_15_gram68_checked

def box30251_15_gram4 : Tree 12 := .split 0 0x0 3 10 (-119787614801521) box30251_15_gram5 box30251_15_gram48
private theorem box30251_15_gram4_checked : box30251_15_gram4.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box30251_15_gram4_run box30251_15_gram4_left_eq box30251_15_gram4_right_eq box30251_15_gram5_checked box30251_15_gram48_checked

def box30251_15_gram0 : Tree 12 := .split 6 0x8265a6526582826565825081 3 5 (-119787614801521) box30251_15_gram1 box30251_15_gram4
private theorem box30251_15_gram0_checked : box30251_15_gram0.checkToFrom row30251Orientation.signs (fun _ => false) box30251_15_start = true :=
  Tree.checkToFrom_split_eq box30251_15_gram0_run box30251_15_gram0_left_eq box30251_15_gram0_right_eq box30251_15_gram1_checked box30251_15_gram4_checked

def box30251_15 : CoherenceTree 12 := .box box30251_15_gram0

theorem box30251_15_checked : box30251_15.withAngles row30251Pattern row30251Orientation.signs row30251Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30251Pattern) (s := row30251Orientation.signs) (cuts := row30251Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30251_15_gram0)
    box30251_15_start_eq box30251_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
