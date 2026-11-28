module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17606 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17606_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17606Pattern row17606Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box17606_6_start : Option (Grid 12) := box17606_6_startRows.map Grid.ofRows
private theorem box17606_6_start_eq : (some (angleStart row17606Pattern row17606Cuts (206004498580110, 206373934487043))) = box17606_6_start := by decide +kernel

private def box17606_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_start.bind (run row17606Orientation.signs 1 0x2130))).map Grid.toRows)
private def box17606_6_gram0_run0 : Option (Grid 12) := box17606_6_gram0_run0Rows.map Grid.ofRows
private theorem box17606_6_gram0_run0_eq : (box17606_6_start.bind (run row17606Orientation.signs 1 0x2130)) = box17606_6_gram0_run0 := by decide +kernel

private theorem box17606_6_gram0_run : box17606_6_start.bind (run row17606Orientation.signs 1 0x2130) = box17606_6_gram0_run0 :=
  box17606_6_gram0_run0_eq

private def box17606_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_6_gram0_run0 0 0 0 5 (115447380884958) false).map Grid.toRows)
private def box17606_6_gram0_left : Option (Grid 12) := box17606_6_gram0_leftRows.map Grid.ofRows
private theorem box17606_6_gram0_left_eq : splitChild? row17606Orientation.signs box17606_6_gram0_run0 0 0 0 5 (115447380884958) false = box17606_6_gram0_left := by decide +kernel

private def box17606_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_6_gram0_run0 0 0 0 5 (115447380884958) true).map Grid.toRows)
private def box17606_6_gram0_right : Option (Grid 12) := box17606_6_gram0_rightRows.map Grid.ofRows
private theorem box17606_6_gram0_right_eq : splitChild? row17606Orientation.signs box17606_6_gram0_run0 0 0 0 5 (115447380884958) true = box17606_6_gram0_right := by decide +kernel

private theorem box17606_6_gram1_run : box17606_6_gram0_left.bind (run row17606Orientation.signs 0 0x0) = box17606_6_gram0_left :=
  run_from_zero row17606Orientation.signs 0 box17606_6_gram0_left

private def box17606_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_6_gram0_left 0 0 1 5 (115447380884958) false).map Grid.toRows)
private def box17606_6_gram1_left : Option (Grid 12) := box17606_6_gram1_leftRows.map Grid.ofRows
private theorem box17606_6_gram1_left_eq : splitChild? row17606Orientation.signs box17606_6_gram0_left 0 0 1 5 (115447380884958) false = box17606_6_gram1_left := by decide +kernel

private def box17606_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_6_gram0_left 0 0 1 5 (115447380884958) true).map Grid.toRows)
private def box17606_6_gram1_right : Option (Grid 12) := box17606_6_gram1_rightRows.map Grid.ofRows
private theorem box17606_6_gram1_right_eq : splitChild? row17606Orientation.signs box17606_6_gram0_left 0 0 1 5 (115447380884958) true = box17606_6_gram1_right := by decide +kernel

private theorem box17606_6_gram2_run : box17606_6_gram1_left.bind (run row17606Orientation.signs 0 0x0) = box17606_6_gram1_left :=
  run_from_zero row17606Orientation.signs 0 box17606_6_gram1_left

private def box17606_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_6_gram1_left 0 0 0 5 (69984104083915) false).map Grid.toRows)
private def box17606_6_gram2_left : Option (Grid 12) := box17606_6_gram2_leftRows.map Grid.ofRows
private theorem box17606_6_gram2_left_eq : splitChild? row17606Orientation.signs box17606_6_gram1_left 0 0 0 5 (69984104083915) false = box17606_6_gram2_left := by decide +kernel

private def box17606_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_6_gram1_left 0 0 0 5 (69984104083915) true).map Grid.toRows)
private def box17606_6_gram2_right : Option (Grid 12) := box17606_6_gram2_rightRows.map Grid.ofRows
private theorem box17606_6_gram2_right_eq : splitChild? row17606Orientation.signs box17606_6_gram1_left 0 0 0 5 (69984104083915) true = box17606_6_gram2_right := by decide +kernel

private def box17606_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram2_left.bind (run row17606Orientation.signs 12 0x9085985385b1852195602130321082b12130321021505310))).map Grid.toRows)
private def box17606_6_gram3_run0 : Option (Grid 12) := box17606_6_gram3_run0Rows.map Grid.ofRows
private theorem box17606_6_gram3_run0_eq : (box17606_6_gram2_left.bind (run row17606Orientation.signs 12 0x9085985385b1852195602130321082b12130321021505310)) = box17606_6_gram3_run0 := by decide +kernel

private theorem box17606_6_gram3_run : box17606_6_gram2_left.bind (run row17606Orientation.signs 12 0x9085985385b1852195602130321082b12130321021505310) = box17606_6_gram3_run0 :=
  box17606_6_gram3_run0_eq

def box17606_6_gram3 : Tree 12 := .close 12 0x9085985385b1852195602130321082b12130321021505310
private theorem box17606_6_gram3_checked : box17606_6_gram3.checkToFrom row17606Orientation.signs (fun _ => false) box17606_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box17606_6_gram3_run (by decide +kernel)

private def box17606_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram2_right.bind (run row17606Orientation.signs 14 0x705275b1b78171959175715071307095975097a59560956292606052))).map Grid.toRows)
private def box17606_6_gram4_run0 : Option (Grid 12) := box17606_6_gram4_run0Rows.map Grid.ofRows
private theorem box17606_6_gram4_run0_eq : (box17606_6_gram2_right.bind (run row17606Orientation.signs 14 0x705275b1b78171959175715071307095975097a59560956292606052)) = box17606_6_gram4_run0 := by decide +kernel

private theorem box17606_6_gram4_run : box17606_6_gram2_right.bind (run row17606Orientation.signs 14 0x705275b1b78171959175715071307095975097a59560956292606052) = box17606_6_gram4_run0 :=
  box17606_6_gram4_run0_eq

def box17606_6_gram4 : Tree 12 := .close 14 0x705275b1b78171959175715071307095975097a59560956292606052
private theorem box17606_6_gram4_checked : box17606_6_gram4.checkToFrom row17606Orientation.signs (fun _ => false) box17606_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box17606_6_gram4_run (by decide +kernel)

def box17606_6_gram2 : Tree 12 := .split 0 0x0 0 5 (69984104083915) box17606_6_gram3 box17606_6_gram4
private theorem box17606_6_gram2_checked : box17606_6_gram2.checkToFrom row17606Orientation.signs (fun _ => false) box17606_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box17606_6_gram2_run box17606_6_gram2_left_eq box17606_6_gram2_right_eq box17606_6_gram3_checked box17606_6_gram4_checked

private def box17606_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram1_right.bind (run row17606Orientation.signs 32 0x21303210b054b08380b14051b32150212150213051203210b154b054b0835021215021305120321050212150213051203210803282b14051b32150212150213051203210b15450212150213051203210502121502130512032105021213051203210213032102150))).map Grid.toRows)
private def box17606_6_gram5_run0 : Option (Grid 12) := box17606_6_gram5_run0Rows.map Grid.ofRows
private theorem box17606_6_gram5_run0_eq : (box17606_6_gram1_right.bind (run row17606Orientation.signs 32 0x21303210b054b08380b14051b32150212150213051203210b154b054b0835021215021305120321050212150213051203210803282b14051b32150212150213051203210b15450212150213051203210502121502130512032105021213051203210213032102150)) = box17606_6_gram5_run0 := by decide +kernel

private def box17606_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram5_run0.bind (run row17606Orientation.signs 20 0x21303210b054b08380b14051b32150212150213051203210b154b054b08350212150213051203210))).map Grid.toRows)
private def box17606_6_gram5_run32 : Option (Grid 12) := box17606_6_gram5_run32Rows.map Grid.ofRows
private theorem box17606_6_gram5_run32_eq : (box17606_6_gram5_run0.bind (run row17606Orientation.signs 20 0x21303210b054b08380b14051b32150212150213051203210b154b054b08350212150213051203210)) = box17606_6_gram5_run32 := by decide +kernel

private theorem box17606_6_gram5_run : box17606_6_gram1_right.bind (run row17606Orientation.signs 52 0x21303210b054b08380b14051b32150212150213051203210b154b054b0835021215021305120321050212150213051203210803282b14051b32150212150213051203210b15450212150213051203210502121502130512032105021213051203210213032102150) = box17606_6_gram5_run32 :=
  run_from_eq row17606Orientation.signs 32 20 0x21303210b054b08380b14051b32150212150213051203210b154b054b0835021215021305120321050212150213051203210803282b14051b32150212150213051203210b15450212150213051203210502121502130512032105021213051203210213032102150 box17606_6_gram5_run0_eq (box17606_6_gram5_run32_eq)

private def box17606_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_6_gram5_run32 0 0 0 5 (78432164974685) false).map Grid.toRows)
private def box17606_6_gram5_left : Option (Grid 12) := box17606_6_gram5_leftRows.map Grid.ofRows
private theorem box17606_6_gram5_left_eq : splitChild? row17606Orientation.signs box17606_6_gram5_run32 0 0 0 5 (78432164974685) false = box17606_6_gram5_left := by decide +kernel

private def box17606_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_6_gram5_run32 0 0 0 5 (78432164974685) true).map Grid.toRows)
private def box17606_6_gram5_right : Option (Grid 12) := box17606_6_gram5_rightRows.map Grid.ofRows
private theorem box17606_6_gram5_right_eq : splitChild? row17606Orientation.signs box17606_6_gram5_run32 0 0 0 5 (78432164974685) true = box17606_6_gram5_right := by decide +kernel

private def box17606_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram5_left.bind (run row17606Orientation.signs 11 0x50838072705285b1853185215321b150215053205120))).map Grid.toRows)
private def box17606_6_gram6_run0 : Option (Grid 12) := box17606_6_gram6_run0Rows.map Grid.ofRows
private theorem box17606_6_gram6_run0_eq : (box17606_6_gram5_left.bind (run row17606Orientation.signs 11 0x50838072705285b1853185215321b150215053205120)) = box17606_6_gram6_run0 := by decide +kernel

private theorem box17606_6_gram6_run : box17606_6_gram5_left.bind (run row17606Orientation.signs 11 0x50838072705285b1853185215321b150215053205120) = box17606_6_gram6_run0 :=
  box17606_6_gram6_run0_eq

def box17606_6_gram6 : Tree 12 := .close 11 0x50838072705285b1853185215321b150215053205120
private theorem box17606_6_gram6_checked : box17606_6_gram6.checkToFrom row17606Orientation.signs (fun _ => false) box17606_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box17606_6_gram6_run (by decide +kernel)

private def box17606_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram5_right.bind (run row17606Orientation.signs 31 0x8297928797a58295985385b182b1923185218590759097509150213053205120321097a592659853853295609540213053203210605282b1946021505310))).map Grid.toRows)
private def box17606_6_gram7_run0 : Option (Grid 12) := box17606_6_gram7_run0Rows.map Grid.ofRows
private theorem box17606_6_gram7_run0_eq : (box17606_6_gram5_right.bind (run row17606Orientation.signs 31 0x8297928797a58295985385b182b1923185218590759097509150213053205120321097a592659853853295609540213053203210605282b1946021505310)) = box17606_6_gram7_run0 := by decide +kernel

private theorem box17606_6_gram7_run : box17606_6_gram5_right.bind (run row17606Orientation.signs 31 0x8297928797a58295985385b182b1923185218590759097509150213053205120321097a592659853853295609540213053203210605282b1946021505310) = box17606_6_gram7_run0 :=
  box17606_6_gram7_run0_eq

def box17606_6_gram7 : Tree 12 := .close 31 0x8297928797a58295985385b182b1923185218590759097509150213053205120321097a592659853853295609540213053203210605282b1946021505310
private theorem box17606_6_gram7_checked : box17606_6_gram7.checkToFrom row17606Orientation.signs (fun _ => false) box17606_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box17606_6_gram7_run (by decide +kernel)

def box17606_6_gram5 : Tree 12 := .split 52 0x21303210b054b08380b14051b32150212150213051203210b154b054b0835021215021305120321050212150213051203210803282b14051b32150212150213051203210b15450212150213051203210502121502130512032105021213051203210213032102150 0 5 (78432164974685) box17606_6_gram6 box17606_6_gram7
private theorem box17606_6_gram5_checked : box17606_6_gram5.checkToFrom row17606Orientation.signs (fun _ => false) box17606_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box17606_6_gram5_run box17606_6_gram5_left_eq box17606_6_gram5_right_eq box17606_6_gram6_checked box17606_6_gram7_checked

def box17606_6_gram1 : Tree 12 := .split 0 0x0 1 5 (115447380884958) box17606_6_gram2 box17606_6_gram5
private theorem box17606_6_gram1_checked : box17606_6_gram1.checkToFrom row17606Orientation.signs (fun _ => false) box17606_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box17606_6_gram1_run box17606_6_gram1_left_eq box17606_6_gram1_right_eq box17606_6_gram2_checked box17606_6_gram5_checked

private theorem box17606_6_gram8_run : box17606_6_gram0_right.bind (run row17606Orientation.signs 0 0x0) = box17606_6_gram0_right :=
  run_from_zero row17606Orientation.signs 0 box17606_6_gram0_right

private def box17606_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_6_gram0_right 0 0 1 5 (115447380884958) false).map Grid.toRows)
private def box17606_6_gram8_left : Option (Grid 12) := box17606_6_gram8_leftRows.map Grid.ofRows
private theorem box17606_6_gram8_left_eq : splitChild? row17606Orientation.signs box17606_6_gram0_right 0 0 1 5 (115447380884958) false = box17606_6_gram8_left := by decide +kernel

private def box17606_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_6_gram0_right 0 0 1 5 (115447380884958) true).map Grid.toRows)
private def box17606_6_gram8_right : Option (Grid 12) := box17606_6_gram8_rightRows.map Grid.ofRows
private theorem box17606_6_gram8_right_eq : splitChild? row17606Orientation.signs box17606_6_gram0_right 0 0 1 5 (115447380884958) true = box17606_6_gram8_right := by decide +kernel

private def box17606_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram8_left.bind (run row17606Orientation.signs 12 0x504140314310403143104031431040314310403143104051))).map Grid.toRows)
private def box17606_6_gram9_run0 : Option (Grid 12) := box17606_6_gram9_run0Rows.map Grid.ofRows
private theorem box17606_6_gram9_run0_eq : (box17606_6_gram8_left.bind (run row17606Orientation.signs 12 0x504140314310403143104031431040314310403143104051)) = box17606_6_gram9_run0 := by decide +kernel

private theorem box17606_6_gram9_run : box17606_6_gram8_left.bind (run row17606Orientation.signs 12 0x504140314310403143104031431040314310403143104051) = box17606_6_gram9_run0 :=
  box17606_6_gram9_run0_eq

private def box17606_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_6_gram9_run0 0 0 1 5 (69984104083915) false).map Grid.toRows)
private def box17606_6_gram9_left : Option (Grid 12) := box17606_6_gram9_leftRows.map Grid.ofRows
private theorem box17606_6_gram9_left_eq : splitChild? row17606Orientation.signs box17606_6_gram9_run0 0 0 1 5 (69984104083915) false = box17606_6_gram9_left := by decide +kernel

private def box17606_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_6_gram9_run0 0 0 1 5 (69984104083915) true).map Grid.toRows)
private def box17606_6_gram9_right : Option (Grid 12) := box17606_6_gram9_rightRows.map Grid.ofRows
private theorem box17606_6_gram9_right_eq : splitChild? row17606Orientation.signs box17606_6_gram9_run0 0 0 1 5 (69984104083915) true = box17606_6_gram9_right := by decide +kernel

private def box17606_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram9_left.bind (run row17606Orientation.signs 6 0x946094304310605240515041))).map Grid.toRows)
private def box17606_6_gram10_run0 : Option (Grid 12) := box17606_6_gram10_run0Rows.map Grid.ofRows
private theorem box17606_6_gram10_run0_eq : (box17606_6_gram9_left.bind (run row17606Orientation.signs 6 0x946094304310605240515041)) = box17606_6_gram10_run0 := by decide +kernel

private theorem box17606_6_gram10_run : box17606_6_gram9_left.bind (run row17606Orientation.signs 6 0x946094304310605240515041) = box17606_6_gram10_run0 :=
  box17606_6_gram10_run0_eq

def box17606_6_gram10 : Tree 12 := .close 6 0x946094304310605240515041
private theorem box17606_6_gram10_checked : box17606_6_gram10.checkToFrom row17606Orientation.signs (fun _ => false) box17606_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box17606_6_gram10_run (by decide +kernel)

private def box17606_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram9_right.bind (run row17606Orientation.signs 32 0x71a5a185718551a4a154a562a65285b1a690a28781a5605282b1a851a0415041403121504310a185a87585b1504140318521215071204310b15482b140515041403121504310))).map Grid.toRows)
private def box17606_6_gram11_run0 : Option (Grid 12) := box17606_6_gram11_run0Rows.map Grid.ofRows
private theorem box17606_6_gram11_run0_eq : (box17606_6_gram9_right.bind (run row17606Orientation.signs 32 0x71a5a185718551a4a154a562a65285b1a690a28781a5605282b1a851a0415041403121504310a185a87585b1504140318521215071204310b15482b140515041403121504310)) = box17606_6_gram11_run0 := by decide +kernel

private def box17606_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram11_run0.bind (run row17606Orientation.signs 3 0x71a5a1857185))).map Grid.toRows)
private def box17606_6_gram11_run32 : Option (Grid 12) := box17606_6_gram11_run32Rows.map Grid.ofRows
private theorem box17606_6_gram11_run32_eq : (box17606_6_gram11_run0.bind (run row17606Orientation.signs 3 0x71a5a1857185)) = box17606_6_gram11_run32 := by decide +kernel

private theorem box17606_6_gram11_run : box17606_6_gram9_right.bind (run row17606Orientation.signs 35 0x71a5a185718551a4a154a562a65285b1a690a28781a5605282b1a851a0415041403121504310a185a87585b1504140318521215071204310b15482b140515041403121504310) = box17606_6_gram11_run32 :=
  run_from_eq row17606Orientation.signs 32 3 0x71a5a185718551a4a154a562a65285b1a690a28781a5605282b1a851a0415041403121504310a185a87585b1504140318521215071204310b15482b140515041403121504310 box17606_6_gram11_run0_eq (box17606_6_gram11_run32_eq)

def box17606_6_gram11 : Tree 12 := .close 35 0x71a5a185718551a4a154a562a65285b1a690a28781a5605282b1a851a0415041403121504310a185a87585b1504140318521215071204310b15482b140515041403121504310
private theorem box17606_6_gram11_checked : box17606_6_gram11.checkToFrom row17606Orientation.signs (fun _ => false) box17606_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box17606_6_gram11_run (by decide +kernel)

def box17606_6_gram9 : Tree 12 := .split 12 0x504140314310403143104031431040314310403143104051 1 5 (69984104083915) box17606_6_gram10 box17606_6_gram11
private theorem box17606_6_gram9_checked : box17606_6_gram9.checkToFrom row17606Orientation.signs (fun _ => false) box17606_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box17606_6_gram9_run box17606_6_gram9_left_eq box17606_6_gram9_right_eq box17606_6_gram10_checked box17606_6_gram11_checked

private theorem box17606_6_gram12_run : box17606_6_gram8_right.bind (run row17606Orientation.signs 0 0x0) = box17606_6_gram8_right :=
  run_from_zero row17606Orientation.signs 0 box17606_6_gram8_right

private def box17606_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_6_gram8_right 0 0 0 5 (160910657686000) false).map Grid.toRows)
private def box17606_6_gram12_left : Option (Grid 12) := box17606_6_gram12_leftRows.map Grid.ofRows
private theorem box17606_6_gram12_left_eq : splitChild? row17606Orientation.signs box17606_6_gram8_right 0 0 0 5 (160910657686000) false = box17606_6_gram12_left := by decide +kernel

private def box17606_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_6_gram8_right 0 0 0 5 (160910657686000) true).map Grid.toRows)
private def box17606_6_gram12_right : Option (Grid 12) := box17606_6_gram12_rightRows.map Grid.ofRows
private theorem box17606_6_gram12_right_eq : splitChild? row17606Orientation.signs box17606_6_gram8_right 0 0 0 5 (160910657686000) true = box17606_6_gram12_right := by decide +kernel

private def box17606_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram12_left.bind (run row17606Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17606_6_gram13_run0 : Option (Grid 12) := box17606_6_gram13_run0Rows.map Grid.ofRows
private theorem box17606_6_gram13_run0_eq : (box17606_6_gram12_left.bind (run row17606Orientation.signs 1 0x6052)) = box17606_6_gram13_run0 := by decide +kernel

private theorem box17606_6_gram13_run : box17606_6_gram12_left.bind (run row17606Orientation.signs 1 0x6052) = box17606_6_gram13_run0 :=
  box17606_6_gram13_run0_eq

private def box17606_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_6_gram13_run0 0 0 1 5 (160910657686000) false).map Grid.toRows)
private def box17606_6_gram13_left : Option (Grid 12) := box17606_6_gram13_leftRows.map Grid.ofRows
private theorem box17606_6_gram13_left_eq : splitChild? row17606Orientation.signs box17606_6_gram13_run0 0 0 1 5 (160910657686000) false = box17606_6_gram13_left := by decide +kernel

private def box17606_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_6_gram13_run0 0 0 1 5 (160910657686000) true).map Grid.toRows)
private def box17606_6_gram13_right : Option (Grid 12) := box17606_6_gram13_rightRows.map Grid.ofRows
private theorem box17606_6_gram13_right_eq : splitChild? row17606Orientation.signs box17606_6_gram13_run0 0 0 1 5 (160910657686000) true = box17606_6_gram13_right := by decide +kernel

private def box17606_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram13_left.bind (run row17606Orientation.signs 6 0x95a482b19460b15440512150))).map Grid.toRows)
private def box17606_6_gram14_run0 : Option (Grid 12) := box17606_6_gram14_run0Rows.map Grid.ofRows
private theorem box17606_6_gram14_run0_eq : (box17606_6_gram13_left.bind (run row17606Orientation.signs 6 0x95a482b19460b15440512150)) = box17606_6_gram14_run0 := by decide +kernel

private theorem box17606_6_gram14_run : box17606_6_gram13_left.bind (run row17606Orientation.signs 6 0x95a482b19460b15440512150) = box17606_6_gram14_run0 :=
  box17606_6_gram14_run0_eq

private def box17606_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_6_gram14_run0 0 0 0 5 (138179019285479) false).map Grid.toRows)
private def box17606_6_gram14_left : Option (Grid 12) := box17606_6_gram14_leftRows.map Grid.ofRows
private theorem box17606_6_gram14_left_eq : splitChild? row17606Orientation.signs box17606_6_gram14_run0 0 0 0 5 (138179019285479) false = box17606_6_gram14_left := by decide +kernel

private def box17606_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_6_gram14_run0 0 0 0 5 (138179019285479) true).map Grid.toRows)
private def box17606_6_gram14_right : Option (Grid 12) := box17606_6_gram14_rightRows.map Grid.ofRows
private theorem box17606_6_gram14_right_eq : splitChild? row17606Orientation.signs box17606_6_gram14_run0 0 0 0 5 (138179019285479) true = box17606_6_gram14_right := by decide +kernel

private def box17606_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram14_left.bind (run row17606Orientation.signs 23 0x807373827082807282b182717150713021307320328773958295709595609750321097a5605282b1956021505310))).map Grid.toRows)
private def box17606_6_gram15_run0 : Option (Grid 12) := box17606_6_gram15_run0Rows.map Grid.ofRows
private theorem box17606_6_gram15_run0_eq : (box17606_6_gram14_left.bind (run row17606Orientation.signs 23 0x807373827082807282b182717150713021307320328773958295709595609750321097a5605282b1956021505310)) = box17606_6_gram15_run0 := by decide +kernel

private theorem box17606_6_gram15_run : box17606_6_gram14_left.bind (run row17606Orientation.signs 23 0x807373827082807282b182717150713021307320328773958295709595609750321097a5605282b1956021505310) = box17606_6_gram15_run0 :=
  box17606_6_gram15_run0_eq

def box17606_6_gram15 : Tree 12 := .close 23 0x807373827082807282b182717150713021307320328773958295709595609750321097a5605282b1956021505310
private theorem box17606_6_gram15_checked : box17606_6_gram15.checkToFrom row17606Orientation.signs (fun _ => false) box17606_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box17606_6_gram15_run (by decide +kernel)

private def box17606_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram14_right.bind (run row17606Orientation.signs 20 0xa052a287a087a895a09580957095985395609562a0419260a185a8756052405285b1852121505310))).map Grid.toRows)
private def box17606_6_gram16_run0 : Option (Grid 12) := box17606_6_gram16_run0Rows.map Grid.ofRows
private theorem box17606_6_gram16_run0_eq : (box17606_6_gram14_right.bind (run row17606Orientation.signs 20 0xa052a287a087a895a09580957095985395609562a0419260a185a8756052405285b1852121505310)) = box17606_6_gram16_run0 := by decide +kernel

private theorem box17606_6_gram16_run : box17606_6_gram14_right.bind (run row17606Orientation.signs 20 0xa052a287a087a895a09580957095985395609562a0419260a185a8756052405285b1852121505310) = box17606_6_gram16_run0 :=
  box17606_6_gram16_run0_eq

def box17606_6_gram16 : Tree 12 := .close 20 0xa052a287a087a895a09580957095985395609562a0419260a185a8756052405285b1852121505310
private theorem box17606_6_gram16_checked : box17606_6_gram16.checkToFrom row17606Orientation.signs (fun _ => false) box17606_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box17606_6_gram16_run (by decide +kernel)

def box17606_6_gram14 : Tree 12 := .split 6 0x95a482b19460b15440512150 0 5 (138179019285479) box17606_6_gram15 box17606_6_gram16
private theorem box17606_6_gram14_checked : box17606_6_gram14.checkToFrom row17606Orientation.signs (fun _ => false) box17606_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box17606_6_gram14_run box17606_6_gram14_left_eq box17606_6_gram14_right_eq box17606_6_gram15_checked box17606_6_gram16_checked

private def box17606_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram13_right.bind (run row17606Orientation.signs 32 0xa09521b4b354a09342534321213032105396a395a3752154631053966142631070954253914361526142432121305320321097a592652154425343219560213061203210215442539543432194604250213043203210b1542154b05440515310))).map Grid.toRows)
private def box17606_6_gram17_run0 : Option (Grid 12) := box17606_6_gram17_run0Rows.map Grid.ofRows
private theorem box17606_6_gram17_run0_eq : (box17606_6_gram13_right.bind (run row17606Orientation.signs 32 0xa09521b4b354a09342534321213032105396a395a3752154631053966142631070954253914361526142432121305320321097a592652154425343219560213061203210215442539543432194604250213043203210b1542154b05440515310)) = box17606_6_gram17_run0 := by decide +kernel

private def box17606_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram17_run0.bind (run row17606Orientation.signs 16 0xa09521b4b354a09342534321213032105396a395a37521546310539661426310))).map Grid.toRows)
private def box17606_6_gram17_run32 : Option (Grid 12) := box17606_6_gram17_run32Rows.map Grid.ofRows
private theorem box17606_6_gram17_run32_eq : (box17606_6_gram17_run0.bind (run row17606Orientation.signs 16 0xa09521b4b354a09342534321213032105396a395a37521546310539661426310)) = box17606_6_gram17_run32 := by decide +kernel

private theorem box17606_6_gram17_run : box17606_6_gram13_right.bind (run row17606Orientation.signs 48 0xa09521b4b354a09342534321213032105396a395a3752154631053966142631070954253914361526142432121305320321097a592652154425343219560213061203210215442539543432194604250213043203210b1542154b05440515310) = box17606_6_gram17_run32 :=
  run_from_eq row17606Orientation.signs 32 16 0xa09521b4b354a09342534321213032105396a395a3752154631053966142631070954253914361526142432121305320321097a592652154425343219560213061203210215442539543432194604250213043203210b1542154b05440515310 box17606_6_gram17_run0_eq (box17606_6_gram17_run32_eq)

private def box17606_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_6_gram17_run32 0 0 1 5 (183642296086521) false).map Grid.toRows)
private def box17606_6_gram17_left : Option (Grid 12) := box17606_6_gram17_leftRows.map Grid.ofRows
private theorem box17606_6_gram17_left_eq : splitChild? row17606Orientation.signs box17606_6_gram17_run32 0 0 1 5 (183642296086521) false = box17606_6_gram17_left := by decide +kernel

private def box17606_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_6_gram17_run32 0 0 1 5 (183642296086521) true).map Grid.toRows)
private def box17606_6_gram17_right : Option (Grid 12) := box17606_6_gram17_rightRows.map Grid.ofRows
private theorem box17606_6_gram17_right_eq : splitChild? row17606Orientation.signs box17606_6_gram17_run32 0 0 1 5 (183642296086521) true = box17606_6_gram17_right := by decide +kernel

private def box17606_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram17_left.bind (run row17606Orientation.signs 32 0xba54a562ba90a690b960ba40b098a287a096a895ba84a243a872a0728072a652a34298b182b142b1b9814321b960324021308420b09882a7a28784b5b983a8539853a243807285b182b142b1b3214321b9603210a395b1542154b0838072b942b642b342b042853282b1405192314321213053103210))).map Grid.toRows)
private def box17606_6_gram18_run0 : Option (Grid 12) := box17606_6_gram18_run0Rows.map Grid.ofRows
private theorem box17606_6_gram18_run0_eq : (box17606_6_gram17_left.bind (run row17606Orientation.signs 32 0xba54a562ba90a690b960ba40b098a287a096a895ba84a243a872a0728072a652a34298b182b142b1b9814321b960324021308420b09882a7a28784b5b983a8539853a243807285b182b142b1b3214321b9603210a395b1542154b0838072b942b642b342b042853282b1405192314321213053103210)) = box17606_6_gram18_run0 := by decide +kernel

private def box17606_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram18_run0.bind (run row17606Orientation.signs 27 0xba54a562ba90a690b960ba40b098a287a096a895ba84a243a872a0728072a652a34298b182b142b1b9814321b960324021308420b098))).map Grid.toRows)
private def box17606_6_gram18_run32 : Option (Grid 12) := box17606_6_gram18_run32Rows.map Grid.ofRows
private theorem box17606_6_gram18_run32_eq : (box17606_6_gram18_run0.bind (run row17606Orientation.signs 27 0xba54a562ba90a690b960ba40b098a287a096a895ba84a243a872a0728072a652a34298b182b142b1b9814321b960324021308420b098)) = box17606_6_gram18_run32 := by decide +kernel

private theorem box17606_6_gram18_run : box17606_6_gram17_left.bind (run row17606Orientation.signs 59 0xba54a562ba90a690b960ba40b098a287a096a895ba84a243a872a0728072a652a34298b182b142b1b9814321b960324021308420b09882a7a28784b5b983a8539853a243807285b182b142b1b3214321b9603210a395b1542154b0838072b942b642b342b042853282b1405192314321213053103210) = box17606_6_gram18_run32 :=
  run_from_eq row17606Orientation.signs 32 27 0xba54a562ba90a690b960ba40b098a287a096a895ba84a243a872a0728072a652a34298b182b142b1b9814321b960324021308420b09882a7a28784b5b983a8539853a243807285b182b142b1b3214321b9603210a395b1542154b0838072b942b642b342b042853282b1405192314321213053103210 box17606_6_gram18_run0_eq (box17606_6_gram18_run32_eq)

def box17606_6_gram18 : Tree 12 := .close 59 0xba54a562ba90a690b960ba40b098a287a096a895ba84a243a872a0728072a652a34298b182b142b1b9814321b960324021308420b09882a7a28784b5b983a8539853a243807285b182b142b1b3214321b9603210a395b1542154b0838072b942b642b342b042853282b1405192314321213053103210
private theorem box17606_6_gram18_checked : box17606_6_gram18.checkToFrom row17606Orientation.signs (fun _ => false) box17606_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box17606_6_gram18_run (by decide +kernel)

private def box17606_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram17_right.bind (run row17606Orientation.signs 13 0x218484b2843282b142b1b24182312130321021b4b15442535310))).map Grid.toRows)
private def box17606_6_gram19_run0 : Option (Grid 12) := box17606_6_gram19_run0Rows.map Grid.ofRows
private theorem box17606_6_gram19_run0_eq : (box17606_6_gram17_right.bind (run row17606Orientation.signs 13 0x218484b2843282b142b1b24182312130321021b4b15442535310)) = box17606_6_gram19_run0 := by decide +kernel

private theorem box17606_6_gram19_run : box17606_6_gram17_right.bind (run row17606Orientation.signs 13 0x218484b2843282b142b1b24182312130321021b4b15442535310) = box17606_6_gram19_run0 :=
  box17606_6_gram19_run0_eq

def box17606_6_gram19 : Tree 12 := .close 13 0x218484b2843282b142b1b24182312130321021b4b15442535310
private theorem box17606_6_gram19_checked : box17606_6_gram19.checkToFrom row17606Orientation.signs (fun _ => false) box17606_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box17606_6_gram19_run (by decide +kernel)

def box17606_6_gram17 : Tree 12 := .split 48 0xa09521b4b354a09342534321213032105396a395a3752154631053966142631070954253914361526142432121305320321097a592652154425343219560213061203210215442539543432194604250213043203210b1542154b05440515310 1 5 (183642296086521) box17606_6_gram18 box17606_6_gram19
private theorem box17606_6_gram17_checked : box17606_6_gram17.checkToFrom row17606Orientation.signs (fun _ => false) box17606_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box17606_6_gram17_run box17606_6_gram17_left_eq box17606_6_gram17_right_eq box17606_6_gram18_checked box17606_6_gram19_checked

def box17606_6_gram13 : Tree 12 := .split 1 0x6052 1 5 (160910657686000) box17606_6_gram14 box17606_6_gram17
private theorem box17606_6_gram13_checked : box17606_6_gram13.checkToFrom row17606Orientation.signs (fun _ => false) box17606_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box17606_6_gram13_run box17606_6_gram13_left_eq box17606_6_gram13_right_eq box17606_6_gram14_checked box17606_6_gram17_checked

private def box17606_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram12_right.bind (run row17606Orientation.signs 17 0x40524031425043104031431040524250405240314250431040314310321060524052))).map Grid.toRows)
private def box17606_6_gram20_run0 : Option (Grid 12) := box17606_6_gram20_run0Rows.map Grid.ofRows
private theorem box17606_6_gram20_run0_eq : (box17606_6_gram12_right.bind (run row17606Orientation.signs 17 0x40524031425043104031431040524250405240314250431040314310321060524052)) = box17606_6_gram20_run0 := by decide +kernel

private theorem box17606_6_gram20_run : box17606_6_gram12_right.bind (run row17606Orientation.signs 17 0x40524031425043104031431040524250405240314250431040314310321060524052) = box17606_6_gram20_run0 :=
  box17606_6_gram20_run0_eq

private def box17606_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_6_gram20_run0 0 0 1 5 (160910657686000) false).map Grid.toRows)
private def box17606_6_gram20_left : Option (Grid 12) := box17606_6_gram20_leftRows.map Grid.ofRows
private theorem box17606_6_gram20_left_eq : splitChild? row17606Orientation.signs box17606_6_gram20_run0 0 0 1 5 (160910657686000) false = box17606_6_gram20_left := by decide +kernel

private def box17606_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_6_gram20_run0 0 0 1 5 (160910657686000) true).map Grid.toRows)
private def box17606_6_gram20_right : Option (Grid 12) := box17606_6_gram20_rightRows.map Grid.ofRows
private theorem box17606_6_gram20_right_eq : splitChild? row17606Orientation.signs box17606_6_gram20_run0 0 0 1 5 (160910657686000) true = box17606_6_gram20_right := by decide +kernel

private def box17606_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram20_left.bind (run row17606Orientation.signs 28 0x4253405240313240431084b5425385b1b04140313240431042534052853282b1403132404310b15442534052425140312150324053104310))).map Grid.toRows)
private def box17606_6_gram21_run0 : Option (Grid 12) := box17606_6_gram21_run0Rows.map Grid.ofRows
private theorem box17606_6_gram21_run0_eq : (box17606_6_gram20_left.bind (run row17606Orientation.signs 28 0x4253405240313240431084b5425385b1b04140313240431042534052853282b1403132404310b15442534052425140312150324053104310)) = box17606_6_gram21_run0 := by decide +kernel

private theorem box17606_6_gram21_run : box17606_6_gram20_left.bind (run row17606Orientation.signs 28 0x4253405240313240431084b5425385b1b04140313240431042534052853282b1403132404310b15442534052425140312150324053104310) = box17606_6_gram21_run0 :=
  box17606_6_gram21_run0_eq

private def box17606_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_6_gram21_run0 0 0 0 5 (183642296086521) false).map Grid.toRows)
private def box17606_6_gram21_left : Option (Grid 12) := box17606_6_gram21_leftRows.map Grid.ofRows
private theorem box17606_6_gram21_left_eq : splitChild? row17606Orientation.signs box17606_6_gram21_run0 0 0 0 5 (183642296086521) false = box17606_6_gram21_left := by decide +kernel

private def box17606_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_6_gram21_run0 0 0 0 5 (183642296086521) true).map Grid.toRows)
private def box17606_6_gram21_right : Option (Grid 12) := box17606_6_gram21_rightRows.map Grid.ofRows
private theorem box17606_6_gram21_right_eq : splitChild? row17606Orientation.signs box17606_6_gram21_run0 0 0 0 5 (183642296086521) true = box17606_6_gram21_right := by decide +kernel

private def box17606_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram21_left.bind (run row17606Orientation.signs 32 0x906494a340a3a043a052a3424031432194603240a287a85382534253a243a0439052405240314321426092503240a3959265403143219560426032404253954340314321425032406052405282b14031432194604250215032405310))).map Grid.toRows)
private def box17606_6_gram22_run0 : Option (Grid 12) := box17606_6_gram22_run0Rows.map Grid.ofRows
private theorem box17606_6_gram22_run0_eq : (box17606_6_gram21_left.bind (run row17606Orientation.signs 32 0x906494a340a3a043a052a3424031432194603240a287a85382534253a243a0439052405240314321426092503240a3959265403143219560426032404253954340314321425032406052405282b14031432194604250215032405310)) = box17606_6_gram22_run0 := by decide +kernel

private def box17606_6_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram22_run0.bind (run row17606Orientation.signs 14 0x906494a340a3a043a052a3424031432194603240a287a85382534253))).map Grid.toRows)
private def box17606_6_gram22_run32 : Option (Grid 12) := box17606_6_gram22_run32Rows.map Grid.ofRows
private theorem box17606_6_gram22_run32_eq : (box17606_6_gram22_run0.bind (run row17606Orientation.signs 14 0x906494a340a3a043a052a3424031432194603240a287a85382534253)) = box17606_6_gram22_run32 := by decide +kernel

private theorem box17606_6_gram22_run : box17606_6_gram21_left.bind (run row17606Orientation.signs 46 0x906494a340a3a043a052a3424031432194603240a287a85382534253a243a0439052405240314321426092503240a3959265403143219560426032404253954340314321425032406052405282b14031432194604250215032405310) = box17606_6_gram22_run32 :=
  run_from_eq row17606Orientation.signs 32 14 0x906494a340a3a043a052a3424031432194603240a287a85382534253a243a0439052405240314321426092503240a3959265403143219560426032404253954340314321425032406052405282b14031432194604250215032405310 box17606_6_gram22_run0_eq (box17606_6_gram22_run32_eq)

def box17606_6_gram22 : Tree 12 := .close 46 0x906494a340a3a043a052a3424031432194603240a287a85382534253a243a0439052405240314321426092503240a3959265403143219560426032404253954340314321425032406052405282b14031432194604250215032405310
private theorem box17606_6_gram22_checked : box17606_6_gram22.checkToFrom row17606Orientation.signs (fun _ => false) box17606_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box17606_6_gram22_run (by decide +kernel)

private def box17606_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram21_right.bind (run row17606Orientation.signs 32 0x73a4a394738484538543946274329241432191b021b0b96094604260b940b240324094305310431053b884b57385926585b4b05484539543904350624062b04260424031b321432121b0946042603240642053b8b05440626052b0424031b32143214250215032405310))).map Grid.toRows)
private def box17606_6_gram23_run0 : Option (Grid 12) := box17606_6_gram23_run0Rows.map Grid.ofRows
private theorem box17606_6_gram23_run0_eq : (box17606_6_gram21_right.bind (run row17606Orientation.signs 32 0x73a4a394738484538543946274329241432191b021b0b96094604260b940b240324094305310431053b884b57385926585b4b05484539543904350624062b04260424031b321432121b0946042603240642053b8b05440626052b0424031b32143214250215032405310)) = box17606_6_gram23_run0 := by decide +kernel

private def box17606_6_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram23_run0.bind (run row17606Orientation.signs 21 0x73a4a394738484538543946274329241432191b021b0b96094604260b940b240324094305310431053b8))).map Grid.toRows)
private def box17606_6_gram23_run32 : Option (Grid 12) := box17606_6_gram23_run32Rows.map Grid.ofRows
private theorem box17606_6_gram23_run32_eq : (box17606_6_gram23_run0.bind (run row17606Orientation.signs 21 0x73a4a394738484538543946274329241432191b021b0b96094604260b940b240324094305310431053b8)) = box17606_6_gram23_run32 := by decide +kernel

private theorem box17606_6_gram23_run : box17606_6_gram21_right.bind (run row17606Orientation.signs 53 0x73a4a394738484538543946274329241432191b021b0b96094604260b940b240324094305310431053b884b57385926585b4b05484539543904350624062b04260424031b321432121b0946042603240642053b8b05440626052b0424031b32143214250215032405310) = box17606_6_gram23_run32 :=
  run_from_eq row17606Orientation.signs 32 21 0x73a4a394738484538543946274329241432191b021b0b96094604260b940b240324094305310431053b884b57385926585b4b05484539543904350624062b04260424031b321432121b0946042603240642053b8b05440626052b0424031b32143214250215032405310 box17606_6_gram23_run0_eq (box17606_6_gram23_run32_eq)

def box17606_6_gram23 : Tree 12 := .close 53 0x73a4a394738484538543946274329241432191b021b0b96094604260b940b240324094305310431053b884b57385926585b4b05484539543904350624062b04260424031b321432121b0946042603240642053b8b05440626052b0424031b32143214250215032405310
private theorem box17606_6_gram23_checked : box17606_6_gram23.checkToFrom row17606Orientation.signs (fun _ => false) box17606_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box17606_6_gram23_run (by decide +kernel)

def box17606_6_gram21 : Tree 12 := .split 28 0x4253405240313240431084b5425385b1b04140313240431042534052853282b1403132404310b15442534052425140312150324053104310 0 5 (183642296086521) box17606_6_gram22 box17606_6_gram23
private theorem box17606_6_gram21_checked : box17606_6_gram21.checkToFrom row17606Orientation.signs (fun _ => false) box17606_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box17606_6_gram21_run box17606_6_gram21_left_eq box17606_6_gram21_right_eq box17606_6_gram22_checked box17606_6_gram23_checked

private def box17606_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram20_right.bind (run row17606Orientation.signs 32 0x5396926585b421b4945342539562506240626152634260424031432194609240213053103210539684b5926585b421b4945342539562506240626342604240318421432192402130531032105396926521b494538253425395625062406263426042403143219240213032105396926521b4945342539562406263424031432194609240213032105396926521b49453425395624062634260424031432192402130321021b4945342534031432121303210539640526342432121303210926521b442539543432194602130321021544253403143212130321053b8b32121303210b154215442533240213053104310))).map Grid.toRows)
private def box17606_6_gram24_run0 : Option (Grid 12) := box17606_6_gram24_run0Rows.map Grid.ofRows
private theorem box17606_6_gram24_run0_eq : (box17606_6_gram20_right.bind (run row17606Orientation.signs 32 0x5396926585b421b4945342539562506240626152634260424031432194609240213053103210539684b5926585b421b4945342539562506240626342604240318421432192402130531032105396926521b494538253425395625062406263426042403143219240213032105396926521b4945342539562406263424031432194609240213032105396926521b49453425395624062634260424031432192402130321021b4945342534031432121303210539640526342432121303210926521b442539543432194602130321021544253403143212130321053b8b32121303210b154215442533240213053104310)) = box17606_6_gram24_run0 := by decide +kernel

private def box17606_6_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram24_run0.bind (run row17606Orientation.signs 32 0x5396926585b421b4945342539562506240626152634260424031432194609240213053103210539684b5926585b421b4945342539562506240626342604240318421432192402130531032105396926521b494538253425395625062406263426042403143219240213032105396926521b4945342539562406263424031432194609240213032105396926521b49453425395624062634260424031432192402130321021b494534253403143212130))).map Grid.toRows)
private def box17606_6_gram24_run32 : Option (Grid 12) := box17606_6_gram24_run32Rows.map Grid.ofRows
private theorem box17606_6_gram24_run32_eq : (box17606_6_gram24_run0.bind (run row17606Orientation.signs 32 0x5396926585b421b4945342539562506240626152634260424031432194609240213053103210539684b5926585b421b4945342539562506240626342604240318421432192402130531032105396926521b494538253425395625062406263426042403143219240213032105396926521b4945342539562406263424031432194609240213032105396926521b49453425395624062634260424031432192402130321021b494534253403143212130)) = box17606_6_gram24_run32 := by decide +kernel

private def box17606_6_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram24_run32.bind (run row17606Orientation.signs 32 0x5396926585b421b4945342539562506240626152634260424031432194609240213053103210539684b5926585b421b4945342539562506240626342604240318421432192402130531032105396926521b4945382534253956250624062634260424031432192402130321053969265))).map Grid.toRows)
private def box17606_6_gram24_run64 : Option (Grid 12) := box17606_6_gram24_run64Rows.map Grid.ofRows
private theorem box17606_6_gram24_run64_eq : (box17606_6_gram24_run32.bind (run row17606Orientation.signs 32 0x5396926585b421b4945342539562506240626152634260424031432194609240213053103210539684b5926585b421b4945342539562506240626342604240318421432192402130531032105396926521b4945382534253956250624062634260424031432192402130321053969265)) = box17606_6_gram24_run64 := by decide +kernel

private def box17606_6_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram24_run64.bind (run row17606Orientation.signs 24 0x5396926585b421b4945342539562506240626152634260424031432194609240213053103210539684b5926585b421b4))).map Grid.toRows)
private def box17606_6_gram24_run96 : Option (Grid 12) := box17606_6_gram24_run96Rows.map Grid.ofRows
private theorem box17606_6_gram24_run96_eq : (box17606_6_gram24_run64.bind (run row17606Orientation.signs 24 0x5396926585b421b4945342539562506240626152634260424031432194609240213053103210539684b5926585b421b4)) = box17606_6_gram24_run96 := by decide +kernel

private theorem box17606_6_gram24_run : box17606_6_gram20_right.bind (run row17606Orientation.signs 120 0x5396926585b421b4945342539562506240626152634260424031432194609240213053103210539684b5926585b421b4945342539562506240626342604240318421432192402130531032105396926521b494538253425395625062406263426042403143219240213032105396926521b4945342539562406263424031432194609240213032105396926521b49453425395624062634260424031432192402130321021b4945342534031432121303210539640526342432121303210926521b442539543432194602130321021544253403143212130321053b8b32121303210b154215442533240213053104310) = box17606_6_gram24_run96 :=
  run_from_eq row17606Orientation.signs 32 88 0x5396926585b421b4945342539562506240626152634260424031432194609240213053103210539684b5926585b421b4945342539562506240626342604240318421432192402130531032105396926521b494538253425395625062406263426042403143219240213032105396926521b4945342539562406263424031432194609240213032105396926521b49453425395624062634260424031432192402130321021b4945342534031432121303210539640526342432121303210926521b442539543432194602130321021544253403143212130321053b8b32121303210b154215442533240213053104310 box17606_6_gram24_run0_eq (run_from_eq row17606Orientation.signs 32 56 0x5396926585b421b4945342539562506240626152634260424031432194609240213053103210539684b5926585b421b4945342539562506240626342604240318421432192402130531032105396926521b494538253425395625062406263426042403143219240213032105396926521b4945342539562406263424031432194609240213032105396926521b49453425395624062634260424031432192402130321021b494534253403143212130 box17606_6_gram24_run32_eq (run_from_eq row17606Orientation.signs 32 24 0x5396926585b421b4945342539562506240626152634260424031432194609240213053103210539684b5926585b421b4945342539562506240626342604240318421432192402130531032105396926521b4945382534253956250624062634260424031432192402130321053969265 box17606_6_gram24_run64_eq (box17606_6_gram24_run96_eq)))

private def box17606_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_6_gram24_run96 0 0 1 5 (183642296086521) false).map Grid.toRows)
private def box17606_6_gram24_left : Option (Grid 12) := box17606_6_gram24_leftRows.map Grid.ofRows
private theorem box17606_6_gram24_left_eq : splitChild? row17606Orientation.signs box17606_6_gram24_run96 0 0 1 5 (183642296086521) false = box17606_6_gram24_left := by decide +kernel

private def box17606_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_6_gram24_run96 0 0 1 5 (183642296086521) true).map Grid.toRows)
private def box17606_6_gram24_right : Option (Grid 12) := box17606_6_gram24_rightRows.map Grid.ofRows
private theorem box17606_6_gram24_right_eq : splitChild? row17606Orientation.signs box17606_6_gram24_run96 0 0 1 5 (183642296086521) true = box17606_6_gram24_right := by decide +kernel

private def box17606_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram24_left.bind (run row17606Orientation.signs 32 0x431043a9a3754062753240314321946021305310321043a95396a3857385a87585b4215442535062406263426042753284614031432186909460213053103210539684b57385215486939853425395625062406261526342614260427532803286b185b182b1403143219240213053103210539661b573859265b1542154945382534253956250624062b642864263426142604285b182b14031432194609240213053103210))).map Grid.toRows)
private def box17606_6_gram25_run0 : Option (Grid 12) := box17606_6_gram25_run0Rows.map Grid.ofRows
private theorem box17606_6_gram25_run0_eq : (box17606_6_gram24_left.bind (run row17606Orientation.signs 32 0x431043a9a3754062753240314321946021305310321043a95396a3857385a87585b4215442535062406263426042753284614031432186909460213053103210539684b57385215486939853425395625062406261526342614260427532803286b185b182b1403143219240213053103210539661b573859265b1542154945382534253956250624062b642864263426142604285b182b14031432194609240213053103210)) = box17606_6_gram25_run0 := by decide +kernel

private def box17606_6_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram25_run0.bind (run row17606Orientation.signs 32 0x431043a9a3754062753240314321946021305310321043a95396a3857385a87585b4215442535062406263426042753284614031432186909460213053103210539684b57385215486939853425395625062406261526342614260427532803286b185b182b1))).map Grid.toRows)
private def box17606_6_gram25_run32 : Option (Grid 12) := box17606_6_gram25_run32Rows.map Grid.ofRows
private theorem box17606_6_gram25_run32_eq : (box17606_6_gram25_run0.bind (run row17606Orientation.signs 32 0x431043a9a3754062753240314321946021305310321043a95396a3857385a87585b4215442535062406263426042753284614031432186909460213053103210539684b57385215486939853425395625062406261526342614260427532803286b185b182b1)) = box17606_6_gram25_run32 := by decide +kernel

private def box17606_6_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram25_run32.bind (run row17606Orientation.signs 19 0x431043a9a3754062753240314321946021305310321043a95396a3857385a87585b421544253))).map Grid.toRows)
private def box17606_6_gram25_run64 : Option (Grid 12) := box17606_6_gram25_run64Rows.map Grid.ofRows
private theorem box17606_6_gram25_run64_eq : (box17606_6_gram25_run32.bind (run row17606Orientation.signs 19 0x431043a9a3754062753240314321946021305310321043a95396a3857385a87585b421544253)) = box17606_6_gram25_run64 := by decide +kernel

private theorem box17606_6_gram25_run : box17606_6_gram24_left.bind (run row17606Orientation.signs 83 0x431043a9a3754062753240314321946021305310321043a95396a3857385a87585b4215442535062406263426042753284614031432186909460213053103210539684b57385215486939853425395625062406261526342614260427532803286b185b182b1403143219240213053103210539661b573859265b1542154945382534253956250624062b642864263426142604285b182b14031432194609240213053103210) = box17606_6_gram25_run64 :=
  run_from_eq row17606Orientation.signs 32 51 0x431043a9a3754062753240314321946021305310321043a95396a3857385a87585b4215442535062406263426042753284614031432186909460213053103210539684b57385215486939853425395625062406261526342614260427532803286b185b182b1403143219240213053103210539661b573859265b1542154945382534253956250624062b642864263426142604285b182b14031432194609240213053103210 box17606_6_gram25_run0_eq (run_from_eq row17606Orientation.signs 32 19 0x431043a9a3754062753240314321946021305310321043a95396a3857385a87585b4215442535062406263426042753284614031432186909460213053103210539684b57385215486939853425395625062406261526342614260427532803286b185b182b1 box17606_6_gram25_run32_eq (box17606_6_gram25_run64_eq))

def box17606_6_gram25 : Tree 12 := .close 83 0x431043a9a3754062753240314321946021305310321043a95396a3857385a87585b4215442535062406263426042753284614031432186909460213053103210539684b57385215486939853425395625062406261526342614260427532803286b185b182b1403143219240213053103210539661b573859265b1542154945382534253956250624062b642864263426142604285b182b14031432194609240213053103210
private theorem box17606_6_gram25_checked : box17606_6_gram25.checkToFrom row17606Orientation.signs (fun _ => false) box17606_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box17606_6_gram25_run (by decide +kernel)

private def box17606_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_6_gram24_right.bind (run row17606Orientation.signs 8 0x421021b4b15442534062605250415310))).map Grid.toRows)
private def box17606_6_gram26_run0 : Option (Grid 12) := box17606_6_gram26_run0Rows.map Grid.ofRows
private theorem box17606_6_gram26_run0_eq : (box17606_6_gram24_right.bind (run row17606Orientation.signs 8 0x421021b4b15442534062605250415310)) = box17606_6_gram26_run0 := by decide +kernel

private theorem box17606_6_gram26_run : box17606_6_gram24_right.bind (run row17606Orientation.signs 8 0x421021b4b15442534062605250415310) = box17606_6_gram26_run0 :=
  box17606_6_gram26_run0_eq

def box17606_6_gram26 : Tree 12 := .close 8 0x421021b4b15442534062605250415310
private theorem box17606_6_gram26_checked : box17606_6_gram26.checkToFrom row17606Orientation.signs (fun _ => false) box17606_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box17606_6_gram26_run (by decide +kernel)

def box17606_6_gram24 : Tree 12 := .split 120 0x5396926585b421b4945342539562506240626152634260424031432194609240213053103210539684b5926585b421b4945342539562506240626342604240318421432192402130531032105396926521b494538253425395625062406263426042403143219240213032105396926521b4945342539562406263424031432194609240213032105396926521b49453425395624062634260424031432192402130321021b4945342534031432121303210539640526342432121303210926521b442539543432194602130321021544253403143212130321053b8b32121303210b154215442533240213053104310 1 5 (183642296086521) box17606_6_gram25 box17606_6_gram26
private theorem box17606_6_gram24_checked : box17606_6_gram24.checkToFrom row17606Orientation.signs (fun _ => false) box17606_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box17606_6_gram24_run box17606_6_gram24_left_eq box17606_6_gram24_right_eq box17606_6_gram25_checked box17606_6_gram26_checked

def box17606_6_gram20 : Tree 12 := .split 17 0x40524031425043104031431040524250405240314250431040314310321060524052 1 5 (160910657686000) box17606_6_gram21 box17606_6_gram24
private theorem box17606_6_gram20_checked : box17606_6_gram20.checkToFrom row17606Orientation.signs (fun _ => false) box17606_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box17606_6_gram20_run box17606_6_gram20_left_eq box17606_6_gram20_right_eq box17606_6_gram21_checked box17606_6_gram24_checked

def box17606_6_gram12 : Tree 12 := .split 0 0x0 0 5 (160910657686000) box17606_6_gram13 box17606_6_gram20
private theorem box17606_6_gram12_checked : box17606_6_gram12.checkToFrom row17606Orientation.signs (fun _ => false) box17606_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box17606_6_gram12_run box17606_6_gram12_left_eq box17606_6_gram12_right_eq box17606_6_gram13_checked box17606_6_gram20_checked

def box17606_6_gram8 : Tree 12 := .split 0 0x0 1 5 (115447380884958) box17606_6_gram9 box17606_6_gram12
private theorem box17606_6_gram8_checked : box17606_6_gram8.checkToFrom row17606Orientation.signs (fun _ => false) box17606_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box17606_6_gram8_run box17606_6_gram8_left_eq box17606_6_gram8_right_eq box17606_6_gram9_checked box17606_6_gram12_checked

def box17606_6_gram0 : Tree 12 := .split 1 0x2130 0 5 (115447380884958) box17606_6_gram1 box17606_6_gram8
private theorem box17606_6_gram0_checked : box17606_6_gram0.checkToFrom row17606Orientation.signs (fun _ => false) box17606_6_start = true :=
  Tree.checkToFrom_split_eq box17606_6_gram0_run box17606_6_gram0_left_eq box17606_6_gram0_right_eq box17606_6_gram1_checked box17606_6_gram8_checked

def box17606_6 : CoherenceTree 12 := .box box17606_6_gram0

theorem box17606_6_checked : box17606_6.withAngles row17606Pattern row17606Orientation.signs row17606Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17606Pattern) (s := row17606Orientation.signs) (cuts := row17606Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box17606_6_gram0)
    box17606_6_start_eq box17606_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
