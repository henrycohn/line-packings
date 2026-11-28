module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30243 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30243_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30243Pattern row30243Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box30243_7_start : Option (Grid 12) := box30243_7_startRows.map Grid.ofRows
private theorem box30243_7_start_eq : (some (angleStart row30243Pattern row30243Cuts (206373934487043, 206743370393976))) = box30243_7_start := by decide +kernel

private def box30243_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_start.bind (run row30243Orientation.signs 6 0x765361532153605343813180))).map Grid.toRows)
private def box30243_7_gram0_run0 : Option (Grid 12) := box30243_7_gram0_run0Rows.map Grid.ofRows
private theorem box30243_7_gram0_run0_eq : (box30243_7_start.bind (run row30243Orientation.signs 6 0x765361532153605343813180)) = box30243_7_gram0_run0 := by decide +kernel

private theorem box30243_7_gram0_run : box30243_7_start.bind (run row30243Orientation.signs 6 0x765361532153605343813180) = box30243_7_gram0_run0 :=
  box30243_7_gram0_run0_eq

private def box30243_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram0_run0 0 0 3 4 (59242420837233) false).map Grid.toRows)
private def box30243_7_gram0_left : Option (Grid 12) := box30243_7_gram0_leftRows.map Grid.ofRows
private theorem box30243_7_gram0_left_eq : splitChild? row30243Orientation.signs box30243_7_gram0_run0 0 0 3 4 (59242420837233) false = box30243_7_gram0_left := by decide +kernel

private def box30243_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram0_run0 0 0 3 4 (59242420837233) true).map Grid.toRows)
private def box30243_7_gram0_right : Option (Grid 12) := box30243_7_gram0_rightRows.map Grid.ofRows
private theorem box30243_7_gram0_right_eq : splitChild? row30243Orientation.signs box30243_7_gram0_run0 0 0 3 4 (59242420837233) true = box30243_7_gram0_right := by decide +kernel

private theorem box30243_7_gram1_run : box30243_7_gram0_left.bind (run row30243Orientation.signs 0 0x0) = box30243_7_gram0_left :=
  run_from_zero row30243Orientation.signs 0 box30243_7_gram0_left

private def box30243_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram0_left 0 0 3 4 (-14508053941138) false).map Grid.toRows)
private def box30243_7_gram1_left : Option (Grid 12) := box30243_7_gram1_leftRows.map Grid.ofRows
private theorem box30243_7_gram1_left_eq : splitChild? row30243Orientation.signs box30243_7_gram0_left 0 0 3 4 (-14508053941138) false = box30243_7_gram1_left := by decide +kernel

private def box30243_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram0_left 0 0 3 4 (-14508053941138) true).map Grid.toRows)
private def box30243_7_gram1_right : Option (Grid 12) := box30243_7_gram1_rightRows.map Grid.ofRows
private theorem box30243_7_gram1_right_eq : splitChild? row30243Orientation.signs box30243_7_gram0_left 0 0 3 4 (-14508053941138) true = box30243_7_gram1_right := by decide +kernel

private def box30243_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram1_left.bind (run row30243Orientation.signs 5 0x64303184548384534031))).map Grid.toRows)
private def box30243_7_gram2_run0 : Option (Grid 12) := box30243_7_gram2_run0Rows.map Grid.ofRows
private theorem box30243_7_gram2_run0_eq : (box30243_7_gram1_left.bind (run row30243Orientation.signs 5 0x64303184548384534031)) = box30243_7_gram2_run0 := by decide +kernel

private theorem box30243_7_gram2_run : box30243_7_gram1_left.bind (run row30243Orientation.signs 5 0x64303184548384534031) = box30243_7_gram2_run0 :=
  box30243_7_gram2_run0_eq

private def box30243_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram2_run0 0 0 1 3 (59779817226797) false).map Grid.toRows)
private def box30243_7_gram2_left : Option (Grid 12) := box30243_7_gram2_leftRows.map Grid.ofRows
private theorem box30243_7_gram2_left_eq : splitChild? row30243Orientation.signs box30243_7_gram2_run0 0 0 1 3 (59779817226797) false = box30243_7_gram2_left := by decide +kernel

private def box30243_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram2_run0 0 0 1 3 (59779817226797) true).map Grid.toRows)
private def box30243_7_gram2_right : Option (Grid 12) := box30243_7_gram2_rightRows.map Grid.ofRows
private theorem box30243_7_gram2_right_eq : splitChild? row30243Orientation.signs box30243_7_gram2_run0 0 0 1 3 (59779817226797) true = box30243_7_gram2_right := by decide +kernel

private def box30243_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram2_left.bind (run row30243Orientation.signs 32 0x613061a83164615286316431612064a861a86084406365436582a681643164a88265a184608454834381863165318031217064ba61a8b497a1868175a184748384537153a68164814381a1868175a1847183845381537153543140316130))).map Grid.toRows)
private def box30243_7_gram3_run0 : Option (Grid 12) := box30243_7_gram3_run0Rows.map Grid.ofRows
private theorem box30243_7_gram3_run0_eq : (box30243_7_gram2_left.bind (run row30243Orientation.signs 32 0x613061a83164615286316431612064a861a86084406365436582a681643164a88265a184608454834381863165318031217064ba61a8b497a1868175a184748384537153a68164814381a1868175a1847183845381537153543140316130)) = box30243_7_gram3_run0 := by decide +kernel

private def box30243_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram3_run0.bind (run row30243Orientation.signs 15 0x613061a83164615286316431612064a861a86084406365436582a6816431))).map Grid.toRows)
private def box30243_7_gram3_run32 : Option (Grid 12) := box30243_7_gram3_run32Rows.map Grid.ofRows
private theorem box30243_7_gram3_run32_eq : (box30243_7_gram3_run0.bind (run row30243Orientation.signs 15 0x613061a83164615286316431612064a861a86084406365436582a6816431)) = box30243_7_gram3_run32 := by decide +kernel

private theorem box30243_7_gram3_run : box30243_7_gram2_left.bind (run row30243Orientation.signs 47 0x613061a83164615286316431612064a861a86084406365436582a681643164a88265a184608454834381863165318031217064ba61a8b497a1868175a184748384537153a68164814381a1868175a1847183845381537153543140316130) = box30243_7_gram3_run32 :=
  run_from_eq row30243Orientation.signs 32 15 0x613061a83164615286316431612064a861a86084406365436582a681643164a88265a184608454834381863165318031217064ba61a8b497a1868175a184748384537153a68164814381a1868175a1847183845381537153543140316130 box30243_7_gram3_run0_eq (box30243_7_gram3_run32_eq)

def box30243_7_gram3 : Tree 12 := .close 47 0x613061a83164615286316431612064a861a86084406365436582a681643164a88265a184608454834381863165318031217064ba61a8b497a1868175a184748384537153a68164814381a1868175a1847183845381537153543140316130
private theorem box30243_7_gram3_checked : box30243_7_gram3.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box30243_7_gram3_run (by decide +kernel)

private def box30243_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram2_right.bind (run row30243Orientation.signs 9 0x86a4a68484536453a6814381653154316130))).map Grid.toRows)
private def box30243_7_gram4_run0 : Option (Grid 12) := box30243_7_gram4_run0Rows.map Grid.ofRows
private theorem box30243_7_gram4_run0_eq : (box30243_7_gram2_right.bind (run row30243Orientation.signs 9 0x86a4a68484536453a6814381653154316130)) = box30243_7_gram4_run0 := by decide +kernel

private theorem box30243_7_gram4_run : box30243_7_gram2_right.bind (run row30243Orientation.signs 9 0x86a4a68484536453a6814381653154316130) = box30243_7_gram4_run0 :=
  box30243_7_gram4_run0_eq

def box30243_7_gram4 : Tree 12 := .close 9 0x86a4a68484536453a6814381653154316130
private theorem box30243_7_gram4_checked : box30243_7_gram4.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box30243_7_gram4_run (by decide +kernel)

def box30243_7_gram2 : Tree 12 := .split 5 0x64303184548384534031 1 3 (59779817226797) box30243_7_gram3 box30243_7_gram4
private theorem box30243_7_gram2_checked : box30243_7_gram2.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box30243_7_gram2_run box30243_7_gram2_left_eq box30243_7_gram2_right_eq box30243_7_gram3_checked box30243_7_gram4_checked

private theorem box30243_7_gram5_run : box30243_7_gram1_right.bind (run row30243Orientation.signs 0 0x0) = box30243_7_gram1_right :=
  run_from_zero row30243Orientation.signs 0 box30243_7_gram1_right

private def box30243_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram1_right 0 0 1 3 (80979417707764) false).map Grid.toRows)
private def box30243_7_gram5_left : Option (Grid 12) := box30243_7_gram5_leftRows.map Grid.ofRows
private theorem box30243_7_gram5_left_eq : splitChild? row30243Orientation.signs box30243_7_gram1_right 0 0 1 3 (80979417707764) false = box30243_7_gram5_left := by decide +kernel

private def box30243_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram1_right 0 0 1 3 (80979417707764) true).map Grid.toRows)
private def box30243_7_gram5_right : Option (Grid 12) := box30243_7_gram5_rightRows.map Grid.ofRows
private theorem box30243_7_gram5_right_eq : splitChild? row30243Orientation.signs box30243_7_gram1_right 0 0 1 3 (80979417707764) true = box30243_7_gram5_right := by decide +kernel

private def box30243_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram5_left.bind (run row30243Orientation.signs 3 0x817571537183))).map Grid.toRows)
private def box30243_7_gram6_run0 : Option (Grid 12) := box30243_7_gram6_run0Rows.map Grid.ofRows
private theorem box30243_7_gram6_run0_eq : (box30243_7_gram5_left.bind (run row30243Orientation.signs 3 0x817571537183)) = box30243_7_gram6_run0 := by decide +kernel

private theorem box30243_7_gram6_run : box30243_7_gram5_left.bind (run row30243Orientation.signs 3 0x817571537183) = box30243_7_gram6_run0 :=
  box30243_7_gram6_run0_eq

private def box30243_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram6_run0 0 0 3 4 (22367183448047) false).map Grid.toRows)
private def box30243_7_gram6_left : Option (Grid 12) := box30243_7_gram6_leftRows.map Grid.ofRows
private theorem box30243_7_gram6_left_eq : splitChild? row30243Orientation.signs box30243_7_gram6_run0 0 0 3 4 (22367183448047) false = box30243_7_gram6_left := by decide +kernel

private def box30243_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram6_run0 0 0 3 4 (22367183448047) true).map Grid.toRows)
private def box30243_7_gram6_right : Option (Grid 12) := box30243_7_gram6_rightRows.map Grid.ofRows
private theorem box30243_7_gram6_right_eq : splitChild? row30243Orientation.signs box30243_7_gram6_run0 0 0 3 4 (22367183448047) true = box30243_7_gram6_right := by decide +kernel

private def box30243_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram6_left.bind (run row30243Orientation.signs 3 0x643084534031))).map Grid.toRows)
private def box30243_7_gram7_run0 : Option (Grid 12) := box30243_7_gram7_run0Rows.map Grid.ofRows
private theorem box30243_7_gram7_run0_eq : (box30243_7_gram6_left.bind (run row30243Orientation.signs 3 0x643084534031)) = box30243_7_gram7_run0 := by decide +kernel

private theorem box30243_7_gram7_run : box30243_7_gram6_left.bind (run row30243Orientation.signs 3 0x643084534031) = box30243_7_gram7_run0 :=
  box30243_7_gram7_run0_eq

private def box30243_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram7_run0 0 0 1 3 (51063009590272) false).map Grid.toRows)
private def box30243_7_gram7_left : Option (Grid 12) := box30243_7_gram7_leftRows.map Grid.ofRows
private theorem box30243_7_gram7_left_eq : splitChild? row30243Orientation.signs box30243_7_gram7_run0 0 0 1 3 (51063009590272) false = box30243_7_gram7_left := by decide +kernel

private def box30243_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram7_run0 0 0 1 3 (51063009590272) true).map Grid.toRows)
private def box30243_7_gram7_right : Option (Grid 12) := box30243_7_gram7_rightRows.map Grid.ofRows
private theorem box30243_7_gram7_right_eq : splitChild? row30243Orientation.signs box30243_7_gram7_run0 0 0 1 3 (51063009590272) true = box30243_7_gram7_right := by decide +kernel

private def box30243_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram7_left.bind (run row30243Orientation.signs 32 0x64baa186a68161436152654364baa186a68186316431614361526543643164baa6818631614361526543643164baa681a18480312170b4978175a174a154845374537153648154316130))).map Grid.toRows)
private def box30243_7_gram8_run0 : Option (Grid 12) := box30243_7_gram8_run0Rows.map Grid.ofRows
private theorem box30243_7_gram8_run0_eq : (box30243_7_gram7_left.bind (run row30243Orientation.signs 32 0x64baa186a68161436152654364baa186a68186316431614361526543643164baa6818631614361526543643164baa681a18480312170b4978175a174a154845374537153648154316130)) = box30243_7_gram8_run0 := by decide +kernel

private def box30243_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram8_run0.bind (run row30243Orientation.signs 5 0x64baa186a68161436152))).map Grid.toRows)
private def box30243_7_gram8_run32 : Option (Grid 12) := box30243_7_gram8_run32Rows.map Grid.ofRows
private theorem box30243_7_gram8_run32_eq : (box30243_7_gram8_run0.bind (run row30243Orientation.signs 5 0x64baa186a68161436152)) = box30243_7_gram8_run32 := by decide +kernel

private theorem box30243_7_gram8_run : box30243_7_gram7_left.bind (run row30243Orientation.signs 37 0x64baa186a68161436152654364baa186a68186316431614361526543643164baa6818631614361526543643164baa681a18480312170b4978175a174a154845374537153648154316130) = box30243_7_gram8_run32 :=
  run_from_eq row30243Orientation.signs 32 5 0x64baa186a68161436152654364baa186a68186316431614361526543643164baa6818631614361526543643164baa681a18480312170b4978175a174a154845374537153648154316130 box30243_7_gram8_run0_eq (box30243_7_gram8_run32_eq)

private def box30243_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram8_run32 0 0 3 4 (3929564753454) false).map Grid.toRows)
private def box30243_7_gram8_left : Option (Grid 12) := box30243_7_gram8_leftRows.map Grid.ofRows
private theorem box30243_7_gram8_left_eq : splitChild? row30243Orientation.signs box30243_7_gram8_run32 0 0 3 4 (3929564753454) false = box30243_7_gram8_left := by decide +kernel

private def box30243_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram8_run32 0 0 3 4 (3929564753454) true).map Grid.toRows)
private def box30243_7_gram8_right : Option (Grid 12) := box30243_7_gram8_rightRows.map Grid.ofRows
private theorem box30243_7_gram8_right_eq : splitChild? row30243Orientation.signs box30243_7_gram8_run32 0 0 3 4 (3929564753454) true = box30243_7_gram8_right := by decide +kernel

private def box30243_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram8_left.bind (run row30243Orientation.signs 9 0x6043605264a8845360536543504354314031))).map Grid.toRows)
private def box30243_7_gram9_run0 : Option (Grid 12) := box30243_7_gram9_run0Rows.map Grid.ofRows
private theorem box30243_7_gram9_run0_eq : (box30243_7_gram8_left.bind (run row30243Orientation.signs 9 0x6043605264a8845360536543504354314031)) = box30243_7_gram9_run0 := by decide +kernel

private theorem box30243_7_gram9_run : box30243_7_gram8_left.bind (run row30243Orientation.signs 9 0x6043605264a8845360536543504354314031) = box30243_7_gram9_run0 :=
  box30243_7_gram9_run0_eq

def box30243_7_gram9 : Tree 12 := .close 9 0x6043605264a8845360536543504354314031
private theorem box30243_7_gram9_checked : box30243_7_gram9.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box30243_7_gram9_run (by decide +kernel)

private def box30243_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram8_right.bind (run row30243Orientation.signs 14 0x80538043506260526543604364a8845360535043a681863154314031))).map Grid.toRows)
private def box30243_7_gram10_run0 : Option (Grid 12) := box30243_7_gram10_run0Rows.map Grid.ofRows
private theorem box30243_7_gram10_run0_eq : (box30243_7_gram8_right.bind (run row30243Orientation.signs 14 0x80538043506260526543604364a8845360535043a681863154314031)) = box30243_7_gram10_run0 := by decide +kernel

private theorem box30243_7_gram10_run : box30243_7_gram8_right.bind (run row30243Orientation.signs 14 0x80538043506260526543604364a8845360535043a681863154314031) = box30243_7_gram10_run0 :=
  box30243_7_gram10_run0_eq

def box30243_7_gram10 : Tree 12 := .close 14 0x80538043506260526543604364a8845360535043a681863154314031
private theorem box30243_7_gram10_checked : box30243_7_gram10.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box30243_7_gram10_run (by decide +kernel)

def box30243_7_gram8 : Tree 12 := .split 37 0x64baa186a68161436152654364baa186a68186316431614361526543643164baa6818631614361526543643164baa681a18480312170b4978175a174a154845374537153648154316130 3 4 (3929564753454) box30243_7_gram9 box30243_7_gram10
private theorem box30243_7_gram8_checked : box30243_7_gram8.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box30243_7_gram8_run box30243_7_gram8_left_eq box30243_7_gram8_right_eq box30243_7_gram9_checked box30243_7_gram10_checked

private def box30243_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram7_right.bind (run row30243Orientation.signs 21 0x76a4a6737653a3416531643176806430613064ba61a8b497a186a184608384537453a681543180316130))).map Grid.toRows)
private def box30243_7_gram11_run0 : Option (Grid 12) := box30243_7_gram11_run0Rows.map Grid.ofRows
private theorem box30243_7_gram11_run0_eq : (box30243_7_gram7_right.bind (run row30243Orientation.signs 21 0x76a4a6737653a3416531643176806430613064ba61a8b497a186a184608384537453a681543180316130)) = box30243_7_gram11_run0 := by decide +kernel

private theorem box30243_7_gram11_run : box30243_7_gram7_right.bind (run row30243Orientation.signs 21 0x76a4a6737653a3416531643176806430613064ba61a8b497a186a184608384537453a681543180316130) = box30243_7_gram11_run0 :=
  box30243_7_gram11_run0_eq

def box30243_7_gram11 : Tree 12 := .close 21 0x76a4a6737653a3416531643176806430613064ba61a8b497a186a184608384537453a681543180316130
private theorem box30243_7_gram11_checked : box30243_7_gram11.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box30243_7_gram11_run (by decide +kernel)

def box30243_7_gram7 : Tree 12 := .split 3 0x643084534031 1 3 (51063009590272) box30243_7_gram8 box30243_7_gram11
private theorem box30243_7_gram7_checked : box30243_7_gram7.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box30243_7_gram7_run box30243_7_gram7_left_eq box30243_7_gram7_right_eq box30243_7_gram8_checked box30243_7_gram11_checked

private theorem box30243_7_gram12_run : box30243_7_gram6_right.bind (run row30243Orientation.signs 0 0x0) = box30243_7_gram6_right :=
  run_from_zero row30243Orientation.signs 0 box30243_7_gram6_right

private def box30243_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram6_right 0 0 1 3 (51063009590272) false).map Grid.toRows)
private def box30243_7_gram12_left : Option (Grid 12) := box30243_7_gram12_leftRows.map Grid.ofRows
private theorem box30243_7_gram12_left_eq : splitChild? row30243Orientation.signs box30243_7_gram6_right 0 0 1 3 (51063009590272) false = box30243_7_gram12_left := by decide +kernel

private def box30243_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram6_right 0 0 1 3 (51063009590272) true).map Grid.toRows)
private def box30243_7_gram12_right : Option (Grid 12) := box30243_7_gram12_rightRows.map Grid.ofRows
private theorem box30243_7_gram12_right_eq : splitChild? row30243Orientation.signs box30243_7_gram6_right 0 0 1 3 (51063009590272) true = box30243_7_gram12_right := by decide +kernel

private def box30243_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram12_left.bind (run row30243Orientation.signs 22 0x914393819143938191439381914393819143938191439381803121708175918484537153a681843140316130))).map Grid.toRows)
private def box30243_7_gram13_run0 : Option (Grid 12) := box30243_7_gram13_run0Rows.map Grid.ofRows
private theorem box30243_7_gram13_run0_eq : (box30243_7_gram12_left.bind (run row30243Orientation.signs 22 0x914393819143938191439381914393819143938191439381803121708175918484537153a681843140316130)) = box30243_7_gram13_run0 := by decide +kernel

private theorem box30243_7_gram13_run : box30243_7_gram12_left.bind (run row30243Orientation.signs 22 0x914393819143938191439381914393819143938191439381803121708175918484537153a681843140316130) = box30243_7_gram13_run0 :=
  box30243_7_gram13_run0_eq

private def box30243_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram13_run0 0 0 3 4 (40804802142640) false).map Grid.toRows)
private def box30243_7_gram13_left : Option (Grid 12) := box30243_7_gram13_leftRows.map Grid.ofRows
private theorem box30243_7_gram13_left_eq : splitChild? row30243Orientation.signs box30243_7_gram13_run0 0 0 3 4 (40804802142640) false = box30243_7_gram13_left := by decide +kernel

private def box30243_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram13_run0 0 0 3 4 (40804802142640) true).map Grid.toRows)
private def box30243_7_gram13_right : Option (Grid 12) := box30243_7_gram13_rightRows.map Grid.ofRows
private theorem box30243_7_gram13_right_eq : splitChild? row30243Orientation.signs box30243_7_gram13_run0 0 0 3 4 (40804802142640) true = box30243_7_gram13_right := by decide +kernel

private def box30243_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram13_left.bind (run row30243Orientation.signs 32 0x528772868276826576a476538643764365436431612064baa6b9b4a961a860a8a9b6a086a063a981a681a0419631863196baa6b961a8a9b6a186a3549143a981a68193819631863196baa6b961a8a9b69143a981968193819631a6b961a8a9b691438043a981a68196819381963161a8a574a174a154845374536053914393815041543140316430))).map Grid.toRows)
private def box30243_7_gram14_run0 : Option (Grid 12) := box30243_7_gram14_run0Rows.map Grid.ofRows
private theorem box30243_7_gram14_run0_eq : (box30243_7_gram13_left.bind (run row30243Orientation.signs 32 0x528772868276826576a476538643764365436431612064baa6b9b4a961a860a8a9b6a086a063a981a681a0419631863196baa6b961a8a9b6a186a3549143a981a68193819631863196baa6b961a8a9b69143a981968193819631a6b961a8a9b691438043a981a68196819381963161a8a574a174a154845374536053914393815041543140316430)) = box30243_7_gram14_run0 := by decide +kernel

private def box30243_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram14_run0.bind (run row30243Orientation.signs 32 0x528772868276826576a476538643764365436431612064baa6b9b4a961a860a8a9b6a086a063a981a681a0419631863196baa6b961a8a9b6a186a3549143a981a681938196318631))).map Grid.toRows)
private def box30243_7_gram14_run32 : Option (Grid 12) := box30243_7_gram14_run32Rows.map Grid.ofRows
private theorem box30243_7_gram14_run32_eq : (box30243_7_gram14_run0.bind (run row30243Orientation.signs 32 0x528772868276826576a476538643764365436431612064baa6b9b4a961a860a8a9b6a086a063a981a681a0419631863196baa6b961a8a9b6a186a3549143a981a681938196318631)) = box30243_7_gram14_run32 := by decide +kernel

private def box30243_7_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram14_run32.bind (run row30243Orientation.signs 4 0x5287728682768265))).map Grid.toRows)
private def box30243_7_gram14_run64 : Option (Grid 12) := box30243_7_gram14_run64Rows.map Grid.ofRows
private theorem box30243_7_gram14_run64_eq : (box30243_7_gram14_run32.bind (run row30243Orientation.signs 4 0x5287728682768265)) = box30243_7_gram14_run64 := by decide +kernel

private theorem box30243_7_gram14_run : box30243_7_gram13_left.bind (run row30243Orientation.signs 68 0x528772868276826576a476538643764365436431612064baa6b9b4a961a860a8a9b6a086a063a981a681a0419631863196baa6b961a8a9b6a186a3549143a981a68193819631863196baa6b961a8a9b69143a981968193819631a6b961a8a9b691438043a981a68196819381963161a8a574a174a154845374536053914393815041543140316430) = box30243_7_gram14_run64 :=
  run_from_eq row30243Orientation.signs 32 36 0x528772868276826576a476538643764365436431612064baa6b9b4a961a860a8a9b6a086a063a981a681a0419631863196baa6b961a8a9b6a186a3549143a981a68193819631863196baa6b961a8a9b69143a981968193819631a6b961a8a9b691438043a981a68196819381963161a8a574a174a154845374536053914393815041543140316430 box30243_7_gram14_run0_eq (run_from_eq row30243Orientation.signs 32 4 0x528772868276826576a476538643764365436431612064baa6b9b4a961a860a8a9b6a086a063a981a681a0419631863196baa6b961a8a9b6a186a3549143a981a681938196318631 box30243_7_gram14_run32_eq (box30243_7_gram14_run64_eq))

def box30243_7_gram14 : Tree 12 := .close 68 0x528772868276826576a476538643764365436431612064baa6b9b4a961a860a8a9b6a086a063a981a681a0419631863196baa6b961a8a9b6a186a3549143a981a68193819631863196baa6b961a8a9b69143a981968193819631a6b961a8a9b691438043a981a68196819381963161a8a574a174a154845374536053914393815041543140316430
private theorem box30243_7_gram14_checked : box30243_7_gram14.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box30243_7_gram14_run (by decide +kernel)

private def box30243_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram13_right.bind (run row30243Orientation.signs 13 0x938191439381a354914361a8a574a17474536053504354316430))).map Grid.toRows)
private def box30243_7_gram15_run0 : Option (Grid 12) := box30243_7_gram15_run0Rows.map Grid.ofRows
private theorem box30243_7_gram15_run0_eq : (box30243_7_gram13_right.bind (run row30243Orientation.signs 13 0x938191439381a354914361a8a574a17474536053504354316430)) = box30243_7_gram15_run0 := by decide +kernel

private theorem box30243_7_gram15_run : box30243_7_gram13_right.bind (run row30243Orientation.signs 13 0x938191439381a354914361a8a574a17474536053504354316430) = box30243_7_gram15_run0 :=
  box30243_7_gram15_run0_eq

private def box30243_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram15_run0 0 0 1 3 (36104805531526) false).map Grid.toRows)
private def box30243_7_gram15_left : Option (Grid 12) := box30243_7_gram15_leftRows.map Grid.ofRows
private theorem box30243_7_gram15_left_eq : splitChild? row30243Orientation.signs box30243_7_gram15_run0 0 0 1 3 (36104805531526) false = box30243_7_gram15_left := by decide +kernel

private def box30243_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram15_run0 0 0 1 3 (36104805531526) true).map Grid.toRows)
private def box30243_7_gram15_right : Option (Grid 12) := box30243_7_gram15_rightRows.map Grid.ofRows
private theorem box30243_7_gram15_right_eq : splitChild? row30243Orientation.signs box30243_7_gram15_run0 0 0 1 3 (36104805531526) true = box30243_7_gram15_right := by decide +kernel

private def box30243_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram15_left.bind (run row30243Orientation.signs 32 0x427664a576a465a4a564a654765476a34263645365423251643142702170421064baa6b9b4a8a9b6a974a5747093a97384537453715365439043a6819381a34196318631543140316130))).map Grid.toRows)
private def box30243_7_gram16_run0 : Option (Grid 12) := box30243_7_gram16_run0Rows.map Grid.ofRows
private theorem box30243_7_gram16_run0_eq : (box30243_7_gram15_left.bind (run row30243Orientation.signs 32 0x427664a576a465a4a564a654765476a34263645365423251643142702170421064baa6b9b4a8a9b6a974a5747093a97384537453715365439043a6819381a34196318631543140316130)) = box30243_7_gram16_run0 := by decide +kernel

private def box30243_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram16_run0.bind (run row30243Orientation.signs 5 0x427664a576a465a4a564))).map Grid.toRows)
private def box30243_7_gram16_run32 : Option (Grid 12) := box30243_7_gram16_run32Rows.map Grid.ofRows
private theorem box30243_7_gram16_run32_eq : (box30243_7_gram16_run0.bind (run row30243Orientation.signs 5 0x427664a576a465a4a564)) = box30243_7_gram16_run32 := by decide +kernel

private theorem box30243_7_gram16_run : box30243_7_gram15_left.bind (run row30243Orientation.signs 37 0x427664a576a465a4a564a654765476a34263645365423251643142702170421064baa6b9b4a8a9b6a974a5747093a97384537453715365439043a6819381a34196318631543140316130) = box30243_7_gram16_run32 :=
  run_from_eq row30243Orientation.signs 32 5 0x427664a576a465a4a564a654765476a34263645365423251643142702170421064baa6b9b4a8a9b6a974a5747093a97384537453715365439043a6819381a34196318631543140316130 box30243_7_gram16_run0_eq (box30243_7_gram16_run32_eq)

def box30243_7_gram16 : Tree 12 := .close 37 0x427664a576a465a4a564a654765476a34263645365423251643142702170421064baa6b9b4a8a9b6a974a5747093a97384537453715365439043a6819381a34196318631543140316130
private theorem box30243_7_gram16_checked : box30243_7_gram16.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box30243_7_gram16_run (by decide +kernel)

private def box30243_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram15_right.bind (run row30243Orientation.signs 19 0xa197a9b6a18697858175a174a973a67396737653745371537643954393816531643154316130))).map Grid.toRows)
private def box30243_7_gram17_run0 : Option (Grid 12) := box30243_7_gram17_run0Rows.map Grid.ofRows
private theorem box30243_7_gram17_run0_eq : (box30243_7_gram15_right.bind (run row30243Orientation.signs 19 0xa197a9b6a18697858175a174a973a67396737653745371537643954393816531643154316130)) = box30243_7_gram17_run0 := by decide +kernel

private theorem box30243_7_gram17_run : box30243_7_gram15_right.bind (run row30243Orientation.signs 19 0xa197a9b6a18697858175a174a973a67396737653745371537643954393816531643154316130) = box30243_7_gram17_run0 :=
  box30243_7_gram17_run0_eq

def box30243_7_gram17 : Tree 12 := .close 19 0xa197a9b6a18697858175a174a973a67396737653745371537643954393816531643154316130
private theorem box30243_7_gram17_checked : box30243_7_gram17.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box30243_7_gram17_run (by decide +kernel)

def box30243_7_gram15 : Tree 12 := .split 13 0x938191439381a354914361a8a574a17474536053504354316430 1 3 (36104805531526) box30243_7_gram16 box30243_7_gram17
private theorem box30243_7_gram15_checked : box30243_7_gram15.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box30243_7_gram15_run box30243_7_gram15_left_eq box30243_7_gram15_right_eq box30243_7_gram16_checked box30243_7_gram17_checked

def box30243_7_gram13 : Tree 12 := .split 22 0x914393819143938191439381914393819143938191439381803121708175918484537153a681843140316130 3 4 (40804802142640) box30243_7_gram14 box30243_7_gram15
private theorem box30243_7_gram13_checked : box30243_7_gram13.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box30243_7_gram13_run box30243_7_gram13_left_eq box30243_7_gram13_right_eq box30243_7_gram14_checked box30243_7_gram15_checked

private def box30243_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram12_right.bind (run row30243Orientation.signs 32 0x91b6b1a491a4a17474536143a98196815461436174a064baa9b6a186a086b476817591a471a4a174a673867376539681a341a0416531643174a0a970613064ba40a7b7a6a186a086a6738673706376539143904360529381a0819081a341a04165318031503164306130b497a1867685817591848453745371536153605350436531543140316130))).map Grid.toRows)
private def box30243_7_gram18_run0 : Option (Grid 12) := box30243_7_gram18_run0Rows.map Grid.ofRows
private theorem box30243_7_gram18_run0_eq : (box30243_7_gram12_right.bind (run row30243Orientation.signs 32 0x91b6b1a491a4a17474536143a98196815461436174a064baa9b6a186a086b476817591a471a4a174a673867376539681a341a0416531643174a0a970613064ba40a7b7a6a186a086a6738673706376539143904360529381a0819081a341a04165318031503164306130b497a1867685817591848453745371536153605350436531543140316130)) = box30243_7_gram18_run0 := by decide +kernel

private def box30243_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram18_run0.bind (run row30243Orientation.signs 32 0x91b6b1a491a4a17474536143a98196815461436174a064baa9b6a186a086b476817591a471a4a174a673867376539681a341a0416531643174a0a970613064ba40a7b7a6a186a086))).map Grid.toRows)
private def box30243_7_gram18_run32 : Option (Grid 12) := box30243_7_gram18_run32Rows.map Grid.ofRows
private theorem box30243_7_gram18_run32_eq : (box30243_7_gram18_run0.bind (run row30243Orientation.signs 32 0x91b6b1a491a4a17474536143a98196815461436174a064baa9b6a186a086b476817591a471a4a174a673867376539681a341a0416531643174a0a970613064ba40a7b7a6a186a086)) = box30243_7_gram18_run32 := by decide +kernel

private def box30243_7_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram18_run32.bind (run row30243Orientation.signs 4 0x91b6b1a491a4a174))).map Grid.toRows)
private def box30243_7_gram18_run64 : Option (Grid 12) := box30243_7_gram18_run64Rows.map Grid.ofRows
private theorem box30243_7_gram18_run64_eq : (box30243_7_gram18_run32.bind (run row30243Orientation.signs 4 0x91b6b1a491a4a174)) = box30243_7_gram18_run64 := by decide +kernel

private theorem box30243_7_gram18_run : box30243_7_gram12_right.bind (run row30243Orientation.signs 68 0x91b6b1a491a4a17474536143a98196815461436174a064baa9b6a186a086b476817591a471a4a174a673867376539681a341a0416531643174a0a970613064ba40a7b7a6a186a086a6738673706376539143904360529381a0819081a341a04165318031503164306130b497a1867685817591848453745371536153605350436531543140316130) = box30243_7_gram18_run64 :=
  run_from_eq row30243Orientation.signs 32 36 0x91b6b1a491a4a17474536143a98196815461436174a064baa9b6a186a086b476817591a471a4a174a673867376539681a341a0416531643174a0a970613064ba40a7b7a6a186a086a6738673706376539143904360529381a0819081a341a04165318031503164306130b497a1867685817591848453745371536153605350436531543140316130 box30243_7_gram18_run0_eq (run_from_eq row30243Orientation.signs 32 4 0x91b6b1a491a4a17474536143a98196815461436174a064baa9b6a186a086b476817591a471a4a174a673867376539681a341a0416531643174a0a970613064ba40a7b7a6a186a086 box30243_7_gram18_run32_eq (box30243_7_gram18_run64_eq))

def box30243_7_gram18 : Tree 12 := .close 68 0x91b6b1a491a4a17474536143a98196815461436174a064baa9b6a186a086b476817591a471a4a174a673867376539681a341a0416531643174a0a970613064ba40a7b7a6a186a086a6738673706376539143904360529381a0819081a341a04165318031503164306130b497a1867685817591848453745371536153605350436531543140316130
private theorem box30243_7_gram18_checked : box30243_7_gram18.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box30243_7_gram18_run (by decide +kernel)

def box30243_7_gram12 : Tree 12 := .split 0 0x0 1 3 (51063009590272) box30243_7_gram13 box30243_7_gram18
private theorem box30243_7_gram12_checked : box30243_7_gram12.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box30243_7_gram12_run box30243_7_gram12_left_eq box30243_7_gram12_right_eq box30243_7_gram13_checked box30243_7_gram18_checked

def box30243_7_gram6 : Tree 12 := .split 3 0x817571537183 3 4 (22367183448047) box30243_7_gram7 box30243_7_gram12
private theorem box30243_7_gram6_checked : box30243_7_gram6.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box30243_7_gram6_run box30243_7_gram6_left_eq box30243_7_gram6_right_eq box30243_7_gram7_checked box30243_7_gram12_checked

private def box30243_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram5_right.bind (run row30243Orientation.signs 10 0x5362653161303210316521536032653161303210))).map Grid.toRows)
private def box30243_7_gram19_run0 : Option (Grid 12) := box30243_7_gram19_run0Rows.map Grid.ofRows
private theorem box30243_7_gram19_run0_eq : (box30243_7_gram5_right.bind (run row30243Orientation.signs 10 0x5362653161303210316521536032653161303210)) = box30243_7_gram19_run0 := by decide +kernel

private theorem box30243_7_gram19_run : box30243_7_gram5_right.bind (run row30243Orientation.signs 10 0x5362653161303210316521536032653161303210) = box30243_7_gram19_run0 :=
  box30243_7_gram19_run0_eq

def box30243_7_gram19 : Tree 12 := .close 10 0x5362653161303210316521536032653161303210
private theorem box30243_7_gram19_checked : box30243_7_gram19.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box30243_7_gram19_run (by decide +kernel)

def box30243_7_gram5 : Tree 12 := .split 0 0x0 1 3 (80979417707764) box30243_7_gram6 box30243_7_gram19
private theorem box30243_7_gram5_checked : box30243_7_gram5.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box30243_7_gram5_run box30243_7_gram5_left_eq box30243_7_gram5_right_eq box30243_7_gram6_checked box30243_7_gram19_checked

def box30243_7_gram1 : Tree 12 := .split 0 0x0 3 4 (-14508053941138) box30243_7_gram2 box30243_7_gram5
private theorem box30243_7_gram1_checked : box30243_7_gram1.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30243_7_gram1_run box30243_7_gram1_left_eq box30243_7_gram1_right_eq box30243_7_gram2_checked box30243_7_gram5_checked

private theorem box30243_7_gram20_run : box30243_7_gram0_right.bind (run row30243Orientation.signs 0 0x0) = box30243_7_gram0_right :=
  run_from_zero row30243Orientation.signs 0 box30243_7_gram0_right

private def box30243_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram0_right 0 0 3 4 (132992895615604) false).map Grid.toRows)
private def box30243_7_gram20_left : Option (Grid 12) := box30243_7_gram20_leftRows.map Grid.ofRows
private theorem box30243_7_gram20_left_eq : splitChild? row30243Orientation.signs box30243_7_gram0_right 0 0 3 4 (132992895615604) false = box30243_7_gram20_left := by decide +kernel

private def box30243_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram0_right 0 0 3 4 (132992895615604) true).map Grid.toRows)
private def box30243_7_gram20_right : Option (Grid 12) := box30243_7_gram20_rightRows.map Grid.ofRows
private theorem box30243_7_gram20_right_eq : splitChild? row30243Orientation.signs box30243_7_gram0_right 0 0 3 4 (132992895615604) true = box30243_7_gram20_right := by decide +kernel

private theorem box30243_7_gram21_run : box30243_7_gram20_left.bind (run row30243Orientation.signs 0 0x0) = box30243_7_gram20_left :=
  run_from_zero row30243Orientation.signs 0 box30243_7_gram20_left

private def box30243_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram20_left 0 0 1 3 (80979417707764) false).map Grid.toRows)
private def box30243_7_gram21_left : Option (Grid 12) := box30243_7_gram21_leftRows.map Grid.ofRows
private theorem box30243_7_gram21_left_eq : splitChild? row30243Orientation.signs box30243_7_gram20_left 0 0 1 3 (80979417707764) false = box30243_7_gram21_left := by decide +kernel

private def box30243_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram20_left 0 0 1 3 (80979417707764) true).map Grid.toRows)
private def box30243_7_gram21_right : Option (Grid 12) := box30243_7_gram21_rightRows.map Grid.ofRows
private theorem box30243_7_gram21_right_eq : splitChild? row30243Orientation.signs box30243_7_gram20_left 0 0 1 3 (80979417707764) true = box30243_7_gram21_right := by decide +kernel

private def box30243_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram21_left.bind (run row30243Orientation.signs 5 0x54717483817571537183))).map Grid.toRows)
private def box30243_7_gram22_run0 : Option (Grid 12) := box30243_7_gram22_run0Rows.map Grid.ofRows
private theorem box30243_7_gram22_run0_eq : (box30243_7_gram21_left.bind (run row30243Orientation.signs 5 0x54717483817571537183)) = box30243_7_gram22_run0 := by decide +kernel

private theorem box30243_7_gram22_run : box30243_7_gram21_left.bind (run row30243Orientation.signs 5 0x54717483817571537183) = box30243_7_gram22_run0 :=
  box30243_7_gram22_run0_eq

private def box30243_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram22_run0 0 0 3 4 (96117658226418) false).map Grid.toRows)
private def box30243_7_gram22_left : Option (Grid 12) := box30243_7_gram22_leftRows.map Grid.ofRows
private theorem box30243_7_gram22_left_eq : splitChild? row30243Orientation.signs box30243_7_gram22_run0 0 0 3 4 (96117658226418) false = box30243_7_gram22_left := by decide +kernel

private def box30243_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram22_run0 0 0 3 4 (96117658226418) true).map Grid.toRows)
private def box30243_7_gram22_right : Option (Grid 12) := box30243_7_gram22_rightRows.map Grid.ofRows
private theorem box30243_7_gram22_right_eq : splitChild? row30243Orientation.signs box30243_7_gram22_run0 0 0 3 4 (96117658226418) true = box30243_7_gram22_right := by decide +kernel

private theorem box30243_7_gram23_run : box30243_7_gram22_left.bind (run row30243Orientation.signs 0 0x0) = box30243_7_gram22_left :=
  run_from_zero row30243Orientation.signs 0 box30243_7_gram22_left

private def box30243_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram22_left 0 0 1 3 (51063009590272) false).map Grid.toRows)
private def box30243_7_gram23_left : Option (Grid 12) := box30243_7_gram23_leftRows.map Grid.ofRows
private theorem box30243_7_gram23_left_eq : splitChild? row30243Orientation.signs box30243_7_gram22_left 0 0 1 3 (51063009590272) false = box30243_7_gram23_left := by decide +kernel

private def box30243_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram22_left 0 0 1 3 (51063009590272) true).map Grid.toRows)
private def box30243_7_gram23_right : Option (Grid 12) := box30243_7_gram23_rightRows.map Grid.ofRows
private theorem box30243_7_gram23_right_eq : splitChild? row30243Orientation.signs box30243_7_gram22_left 0 0 1 3 (51063009590272) true = box30243_7_gram23_right := by decide +kernel

private def box30243_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram23_left.bind (run row30243Orientation.signs 13 0x9143938191439381914393819143817593848453715354314031))).map Grid.toRows)
private def box30243_7_gram24_run0 : Option (Grid 12) := box30243_7_gram24_run0Rows.map Grid.ofRows
private theorem box30243_7_gram24_run0_eq : (box30243_7_gram23_left.bind (run row30243Orientation.signs 13 0x9143938191439381914393819143817593848453715354314031)) = box30243_7_gram24_run0 := by decide +kernel

private theorem box30243_7_gram24_run : box30243_7_gram23_left.bind (run row30243Orientation.signs 13 0x9143938191439381914393819143817593848453715354314031) = box30243_7_gram24_run0 :=
  box30243_7_gram24_run0_eq

private def box30243_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram24_run0 0 0 3 4 (77680039531825) false).map Grid.toRows)
private def box30243_7_gram24_left : Option (Grid 12) := box30243_7_gram24_leftRows.map Grid.ofRows
private theorem box30243_7_gram24_left_eq : splitChild? row30243Orientation.signs box30243_7_gram24_run0 0 0 3 4 (77680039531825) false = box30243_7_gram24_left := by decide +kernel

private def box30243_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram24_run0 0 0 3 4 (77680039531825) true).map Grid.toRows)
private def box30243_7_gram24_right : Option (Grid 12) := box30243_7_gram24_rightRows.map Grid.ofRows
private theorem box30243_7_gram24_right_eq : splitChild? row30243Orientation.signs box30243_7_gram24_run0 0 0 3 4 (77680039531825) true = box30243_7_gram24_right := by decide +kernel

private def box30243_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram24_left.bind (run row30243Orientation.signs 11 0x9143a9819381a1747453605391435043543140316430))).map Grid.toRows)
private def box30243_7_gram25_run0 : Option (Grid 12) := box30243_7_gram25_run0Rows.map Grid.ofRows
private theorem box30243_7_gram25_run0_eq : (box30243_7_gram24_left.bind (run row30243Orientation.signs 11 0x9143a9819381a1747453605391435043543140316430)) = box30243_7_gram25_run0 := by decide +kernel

private theorem box30243_7_gram25_run : box30243_7_gram24_left.bind (run row30243Orientation.signs 11 0x9143a9819381a1747453605391435043543140316430) = box30243_7_gram25_run0 :=
  box30243_7_gram25_run0_eq

private def box30243_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram25_run0 0 0 1 3 (36104805531526) false).map Grid.toRows)
private def box30243_7_gram25_left : Option (Grid 12) := box30243_7_gram25_leftRows.map Grid.ofRows
private theorem box30243_7_gram25_left_eq : splitChild? row30243Orientation.signs box30243_7_gram25_run0 0 0 1 3 (36104805531526) false = box30243_7_gram25_left := by decide +kernel

private def box30243_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram25_run0 0 0 1 3 (36104805531526) true).map Grid.toRows)
private def box30243_7_gram25_right : Option (Grid 12) := box30243_7_gram25_rightRows.map Grid.ofRows
private theorem box30243_7_gram25_right_eq : splitChild? row30243Orientation.signs box30243_7_gram25_run0 0 0 1 3 (36104805531526) true = box30243_7_gram25_right := by decide +kernel

private def box30243_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram25_left.bind (run row30243Orientation.signs 22 0x96baa6b9a9b6a974978374838491a981a681938193419631a174745381537153914393819341863154316130))).map Grid.toRows)
private def box30243_7_gram26_run0 : Option (Grid 12) := box30243_7_gram26_run0Rows.map Grid.ofRows
private theorem box30243_7_gram26_run0_eq : (box30243_7_gram25_left.bind (run row30243Orientation.signs 22 0x96baa6b9a9b6a974978374838491a981a681938193419631a174745381537153914393819341863154316130)) = box30243_7_gram26_run0 := by decide +kernel

private theorem box30243_7_gram26_run : box30243_7_gram25_left.bind (run row30243Orientation.signs 22 0x96baa6b9a9b6a974978374838491a981a681938193419631a174745381537153914393819341863154316130) = box30243_7_gram26_run0 :=
  box30243_7_gram26_run0_eq

def box30243_7_gram26 : Tree 12 := .close 22 0x96baa6b9a9b6a974978374838491a981a681938193419631a174745381537153914393819341863154316130
private theorem box30243_7_gram26_checked : box30243_7_gram26.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box30243_7_gram26_run (by decide +kernel)

private def box30243_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram25_right.bind (run row30243Orientation.signs 22 0xa8616130a6b9a9b68175a174967386737653745371536153605376435043a681938165316431543140316130))).map Grid.toRows)
private def box30243_7_gram27_run0 : Option (Grid 12) := box30243_7_gram27_run0Rows.map Grid.ofRows
private theorem box30243_7_gram27_run0_eq : (box30243_7_gram25_right.bind (run row30243Orientation.signs 22 0xa8616130a6b9a9b68175a174967386737653745371536153605376435043a681938165316431543140316130)) = box30243_7_gram27_run0 := by decide +kernel

private theorem box30243_7_gram27_run : box30243_7_gram25_right.bind (run row30243Orientation.signs 22 0xa8616130a6b9a9b68175a174967386737653745371536153605376435043a681938165316431543140316130) = box30243_7_gram27_run0 :=
  box30243_7_gram27_run0_eq

def box30243_7_gram27 : Tree 12 := .close 22 0xa8616130a6b9a9b68175a174967386737653745371536153605376435043a681938165316431543140316130
private theorem box30243_7_gram27_checked : box30243_7_gram27.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box30243_7_gram27_run (by decide +kernel)

def box30243_7_gram25 : Tree 12 := .split 11 0x9143a9819381a1747453605391435043543140316430 1 3 (36104805531526) box30243_7_gram26 box30243_7_gram27
private theorem box30243_7_gram25_checked : box30243_7_gram25.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box30243_7_gram25_run box30243_7_gram25_left_eq box30243_7_gram25_right_eq box30243_7_gram26_checked box30243_7_gram27_checked

private def box30243_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram24_right.bind (run row30243Orientation.signs 32 0x605260516531503161b9b1a8a197a9b697858175b1943194a17495839673745371536153954391435043a681768193419631543140316130978593853194a174958374536053954391435043a9819381934154314031))).map Grid.toRows)
private def box30243_7_gram28_run0 : Option (Grid 12) := box30243_7_gram28_run0Rows.map Grid.ofRows
private theorem box30243_7_gram28_run0_eq : (box30243_7_gram24_right.bind (run row30243Orientation.signs 32 0x605260516531503161b9b1a8a197a9b697858175b1943194a17495839673745371536153954391435043a681768193419631543140316130978593853194a174958374536053954391435043a9819381934154314031)) = box30243_7_gram28_run0 := by decide +kernel

private def box30243_7_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram28_run0.bind (run row30243Orientation.signs 11 0x605260516531503161b9b1a8a197a9b697858175b194))).map Grid.toRows)
private def box30243_7_gram28_run32 : Option (Grid 12) := box30243_7_gram28_run32Rows.map Grid.ofRows
private theorem box30243_7_gram28_run32_eq : (box30243_7_gram28_run0.bind (run row30243Orientation.signs 11 0x605260516531503161b9b1a8a197a9b697858175b194)) = box30243_7_gram28_run32 := by decide +kernel

private theorem box30243_7_gram28_run : box30243_7_gram24_right.bind (run row30243Orientation.signs 43 0x605260516531503161b9b1a8a197a9b697858175b1943194a17495839673745371536153954391435043a681768193419631543140316130978593853194a174958374536053954391435043a9819381934154314031) = box30243_7_gram28_run32 :=
  run_from_eq row30243Orientation.signs 32 11 0x605260516531503161b9b1a8a197a9b697858175b1943194a17495839673745371536153954391435043a681768193419631543140316130978593853194a174958374536053954391435043a9819381934154314031 box30243_7_gram28_run0_eq (box30243_7_gram28_run32_eq)

def box30243_7_gram28 : Tree 12 := .close 43 0x605260516531503161b9b1a8a197a9b697858175b1943194a17495839673745371536153954391435043a681768193419631543140316130978593853194a174958374536053954391435043a9819381934154314031
private theorem box30243_7_gram28_checked : box30243_7_gram28.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box30243_7_gram28_run (by decide +kernel)

def box30243_7_gram24 : Tree 12 := .split 13 0x9143938191439381914393819143817593848453715354314031 3 4 (77680039531825) box30243_7_gram25 box30243_7_gram28
private theorem box30243_7_gram24_checked : box30243_7_gram24.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box30243_7_gram24_run box30243_7_gram24_left_eq box30243_7_gram24_right_eq box30243_7_gram25_checked box30243_7_gram28_checked

private def box30243_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram23_right.bind (run row30243Orientation.signs 32 0x2065658360835083806386b99681b86165316130b1a8a186b194867376539143605276819381605165318031503161308175918484538153715361536053504354314031))).map Grid.toRows)
private def box30243_7_gram29_run0 : Option (Grid 12) := box30243_7_gram29_run0Rows.map Grid.ofRows
private theorem box30243_7_gram29_run0_eq : (box30243_7_gram23_right.bind (run row30243Orientation.signs 32 0x2065658360835083806386b99681b86165316130b1a8a186b194867376539143605276819381605165318031503161308175918484538153715361536053504354314031)) = box30243_7_gram29_run0 := by decide +kernel

private def box30243_7_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram29_run0.bind (run row30243Orientation.signs 2 0x20656583))).map Grid.toRows)
private def box30243_7_gram29_run32 : Option (Grid 12) := box30243_7_gram29_run32Rows.map Grid.ofRows
private theorem box30243_7_gram29_run32_eq : (box30243_7_gram29_run0.bind (run row30243Orientation.signs 2 0x20656583)) = box30243_7_gram29_run32 := by decide +kernel

private theorem box30243_7_gram29_run : box30243_7_gram23_right.bind (run row30243Orientation.signs 34 0x2065658360835083806386b99681b86165316130b1a8a186b194867376539143605276819381605165318031503161308175918484538153715361536053504354314031) = box30243_7_gram29_run32 :=
  run_from_eq row30243Orientation.signs 32 2 0x2065658360835083806386b99681b86165316130b1a8a186b194867376539143605276819381605165318031503161308175918484538153715361536053504354314031 box30243_7_gram29_run0_eq (box30243_7_gram29_run32_eq)

def box30243_7_gram29 : Tree 12 := .close 34 0x2065658360835083806386b99681b86165316130b1a8a186b194867376539143605276819381605165318031503161308175918484538153715361536053504354314031
private theorem box30243_7_gram29_checked : box30243_7_gram29.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box30243_7_gram29_run (by decide +kernel)

def box30243_7_gram23 : Tree 12 := .split 0 0x0 1 3 (51063009590272) box30243_7_gram24 box30243_7_gram29
private theorem box30243_7_gram23_checked : box30243_7_gram23.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box30243_7_gram23_run box30243_7_gram23_left_eq box30243_7_gram23_right_eq box30243_7_gram24_checked box30243_7_gram29_checked

private def box30243_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram22_right.bind (run row30243Orientation.signs 3 0x918484538431))).map Grid.toRows)
private def box30243_7_gram30_run0 : Option (Grid 12) := box30243_7_gram30_run0Rows.map Grid.ofRows
private theorem box30243_7_gram30_run0_eq : (box30243_7_gram22_right.bind (run row30243Orientation.signs 3 0x918484538431)) = box30243_7_gram30_run0 := by decide +kernel

private theorem box30243_7_gram30_run : box30243_7_gram22_right.bind (run row30243Orientation.signs 3 0x918484538431) = box30243_7_gram30_run0 :=
  box30243_7_gram30_run0_eq

private def box30243_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram30_run0 0 0 1 3 (51063009590272) false).map Grid.toRows)
private def box30243_7_gram30_left : Option (Grid 12) := box30243_7_gram30_leftRows.map Grid.ofRows
private theorem box30243_7_gram30_left_eq : splitChild? row30243Orientation.signs box30243_7_gram30_run0 0 0 1 3 (51063009590272) false = box30243_7_gram30_left := by decide +kernel

private def box30243_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram30_run0 0 0 1 3 (51063009590272) true).map Grid.toRows)
private def box30243_7_gram30_right : Option (Grid 12) := box30243_7_gram30_rightRows.map Grid.ofRows
private theorem box30243_7_gram30_right_eq : splitChild? row30243Orientation.signs box30243_7_gram30_run0 0 0 1 3 (51063009590272) true = box30243_7_gram30_right := by decide +kernel

private def box30243_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram30_left.bind (run row30243Orientation.signs 12 0x319491839381934191439381934181757153914393819341))).map Grid.toRows)
private def box30243_7_gram31_run0 : Option (Grid 12) := box30243_7_gram31_run0Rows.map Grid.ofRows
private theorem box30243_7_gram31_run0_eq : (box30243_7_gram30_left.bind (run row30243Orientation.signs 12 0x319491839381934191439381934181757153914393819341)) = box30243_7_gram31_run0 := by decide +kernel

private theorem box30243_7_gram31_run : box30243_7_gram30_left.bind (run row30243Orientation.signs 12 0x319491839381934191439381934181757153914393819341) = box30243_7_gram31_run0 :=
  box30243_7_gram31_run0_eq

def box30243_7_gram31 : Tree 12 := .close 12 0x319491839381934191439381934181757153914393819341
private theorem box30243_7_gram31_checked : box30243_7_gram31.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box30243_7_gram31_run (by decide +kernel)

private def box30243_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram30_right.bind (run row30243Orientation.signs 24 0x86b99681b8616130b1a8a1868673765391436052938160815031768050878175b1949174745371536531543180316130))).map Grid.toRows)
private def box30243_7_gram32_run0 : Option (Grid 12) := box30243_7_gram32_run0Rows.map Grid.ofRows
private theorem box30243_7_gram32_run0_eq : (box30243_7_gram30_right.bind (run row30243Orientation.signs 24 0x86b99681b8616130b1a8a1868673765391436052938160815031768050878175b1949174745371536531543180316130)) = box30243_7_gram32_run0 := by decide +kernel

private theorem box30243_7_gram32_run : box30243_7_gram30_right.bind (run row30243Orientation.signs 24 0x86b99681b8616130b1a8a1868673765391436052938160815031768050878175b1949174745371536531543180316130) = box30243_7_gram32_run0 :=
  box30243_7_gram32_run0_eq

def box30243_7_gram32 : Tree 12 := .close 24 0x86b99681b8616130b1a8a1868673765391436052938160815031768050878175b1949174745371536531543180316130
private theorem box30243_7_gram32_checked : box30243_7_gram32.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box30243_7_gram32_run (by decide +kernel)

def box30243_7_gram30 : Tree 12 := .split 3 0x918484538431 1 3 (51063009590272) box30243_7_gram31 box30243_7_gram32
private theorem box30243_7_gram30_checked : box30243_7_gram30.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box30243_7_gram30_run box30243_7_gram30_left_eq box30243_7_gram30_right_eq box30243_7_gram31_checked box30243_7_gram32_checked

def box30243_7_gram22 : Tree 12 := .split 5 0x54717483817571537183 3 4 (96117658226418) box30243_7_gram23 box30243_7_gram30
private theorem box30243_7_gram22_checked : box30243_7_gram22.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box30243_7_gram22_run box30243_7_gram22_left_eq box30243_7_gram22_right_eq box30243_7_gram23_checked box30243_7_gram30_checked

private def box30243_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram21_right.bind (run row30243Orientation.signs 10 0x5362653161303210316521536032653161303210))).map Grid.toRows)
private def box30243_7_gram33_run0 : Option (Grid 12) := box30243_7_gram33_run0Rows.map Grid.ofRows
private theorem box30243_7_gram33_run0_eq : (box30243_7_gram21_right.bind (run row30243Orientation.signs 10 0x5362653161303210316521536032653161303210)) = box30243_7_gram33_run0 := by decide +kernel

private theorem box30243_7_gram33_run : box30243_7_gram21_right.bind (run row30243Orientation.signs 10 0x5362653161303210316521536032653161303210) = box30243_7_gram33_run0 :=
  box30243_7_gram33_run0_eq

def box30243_7_gram33 : Tree 12 := .close 10 0x5362653161303210316521536032653161303210
private theorem box30243_7_gram33_checked : box30243_7_gram33.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box30243_7_gram33_run (by decide +kernel)

def box30243_7_gram21 : Tree 12 := .split 0 0x0 1 3 (80979417707764) box30243_7_gram22 box30243_7_gram33
private theorem box30243_7_gram21_checked : box30243_7_gram21.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box30243_7_gram21_run box30243_7_gram21_left_eq box30243_7_gram21_right_eq box30243_7_gram22_checked box30243_7_gram33_checked

private theorem box30243_7_gram34_run : box30243_7_gram20_right.bind (run row30243Orientation.signs 0 0x0) = box30243_7_gram20_right :=
  run_from_zero row30243Orientation.signs 0 box30243_7_gram20_right

private def box30243_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram20_right 0 0 1 3 (80979417707764) false).map Grid.toRows)
private def box30243_7_gram34_left : Option (Grid 12) := box30243_7_gram34_leftRows.map Grid.ofRows
private theorem box30243_7_gram34_left_eq : splitChild? row30243Orientation.signs box30243_7_gram20_right 0 0 1 3 (80979417707764) false = box30243_7_gram34_left := by decide +kernel

private def box30243_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram20_right 0 0 1 3 (80979417707764) true).map Grid.toRows)
private def box30243_7_gram34_right : Option (Grid 12) := box30243_7_gram34_rightRows.map Grid.ofRows
private theorem box30243_7_gram34_right_eq : splitChild? row30243Orientation.signs box30243_7_gram20_right 0 0 1 3 (80979417707764) true = box30243_7_gram34_right := by decide +kernel

private def box30243_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram34_left.bind (run row30243Orientation.signs 3 0x817571537183))).map Grid.toRows)
private def box30243_7_gram35_run0 : Option (Grid 12) := box30243_7_gram35_run0Rows.map Grid.ofRows
private theorem box30243_7_gram35_run0_eq : (box30243_7_gram34_left.bind (run row30243Orientation.signs 3 0x817571537183)) = box30243_7_gram35_run0 := by decide +kernel

private theorem box30243_7_gram35_run : box30243_7_gram34_left.bind (run row30243Orientation.signs 3 0x817571537183) = box30243_7_gram35_run0 :=
  box30243_7_gram35_run0_eq

private def box30243_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram35_run0 0 0 3 4 (169868133004790) false).map Grid.toRows)
private def box30243_7_gram35_left : Option (Grid 12) := box30243_7_gram35_leftRows.map Grid.ofRows
private theorem box30243_7_gram35_left_eq : splitChild? row30243Orientation.signs box30243_7_gram35_run0 0 0 3 4 (169868133004790) false = box30243_7_gram35_left := by decide +kernel

private def box30243_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram35_run0 0 0 3 4 (169868133004790) true).map Grid.toRows)
private def box30243_7_gram35_right : Option (Grid 12) := box30243_7_gram35_rightRows.map Grid.ofRows
private theorem box30243_7_gram35_right_eq : splitChild? row30243Orientation.signs box30243_7_gram35_run0 0 0 3 4 (169868133004790) true = box30243_7_gram35_right := by decide +kernel

private def box30243_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram35_left.bind (run row30243Orientation.signs 4 0x5471918474838453))).map Grid.toRows)
private def box30243_7_gram36_run0 : Option (Grid 12) := box30243_7_gram36_run0Rows.map Grid.ofRows
private theorem box30243_7_gram36_run0_eq : (box30243_7_gram35_left.bind (run row30243Orientation.signs 4 0x5471918474838453)) = box30243_7_gram36_run0 := by decide +kernel

private theorem box30243_7_gram36_run : box30243_7_gram35_left.bind (run row30243Orientation.signs 4 0x5471918474838453) = box30243_7_gram36_run0 :=
  box30243_7_gram36_run0_eq

private def box30243_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram36_run0 0 0 1 3 (51063009590272) false).map Grid.toRows)
private def box30243_7_gram36_left : Option (Grid 12) := box30243_7_gram36_leftRows.map Grid.ofRows
private theorem box30243_7_gram36_left_eq : splitChild? row30243Orientation.signs box30243_7_gram36_run0 0 0 1 3 (51063009590272) false = box30243_7_gram36_left := by decide +kernel

private def box30243_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_7_gram36_run0 0 0 1 3 (51063009590272) true).map Grid.toRows)
private def box30243_7_gram36_right : Option (Grid 12) := box30243_7_gram36_rightRows.map Grid.ofRows
private theorem box30243_7_gram36_right_eq : splitChild? row30243Orientation.signs box30243_7_gram36_run0 0 0 1 3 (51063009590272) true = box30243_7_gram36_right := by decide +kernel

private def box30243_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram36_left.bind (run row30243Orientation.signs 4 0x3194918393819341))).map Grid.toRows)
private def box30243_7_gram37_run0 : Option (Grid 12) := box30243_7_gram37_run0Rows.map Grid.ofRows
private theorem box30243_7_gram37_run0_eq : (box30243_7_gram36_left.bind (run row30243Orientation.signs 4 0x3194918393819341)) = box30243_7_gram37_run0 := by decide +kernel

private theorem box30243_7_gram37_run : box30243_7_gram36_left.bind (run row30243Orientation.signs 4 0x3194918393819341) = box30243_7_gram37_run0 :=
  box30243_7_gram37_run0_eq

def box30243_7_gram37 : Tree 12 := .close 4 0x3194918393819341
private theorem box30243_7_gram37_checked : box30243_7_gram37.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram36_left = true :=
  Tree.checkToFrom_close_eq box30243_7_gram37_run (by decide +kernel)

private def box30243_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram36_right.bind (run row30243Orientation.signs 7 0x3194938181759174745371535431))).map Grid.toRows)
private def box30243_7_gram38_run0 : Option (Grid 12) := box30243_7_gram38_run0Rows.map Grid.ofRows
private theorem box30243_7_gram38_run0_eq : (box30243_7_gram36_right.bind (run row30243Orientation.signs 7 0x3194938181759174745371535431)) = box30243_7_gram38_run0 := by decide +kernel

private theorem box30243_7_gram38_run : box30243_7_gram36_right.bind (run row30243Orientation.signs 7 0x3194938181759174745371535431) = box30243_7_gram38_run0 :=
  box30243_7_gram38_run0_eq

def box30243_7_gram38 : Tree 12 := .close 7 0x3194938181759174745371535431
private theorem box30243_7_gram38_checked : box30243_7_gram38.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram36_right = true :=
  Tree.checkToFrom_close_eq box30243_7_gram38_run (by decide +kernel)

def box30243_7_gram36 : Tree 12 := .split 4 0x5471918474838453 1 3 (51063009590272) box30243_7_gram37 box30243_7_gram38
private theorem box30243_7_gram36_checked : box30243_7_gram36.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram35_left = true :=
  Tree.checkToFrom_split_eq box30243_7_gram36_run box30243_7_gram36_left_eq box30243_7_gram36_right_eq box30243_7_gram37_checked box30243_7_gram38_checked

private def box30243_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram35_right.bind (run row30243Orientation.signs 5 0x71545473745354717430))).map Grid.toRows)
private def box30243_7_gram39_run0 : Option (Grid 12) := box30243_7_gram39_run0Rows.map Grid.ofRows
private theorem box30243_7_gram39_run0_eq : (box30243_7_gram35_right.bind (run row30243Orientation.signs 5 0x71545473745354717430)) = box30243_7_gram39_run0 := by decide +kernel

private theorem box30243_7_gram39_run : box30243_7_gram35_right.bind (run row30243Orientation.signs 5 0x71545473745354717430) = box30243_7_gram39_run0 :=
  box30243_7_gram39_run0_eq

def box30243_7_gram39 : Tree 12 := .close 5 0x71545473745354717430
private theorem box30243_7_gram39_checked : box30243_7_gram39.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram35_right = true :=
  Tree.checkToFrom_close_eq box30243_7_gram39_run (by decide +kernel)

def box30243_7_gram35 : Tree 12 := .split 3 0x817571537183 3 4 (169868133004790) box30243_7_gram36 box30243_7_gram39
private theorem box30243_7_gram35_checked : box30243_7_gram35.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram34_left = true :=
  Tree.checkToFrom_split_eq box30243_7_gram35_run box30243_7_gram35_left_eq box30243_7_gram35_right_eq box30243_7_gram36_checked box30243_7_gram39_checked

private def box30243_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_7_gram34_right.bind (run row30243Orientation.signs 10 0x5362653161303210316521536032653161303210))).map Grid.toRows)
private def box30243_7_gram40_run0 : Option (Grid 12) := box30243_7_gram40_run0Rows.map Grid.ofRows
private theorem box30243_7_gram40_run0_eq : (box30243_7_gram34_right.bind (run row30243Orientation.signs 10 0x5362653161303210316521536032653161303210)) = box30243_7_gram40_run0 := by decide +kernel

private theorem box30243_7_gram40_run : box30243_7_gram34_right.bind (run row30243Orientation.signs 10 0x5362653161303210316521536032653161303210) = box30243_7_gram40_run0 :=
  box30243_7_gram40_run0_eq

def box30243_7_gram40 : Tree 12 := .close 10 0x5362653161303210316521536032653161303210
private theorem box30243_7_gram40_checked : box30243_7_gram40.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box30243_7_gram40_run (by decide +kernel)

def box30243_7_gram34 : Tree 12 := .split 0 0x0 1 3 (80979417707764) box30243_7_gram35 box30243_7_gram40
private theorem box30243_7_gram34_checked : box30243_7_gram34.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box30243_7_gram34_run box30243_7_gram34_left_eq box30243_7_gram34_right_eq box30243_7_gram35_checked box30243_7_gram40_checked

def box30243_7_gram20 : Tree 12 := .split 0 0x0 3 4 (132992895615604) box30243_7_gram21 box30243_7_gram34
private theorem box30243_7_gram20_checked : box30243_7_gram20.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30243_7_gram20_run box30243_7_gram20_left_eq box30243_7_gram20_right_eq box30243_7_gram21_checked box30243_7_gram34_checked

def box30243_7_gram0 : Tree 12 := .split 6 0x765361532153605343813180 3 4 (59242420837233) box30243_7_gram1 box30243_7_gram20
private theorem box30243_7_gram0_checked : box30243_7_gram0.checkToFrom row30243Orientation.signs (fun _ => false) box30243_7_start = true :=
  Tree.checkToFrom_split_eq box30243_7_gram0_run box30243_7_gram0_left_eq box30243_7_gram0_right_eq box30243_7_gram1_checked box30243_7_gram20_checked

def box30243_7 : CoherenceTree 12 := .box box30243_7_gram0

theorem box30243_7_checked : box30243_7.withAngles row30243Pattern row30243Orientation.signs row30243Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30243Pattern) (s := row30243Orientation.signs) (cuts := row30243Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box30243_7_gram0)
    box30243_7_start_eq box30243_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
