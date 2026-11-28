module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_31_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram199_right.bind (run row30328Orientation.signs 2 0x65a7ba75))).map Grid.toRows)
private def box30328_31_gram223_run0 : Option (Grid 12) := box30328_31_gram223_run0Rows.map Grid.ofRows
private theorem box30328_31_gram223_run0_eq : (box30328_31_gram199_right.bind (run row30328Orientation.signs 2 0x65a7ba75)) = box30328_31_gram223_run0 := by decide +kernel

private theorem box30328_31_gram223_run : box30328_31_gram199_right.bind (run row30328Orientation.signs 2 0x65a7ba75) = box30328_31_gram223_run0 :=
  box30328_31_gram223_run0_eq

private def box30328_31_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram223_run0 0 0 0 5 (97653386698533) false).map Grid.toRows)
private def box30328_31_gram223_left : Option (Grid 12) := box30328_31_gram223_leftRows.map Grid.ofRows
private theorem box30328_31_gram223_left_eq : splitChild? row30328Orientation.signs box30328_31_gram223_run0 0 0 0 5 (97653386698533) false = box30328_31_gram223_left := by decide +kernel

private def box30328_31_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram223_run0 0 0 0 5 (97653386698533) true).map Grid.toRows)
private def box30328_31_gram223_right : Option (Grid 12) := box30328_31_gram223_rightRows.map Grid.ofRows
private theorem box30328_31_gram223_right_eq : splitChild? row30328Orientation.signs box30328_31_gram223_run0 0 0 0 5 (97653386698533) true = box30328_31_gram223_right := by decide +kernel

private def box30328_31_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram223_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_31_gram224_run0 : Option (Grid 12) := box30328_31_gram224_run0Rows.map Grid.ofRows
private theorem box30328_31_gram224_run0_eq : (box30328_31_gram223_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_31_gram224_run0 := by decide +kernel

private theorem box30328_31_gram224_run : box30328_31_gram223_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_31_gram224_run0 :=
  box30328_31_gram224_run0_eq

private def box30328_31_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram224_run0 0 0 0 7 (142471575078895) false).map Grid.toRows)
private def box30328_31_gram224_left : Option (Grid 12) := box30328_31_gram224_leftRows.map Grid.ofRows
private theorem box30328_31_gram224_left_eq : splitChild? row30328Orientation.signs box30328_31_gram224_run0 0 0 0 7 (142471575078895) false = box30328_31_gram224_left := by decide +kernel

private def box30328_31_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram224_run0 0 0 0 7 (142471575078895) true).map Grid.toRows)
private def box30328_31_gram224_right : Option (Grid 12) := box30328_31_gram224_rightRows.map Grid.ofRows
private theorem box30328_31_gram224_right_eq : splitChild? row30328Orientation.signs box30328_31_gram224_run0 0 0 0 7 (142471575078895) true = box30328_31_gram224_right := by decide +kernel

private def box30328_31_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram224_left.bind (run row30328Orientation.signs 8 0x5320a120312053a7a372a07232707120))).map Grid.toRows)
private def box30328_31_gram225_run0 : Option (Grid 12) := box30328_31_gram225_run0Rows.map Grid.ofRows
private theorem box30328_31_gram225_run0_eq : (box30328_31_gram224_left.bind (run row30328Orientation.signs 8 0x5320a120312053a7a372a07232707120)) = box30328_31_gram225_run0 := by decide +kernel

private theorem box30328_31_gram225_run : box30328_31_gram224_left.bind (run row30328Orientation.signs 8 0x5320a120312053a7a372a07232707120) = box30328_31_gram225_run0 :=
  box30328_31_gram225_run0_eq

private def box30328_31_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram225_run0 0 0 5 7 (-150627160340864) false).map Grid.toRows)
private def box30328_31_gram225_left : Option (Grid 12) := box30328_31_gram225_leftRows.map Grid.ofRows
private theorem box30328_31_gram225_left_eq : splitChild? row30328Orientation.signs box30328_31_gram225_run0 0 0 5 7 (-150627160340864) false = box30328_31_gram225_left := by decide +kernel

private def box30328_31_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram225_run0 0 0 5 7 (-150627160340864) true).map Grid.toRows)
private def box30328_31_gram225_right : Option (Grid 12) := box30328_31_gram225_rightRows.map Grid.ofRows
private theorem box30328_31_gram225_right_eq : splitChild? row30328Orientation.signs box30328_31_gram225_run0 0 0 5 7 (-150627160340864) true = box30328_31_gram225_right := by decide +kernel

private def box30328_31_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram225_left.bind (run row30328Orientation.signs 2 0x71a5ba75))).map Grid.toRows)
private def box30328_31_gram226_run0 : Option (Grid 12) := box30328_31_gram226_run0Rows.map Grid.ofRows
private theorem box30328_31_gram226_run0_eq : (box30328_31_gram225_left.bind (run row30328Orientation.signs 2 0x71a5ba75)) = box30328_31_gram226_run0 := by decide +kernel

private theorem box30328_31_gram226_run : box30328_31_gram225_left.bind (run row30328Orientation.signs 2 0x71a5ba75) = box30328_31_gram226_run0 :=
  box30328_31_gram226_run0_eq

private def box30328_31_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram226_run0 0 0 0 5 (86448839603442) false).map Grid.toRows)
private def box30328_31_gram226_left : Option (Grid 12) := box30328_31_gram226_leftRows.map Grid.ofRows
private theorem box30328_31_gram226_left_eq : splitChild? row30328Orientation.signs box30328_31_gram226_run0 0 0 0 5 (86448839603442) false = box30328_31_gram226_left := by decide +kernel

private def box30328_31_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram226_run0 0 0 0 5 (86448839603442) true).map Grid.toRows)
private def box30328_31_gram226_right : Option (Grid 12) := box30328_31_gram226_rightRows.map Grid.ofRows
private theorem box30328_31_gram226_right_eq : splitChild? row30328Orientation.signs box30328_31_gram226_run0 0 0 0 5 (86448839603442) true = box30328_31_gram226_right := by decide +kernel

private theorem box30328_31_gram227_run : box30328_31_gram226_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram226_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram226_left

private def box30328_31_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram226_left 0 0 0 7 (131267027983804) false).map Grid.toRows)
private def box30328_31_gram227_left : Option (Grid 12) := box30328_31_gram227_leftRows.map Grid.ofRows
private theorem box30328_31_gram227_left_eq : splitChild? row30328Orientation.signs box30328_31_gram226_left 0 0 0 7 (131267027983804) false = box30328_31_gram227_left := by decide +kernel

private def box30328_31_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram226_left 0 0 0 7 (131267027983804) true).map Grid.toRows)
private def box30328_31_gram227_right : Option (Grid 12) := box30328_31_gram227_rightRows.map Grid.ofRows
private theorem box30328_31_gram227_right_eq : splitChild? row30328Orientation.signs box30328_31_gram226_left 0 0 0 7 (131267027983804) true = box30328_31_gram227_right := by decide +kernel

private def box30328_31_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram227_left.bind (run row30328Orientation.signs 5 0xa075a072a052a2707250))).map Grid.toRows)
private def box30328_31_gram228_run0 : Option (Grid 12) := box30328_31_gram228_run0Rows.map Grid.ofRows
private theorem box30328_31_gram228_run0_eq : (box30328_31_gram227_left.bind (run row30328Orientation.signs 5 0xa075a072a052a2707250)) = box30328_31_gram228_run0 := by decide +kernel

private theorem box30328_31_gram228_run : box30328_31_gram227_left.bind (run row30328Orientation.signs 5 0xa075a072a052a2707250) = box30328_31_gram228_run0 :=
  box30328_31_gram228_run0_eq

def box30328_31_gram228 : Tree 12 := .close 5 0xa075a072a052a2707250
private theorem box30328_31_gram228_checked : box30328_31_gram228.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram227_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram228_run (by decide +kernel)

private def box30328_31_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram227_right.bind (run row30328Orientation.signs 6 0x50a7a075a073a07272507230))).map Grid.toRows)
private def box30328_31_gram229_run0 : Option (Grid 12) := box30328_31_gram229_run0Rows.map Grid.ofRows
private theorem box30328_31_gram229_run0_eq : (box30328_31_gram227_right.bind (run row30328Orientation.signs 6 0x50a7a075a073a07272507230)) = box30328_31_gram229_run0 := by decide +kernel

private theorem box30328_31_gram229_run : box30328_31_gram227_right.bind (run row30328Orientation.signs 6 0x50a7a075a073a07272507230) = box30328_31_gram229_run0 :=
  box30328_31_gram229_run0_eq

def box30328_31_gram229 : Tree 12 := .close 6 0x50a7a075a073a07272507230
private theorem box30328_31_gram229_checked : box30328_31_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram227_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram229_run (by decide +kernel)

def box30328_31_gram227 : Tree 12 := .split 0 0x0 0 7 (131267027983804) box30328_31_gram228 box30328_31_gram229
private theorem box30328_31_gram227_checked : box30328_31_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram226_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram227_run box30328_31_gram227_left_eq box30328_31_gram227_right_eq box30328_31_gram228_checked box30328_31_gram229_checked

private def box30328_31_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram226_right.bind (run row30328Orientation.signs 3 0x71a5a1b72150))).map Grid.toRows)
private def box30328_31_gram230_run0 : Option (Grid 12) := box30328_31_gram230_run0Rows.map Grid.ofRows
private theorem box30328_31_gram230_run0_eq : (box30328_31_gram226_right.bind (run row30328Orientation.signs 3 0x71a5a1b72150)) = box30328_31_gram230_run0 := by decide +kernel

private theorem box30328_31_gram230_run : box30328_31_gram226_right.bind (run row30328Orientation.signs 3 0x71a5a1b72150) = box30328_31_gram230_run0 :=
  box30328_31_gram230_run0_eq

private def box30328_31_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram230_run0 0 0 0 7 (131267027983804) false).map Grid.toRows)
private def box30328_31_gram230_left : Option (Grid 12) := box30328_31_gram230_leftRows.map Grid.ofRows
private theorem box30328_31_gram230_left_eq : splitChild? row30328Orientation.signs box30328_31_gram230_run0 0 0 0 7 (131267027983804) false = box30328_31_gram230_left := by decide +kernel

private def box30328_31_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram230_run0 0 0 0 7 (131267027983804) true).map Grid.toRows)
private def box30328_31_gram230_right : Option (Grid 12) := box30328_31_gram230_rightRows.map Grid.ofRows
private theorem box30328_31_gram230_right_eq : splitChild? row30328Orientation.signs box30328_31_gram230_run0 0 0 0 7 (131267027983804) true = box30328_31_gram230_right := by decide +kernel

private def box30328_31_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram230_left.bind (run row30328Orientation.signs 13 0xb0a5b075b073b3a2a372a072b27172a0a2703270725071507120))).map Grid.toRows)
private def box30328_31_gram231_run0 : Option (Grid 12) := box30328_31_gram231_run0Rows.map Grid.ofRows
private theorem box30328_31_gram231_run0_eq : (box30328_31_gram230_left.bind (run row30328Orientation.signs 13 0xb0a5b075b073b3a2a372a072b27172a0a2703270725071507120)) = box30328_31_gram231_run0 := by decide +kernel

private theorem box30328_31_gram231_run : box30328_31_gram230_left.bind (run row30328Orientation.signs 13 0xb0a5b075b073b3a2a372a072b27172a0a2703270725071507120) = box30328_31_gram231_run0 :=
  box30328_31_gram231_run0_eq

def box30328_31_gram231 : Tree 12 := .close 13 0xb0a5b075b073b3a2a372a072b27172a0a2703270725071507120
private theorem box30328_31_gram231_checked : box30328_31_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram230_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram231_run (by decide +kernel)

private def box30328_31_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram230_right.bind (run row30328Orientation.signs 21 0x7053537075305320321053b731b7b3a5b1a571a5a1755320a1207120312053a7a372a072327072507230))).map Grid.toRows)
private def box30328_31_gram232_run0 : Option (Grid 12) := box30328_31_gram232_run0Rows.map Grid.ofRows
private theorem box30328_31_gram232_run0_eq : (box30328_31_gram230_right.bind (run row30328Orientation.signs 21 0x7053537075305320321053b731b7b3a5b1a571a5a1755320a1207120312053a7a372a072327072507230)) = box30328_31_gram232_run0 := by decide +kernel

private theorem box30328_31_gram232_run : box30328_31_gram230_right.bind (run row30328Orientation.signs 21 0x7053537075305320321053b731b7b3a5b1a571a5a1755320a1207120312053a7a372a072327072507230) = box30328_31_gram232_run0 :=
  box30328_31_gram232_run0_eq

def box30328_31_gram232 : Tree 12 := .close 21 0x7053537075305320321053b731b7b3a5b1a571a5a1755320a1207120312053a7a372a072327072507230
private theorem box30328_31_gram232_checked : box30328_31_gram232.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram230_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram232_run (by decide +kernel)

def box30328_31_gram230 : Tree 12 := .split 3 0x71a5a1b72150 0 7 (131267027983804) box30328_31_gram231 box30328_31_gram232
private theorem box30328_31_gram230_checked : box30328_31_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram226_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram230_run box30328_31_gram230_left_eq box30328_31_gram230_right_eq box30328_31_gram231_checked box30328_31_gram232_checked

def box30328_31_gram226 : Tree 12 := .split 2 0x71a5ba75 0 5 (86448839603442) box30328_31_gram227 box30328_31_gram230
private theorem box30328_31_gram226_checked : box30328_31_gram226.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram225_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram226_run box30328_31_gram226_left_eq box30328_31_gram226_right_eq box30328_31_gram227_checked box30328_31_gram230_checked

private def box30328_31_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram225_right.bind (run row30328Orientation.signs 13 0x53705320321053b731b7b3a571a5a3b7a1b7b3a7b3a571a5ba75))).map Grid.toRows)
private def box30328_31_gram233_run0 : Option (Grid 12) := box30328_31_gram233_run0Rows.map Grid.ofRows
private theorem box30328_31_gram233_run0_eq : (box30328_31_gram225_right.bind (run row30328Orientation.signs 13 0x53705320321053b731b7b3a571a5a3b7a1b7b3a7b3a571a5ba75)) = box30328_31_gram233_run0 := by decide +kernel

private theorem box30328_31_gram233_run : box30328_31_gram225_right.bind (run row30328Orientation.signs 13 0x53705320321053b731b7b3a571a5a3b7a1b7b3a7b3a571a5ba75) = box30328_31_gram233_run0 :=
  box30328_31_gram233_run0_eq

def box30328_31_gram233 : Tree 12 := .close 13 0x53705320321053b731b7b3a571a5a3b7a1b7b3a7b3a571a5ba75
private theorem box30328_31_gram233_checked : box30328_31_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram225_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram233_run (by decide +kernel)

def box30328_31_gram225 : Tree 12 := .split 8 0x5320a120312053a7a372a07232707120 5 7 (-150627160340864) box30328_31_gram226 box30328_31_gram233
private theorem box30328_31_gram225_checked : box30328_31_gram225.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram224_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram225_run box30328_31_gram225_left_eq box30328_31_gram225_right_eq box30328_31_gram226_checked box30328_31_gram233_checked

private def box30328_31_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram224_right.bind (run row30328Orientation.signs 20 0x8650805353b7b3a5a372a072532072a6a672657260723270712053a772a6a073a672a37232707230))).map Grid.toRows)
private def box30328_31_gram234_run0 : Option (Grid 12) := box30328_31_gram234_run0Rows.map Grid.ofRows
private theorem box30328_31_gram234_run0_eq : (box30328_31_gram224_right.bind (run row30328Orientation.signs 20 0x8650805353b7b3a5a372a072532072a6a672657260723270712053a772a6a073a672a37232707230)) = box30328_31_gram234_run0 := by decide +kernel

private theorem box30328_31_gram234_run : box30328_31_gram224_right.bind (run row30328Orientation.signs 20 0x8650805353b7b3a5a372a072532072a6a672657260723270712053a772a6a073a672a37232707230) = box30328_31_gram234_run0 :=
  box30328_31_gram234_run0_eq

private def box30328_31_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram234_run0 0 0 5 7 (-150627160340864) false).map Grid.toRows)
private def box30328_31_gram234_left : Option (Grid 12) := box30328_31_gram234_leftRows.map Grid.ofRows
private theorem box30328_31_gram234_left_eq : splitChild? row30328Orientation.signs box30328_31_gram234_run0 0 0 5 7 (-150627160340864) false = box30328_31_gram234_left := by decide +kernel

private def box30328_31_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram234_run0 0 0 5 7 (-150627160340864) true).map Grid.toRows)
private def box30328_31_gram234_right : Option (Grid 12) := box30328_31_gram234_rightRows.map Grid.ofRows
private theorem box30328_31_gram234_right_eq : splitChild? row30328Orientation.signs box30328_31_gram234_run0 0 0 5 7 (-150627160340864) true = box30328_31_gram234_right := by decide +kernel

private def box30328_31_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram234_left.bind (run row30328Orientation.signs 26 0x5320321053b7b3763276317671a5a1637163a672a3726372617261523270726076206520632031206073637263b8b3a5ba756572))).map Grid.toRows)
private def box30328_31_gram235_run0 : Option (Grid 12) := box30328_31_gram235_run0Rows.map Grid.ofRows
private theorem box30328_31_gram235_run0_eq : (box30328_31_gram234_left.bind (run row30328Orientation.signs 26 0x5320321053b7b3763276317671a5a1637163a672a3726372617261523270726076206520632031206073637263b8b3a5ba756572)) = box30328_31_gram235_run0 := by decide +kernel

private theorem box30328_31_gram235_run : box30328_31_gram234_left.bind (run row30328Orientation.signs 26 0x5320321053b7b3763276317671a5a1637163a672a3726372617261523270726076206520632031206073637263b8b3a5ba756572) = box30328_31_gram235_run0 :=
  box30328_31_gram235_run0_eq

def box30328_31_gram235 : Tree 12 := .close 26 0x5320321053b7b3763276317671a5a1637163a672a3726372617261523270726076206520632031206073637263b8b3a5ba756572
private theorem box30328_31_gram235_checked : box30328_31_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram234_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram235_run (by decide +kernel)

private def box30328_31_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram234_right.bind (run row30328Orientation.signs 19 0x508685766583607387538653805363727632653263a032a0a23063b8a3b753b7b3a7b3a5ba75))).map Grid.toRows)
private def box30328_31_gram236_run0 : Option (Grid 12) := box30328_31_gram236_run0Rows.map Grid.ofRows
private theorem box30328_31_gram236_run0_eq : (box30328_31_gram234_right.bind (run row30328Orientation.signs 19 0x508685766583607387538653805363727632653263a032a0a23063b8a3b753b7b3a7b3a5ba75)) = box30328_31_gram236_run0 := by decide +kernel

private theorem box30328_31_gram236_run : box30328_31_gram234_right.bind (run row30328Orientation.signs 19 0x508685766583607387538653805363727632653263a032a0a23063b8a3b753b7b3a7b3a5ba75) = box30328_31_gram236_run0 :=
  box30328_31_gram236_run0_eq

def box30328_31_gram236 : Tree 12 := .close 19 0x508685766583607387538653805363727632653263a032a0a23063b8a3b753b7b3a7b3a5ba75
private theorem box30328_31_gram236_checked : box30328_31_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram234_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram236_run (by decide +kernel)

def box30328_31_gram234 : Tree 12 := .split 20 0x8650805353b7b3a5a372a072532072a6a672657260723270712053a772a6a073a672a37232707230 5 7 (-150627160340864) box30328_31_gram235 box30328_31_gram236
private theorem box30328_31_gram234_checked : box30328_31_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram224_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram234_run box30328_31_gram234_left_eq box30328_31_gram234_right_eq box30328_31_gram235_checked box30328_31_gram236_checked

def box30328_31_gram224 : Tree 12 := .split 1 0x2150 0 7 (142471575078895) box30328_31_gram225 box30328_31_gram234
private theorem box30328_31_gram224_checked : box30328_31_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram223_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram224_run box30328_31_gram224_left_eq box30328_31_gram224_right_eq box30328_31_gram225_checked box30328_31_gram234_checked

private theorem box30328_31_gram237_run : box30328_31_gram223_right.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram223_right :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram223_right

private def box30328_31_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram223_right 0 0 0 7 (142471575078895) false).map Grid.toRows)
private def box30328_31_gram237_left : Option (Grid 12) := box30328_31_gram237_leftRows.map Grid.ofRows
private theorem box30328_31_gram237_left_eq : splitChild? row30328Orientation.signs box30328_31_gram223_right 0 0 0 7 (142471575078895) false = box30328_31_gram237_left := by decide +kernel

private def box30328_31_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram223_right 0 0 0 7 (142471575078895) true).map Grid.toRows)
private def box30328_31_gram237_right : Option (Grid 12) := box30328_31_gram237_rightRows.map Grid.ofRows
private theorem box30328_31_gram237_right_eq : splitChild? row30328Orientation.signs box30328_31_gram223_right 0 0 0 7 (142471575078895) true = box30328_31_gram237_right := by decide +kernel

private def box30328_31_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram237_left.bind (run row30328Orientation.signs 1 0xa072))).map Grid.toRows)
private def box30328_31_gram238_run0 : Option (Grid 12) := box30328_31_gram238_run0Rows.map Grid.ofRows
private theorem box30328_31_gram238_run0_eq : (box30328_31_gram237_left.bind (run row30328Orientation.signs 1 0xa072)) = box30328_31_gram238_run0 := by decide +kernel

private theorem box30328_31_gram238_run : box30328_31_gram237_left.bind (run row30328Orientation.signs 1 0xa072) = box30328_31_gram238_run0 :=
  box30328_31_gram238_run0_eq

private def box30328_31_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram238_run0 0 0 5 7 (-150627160340864) false).map Grid.toRows)
private def box30328_31_gram238_left : Option (Grid 12) := box30328_31_gram238_leftRows.map Grid.ofRows
private theorem box30328_31_gram238_left_eq : splitChild? row30328Orientation.signs box30328_31_gram238_run0 0 0 5 7 (-150627160340864) false = box30328_31_gram238_left := by decide +kernel

private def box30328_31_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram238_run0 0 0 5 7 (-150627160340864) true).map Grid.toRows)
private def box30328_31_gram238_right : Option (Grid 12) := box30328_31_gram238_rightRows.map Grid.ofRows
private theorem box30328_31_gram238_right_eq : splitChild? row30328Orientation.signs box30328_31_gram238_run0 0 0 5 7 (-150627160340864) true = box30328_31_gram238_right := by decide +kernel

private def box30328_31_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram238_left.bind (run row30328Orientation.signs 5 0x71a5b2a7b2a6a1b5ba75))).map Grid.toRows)
private def box30328_31_gram239_run0 : Option (Grid 12) := box30328_31_gram239_run0Rows.map Grid.ofRows
private theorem box30328_31_gram239_run0_eq : (box30328_31_gram238_left.bind (run row30328Orientation.signs 5 0x71a5b2a7b2a6a1b5ba75)) = box30328_31_gram239_run0 := by decide +kernel

private theorem box30328_31_gram239_run : box30328_31_gram238_left.bind (run row30328Orientation.signs 5 0x71a5b2a7b2a6a1b5ba75) = box30328_31_gram239_run0 :=
  box30328_31_gram239_run0_eq

private def box30328_31_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram239_run0 0 0 0 5 (108857933793623) false).map Grid.toRows)
private def box30328_31_gram239_left : Option (Grid 12) := box30328_31_gram239_leftRows.map Grid.ofRows
private theorem box30328_31_gram239_left_eq : splitChild? row30328Orientation.signs box30328_31_gram239_run0 0 0 0 5 (108857933793623) false = box30328_31_gram239_left := by decide +kernel

private def box30328_31_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram239_run0 0 0 0 5 (108857933793623) true).map Grid.toRows)
private def box30328_31_gram239_right : Option (Grid 12) := box30328_31_gram239_rightRows.map Grid.ofRows
private theorem box30328_31_gram239_right_eq : splitChild? row30328Orientation.signs box30328_31_gram239_run0 0 0 0 5 (108857933793623) true = box30328_31_gram239_right := by decide +kernel

private def box30328_31_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram239_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150))).map Grid.toRows)
private def box30328_31_gram240_run0 : Option (Grid 12) := box30328_31_gram240_run0Rows.map Grid.ofRows
private theorem box30328_31_gram240_run0_eq : (box30328_31_gram239_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150)) = box30328_31_gram240_run0 := by decide +kernel

private theorem box30328_31_gram240_run : box30328_31_gram239_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150) = box30328_31_gram240_run0 :=
  box30328_31_gram240_run0_eq

private def box30328_31_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram240_run0 0 0 0 7 (131267027983804) false).map Grid.toRows)
private def box30328_31_gram240_left : Option (Grid 12) := box30328_31_gram240_leftRows.map Grid.ofRows
private theorem box30328_31_gram240_left_eq : splitChild? row30328Orientation.signs box30328_31_gram240_run0 0 0 0 7 (131267027983804) false = box30328_31_gram240_left := by decide +kernel

private def box30328_31_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram240_run0 0 0 0 7 (131267027983804) true).map Grid.toRows)
private def box30328_31_gram240_right : Option (Grid 12) := box30328_31_gram240_rightRows.map Grid.ofRows
private theorem box30328_31_gram240_right_eq : splitChild? row30328Orientation.signs box30328_31_gram240_run0 0 0 0 7 (131267027983804) true = box30328_31_gram240_right := by decide +kernel

private def box30328_31_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram240_left.bind (run row30328Orientation.signs 32 0x762060b8b0877286827686756583b073807387538653825380537053637276b165b053708650823071305320321053b731b7b3a5b1a5a175b073a37261726072b3a03270532071207210321053b731b7b3a5b1a571a5b0a5a175a372a07272a03270532071203120721053a7b0a771a5a372a172a07272a032707120))).map Grid.toRows)
private def box30328_31_gram241_run0 : Option (Grid 12) := box30328_31_gram241_run0Rows.map Grid.ofRows
private theorem box30328_31_gram241_run0_eq : (box30328_31_gram240_left.bind (run row30328Orientation.signs 32 0x762060b8b0877286827686756583b073807387538653825380537053637276b165b053708650823071305320321053b731b7b3a5b1a5a175b073a37261726072b3a03270532071207210321053b731b7b3a5b1a571a5b0a5a175a372a07272a03270532071203120721053a7b0a771a5a372a172a07272a032707120)) = box30328_31_gram241_run0 := by decide +kernel

private def box30328_31_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram241_run0.bind (run row30328Orientation.signs 30 0x762060b8b0877286827686756583b073807387538653825380537053637276b165b053708650823071305320321053b731b7b3a5b1a5a175b073a372))).map Grid.toRows)
private def box30328_31_gram241_run32 : Option (Grid 12) := box30328_31_gram241_run32Rows.map Grid.ofRows
private theorem box30328_31_gram241_run32_eq : (box30328_31_gram241_run0.bind (run row30328Orientation.signs 30 0x762060b8b0877286827686756583b073807387538653825380537053637276b165b053708650823071305320321053b731b7b3a5b1a5a175b073a372)) = box30328_31_gram241_run32 := by decide +kernel

private theorem box30328_31_gram241_run : box30328_31_gram240_left.bind (run row30328Orientation.signs 62 0x762060b8b0877286827686756583b073807387538653825380537053637276b165b053708650823071305320321053b731b7b3a5b1a5a175b073a37261726072b3a03270532071207210321053b731b7b3a5b1a571a5b0a5a175a372a07272a03270532071203120721053a7b0a771a5a372a172a07272a032707120) = box30328_31_gram241_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x762060b8b0877286827686756583b073807387538653825380537053637276b165b053708650823071305320321053b731b7b3a5b1a5a175b073a37261726072b3a03270532071207210321053b731b7b3a5b1a571a5b0a5a175a372a07272a03270532071203120721053a7b0a771a5a372a172a07272a032707120 box30328_31_gram241_run0_eq (box30328_31_gram241_run32_eq)

def box30328_31_gram241 : Tree 12 := .close 62 0x762060b8b0877286827686756583b073807387538653825380537053637276b165b053708650823071305320321053b731b7b3a5b1a5a175b073a37261726072b3a03270532071207210321053b731b7b3a5b1a571a5b0a5a175a372a07272a03270532071203120721053a7b0a771a5a372a172a07272a032707120
private theorem box30328_31_gram241_checked : box30328_31_gram241.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram240_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram241_run (by decide +kernel)

private def box30328_31_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram240_right.bind (run row30328Orientation.signs 32 0x7632321063b88653637265b0b3a072a031505320321063b853b731b7b3a5b1a571a5a175b073b3a2a372a172a0726072b05272a03270865053207120312053a7b2a7b2a672a6a0738073a6726572a372a072607232707230))).map Grid.toRows)
private def box30328_31_gram242_run0 : Option (Grid 12) := box30328_31_gram242_run0Rows.map Grid.ofRows
private theorem box30328_31_gram242_run0_eq : (box30328_31_gram240_right.bind (run row30328Orientation.signs 32 0x7632321063b88653637265b0b3a072a031505320321063b853b731b7b3a5b1a571a5a175b073b3a2a372a172a0726072b05272a03270865053207120312053a7b2a7b2a672a6a0738073a6726572a372a072607232707230)) = box30328_31_gram242_run0 := by decide +kernel

private def box30328_31_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram242_run0.bind (run row30328Orientation.signs 12 0x7632321063b88653637265b0b3a072a031505320321063b8))).map Grid.toRows)
private def box30328_31_gram242_run32 : Option (Grid 12) := box30328_31_gram242_run32Rows.map Grid.ofRows
private theorem box30328_31_gram242_run32_eq : (box30328_31_gram242_run0.bind (run row30328Orientation.signs 12 0x7632321063b88653637265b0b3a072a031505320321063b8)) = box30328_31_gram242_run32 := by decide +kernel

private theorem box30328_31_gram242_run : box30328_31_gram240_right.bind (run row30328Orientation.signs 44 0x7632321063b88653637265b0b3a072a031505320321063b853b731b7b3a5b1a571a5a175b073b3a2a372a172a0726072b05272a03270865053207120312053a7b2a7b2a672a6a0738073a6726572a372a072607232707230) = box30328_31_gram242_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x7632321063b88653637265b0b3a072a031505320321063b853b731b7b3a5b1a571a5a175b073b3a2a372a172a0726072b05272a03270865053207120312053a7b2a7b2a672a6a0738073a6726572a372a072607232707230 box30328_31_gram242_run0_eq (box30328_31_gram242_run32_eq)

def box30328_31_gram242 : Tree 12 := .close 44 0x7632321063b88653637265b0b3a072a031505320321063b853b731b7b3a5b1a571a5a175b073b3a2a372a172a0726072b05272a03270865053207120312053a7b2a7b2a672a6a0738073a6726572a372a072607232707230
private theorem box30328_31_gram242_checked : box30328_31_gram242.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram240_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram242_run (by decide +kernel)

def box30328_31_gram240 : Tree 12 := .split 4 0x71a5a1b771202150 0 7 (131267027983804) box30328_31_gram241 box30328_31_gram242
private theorem box30328_31_gram240_checked : box30328_31_gram240.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram239_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram240_run box30328_31_gram240_left_eq box30328_31_gram240_right_eq box30328_31_gram241_checked box30328_31_gram242_checked

private def box30328_31_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram239_right.bind (run row30328Orientation.signs 3 0x3120b0522150))).map Grid.toRows)
private def box30328_31_gram243_run0 : Option (Grid 12) := box30328_31_gram243_run0Rows.map Grid.ofRows
private theorem box30328_31_gram243_run0_eq : (box30328_31_gram239_right.bind (run row30328Orientation.signs 3 0x3120b0522150)) = box30328_31_gram243_run0 := by decide +kernel

private theorem box30328_31_gram243_run : box30328_31_gram239_right.bind (run row30328Orientation.signs 3 0x3120b0522150) = box30328_31_gram243_run0 :=
  box30328_31_gram243_run0_eq

private def box30328_31_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram243_run0 0 0 0 7 (131267027983804) false).map Grid.toRows)
private def box30328_31_gram243_left : Option (Grid 12) := box30328_31_gram243_leftRows.map Grid.ofRows
private theorem box30328_31_gram243_left_eq : splitChild? row30328Orientation.signs box30328_31_gram243_run0 0 0 0 7 (131267027983804) false = box30328_31_gram243_left := by decide +kernel

private def box30328_31_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram243_run0 0 0 0 7 (131267027983804) true).map Grid.toRows)
private def box30328_31_gram243_right : Option (Grid 12) := box30328_31_gram243_rightRows.map Grid.ofRows
private theorem box30328_31_gram243_right_eq : splitChild? row30328Orientation.signs box30328_31_gram243_run0 0 0 0 7 (131267027983804) true = box30328_31_gram243_right := by decide +kernel

private def box30328_31_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram243_left.bind (run row30328Orientation.signs 32 0x865285326532321063b882b6b265658386538253637265b072a0315082305320321063b853b7b073b352865031505320b210321053b731b7a072607265b0b3a0b073a372b052b3a072a0b2103210b0736572a3723172a0726072b052b271b3a072a032a0b1a571a5a175b073a372a072b052b271b3a072a03270b0a771a5a372a172a07272a032707120))).map Grid.toRows)
private def box30328_31_gram244_run0 : Option (Grid 12) := box30328_31_gram244_run0Rows.map Grid.ofRows
private theorem box30328_31_gram244_run0_eq : (box30328_31_gram243_left.bind (run row30328Orientation.signs 32 0x865285326532321063b882b6b265658386538253637265b072a0315082305320321063b853b7b073b352865031505320b210321053b731b7a072607265b0b3a0b073a372b052b3a072a0b2103210b0736572a3723172a0726072b052b271b3a072a032a0b1a571a5a175b073a372a072b052b271b3a072a03270b0a771a5a372a172a07272a032707120)) = box30328_31_gram244_run0 := by decide +kernel

private def box30328_31_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram244_run0.bind (run row30328Orientation.signs 32 0x865285326532321063b882b6b265658386538253637265b072a0315082305320321063b853b7b073b352865031505320b210321053b731b7a072607265b0b3a0b073a372b052b3a072a0))).map Grid.toRows)
private def box30328_31_gram244_run32 : Option (Grid 12) := box30328_31_gram244_run32Rows.map Grid.ofRows
private theorem box30328_31_gram244_run32_eq : (box30328_31_gram244_run0.bind (run row30328Orientation.signs 32 0x865285326532321063b882b6b265658386538253637265b072a0315082305320321063b853b7b073b352865031505320b210321053b731b7a072607265b0b3a0b073a372b052b3a072a0)) = box30328_31_gram244_run32 := by decide +kernel

private def box30328_31_gram244_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram244_run32.bind (run row30328Orientation.signs 5 0x865285326532321063b8))).map Grid.toRows)
private def box30328_31_gram244_run64 : Option (Grid 12) := box30328_31_gram244_run64Rows.map Grid.ofRows
private theorem box30328_31_gram244_run64_eq : (box30328_31_gram244_run32.bind (run row30328Orientation.signs 5 0x865285326532321063b8)) = box30328_31_gram244_run64 := by decide +kernel

private theorem box30328_31_gram244_run : box30328_31_gram243_left.bind (run row30328Orientation.signs 69 0x865285326532321063b882b6b265658386538253637265b072a0315082305320321063b853b7b073b352865031505320b210321053b731b7a072607265b0b3a0b073a372b052b3a072a0b2103210b0736572a3723172a0726072b052b271b3a072a032a0b1a571a5a175b073a372a072b052b271b3a072a03270b0a771a5a372a172a07272a032707120) = box30328_31_gram244_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x865285326532321063b882b6b265658386538253637265b072a0315082305320321063b853b7b073b352865031505320b210321053b731b7a072607265b0b3a0b073a372b052b3a072a0b2103210b0736572a3723172a0726072b052b271b3a072a032a0b1a571a5a175b073a372a072b052b271b3a072a03270b0a771a5a372a172a07272a032707120 box30328_31_gram244_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x865285326532321063b882b6b265658386538253637265b072a0315082305320321063b853b7b073b352865031505320b210321053b731b7a072607265b0b3a0b073a372b052b3a072a0 box30328_31_gram244_run32_eq (box30328_31_gram244_run64_eq))

def box30328_31_gram244 : Tree 12 := .close 69 0x865285326532321063b882b6b265658386538253637265b072a0315082305320321063b853b7b073b352865031505320b210321053b731b7a072607265b0b3a0b073a372b052b3a072a0b2103210b0736572a3723172a0726072b052b271b3a072a032a0b1a571a5a175b073a372a072b052b271b3a072a03270b0a771a5a372a172a07272a032707120
private theorem box30328_31_gram244_checked : box30328_31_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram243_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram244_run (by decide +kernel)

private def box30328_31_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram243_right.bind (run row30328Orientation.signs 32 0x7632321063b88653637265b031505320321063b853b731b7b0736052b3a0b1a571a5a175b073b3a2a372a172a072b05272a0327086507120b2a7a07380736572a07260727230))).map Grid.toRows)
private def box30328_31_gram245_run0 : Option (Grid 12) := box30328_31_gram245_run0Rows.map Grid.ofRows
private theorem box30328_31_gram245_run0_eq : (box30328_31_gram243_right.bind (run row30328Orientation.signs 32 0x7632321063b88653637265b031505320321063b853b731b7b0736052b3a0b1a571a5a175b073b3a2a372a172a072b05272a0327086507120b2a7a07380736572a07260727230)) = box30328_31_gram245_run0 := by decide +kernel

private def box30328_31_gram245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram245_run0.bind (run row30328Orientation.signs 3 0x7632321063b8))).map Grid.toRows)
private def box30328_31_gram245_run32 : Option (Grid 12) := box30328_31_gram245_run32Rows.map Grid.ofRows
private theorem box30328_31_gram245_run32_eq : (box30328_31_gram245_run0.bind (run row30328Orientation.signs 3 0x7632321063b8)) = box30328_31_gram245_run32 := by decide +kernel

private theorem box30328_31_gram245_run : box30328_31_gram243_right.bind (run row30328Orientation.signs 35 0x7632321063b88653637265b031505320321063b853b731b7b0736052b3a0b1a571a5a175b073b3a2a372a172a072b05272a0327086507120b2a7a07380736572a07260727230) = box30328_31_gram245_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x7632321063b88653637265b031505320321063b853b731b7b0736052b3a0b1a571a5a175b073b3a2a372a172a072b05272a0327086507120b2a7a07380736572a07260727230 box30328_31_gram245_run0_eq (box30328_31_gram245_run32_eq)

def box30328_31_gram245 : Tree 12 := .close 35 0x7632321063b88653637265b031505320321063b853b731b7b0736052b3a0b1a571a5a175b073b3a2a372a172a072b05272a0327086507120b2a7a07380736572a07260727230
private theorem box30328_31_gram245_checked : box30328_31_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram243_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram245_run (by decide +kernel)

def box30328_31_gram243 : Tree 12 := .split 3 0x3120b0522150 0 7 (131267027983804) box30328_31_gram244 box30328_31_gram245
private theorem box30328_31_gram243_checked : box30328_31_gram243.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram239_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram243_run box30328_31_gram243_left_eq box30328_31_gram243_right_eq box30328_31_gram244_checked box30328_31_gram245_checked

def box30328_31_gram239 : Tree 12 := .split 5 0x71a5b2a7b2a6a1b5ba75 0 5 (108857933793623) box30328_31_gram240 box30328_31_gram243
private theorem box30328_31_gram239_checked : box30328_31_gram239.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram238_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram239_run box30328_31_gram239_left_eq box30328_31_gram239_right_eq box30328_31_gram240_checked box30328_31_gram243_checked

private def box30328_31_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram238_right.bind (run row30328Orientation.signs 5 0x71a5b3a787b5a1b5ba75))).map Grid.toRows)
private def box30328_31_gram246_run0 : Option (Grid 12) := box30328_31_gram246_run0Rows.map Grid.ofRows
private theorem box30328_31_gram246_run0_eq : (box30328_31_gram238_right.bind (run row30328Orientation.signs 5 0x71a5b3a787b5a1b5ba75)) = box30328_31_gram246_run0 := by decide +kernel

private theorem box30328_31_gram246_run : box30328_31_gram238_right.bind (run row30328Orientation.signs 5 0x71a5b3a787b5a1b5ba75) = box30328_31_gram246_run0 :=
  box30328_31_gram246_run0_eq

private def box30328_31_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram246_run0 0 0 0 5 (108857933793623) false).map Grid.toRows)
private def box30328_31_gram246_left : Option (Grid 12) := box30328_31_gram246_leftRows.map Grid.ofRows
private theorem box30328_31_gram246_left_eq : splitChild? row30328Orientation.signs box30328_31_gram246_run0 0 0 0 5 (108857933793623) false = box30328_31_gram246_left := by decide +kernel

private def box30328_31_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram246_run0 0 0 0 5 (108857933793623) true).map Grid.toRows)
private def box30328_31_gram246_right : Option (Grid 12) := box30328_31_gram246_rightRows.map Grid.ofRows
private theorem box30328_31_gram246_right_eq : splitChild? row30328Orientation.signs box30328_31_gram246_run0 0 0 0 5 (108857933793623) true = box30328_31_gram246_right := by decide +kernel

private def box30328_31_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram246_left.bind (run row30328Orientation.signs 6 0xb1a5a17571a5a1b771202150))).map Grid.toRows)
private def box30328_31_gram247_run0 : Option (Grid 12) := box30328_31_gram247_run0Rows.map Grid.ofRows
private theorem box30328_31_gram247_run0_eq : (box30328_31_gram246_left.bind (run row30328Orientation.signs 6 0xb1a5a17571a5a1b771202150)) = box30328_31_gram247_run0 := by decide +kernel

private theorem box30328_31_gram247_run : box30328_31_gram246_left.bind (run row30328Orientation.signs 6 0xb1a5a17571a5a1b771202150) = box30328_31_gram247_run0 :=
  box30328_31_gram247_run0_eq

private def box30328_31_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram247_run0 0 0 0 7 (131267027983804) false).map Grid.toRows)
private def box30328_31_gram247_left : Option (Grid 12) := box30328_31_gram247_leftRows.map Grid.ofRows
private theorem box30328_31_gram247_left_eq : splitChild? row30328Orientation.signs box30328_31_gram247_run0 0 0 0 7 (131267027983804) false = box30328_31_gram247_left := by decide +kernel

private def box30328_31_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram247_run0 0 0 0 7 (131267027983804) true).map Grid.toRows)
private def box30328_31_gram247_right : Option (Grid 12) := box30328_31_gram247_rightRows.map Grid.ofRows
private theorem box30328_31_gram247_right_eq : splitChild? row30328Orientation.signs box30328_31_gram247_run0 0 0 0 7 (131267027983804) true = box30328_31_gram247_right := by decide +kernel

private def box30328_31_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram247_left.bind (run row30328Orientation.signs 2 0x72507210))).map Grid.toRows)
private def box30328_31_gram248_run0 : Option (Grid 12) := box30328_31_gram248_run0Rows.map Grid.ofRows
private theorem box30328_31_gram248_run0_eq : (box30328_31_gram247_left.bind (run row30328Orientation.signs 2 0x72507210)) = box30328_31_gram248_run0 := by decide +kernel

private theorem box30328_31_gram248_run : box30328_31_gram247_left.bind (run row30328Orientation.signs 2 0x72507210) = box30328_31_gram248_run0 :=
  box30328_31_gram248_run0_eq

def box30328_31_gram248 : Tree 12 := .close 2 0x72507210
private theorem box30328_31_gram248_checked : box30328_31_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram247_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram248_run (by decide +kernel)

private def box30328_31_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram247_right.bind (run row30328Orientation.signs 12 0xb0a5b075b073b3a2a372a072b271a2703270725072307120))).map Grid.toRows)
private def box30328_31_gram249_run0 : Option (Grid 12) := box30328_31_gram249_run0Rows.map Grid.ofRows
private theorem box30328_31_gram249_run0_eq : (box30328_31_gram247_right.bind (run row30328Orientation.signs 12 0xb0a5b075b073b3a2a372a072b271a2703270725072307120)) = box30328_31_gram249_run0 := by decide +kernel

private theorem box30328_31_gram249_run : box30328_31_gram247_right.bind (run row30328Orientation.signs 12 0xb0a5b075b073b3a2a372a072b271a2703270725072307120) = box30328_31_gram249_run0 :=
  box30328_31_gram249_run0_eq

def box30328_31_gram249 : Tree 12 := .close 12 0xb0a5b075b073b3a2a372a072b271a2703270725072307120
private theorem box30328_31_gram249_checked : box30328_31_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram247_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram249_run (by decide +kernel)

def box30328_31_gram247 : Tree 12 := .split 6 0xb1a5a17571a5a1b771202150 0 7 (131267027983804) box30328_31_gram248 box30328_31_gram249
private theorem box30328_31_gram247_checked : box30328_31_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram246_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram247_run box30328_31_gram247_left_eq box30328_31_gram247_right_eq box30328_31_gram248_checked box30328_31_gram249_checked

private def box30328_31_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram246_right.bind (run row30328Orientation.signs 5 0x71a5a1b7712031202150))).map Grid.toRows)
private def box30328_31_gram250_run0 : Option (Grid 12) := box30328_31_gram250_run0Rows.map Grid.ofRows
private theorem box30328_31_gram250_run0_eq : (box30328_31_gram246_right.bind (run row30328Orientation.signs 5 0x71a5a1b7712031202150)) = box30328_31_gram250_run0 := by decide +kernel

private theorem box30328_31_gram250_run : box30328_31_gram246_right.bind (run row30328Orientation.signs 5 0x71a5a1b7712031202150) = box30328_31_gram250_run0 :=
  box30328_31_gram250_run0_eq

private def box30328_31_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram250_run0 0 0 0 7 (131267027983804) false).map Grid.toRows)
private def box30328_31_gram250_left : Option (Grid 12) := box30328_31_gram250_leftRows.map Grid.ofRows
private theorem box30328_31_gram250_left_eq : splitChild? row30328Orientation.signs box30328_31_gram250_run0 0 0 0 7 (131267027983804) false = box30328_31_gram250_left := by decide +kernel

private def box30328_31_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram250_run0 0 0 0 7 (131267027983804) true).map Grid.toRows)
private def box30328_31_gram250_right : Option (Grid 12) := box30328_31_gram250_rightRows.map Grid.ofRows
private theorem box30328_31_gram250_right_eq : splitChild? row30328Orientation.signs box30328_31_gram250_run0 0 0 0 7 (131267027983804) true = box30328_31_gram250_right := by decide +kernel

private def box30328_31_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram250_left.bind (run row30328Orientation.signs 5 0xa072a052a27072507210))).map Grid.toRows)
private def box30328_31_gram251_run0 : Option (Grid 12) := box30328_31_gram251_run0Rows.map Grid.ofRows
private theorem box30328_31_gram251_run0_eq : (box30328_31_gram250_left.bind (run row30328Orientation.signs 5 0xa072a052a27072507210)) = box30328_31_gram251_run0 := by decide +kernel

private theorem box30328_31_gram251_run : box30328_31_gram250_left.bind (run row30328Orientation.signs 5 0xa072a052a27072507210) = box30328_31_gram251_run0 :=
  box30328_31_gram251_run0_eq

def box30328_31_gram251 : Tree 12 := .close 5 0xa072a052a27072507210
private theorem box30328_31_gram251_checked : box30328_31_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram250_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram251_run (by decide +kernel)

private def box30328_31_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram250_right.bind (run row30328Orientation.signs 32 0x658386536372653276b153705310321063b853b731b7b3a5b1a571a5a175a372617272a0865071505320712053a7a07380736572a3726372a072607232707230))).map Grid.toRows)
private def box30328_31_gram252_run0 : Option (Grid 12) := box30328_31_gram252_run0Rows.map Grid.ofRows
private theorem box30328_31_gram252_run0_eq : (box30328_31_gram250_right.bind (run row30328Orientation.signs 32 0x658386536372653276b153705310321063b853b731b7b3a5b1a571a5a175a372617272a0865071505320712053a7a07380736572a3726372a072607232707230)) = box30328_31_gram252_run0 := by decide +kernel

private theorem box30328_31_gram252_run : box30328_31_gram250_right.bind (run row30328Orientation.signs 32 0x658386536372653276b153705310321063b853b731b7b3a5b1a571a5a175a372617272a0865071505320712053a7a07380736572a3726372a072607232707230) = box30328_31_gram252_run0 :=
  box30328_31_gram252_run0_eq

def box30328_31_gram252 : Tree 12 := .close 32 0x658386536372653276b153705310321063b853b731b7b3a5b1a571a5a175a372617272a0865071505320712053a7a07380736572a3726372a072607232707230
private theorem box30328_31_gram252_checked : box30328_31_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram250_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram252_run (by decide +kernel)

def box30328_31_gram250 : Tree 12 := .split 5 0x71a5a1b7712031202150 0 7 (131267027983804) box30328_31_gram251 box30328_31_gram252
private theorem box30328_31_gram250_checked : box30328_31_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram246_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram250_run box30328_31_gram250_left_eq box30328_31_gram250_right_eq box30328_31_gram251_checked box30328_31_gram252_checked

def box30328_31_gram246 : Tree 12 := .split 5 0x71a5b3a787b5a1b5ba75 0 5 (108857933793623) box30328_31_gram247 box30328_31_gram250
private theorem box30328_31_gram246_checked : box30328_31_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram238_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram246_run box30328_31_gram246_left_eq box30328_31_gram246_right_eq box30328_31_gram247_checked box30328_31_gram250_checked

def box30328_31_gram238 : Tree 12 := .split 1 0xa072 5 7 (-150627160340864) box30328_31_gram239 box30328_31_gram246
private theorem box30328_31_gram238_checked : box30328_31_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram237_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram238_run box30328_31_gram238_left_eq box30328_31_gram238_right_eq box30328_31_gram239_checked box30328_31_gram246_checked

private def box30328_31_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram237_right.bind (run row30328Orientation.signs 16 0xa3726372a072532053a73270865072a6a0738073a6726572a372607232707230))).map Grid.toRows)
private def box30328_31_gram253_run0 : Option (Grid 12) := box30328_31_gram253_run0Rows.map Grid.ofRows
private theorem box30328_31_gram253_run0_eq : (box30328_31_gram237_right.bind (run row30328Orientation.signs 16 0xa3726372a072532053a73270865072a6a0738073a6726572a372607232707230)) = box30328_31_gram253_run0 := by decide +kernel

private theorem box30328_31_gram253_run : box30328_31_gram237_right.bind (run row30328Orientation.signs 16 0xa3726372a072532053a73270865072a6a0738073a6726572a372607232707230) = box30328_31_gram253_run0 :=
  box30328_31_gram253_run0_eq

private def box30328_31_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram253_run0 0 0 5 7 (-150627160340864) false).map Grid.toRows)
private def box30328_31_gram253_left : Option (Grid 12) := box30328_31_gram253_leftRows.map Grid.ofRows
private theorem box30328_31_gram253_left_eq : splitChild? row30328Orientation.signs box30328_31_gram253_run0 0 0 5 7 (-150627160340864) false = box30328_31_gram253_left := by decide +kernel

private def box30328_31_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram253_run0 0 0 5 7 (-150627160340864) true).map Grid.toRows)
private def box30328_31_gram253_right : Option (Grid 12) := box30328_31_gram253_rightRows.map Grid.ofRows
private theorem box30328_31_gram253_right_eq : splitChild? row30328Orientation.signs box30328_31_gram253_run0 0 0 5 7 (-150627160340864) true = box30328_31_gram253_right := by decide +kernel

private def box30328_31_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram253_left.bind (run row30328Orientation.signs 20 0x76206073706363b8865365b063b853b7b073b3a063a08650b073b3a2b0526052b2a7b2a6ba756572))).map Grid.toRows)
private def box30328_31_gram254_run0 : Option (Grid 12) := box30328_31_gram254_run0Rows.map Grid.ofRows
private theorem box30328_31_gram254_run0_eq : (box30328_31_gram253_left.bind (run row30328Orientation.signs 20 0x76206073706363b8865365b063b853b7b073b3a063a08650b073b3a2b0526052b2a7b2a6ba756572)) = box30328_31_gram254_run0 := by decide +kernel

private theorem box30328_31_gram254_run : box30328_31_gram253_left.bind (run row30328Orientation.signs 20 0x76206073706363b8865365b063b853b7b073b3a063a08650b073b3a2b0526052b2a7b2a6ba756572) = box30328_31_gram254_run0 :=
  box30328_31_gram254_run0_eq

def box30328_31_gram254 : Tree 12 := .close 20 0x76206073706363b8865365b063b853b7b073b3a063a08650b073b3a2b0526052b2a7b2a6ba756572
private theorem box30328_31_gram254_checked : box30328_31_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram253_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram254_run (by decide +kernel)

private def box30328_31_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram253_right.bind (run row30328Orientation.signs 11 0x7620607363b88653865063b853b765a7b3a7b3a5ba75))).map Grid.toRows)
private def box30328_31_gram255_run0 : Option (Grid 12) := box30328_31_gram255_run0Rows.map Grid.ofRows
private theorem box30328_31_gram255_run0_eq : (box30328_31_gram253_right.bind (run row30328Orientation.signs 11 0x7620607363b88653865063b853b765a7b3a7b3a5ba75)) = box30328_31_gram255_run0 := by decide +kernel

private theorem box30328_31_gram255_run : box30328_31_gram253_right.bind (run row30328Orientation.signs 11 0x7620607363b88653865063b853b765a7b3a7b3a5ba75) = box30328_31_gram255_run0 :=
  box30328_31_gram255_run0_eq

def box30328_31_gram255 : Tree 12 := .close 11 0x7620607363b88653865063b853b765a7b3a7b3a5ba75
private theorem box30328_31_gram255_checked : box30328_31_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram253_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram255_run (by decide +kernel)

def box30328_31_gram253 : Tree 12 := .split 16 0xa3726372a072532053a73270865072a6a0738073a6726572a372607232707230 5 7 (-150627160340864) box30328_31_gram254 box30328_31_gram255
private theorem box30328_31_gram253_checked : box30328_31_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram237_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram253_run box30328_31_gram253_left_eq box30328_31_gram253_right_eq box30328_31_gram254_checked box30328_31_gram255_checked

def box30328_31_gram237 : Tree 12 := .split 0 0x0 0 7 (142471575078895) box30328_31_gram238 box30328_31_gram253
private theorem box30328_31_gram237_checked : box30328_31_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram223_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram237_run box30328_31_gram237_left_eq box30328_31_gram237_right_eq box30328_31_gram238_checked box30328_31_gram253_checked

def box30328_31_gram223 : Tree 12 := .split 2 0x65a7ba75 0 5 (97653386698533) box30328_31_gram224 box30328_31_gram237
theorem box30328_31_gram223_checked : box30328_31_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram199_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram223_run box30328_31_gram223_left_eq box30328_31_gram223_right_eq box30328_31_gram224_checked box30328_31_gram237_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
