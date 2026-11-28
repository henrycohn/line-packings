module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box14.Bounds

/-! # Gram checks for row 27034 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_14_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram388_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_14_gram444_run0 : Option (Grid 12) := box27034_14_gram444_run0Rows.map Grid.ofRows
private theorem box27034_14_gram444_run0_eq : (box27034_14_gram388_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_14_gram444_run0 := by decide +kernel

private theorem box27034_14_gram444_run : box27034_14_gram388_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_14_gram444_run0 :=
  box27034_14_gram444_run0_eq

private def box27034_14_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram444_run0 0 0 4 6 (-119053892000608) false).map Grid.toRows)
private def box27034_14_gram444_left : Option (Grid 12) := box27034_14_gram444_leftRows.map Grid.ofRows
private theorem box27034_14_gram444_left_eq : splitChild? row27034Orientation.signs box27034_14_gram444_run0 0 0 4 6 (-119053892000608) false = box27034_14_gram444_left := by decide +kernel

private def box27034_14_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram444_run0 0 0 4 6 (-119053892000608) true).map Grid.toRows)
private def box27034_14_gram444_right : Option (Grid 12) := box27034_14_gram444_rightRows.map Grid.ofRows
private theorem box27034_14_gram444_right_eq : splitChild? row27034Orientation.signs box27034_14_gram444_run0 0 0 4 6 (-119053892000608) true = box27034_14_gram444_right := by decide +kernel

private def box27034_14_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram444_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_14_gram445_run0 : Option (Grid 12) := box27034_14_gram445_run0Rows.map Grid.ofRows
private theorem box27034_14_gram445_run0_eq : (box27034_14_gram444_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_14_gram445_run0 := by decide +kernel

private theorem box27034_14_gram445_run : box27034_14_gram444_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_14_gram445_run0 :=
  box27034_14_gram445_run0_eq

private def box27034_14_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram445_run0 0 0 0 11 (162868793736396) false).map Grid.toRows)
private def box27034_14_gram445_left : Option (Grid 12) := box27034_14_gram445_leftRows.map Grid.ofRows
private theorem box27034_14_gram445_left_eq : splitChild? row27034Orientation.signs box27034_14_gram445_run0 0 0 0 11 (162868793736396) false = box27034_14_gram445_left := by decide +kernel

private def box27034_14_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram445_run0 0 0 0 11 (162868793736396) true).map Grid.toRows)
private def box27034_14_gram445_right : Option (Grid 12) := box27034_14_gram445_rightRows.map Grid.ofRows
private theorem box27034_14_gram445_right_eq : splitChild? row27034Orientation.signs box27034_14_gram445_run0 0 0 0 11 (162868793736396) true = box27034_14_gram445_right := by decide +kernel

private theorem box27034_14_gram446_run : box27034_14_gram445_left.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram445_left :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram445_left

private def box27034_14_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram445_left 0 0 0 6 (164191656871557) false).map Grid.toRows)
private def box27034_14_gram446_left : Option (Grid 12) := box27034_14_gram446_leftRows.map Grid.ofRows
private theorem box27034_14_gram446_left_eq : splitChild? row27034Orientation.signs box27034_14_gram445_left 0 0 0 6 (164191656871557) false = box27034_14_gram446_left := by decide +kernel

private def box27034_14_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram445_left 0 0 0 6 (164191656871557) true).map Grid.toRows)
private def box27034_14_gram446_right : Option (Grid 12) := box27034_14_gram446_rightRows.map Grid.ofRows
private theorem box27034_14_gram446_right_eq : splitChild? row27034Orientation.signs box27034_14_gram445_left 0 0 0 6 (164191656871557) true = box27034_14_gram446_right := by decide +kernel

private def box27034_14_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram446_left.bind (run row27034Orientation.signs 1 0x4260))).map Grid.toRows)
private def box27034_14_gram447_run0 : Option (Grid 12) := box27034_14_gram447_run0Rows.map Grid.ofRows
private theorem box27034_14_gram447_run0_eq : (box27034_14_gram446_left.bind (run row27034Orientation.signs 1 0x4260)) = box27034_14_gram447_run0 := by decide +kernel

private theorem box27034_14_gram447_run : box27034_14_gram446_left.bind (run row27034Orientation.signs 1 0x4260) = box27034_14_gram447_run0 :=
  box27034_14_gram447_run0_eq

private def box27034_14_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram447_run0 0 0 4 6 (-164191656871557) false).map Grid.toRows)
private def box27034_14_gram447_left : Option (Grid 12) := box27034_14_gram447_leftRows.map Grid.ofRows
private theorem box27034_14_gram447_left_eq : splitChild? row27034Orientation.signs box27034_14_gram447_run0 0 0 4 6 (-164191656871557) false = box27034_14_gram447_left := by decide +kernel

private def box27034_14_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram447_run0 0 0 4 6 (-164191656871557) true).map Grid.toRows)
private def box27034_14_gram447_right : Option (Grid 12) := box27034_14_gram447_rightRows.map Grid.ofRows
private theorem box27034_14_gram447_right_eq : splitChild? row27034Orientation.signs box27034_14_gram447_run0 0 0 4 6 (-164191656871557) true = box27034_14_gram447_right := by decide +kernel

private def box27034_14_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram447_left.bind (run row27034Orientation.signs 4 0x9364b49663946340))).map Grid.toRows)
private def box27034_14_gram448_run0 : Option (Grid 12) := box27034_14_gram448_run0Rows.map Grid.ofRows
private theorem box27034_14_gram448_run0_eq : (box27034_14_gram447_left.bind (run row27034Orientation.signs 4 0x9364b49663946340)) = box27034_14_gram448_run0 := by decide +kernel

private theorem box27034_14_gram448_run : box27034_14_gram447_left.bind (run row27034Orientation.signs 4 0x9364b49663946340) = box27034_14_gram448_run0 :=
  box27034_14_gram448_run0_eq

private def box27034_14_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram448_run0 0 0 0 11 (139638479733341) false).map Grid.toRows)
private def box27034_14_gram448_left : Option (Grid 12) := box27034_14_gram448_leftRows.map Grid.ofRows
private theorem box27034_14_gram448_left_eq : splitChild? row27034Orientation.signs box27034_14_gram448_run0 0 0 0 11 (139638479733341) false = box27034_14_gram448_left := by decide +kernel

private def box27034_14_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram448_run0 0 0 0 11 (139638479733341) true).map Grid.toRows)
private def box27034_14_gram448_right : Option (Grid 12) := box27034_14_gram448_rightRows.map Grid.ofRows
private theorem box27034_14_gram448_right_eq : splitChild? row27034Orientation.signs box27034_14_gram448_run0 0 0 0 11 (139638479733341) true = box27034_14_gram448_right := by decide +kernel

private def box27034_14_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram448_left.bind (run row27034Orientation.signs 5 0x321021b0b260b140b310))).map Grid.toRows)
private def box27034_14_gram449_run0 : Option (Grid 12) := box27034_14_gram449_run0Rows.map Grid.ofRows
private theorem box27034_14_gram449_run0_eq : (box27034_14_gram448_left.bind (run row27034Orientation.signs 5 0x321021b0b260b140b310)) = box27034_14_gram449_run0 := by decide +kernel

private theorem box27034_14_gram449_run : box27034_14_gram448_left.bind (run row27034Orientation.signs 5 0x321021b0b260b140b310) = box27034_14_gram449_run0 :=
  box27034_14_gram449_run0_eq

private def box27034_14_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram449_run0 0 0 0 6 (141622774436082) false).map Grid.toRows)
private def box27034_14_gram449_left : Option (Grid 12) := box27034_14_gram449_leftRows.map Grid.ofRows
private theorem box27034_14_gram449_left_eq : splitChild? row27034Orientation.signs box27034_14_gram449_run0 0 0 0 6 (141622774436082) false = box27034_14_gram449_left := by decide +kernel

private def box27034_14_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram449_run0 0 0 0 6 (141622774436082) true).map Grid.toRows)
private def box27034_14_gram449_right : Option (Grid 12) := box27034_14_gram449_rightRows.map Grid.ofRows
private theorem box27034_14_gram449_right_eq : splitChild? row27034Orientation.signs box27034_14_gram449_run0 0 0 0 6 (141622774436082) true = box27034_14_gram449_right := by decide +kernel

private def box27034_14_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram449_left.bind (run row27034Orientation.signs 12 0x429693b492b3b9634231b410b310321021b0b120b2606340))).map Grid.toRows)
private def box27034_14_gram450_run0 : Option (Grid 12) := box27034_14_gram450_run0Rows.map Grid.ofRows
private theorem box27034_14_gram450_run0_eq : (box27034_14_gram449_left.bind (run row27034Orientation.signs 12 0x429693b492b3b9634231b410b310321021b0b120b2606340)) = box27034_14_gram450_run0 := by decide +kernel

private theorem box27034_14_gram450_run : box27034_14_gram449_left.bind (run row27034Orientation.signs 12 0x429693b492b3b9634231b410b310321021b0b120b2606340) = box27034_14_gram450_run0 :=
  box27034_14_gram450_run0_eq

private def box27034_14_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram450_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box27034_14_gram450_left : Option (Grid 12) := box27034_14_gram450_leftRows.map Grid.ofRows
private theorem box27034_14_gram450_left_eq : splitChild? row27034Orientation.signs box27034_14_gram450_run0 0 0 4 6 (-186760539307032) false = box27034_14_gram450_left := by decide +kernel

private def box27034_14_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram450_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box27034_14_gram450_right : Option (Grid 12) := box27034_14_gram450_rightRows.map Grid.ofRows
private theorem box27034_14_gram450_right_eq : splitChild? row27034Orientation.signs box27034_14_gram450_run0 0 0 4 6 (-186760539307032) true = box27034_14_gram450_right := by decide +kernel

private def box27034_14_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram450_left.bind (run row27034Orientation.signs 16 0x6032324032104296329692b49364b963b4632140429692b4639492b3b9636340))).map Grid.toRows)
private def box27034_14_gram451_run0 : Option (Grid 12) := box27034_14_gram451_run0Rows.map Grid.ofRows
private theorem box27034_14_gram451_run0_eq : (box27034_14_gram450_left.bind (run row27034Orientation.signs 16 0x6032324032104296329692b49364b963b4632140429692b4639492b3b9636340)) = box27034_14_gram451_run0 := by decide +kernel

private theorem box27034_14_gram451_run : box27034_14_gram450_left.bind (run row27034Orientation.signs 16 0x6032324032104296329692b49364b963b4632140429692b4639492b3b9636340) = box27034_14_gram451_run0 :=
  box27034_14_gram451_run0_eq

def box27034_14_gram451 : Tree 12 := .close 16 0x6032324032104296329692b49364b963b4632140429692b4639492b3b9636340
private theorem box27034_14_gram451_checked : box27034_14_gram451.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram450_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram451_run (by decide +kernel)

private def box27034_14_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram450_right.bind (run row27034Orientation.signs 8 0x62406420429692b492b3b96342606340))).map Grid.toRows)
private def box27034_14_gram452_run0 : Option (Grid 12) := box27034_14_gram452_run0Rows.map Grid.ofRows
private theorem box27034_14_gram452_run0_eq : (box27034_14_gram450_right.bind (run row27034Orientation.signs 8 0x62406420429692b492b3b96342606340)) = box27034_14_gram452_run0 := by decide +kernel

private theorem box27034_14_gram452_run : box27034_14_gram450_right.bind (run row27034Orientation.signs 8 0x62406420429692b492b3b96342606340) = box27034_14_gram452_run0 :=
  box27034_14_gram452_run0_eq

def box27034_14_gram452 : Tree 12 := .close 8 0x62406420429692b492b3b96342606340
private theorem box27034_14_gram452_checked : box27034_14_gram452.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram450_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram452_run (by decide +kernel)

def box27034_14_gram450 : Tree 12 := .split 12 0x429693b492b3b9634231b410b310321021b0b120b2606340 4 6 (-186760539307032) box27034_14_gram451 box27034_14_gram452
private theorem box27034_14_gram450_checked : box27034_14_gram450.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram449_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram450_run box27034_14_gram450_left_eq box27034_14_gram450_right_eq box27034_14_gram451_checked box27034_14_gram452_checked

private def box27034_14_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram449_right.bind (run row27034Orientation.signs 27 0x31203240429692b432412140b410429692b4b963423121b0b120b410b310631032104296936492b3b96321b0b260b160634061406120))).map Grid.toRows)
private def box27034_14_gram453_run0 : Option (Grid 12) := box27034_14_gram453_run0Rows.map Grid.ofRows
private theorem box27034_14_gram453_run0_eq : (box27034_14_gram449_right.bind (run row27034Orientation.signs 27 0x31203240429692b432412140b410429692b4b963423121b0b120b410b310631032104296936492b3b96321b0b260b160634061406120)) = box27034_14_gram453_run0 := by decide +kernel

private theorem box27034_14_gram453_run : box27034_14_gram449_right.bind (run row27034Orientation.signs 27 0x31203240429692b432412140b410429692b4b963423121b0b120b410b310631032104296936492b3b96321b0b260b160634061406120) = box27034_14_gram453_run0 :=
  box27034_14_gram453_run0_eq

def box27034_14_gram453 : Tree 12 := .close 27 0x31203240429692b432412140b410429692b4b963423121b0b120b410b310631032104296936492b3b96321b0b260b160634061406120
private theorem box27034_14_gram453_checked : box27034_14_gram453.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram449_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram453_run (by decide +kernel)

def box27034_14_gram449 : Tree 12 := .split 5 0x321021b0b260b140b310 0 6 (141622774436082) box27034_14_gram450 box27034_14_gram453
private theorem box27034_14_gram449_checked : box27034_14_gram449.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram448_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram449_run box27034_14_gram449_left_eq box27034_14_gram449_right_eq box27034_14_gram450_checked box27034_14_gram453_checked

private def box27034_14_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram448_right.bind (run row27034Orientation.signs 2 0xb430b130))).map Grid.toRows)
private def box27034_14_gram454_run0 : Option (Grid 12) := box27034_14_gram454_run0Rows.map Grid.ofRows
private theorem box27034_14_gram454_run0_eq : (box27034_14_gram448_right.bind (run row27034Orientation.signs 2 0xb430b130)) = box27034_14_gram454_run0 := by decide +kernel

private theorem box27034_14_gram454_run : box27034_14_gram448_right.bind (run row27034Orientation.signs 2 0xb430b130) = box27034_14_gram454_run0 :=
  box27034_14_gram454_run0_eq

private def box27034_14_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram454_run0 0 0 0 6 (141622774436082) false).map Grid.toRows)
private def box27034_14_gram454_left : Option (Grid 12) := box27034_14_gram454_leftRows.map Grid.ofRows
private theorem box27034_14_gram454_left_eq : splitChild? row27034Orientation.signs box27034_14_gram454_run0 0 0 0 6 (141622774436082) false = box27034_14_gram454_left := by decide +kernel

private def box27034_14_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram454_run0 0 0 0 6 (141622774436082) true).map Grid.toRows)
private def box27034_14_gram454_right : Option (Grid 12) := box27034_14_gram454_rightRows.map Grid.ofRows
private theorem box27034_14_gram454_right_eq : splitChild? row27034Orientation.signs box27034_14_gram454_run0 0 0 0 6 (141622774436082) true = box27034_14_gram454_right := by decide +kernel

private def box27034_14_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram454_left.bind (run row27034Orientation.signs 24 0x31203240429692b3324142312140429693b492b3b9634231b410b310321093b4b96321b0b120b410b310b260b1606340))).map Grid.toRows)
private def box27034_14_gram455_run0 : Option (Grid 12) := box27034_14_gram455_run0Rows.map Grid.ofRows
private theorem box27034_14_gram455_run0_eq : (box27034_14_gram454_left.bind (run row27034Orientation.signs 24 0x31203240429692b3324142312140429693b492b3b9634231b410b310321093b4b96321b0b120b410b310b260b1606340)) = box27034_14_gram455_run0 := by decide +kernel

private theorem box27034_14_gram455_run : box27034_14_gram454_left.bind (run row27034Orientation.signs 24 0x31203240429692b3324142312140429693b492b3b9634231b410b310321093b4b96321b0b120b410b310b260b1606340) = box27034_14_gram455_run0 :=
  box27034_14_gram455_run0_eq

def box27034_14_gram455 : Tree 12 := .close 24 0x31203240429692b3324142312140429693b492b3b9634231b410b310321093b4b96321b0b120b410b310b260b1606340
private theorem box27034_14_gram455_checked : box27034_14_gram455.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram454_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram455_run (by decide +kernel)

private def box27034_14_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram454_right.bind (run row27034Orientation.signs 19 0x3120324042303210429692b3b963423132b02130b3103210936432b021b0b260b16063406120))).map Grid.toRows)
private def box27034_14_gram456_run0 : Option (Grid 12) := box27034_14_gram456_run0Rows.map Grid.ofRows
private theorem box27034_14_gram456_run0_eq : (box27034_14_gram454_right.bind (run row27034Orientation.signs 19 0x3120324042303210429692b3b963423132b02130b3103210936432b021b0b260b16063406120)) = box27034_14_gram456_run0 := by decide +kernel

private theorem box27034_14_gram456_run : box27034_14_gram454_right.bind (run row27034Orientation.signs 19 0x3120324042303210429692b3b963423132b02130b3103210936432b021b0b260b16063406120) = box27034_14_gram456_run0 :=
  box27034_14_gram456_run0_eq

def box27034_14_gram456 : Tree 12 := .close 19 0x3120324042303210429692b3b963423132b02130b3103210936432b021b0b260b16063406120
private theorem box27034_14_gram456_checked : box27034_14_gram456.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram454_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram456_run (by decide +kernel)

def box27034_14_gram454 : Tree 12 := .split 2 0xb430b130 0 6 (141622774436082) box27034_14_gram455 box27034_14_gram456
private theorem box27034_14_gram454_checked : box27034_14_gram454.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram448_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram454_run box27034_14_gram454_left_eq box27034_14_gram454_right_eq box27034_14_gram455_checked box27034_14_gram456_checked

def box27034_14_gram448 : Tree 12 := .split 4 0x9364b49663946340 0 11 (139638479733341) box27034_14_gram449 box27034_14_gram454
private theorem box27034_14_gram448_checked : box27034_14_gram448.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram447_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram448_run box27034_14_gram448_left_eq box27034_14_gram448_right_eq box27034_14_gram449_checked box27034_14_gram454_checked

private def box27034_14_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram447_right.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_14_gram457_run0 : Option (Grid 12) := box27034_14_gram457_run0Rows.map Grid.ofRows
private theorem box27034_14_gram457_run0_eq : (box27034_14_gram447_right.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_14_gram457_run0 := by decide +kernel

private theorem box27034_14_gram457_run : box27034_14_gram447_right.bind (run row27034Orientation.signs 2 0x93646340) = box27034_14_gram457_run0 :=
  box27034_14_gram457_run0_eq

private def box27034_14_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram457_run0 0 0 0 11 (139638479733341) false).map Grid.toRows)
private def box27034_14_gram457_left : Option (Grid 12) := box27034_14_gram457_leftRows.map Grid.ofRows
private theorem box27034_14_gram457_left_eq : splitChild? row27034Orientation.signs box27034_14_gram457_run0 0 0 0 11 (139638479733341) false = box27034_14_gram457_left := by decide +kernel

private def box27034_14_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram457_run0 0 0 0 11 (139638479733341) true).map Grid.toRows)
private def box27034_14_gram457_right : Option (Grid 12) := box27034_14_gram457_rightRows.map Grid.ofRows
private theorem box27034_14_gram457_right_eq : splitChild? row27034Orientation.signs box27034_14_gram457_run0 0 0 0 11 (139638479733341) true = box27034_14_gram457_right := by decide +kernel

private def box27034_14_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram457_left.bind (run row27034Orientation.signs 8 0x423121b0b120321021b0b260b430b130))).map Grid.toRows)
private def box27034_14_gram458_run0 : Option (Grid 12) := box27034_14_gram458_run0Rows.map Grid.ofRows
private theorem box27034_14_gram458_run0_eq : (box27034_14_gram457_left.bind (run row27034Orientation.signs 8 0x423121b0b120321021b0b260b430b130)) = box27034_14_gram458_run0 := by decide +kernel

private theorem box27034_14_gram458_run : box27034_14_gram457_left.bind (run row27034Orientation.signs 8 0x423121b0b120321021b0b260b430b130) = box27034_14_gram458_run0 :=
  box27034_14_gram458_run0_eq

private def box27034_14_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram458_run0 0 0 0 6 (141622774436082) false).map Grid.toRows)
private def box27034_14_gram458_left : Option (Grid 12) := box27034_14_gram458_leftRows.map Grid.ofRows
private theorem box27034_14_gram458_left_eq : splitChild? row27034Orientation.signs box27034_14_gram458_run0 0 0 0 6 (141622774436082) false = box27034_14_gram458_left := by decide +kernel

private def box27034_14_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram458_run0 0 0 0 6 (141622774436082) true).map Grid.toRows)
private def box27034_14_gram458_right : Option (Grid 12) := box27034_14_gram458_rightRows.map Grid.ofRows
private theorem box27034_14_gram458_right_eq : splitChild? row27034Orientation.signs box27034_14_gram458_run0 0 0 0 6 (141622774436082) true = box27034_14_gram458_right := by decide +kernel

private def box27034_14_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram458_left.bind (run row27034Orientation.signs 3 0x631061b0b260))).map Grid.toRows)
private def box27034_14_gram459_run0 : Option (Grid 12) := box27034_14_gram459_run0Rows.map Grid.ofRows
private theorem box27034_14_gram459_run0_eq : (box27034_14_gram458_left.bind (run row27034Orientation.signs 3 0x631061b0b260)) = box27034_14_gram459_run0 := by decide +kernel

private theorem box27034_14_gram459_run : box27034_14_gram458_left.bind (run row27034Orientation.signs 3 0x631061b0b260) = box27034_14_gram459_run0 :=
  box27034_14_gram459_run0_eq

private def box27034_14_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram459_run0 0 0 4 6 (-141622774436083) false).map Grid.toRows)
private def box27034_14_gram459_left : Option (Grid 12) := box27034_14_gram459_leftRows.map Grid.ofRows
private theorem box27034_14_gram459_left_eq : splitChild? row27034Orientation.signs box27034_14_gram459_run0 0 0 4 6 (-141622774436083) false = box27034_14_gram459_left := by decide +kernel

private def box27034_14_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram459_run0 0 0 4 6 (-141622774436083) true).map Grid.toRows)
private def box27034_14_gram459_right : Option (Grid 12) := box27034_14_gram459_rightRows.map Grid.ofRows
private theorem box27034_14_gram459_right_eq : splitChild? row27034Orientation.signs box27034_14_gram459_run0 0 0 4 6 (-141622774436083) true = box27034_14_gram459_right := by decide +kernel

private def box27034_14_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram459_left.bind (run row27034Orientation.signs 15 0xb294b96492b3b96342b0b4606340b410b310631093644260b16063406140))).map Grid.toRows)
private def box27034_14_gram460_run0 : Option (Grid 12) := box27034_14_gram460_run0Rows.map Grid.ofRows
private theorem box27034_14_gram460_run0_eq : (box27034_14_gram459_left.bind (run row27034Orientation.signs 15 0xb294b96492b3b96342b0b4606340b410b310631093644260b16063406140)) = box27034_14_gram460_run0 := by decide +kernel

private theorem box27034_14_gram460_run : box27034_14_gram459_left.bind (run row27034Orientation.signs 15 0xb294b96492b3b96342b0b4606340b410b310631093644260b16063406140) = box27034_14_gram460_run0 :=
  box27034_14_gram460_run0_eq

def box27034_14_gram460 : Tree 12 := .close 15 0xb294b96492b3b96342b0b4606340b410b310631093644260b16063406140
private theorem box27034_14_gram460_checked : box27034_14_gram460.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram459_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram460_run (by decide +kernel)

private def box27034_14_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram459_right.bind (run row27034Orientation.signs 4 0x41b0b460b1606140))).map Grid.toRows)
private def box27034_14_gram461_run0 : Option (Grid 12) := box27034_14_gram461_run0Rows.map Grid.ofRows
private theorem box27034_14_gram461_run0_eq : (box27034_14_gram459_right.bind (run row27034Orientation.signs 4 0x41b0b460b1606140)) = box27034_14_gram461_run0 := by decide +kernel

private theorem box27034_14_gram461_run : box27034_14_gram459_right.bind (run row27034Orientation.signs 4 0x41b0b460b1606140) = box27034_14_gram461_run0 :=
  box27034_14_gram461_run0_eq

def box27034_14_gram461 : Tree 12 := .close 4 0x41b0b460b1606140
private theorem box27034_14_gram461_checked : box27034_14_gram461.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram459_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram461_run (by decide +kernel)

def box27034_14_gram459 : Tree 12 := .split 3 0x631061b0b260 4 6 (-141622774436083) box27034_14_gram460 box27034_14_gram461
private theorem box27034_14_gram459_checked : box27034_14_gram459.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram458_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram459_run box27034_14_gram459_left_eq box27034_14_gram459_right_eq box27034_14_gram460_checked box27034_14_gram461_checked

private def box27034_14_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram458_right.bind (run row27034Orientation.signs 3 0xb410b120b260))).map Grid.toRows)
private def box27034_14_gram462_run0 : Option (Grid 12) := box27034_14_gram462_run0Rows.map Grid.ofRows
private theorem box27034_14_gram462_run0_eq : (box27034_14_gram458_right.bind (run row27034Orientation.signs 3 0xb410b120b260)) = box27034_14_gram462_run0 := by decide +kernel

private theorem box27034_14_gram462_run : box27034_14_gram458_right.bind (run row27034Orientation.signs 3 0xb410b120b260) = box27034_14_gram462_run0 :=
  box27034_14_gram462_run0_eq

private def box27034_14_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram462_run0 0 0 4 6 (-141622774436083) false).map Grid.toRows)
private def box27034_14_gram462_left : Option (Grid 12) := box27034_14_gram462_leftRows.map Grid.ofRows
private theorem box27034_14_gram462_left_eq : splitChild? row27034Orientation.signs box27034_14_gram462_run0 0 0 4 6 (-141622774436083) false = box27034_14_gram462_left := by decide +kernel

private def box27034_14_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram462_run0 0 0 4 6 (-141622774436083) true).map Grid.toRows)
private def box27034_14_gram462_right : Option (Grid 12) := box27034_14_gram462_rightRows.map Grid.ofRows
private theorem box27034_14_gram462_right_eq : splitChild? row27034Orientation.signs box27034_14_gram462_run0 0 0 4 6 (-141622774436083) true = box27034_14_gram462_right := by decide +kernel

private def box27034_14_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram462_left.bind (run row27034Orientation.signs 9 0x6240429692b3b963b3106394936442606340))).map Grid.toRows)
private def box27034_14_gram463_run0 : Option (Grid 12) := box27034_14_gram463_run0Rows.map Grid.ofRows
private theorem box27034_14_gram463_run0_eq : (box27034_14_gram462_left.bind (run row27034Orientation.signs 9 0x6240429692b3b963b3106394936442606340)) = box27034_14_gram463_run0 := by decide +kernel

private theorem box27034_14_gram463_run : box27034_14_gram462_left.bind (run row27034Orientation.signs 9 0x6240429692b3b963b3106394936442606340) = box27034_14_gram463_run0 :=
  box27034_14_gram463_run0_eq

def box27034_14_gram463 : Tree 12 := .close 9 0x6240429692b3b963b3106394936442606340
private theorem box27034_14_gram463_checked : box27034_14_gram463.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram462_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram463_run (by decide +kernel)

private def box27034_14_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram462_right.bind (run row27034Orientation.signs 6 0x209692b490b4b9649064b460))).map Grid.toRows)
private def box27034_14_gram464_run0 : Option (Grid 12) := box27034_14_gram464_run0Rows.map Grid.ofRows
private theorem box27034_14_gram464_run0_eq : (box27034_14_gram462_right.bind (run row27034Orientation.signs 6 0x209692b490b4b9649064b460)) = box27034_14_gram464_run0 := by decide +kernel

private theorem box27034_14_gram464_run : box27034_14_gram462_right.bind (run row27034Orientation.signs 6 0x209692b490b4b9649064b460) = box27034_14_gram464_run0 :=
  box27034_14_gram464_run0_eq

def box27034_14_gram464 : Tree 12 := .close 6 0x209692b490b4b9649064b460
private theorem box27034_14_gram464_checked : box27034_14_gram464.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram462_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram464_run (by decide +kernel)

def box27034_14_gram462 : Tree 12 := .split 3 0xb410b120b260 4 6 (-141622774436083) box27034_14_gram463 box27034_14_gram464
private theorem box27034_14_gram462_checked : box27034_14_gram462.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram458_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram462_run box27034_14_gram462_left_eq box27034_14_gram462_right_eq box27034_14_gram463_checked box27034_14_gram464_checked

def box27034_14_gram458 : Tree 12 := .split 8 0x423121b0b120321021b0b260b430b130 0 6 (141622774436082) box27034_14_gram459 box27034_14_gram462
private theorem box27034_14_gram458_checked : box27034_14_gram458.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram457_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram458_run box27034_14_gram458_left_eq box27034_14_gram458_right_eq box27034_14_gram459_checked box27034_14_gram462_checked

private def box27034_14_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram457_right.bind (run row27034Orientation.signs 11 0x42b64231b410b310321021b0b120b210b260b430b130))).map Grid.toRows)
private def box27034_14_gram465_run0 : Option (Grid 12) := box27034_14_gram465_run0Rows.map Grid.ofRows
private theorem box27034_14_gram465_run0_eq : (box27034_14_gram457_right.bind (run row27034Orientation.signs 11 0x42b64231b410b310321021b0b120b210b260b430b130)) = box27034_14_gram465_run0 := by decide +kernel

private theorem box27034_14_gram465_run : box27034_14_gram457_right.bind (run row27034Orientation.signs 11 0x42b64231b410b310321021b0b120b210b260b430b130) = box27034_14_gram465_run0 :=
  box27034_14_gram465_run0_eq

private def box27034_14_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram465_run0 0 0 0 6 (141622774436082) false).map Grid.toRows)
private def box27034_14_gram465_left : Option (Grid 12) := box27034_14_gram465_leftRows.map Grid.ofRows
private theorem box27034_14_gram465_left_eq : splitChild? row27034Orientation.signs box27034_14_gram465_run0 0 0 0 6 (141622774436082) false = box27034_14_gram465_left := by decide +kernel

private def box27034_14_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram465_run0 0 0 0 6 (141622774436082) true).map Grid.toRows)
private def box27034_14_gram465_right : Option (Grid 12) := box27034_14_gram465_rightRows.map Grid.ofRows
private theorem box27034_14_gram465_right_eq : splitChild? row27034Orientation.signs box27034_14_gram465_run0 0 0 0 6 (141622774436082) true = box27034_14_gram465_right := by decide +kernel

private def box27034_14_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram465_left.bind (run row27034Orientation.signs 7 0x429692b4b964b264b943b4604260))).map Grid.toRows)
private def box27034_14_gram466_run0 : Option (Grid 12) := box27034_14_gram466_run0Rows.map Grid.ofRows
private theorem box27034_14_gram466_run0_eq : (box27034_14_gram465_left.bind (run row27034Orientation.signs 7 0x429692b4b964b264b943b4604260)) = box27034_14_gram466_run0 := by decide +kernel

private theorem box27034_14_gram466_run : box27034_14_gram465_left.bind (run row27034Orientation.signs 7 0x429692b4b964b264b943b4604260) = box27034_14_gram466_run0 :=
  box27034_14_gram466_run0_eq

def box27034_14_gram466 : Tree 12 := .close 7 0x429692b4b964b264b943b4604260
private theorem box27034_14_gram466_checked : box27034_14_gram466.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram465_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram466_run (by decide +kernel)

private def box27034_14_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram465_right.bind (run row27034Orientation.signs 32 0x43203210429692b4b963b4624231632161b032402140b210429692b3b963b143423132b021306320b410b31032109364632132b061b021b0b260b16063406120))).map Grid.toRows)
private def box27034_14_gram467_run0 : Option (Grid 12) := box27034_14_gram467_run0Rows.map Grid.ofRows
private theorem box27034_14_gram467_run0_eq : (box27034_14_gram465_right.bind (run row27034Orientation.signs 32 0x43203210429692b4b963b4624231632161b032402140b210429692b3b963b143423132b021306320b410b31032109364632132b061b021b0b260b16063406120)) = box27034_14_gram467_run0 := by decide +kernel

private theorem box27034_14_gram467_run : box27034_14_gram465_right.bind (run row27034Orientation.signs 32 0x43203210429692b4b963b4624231632161b032402140b210429692b3b963b143423132b021306320b410b31032109364632132b061b021b0b260b16063406120) = box27034_14_gram467_run0 :=
  box27034_14_gram467_run0_eq

def box27034_14_gram467 : Tree 12 := .close 32 0x43203210429692b4b963b4624231632161b032402140b210429692b3b963b143423132b021306320b410b31032109364632132b061b021b0b260b16063406120
private theorem box27034_14_gram467_checked : box27034_14_gram467.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram465_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram467_run (by decide +kernel)

def box27034_14_gram465 : Tree 12 := .split 11 0x42b64231b410b310321021b0b120b210b260b430b130 0 6 (141622774436082) box27034_14_gram466 box27034_14_gram467
private theorem box27034_14_gram465_checked : box27034_14_gram465.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram457_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram465_run box27034_14_gram465_left_eq box27034_14_gram465_right_eq box27034_14_gram466_checked box27034_14_gram467_checked

def box27034_14_gram457 : Tree 12 := .split 2 0x93646340 0 11 (139638479733341) box27034_14_gram458 box27034_14_gram465
private theorem box27034_14_gram457_checked : box27034_14_gram457.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram447_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram457_run box27034_14_gram457_left_eq box27034_14_gram457_right_eq box27034_14_gram458_checked box27034_14_gram465_checked

def box27034_14_gram447 : Tree 12 := .split 1 0x4260 4 6 (-164191656871557) box27034_14_gram448 box27034_14_gram457
private theorem box27034_14_gram447_checked : box27034_14_gram447.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram446_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram447_run box27034_14_gram447_left_eq box27034_14_gram447_right_eq box27034_14_gram448_checked box27034_14_gram457_checked

private def box27034_14_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram446_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_14_gram468_run0 : Option (Grid 12) := box27034_14_gram468_run0Rows.map Grid.ofRows
private theorem box27034_14_gram468_run0_eq : (box27034_14_gram446_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_14_gram468_run0 := by decide +kernel

private theorem box27034_14_gram468_run : box27034_14_gram446_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_14_gram468_run0 :=
  box27034_14_gram468_run0_eq

private def box27034_14_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram468_run0 0 0 4 6 (-164191656871557) false).map Grid.toRows)
private def box27034_14_gram468_left : Option (Grid 12) := box27034_14_gram468_leftRows.map Grid.ofRows
private theorem box27034_14_gram468_left_eq : splitChild? row27034Orientation.signs box27034_14_gram468_run0 0 0 4 6 (-164191656871557) false = box27034_14_gram468_left := by decide +kernel

private def box27034_14_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram468_run0 0 0 4 6 (-164191656871557) true).map Grid.toRows)
private def box27034_14_gram468_right : Option (Grid 12) := box27034_14_gram468_rightRows.map Grid.ofRows
private theorem box27034_14_gram468_right_eq : splitChild? row27034Orientation.signs box27034_14_gram468_run0 0 0 4 6 (-164191656871557) true = box27034_14_gram468_right := by decide +kernel

private def box27034_14_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram468_left.bind (run row27034Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27034_14_gram469_run0 : Option (Grid 12) := box27034_14_gram469_run0Rows.map Grid.ofRows
private theorem box27034_14_gram469_run0_eq : (box27034_14_gram468_left.bind (run row27034Orientation.signs 1 0x6041)) = box27034_14_gram469_run0 := by decide +kernel

private theorem box27034_14_gram469_run : box27034_14_gram468_left.bind (run row27034Orientation.signs 1 0x6041) = box27034_14_gram469_run0 :=
  box27034_14_gram469_run0_eq

def box27034_14_gram469 : Tree 12 := .close 1 0x6041
private theorem box27034_14_gram469_checked : box27034_14_gram469.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram468_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram469_run (by decide +kernel)

private def box27034_14_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram468_right.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_14_gram470_run0 : Option (Grid 12) := box27034_14_gram470_run0Rows.map Grid.ofRows
private theorem box27034_14_gram470_run0_eq : (box27034_14_gram468_right.bind (run row27034Orientation.signs 1 0x6340)) = box27034_14_gram470_run0 := by decide +kernel

private theorem box27034_14_gram470_run : box27034_14_gram468_right.bind (run row27034Orientation.signs 1 0x6340) = box27034_14_gram470_run0 :=
  box27034_14_gram470_run0_eq

private def box27034_14_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram470_run0 0 0 0 11 (139638479733341) false).map Grid.toRows)
private def box27034_14_gram470_left : Option (Grid 12) := box27034_14_gram470_leftRows.map Grid.ofRows
private theorem box27034_14_gram470_left_eq : splitChild? row27034Orientation.signs box27034_14_gram470_run0 0 0 0 11 (139638479733341) false = box27034_14_gram470_left := by decide +kernel

private def box27034_14_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram470_run0 0 0 0 11 (139638479733341) true).map Grid.toRows)
private def box27034_14_gram470_right : Option (Grid 12) := box27034_14_gram470_rightRows.map Grid.ofRows
private theorem box27034_14_gram470_right_eq : splitChild? row27034Orientation.signs box27034_14_gram470_run0 0 0 0 11 (139638479733341) true = box27034_14_gram470_right := by decide +kernel

private def box27034_14_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram470_left.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_14_gram471_run0 : Option (Grid 12) := box27034_14_gram471_run0Rows.map Grid.ofRows
private theorem box27034_14_gram471_run0_eq : (box27034_14_gram470_left.bind (run row27034Orientation.signs 1 0xb130)) = box27034_14_gram471_run0 := by decide +kernel

private theorem box27034_14_gram471_run : box27034_14_gram470_left.bind (run row27034Orientation.signs 1 0xb130) = box27034_14_gram471_run0 :=
  box27034_14_gram471_run0_eq

private def box27034_14_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram471_run0 0 0 0 6 (186760539307031) false).map Grid.toRows)
private def box27034_14_gram471_left : Option (Grid 12) := box27034_14_gram471_leftRows.map Grid.ofRows
private theorem box27034_14_gram471_left_eq : splitChild? row27034Orientation.signs box27034_14_gram471_run0 0 0 0 6 (186760539307031) false = box27034_14_gram471_left := by decide +kernel

private def box27034_14_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram471_run0 0 0 0 6 (186760539307031) true).map Grid.toRows)
private def box27034_14_gram471_right : Option (Grid 12) := box27034_14_gram471_rightRows.map Grid.ofRows
private theorem box27034_14_gram471_right_eq : splitChild? row27034Orientation.signs box27034_14_gram471_run0 0 0 0 6 (186760539307031) true = box27034_14_gram471_right := by decide +kernel

private def box27034_14_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram471_left.bind (run row27034Orientation.signs 10 0x423132b0b310b1203210936421b0b260b1606340))).map Grid.toRows)
private def box27034_14_gram472_run0 : Option (Grid 12) := box27034_14_gram472_run0Rows.map Grid.ofRows
private theorem box27034_14_gram472_run0_eq : (box27034_14_gram471_left.bind (run row27034Orientation.signs 10 0x423132b0b310b1203210936421b0b260b1606340)) = box27034_14_gram472_run0 := by decide +kernel

private theorem box27034_14_gram472_run : box27034_14_gram471_left.bind (run row27034Orientation.signs 10 0x423132b0b310b1203210936421b0b260b1606340) = box27034_14_gram472_run0 :=
  box27034_14_gram472_run0_eq

private def box27034_14_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram472_run0 0 0 4 6 (-141622774436083) false).map Grid.toRows)
private def box27034_14_gram472_left : Option (Grid 12) := box27034_14_gram472_leftRows.map Grid.ofRows
private theorem box27034_14_gram472_left_eq : splitChild? row27034Orientation.signs box27034_14_gram472_run0 0 0 4 6 (-141622774436083) false = box27034_14_gram472_left := by decide +kernel

private def box27034_14_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram472_run0 0 0 4 6 (-141622774436083) true).map Grid.toRows)
private def box27034_14_gram472_right : Option (Grid 12) := box27034_14_gram472_rightRows.map Grid.ofRows
private theorem box27034_14_gram472_right_eq : splitChild? row27034Orientation.signs box27034_14_gram472_run0 0 0 4 6 (-141622774436083) true = box27034_14_gram472_right := by decide +kernel

private def box27034_14_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram472_left.bind (run row27034Orientation.signs 14 0x4230321042963296936492b3b963214042966394936492b3b9636340))).map Grid.toRows)
private def box27034_14_gram473_run0 : Option (Grid 12) := box27034_14_gram473_run0Rows.map Grid.ofRows
private theorem box27034_14_gram473_run0_eq : (box27034_14_gram472_left.bind (run row27034Orientation.signs 14 0x4230321042963296936492b3b963214042966394936492b3b9636340)) = box27034_14_gram473_run0 := by decide +kernel

private theorem box27034_14_gram473_run : box27034_14_gram472_left.bind (run row27034Orientation.signs 14 0x4230321042963296936492b3b963214042966394936492b3b9636340) = box27034_14_gram473_run0 :=
  box27034_14_gram473_run0_eq

def box27034_14_gram473 : Tree 12 := .close 14 0x4230321042963296936492b3b963214042966394936492b3b9636340
private theorem box27034_14_gram473_checked : box27034_14_gram473.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram472_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram473_run (by decide +kernel)

private def box27034_14_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram472_right.bind (run row27034Orientation.signs 11 0x429692b3b963423121404296936492b3b96342606340))).map Grid.toRows)
private def box27034_14_gram474_run0 : Option (Grid 12) := box27034_14_gram474_run0Rows.map Grid.ofRows
private theorem box27034_14_gram474_run0_eq : (box27034_14_gram472_right.bind (run row27034Orientation.signs 11 0x429692b3b963423121404296936492b3b96342606340)) = box27034_14_gram474_run0 := by decide +kernel

private theorem box27034_14_gram474_run : box27034_14_gram472_right.bind (run row27034Orientation.signs 11 0x429692b3b963423121404296936492b3b96342606340) = box27034_14_gram474_run0 :=
  box27034_14_gram474_run0_eq

def box27034_14_gram474 : Tree 12 := .close 11 0x429692b3b963423121404296936492b3b96342606340
private theorem box27034_14_gram474_checked : box27034_14_gram474.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram472_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram474_run (by decide +kernel)

def box27034_14_gram472 : Tree 12 := .split 10 0x423132b0b310b1203210936421b0b260b1606340 4 6 (-141622774436083) box27034_14_gram473 box27034_14_gram474
private theorem box27034_14_gram472_checked : box27034_14_gram472.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram471_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram472_run box27034_14_gram472_left_eq box27034_14_gram472_right_eq box27034_14_gram473_checked box27034_14_gram474_checked

private def box27034_14_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram471_right.bind (run row27034Orientation.signs 25 0x43203210429692b3b9633241423121404296936492b3b963643142314230b32063103210936421b0b260b160634061406120))).map Grid.toRows)
private def box27034_14_gram475_run0 : Option (Grid 12) := box27034_14_gram475_run0Rows.map Grid.ofRows
private theorem box27034_14_gram475_run0_eq : (box27034_14_gram471_right.bind (run row27034Orientation.signs 25 0x43203210429692b3b9633241423121404296936492b3b963643142314230b32063103210936421b0b260b160634061406120)) = box27034_14_gram475_run0 := by decide +kernel

private theorem box27034_14_gram475_run : box27034_14_gram471_right.bind (run row27034Orientation.signs 25 0x43203210429692b3b9633241423121404296936492b3b963643142314230b32063103210936421b0b260b160634061406120) = box27034_14_gram475_run0 :=
  box27034_14_gram475_run0_eq

def box27034_14_gram475 : Tree 12 := .close 25 0x43203210429692b3b9633241423121404296936492b3b963643142314230b32063103210936421b0b260b160634061406120
private theorem box27034_14_gram475_checked : box27034_14_gram475.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram471_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram475_run (by decide +kernel)

def box27034_14_gram471 : Tree 12 := .split 1 0xb130 0 6 (186760539307031) box27034_14_gram472 box27034_14_gram475
private theorem box27034_14_gram471_checked : box27034_14_gram471.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram470_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram471_run box27034_14_gram471_left_eq box27034_14_gram471_right_eq box27034_14_gram472_checked box27034_14_gram475_checked

private def box27034_14_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram470_right.bind (run row27034Orientation.signs 17 0x3240429692b3b96393b4b964423132b0b410b310321021b0b120b210b260b430b130))).map Grid.toRows)
private def box27034_14_gram476_run0 : Option (Grid 12) := box27034_14_gram476_run0Rows.map Grid.ofRows
private theorem box27034_14_gram476_run0_eq : (box27034_14_gram470_right.bind (run row27034Orientation.signs 17 0x3240429692b3b96393b4b964423132b0b410b310321021b0b120b210b260b430b130)) = box27034_14_gram476_run0 := by decide +kernel

private theorem box27034_14_gram476_run : box27034_14_gram470_right.bind (run row27034Orientation.signs 17 0x3240429692b3b96393b4b964423132b0b410b310321021b0b120b210b260b430b130) = box27034_14_gram476_run0 :=
  box27034_14_gram476_run0_eq

def box27034_14_gram476 : Tree 12 := .close 17 0x3240429692b3b96393b4b964423132b0b410b310321021b0b120b210b260b430b130
private theorem box27034_14_gram476_checked : box27034_14_gram476.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram470_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram476_run (by decide +kernel)

def box27034_14_gram470 : Tree 12 := .split 1 0x6340 0 11 (139638479733341) box27034_14_gram471 box27034_14_gram476
private theorem box27034_14_gram470_checked : box27034_14_gram470.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram468_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram470_run box27034_14_gram470_left_eq box27034_14_gram470_right_eq box27034_14_gram471_checked box27034_14_gram476_checked

def box27034_14_gram468 : Tree 12 := .split 1 0x6120 4 6 (-164191656871557) box27034_14_gram469 box27034_14_gram470
private theorem box27034_14_gram468_checked : box27034_14_gram468.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram446_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram468_run box27034_14_gram468_left_eq box27034_14_gram468_right_eq box27034_14_gram469_checked box27034_14_gram470_checked

def box27034_14_gram446 : Tree 12 := .split 0 0x0 0 6 (164191656871557) box27034_14_gram447 box27034_14_gram468
private theorem box27034_14_gram446_checked : box27034_14_gram446.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram445_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram446_run box27034_14_gram446_left_eq box27034_14_gram446_right_eq box27034_14_gram447_checked box27034_14_gram468_checked

private def box27034_14_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram445_right.bind (run row27034Orientation.signs 21 0xb061602161b021b0b1206120b21021b6b143b04361b0b480b380b180b210b1438043804184b0b430b310))).map Grid.toRows)
private def box27034_14_gram477_run0 : Option (Grid 12) := box27034_14_gram477_run0Rows.map Grid.ofRows
private theorem box27034_14_gram477_run0_eq : (box27034_14_gram445_right.bind (run row27034Orientation.signs 21 0xb061602161b021b0b1206120b21021b6b143b04361b0b480b380b180b210b1438043804184b0b430b310)) = box27034_14_gram477_run0 := by decide +kernel

private theorem box27034_14_gram477_run : box27034_14_gram445_right.bind (run row27034Orientation.signs 21 0xb061602161b021b0b1206120b21021b6b143b04361b0b480b380b180b210b1438043804184b0b430b310) = box27034_14_gram477_run0 :=
  box27034_14_gram477_run0_eq

def box27034_14_gram477 : Tree 12 := .close 21 0xb061602161b021b0b1206120b21021b6b143b04361b0b480b380b180b210b1438043804184b0b430b310
private theorem box27034_14_gram477_checked : box27034_14_gram477.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram445_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram477_run (by decide +kernel)

def box27034_14_gram445 : Tree 12 := .split 1 0x6394 0 11 (162868793736396) box27034_14_gram446 box27034_14_gram477
private theorem box27034_14_gram445_checked : box27034_14_gram445.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram444_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram445_run box27034_14_gram445_left_eq box27034_14_gram445_right_eq box27034_14_gram446_checked box27034_14_gram477_checked

private theorem box27034_14_gram478_run : box27034_14_gram444_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram444_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram444_right

private def box27034_14_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram444_right 0 0 0 11 (162868793736396) false).map Grid.toRows)
private def box27034_14_gram478_left : Option (Grid 12) := box27034_14_gram478_leftRows.map Grid.ofRows
private theorem box27034_14_gram478_left_eq : splitChild? row27034Orientation.signs box27034_14_gram444_right 0 0 0 11 (162868793736396) false = box27034_14_gram478_left := by decide +kernel

private def box27034_14_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram444_right 0 0 0 11 (162868793736396) true).map Grid.toRows)
private def box27034_14_gram478_right : Option (Grid 12) := box27034_14_gram478_rightRows.map Grid.ofRows
private theorem box27034_14_gram478_right_eq : splitChild? row27034Orientation.signs box27034_14_gram444_right 0 0 0 11 (162868793736396) true = box27034_14_gram478_right := by decide +kernel

private def box27034_14_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram478_left.bind (run row27034Orientation.signs 3 0xb430b130b310))).map Grid.toRows)
private def box27034_14_gram479_run0 : Option (Grid 12) := box27034_14_gram479_run0Rows.map Grid.ofRows
private theorem box27034_14_gram479_run0_eq : (box27034_14_gram478_left.bind (run row27034Orientation.signs 3 0xb430b130b310)) = box27034_14_gram479_run0 := by decide +kernel

private theorem box27034_14_gram479_run : box27034_14_gram478_left.bind (run row27034Orientation.signs 3 0xb430b130b310) = box27034_14_gram479_run0 :=
  box27034_14_gram479_run0_eq

private def box27034_14_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram479_run0 0 0 0 6 (164191656871557) false).map Grid.toRows)
private def box27034_14_gram479_left : Option (Grid 12) := box27034_14_gram479_leftRows.map Grid.ofRows
private theorem box27034_14_gram479_left_eq : splitChild? row27034Orientation.signs box27034_14_gram479_run0 0 0 0 6 (164191656871557) false = box27034_14_gram479_left := by decide +kernel

private def box27034_14_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram479_run0 0 0 0 6 (164191656871557) true).map Grid.toRows)
private def box27034_14_gram479_right : Option (Grid 12) := box27034_14_gram479_rightRows.map Grid.ofRows
private theorem box27034_14_gram479_right_eq : splitChild? row27034Orientation.signs box27034_14_gram479_run0 0 0 0 6 (164191656871557) true = box27034_14_gram479_right := by decide +kernel

private def box27034_14_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram479_left.bind (run row27034Orientation.signs 4 0x4210321021b0b260))).map Grid.toRows)
private def box27034_14_gram480_run0 : Option (Grid 12) := box27034_14_gram480_run0Rows.map Grid.ofRows
private theorem box27034_14_gram480_run0_eq : (box27034_14_gram479_left.bind (run row27034Orientation.signs 4 0x4210321021b0b260)) = box27034_14_gram480_run0 := by decide +kernel

private theorem box27034_14_gram480_run : box27034_14_gram479_left.bind (run row27034Orientation.signs 4 0x4210321021b0b260) = box27034_14_gram480_run0 :=
  box27034_14_gram480_run0_eq

private def box27034_14_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram480_run0 0 0 4 6 (-73916127129659) false).map Grid.toRows)
private def box27034_14_gram480_left : Option (Grid 12) := box27034_14_gram480_leftRows.map Grid.ofRows
private theorem box27034_14_gram480_left_eq : splitChild? row27034Orientation.signs box27034_14_gram480_run0 0 0 4 6 (-73916127129659) false = box27034_14_gram480_left := by decide +kernel

private def box27034_14_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram480_run0 0 0 4 6 (-73916127129659) true).map Grid.toRows)
private def box27034_14_gram480_right : Option (Grid 12) := box27034_14_gram480_rightRows.map Grid.ofRows
private theorem box27034_14_gram480_right_eq : splitChild? row27034Orientation.signs box27034_14_gram480_run0 0 0 4 6 (-73916127129659) true = box27034_14_gram480_right := by decide +kernel

private theorem box27034_14_gram481_run : box27034_14_gram480_left.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram480_left :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram480_left

private def box27034_14_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram480_left 0 0 0 11 (139638479733341) false).map Grid.toRows)
private def box27034_14_gram481_left : Option (Grid 12) := box27034_14_gram481_leftRows.map Grid.ofRows
private theorem box27034_14_gram481_left_eq : splitChild? row27034Orientation.signs box27034_14_gram480_left 0 0 0 11 (139638479733341) false = box27034_14_gram481_left := by decide +kernel

private def box27034_14_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram480_left 0 0 0 11 (139638479733341) true).map Grid.toRows)
private def box27034_14_gram481_right : Option (Grid 12) := box27034_14_gram481_rightRows.map Grid.ofRows
private theorem box27034_14_gram481_right_eq : splitChild? row27034Orientation.signs box27034_14_gram480_left 0 0 0 11 (139638479733341) true = box27034_14_gram481_right := by decide +kernel

private def box27034_14_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram481_left.bind (run row27034Orientation.signs 7 0x6042426042b6423121b0b460b260))).map Grid.toRows)
private def box27034_14_gram482_run0 : Option (Grid 12) := box27034_14_gram482_run0Rows.map Grid.ofRows
private theorem box27034_14_gram482_run0_eq : (box27034_14_gram481_left.bind (run row27034Orientation.signs 7 0x6042426042b6423121b0b460b260)) = box27034_14_gram482_run0 := by decide +kernel

private theorem box27034_14_gram482_run : box27034_14_gram481_left.bind (run row27034Orientation.signs 7 0x6042426042b6423121b0b460b260) = box27034_14_gram482_run0 :=
  box27034_14_gram482_run0_eq

def box27034_14_gram482 : Tree 12 := .close 7 0x6042426042b6423121b0b460b260
private theorem box27034_14_gram482_checked : box27034_14_gram482.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram481_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram482_run (by decide +kernel)

private def box27034_14_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram481_right.bind (run row27034Orientation.signs 14 0x6042423121b0b120b210321042b6b14321b0b460b260b130b120b310))).map Grid.toRows)
private def box27034_14_gram483_run0 : Option (Grid 12) := box27034_14_gram483_run0Rows.map Grid.ofRows
private theorem box27034_14_gram483_run0_eq : (box27034_14_gram481_right.bind (run row27034Orientation.signs 14 0x6042423121b0b120b210321042b6b14321b0b460b260b130b120b310)) = box27034_14_gram483_run0 := by decide +kernel

private theorem box27034_14_gram483_run : box27034_14_gram481_right.bind (run row27034Orientation.signs 14 0x6042423121b0b120b210321042b6b14321b0b460b260b130b120b310) = box27034_14_gram483_run0 :=
  box27034_14_gram483_run0_eq

def box27034_14_gram483 : Tree 12 := .close 14 0x6042423121b0b120b210321042b6b14321b0b460b260b130b120b310
private theorem box27034_14_gram483_checked : box27034_14_gram483.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram481_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram483_run (by decide +kernel)

def box27034_14_gram481 : Tree 12 := .split 0 0x0 0 11 (139638479733341) box27034_14_gram482 box27034_14_gram483
private theorem box27034_14_gram481_checked : box27034_14_gram481.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram480_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram481_run box27034_14_gram481_left_eq box27034_14_gram481_right_eq box27034_14_gram482_checked box27034_14_gram483_checked

private def box27034_14_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram480_right.bind (run row27034Orientation.signs 11 0x6042423121b0b210421021b0b140b21042b6b143b460))).map Grid.toRows)
private def box27034_14_gram484_run0 : Option (Grid 12) := box27034_14_gram484_run0Rows.map Grid.ofRows
private theorem box27034_14_gram484_run0_eq : (box27034_14_gram480_right.bind (run row27034Orientation.signs 11 0x6042423121b0b210421021b0b140b21042b6b143b460)) = box27034_14_gram484_run0 := by decide +kernel

private theorem box27034_14_gram484_run : box27034_14_gram480_right.bind (run row27034Orientation.signs 11 0x6042423121b0b210421021b0b140b21042b6b143b460) = box27034_14_gram484_run0 :=
  box27034_14_gram484_run0_eq

def box27034_14_gram484 : Tree 12 := .close 11 0x6042423121b0b210421021b0b140b21042b6b143b460
private theorem box27034_14_gram484_checked : box27034_14_gram484.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram480_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram484_run (by decide +kernel)

def box27034_14_gram480 : Tree 12 := .split 4 0x4210321021b0b260 4 6 (-73916127129659) box27034_14_gram481 box27034_14_gram484
private theorem box27034_14_gram480_checked : box27034_14_gram480.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram479_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram480_run box27034_14_gram480_left_eq box27034_14_gram480_right_eq box27034_14_gram481_checked box27034_14_gram484_checked

private def box27034_14_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram479_right.bind (run row27034Orientation.signs 5 0x321021b0b120b2606120))).map Grid.toRows)
private def box27034_14_gram485_run0 : Option (Grid 12) := box27034_14_gram485_run0Rows.map Grid.ofRows
private theorem box27034_14_gram485_run0_eq : (box27034_14_gram479_right.bind (run row27034Orientation.signs 5 0x321021b0b120b2606120)) = box27034_14_gram485_run0 := by decide +kernel

private theorem box27034_14_gram485_run : box27034_14_gram479_right.bind (run row27034Orientation.signs 5 0x321021b0b120b2606120) = box27034_14_gram485_run0 :=
  box27034_14_gram485_run0_eq

private def box27034_14_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram485_run0 0 0 4 6 (-73916127129659) false).map Grid.toRows)
private def box27034_14_gram485_left : Option (Grid 12) := box27034_14_gram485_leftRows.map Grid.ofRows
private theorem box27034_14_gram485_left_eq : splitChild? row27034Orientation.signs box27034_14_gram485_run0 0 0 4 6 (-73916127129659) false = box27034_14_gram485_left := by decide +kernel

private def box27034_14_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram485_run0 0 0 4 6 (-73916127129659) true).map Grid.toRows)
private def box27034_14_gram485_right : Option (Grid 12) := box27034_14_gram485_rightRows.map Grid.ofRows
private theorem box27034_14_gram485_right_eq : splitChild? row27034Orientation.signs box27034_14_gram485_run0 0 0 4 6 (-73916127129659) true = box27034_14_gram485_right := by decide +kernel

private theorem box27034_14_gram486_run : box27034_14_gram485_left.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram485_left :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram485_left

private def box27034_14_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram485_left 0 0 0 11 (139638479733341) false).map Grid.toRows)
private def box27034_14_gram486_left : Option (Grid 12) := box27034_14_gram486_leftRows.map Grid.ofRows
private theorem box27034_14_gram486_left_eq : splitChild? row27034Orientation.signs box27034_14_gram485_left 0 0 0 11 (139638479733341) false = box27034_14_gram486_left := by decide +kernel

private def box27034_14_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram485_left 0 0 0 11 (139638479733341) true).map Grid.toRows)
private def box27034_14_gram486_right : Option (Grid 12) := box27034_14_gram486_rightRows.map Grid.ofRows
private theorem box27034_14_gram486_right_eq : splitChild? row27034Orientation.signs box27034_14_gram485_left 0 0 0 11 (139638479733341) true = box27034_14_gram486_right := by decide +kernel

private def box27034_14_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram486_left.bind (run row27034Orientation.signs 3 0x61b0b430b130))).map Grid.toRows)
private def box27034_14_gram487_run0 : Option (Grid 12) := box27034_14_gram487_run0Rows.map Grid.ofRows
private theorem box27034_14_gram487_run0_eq : (box27034_14_gram486_left.bind (run row27034Orientation.signs 3 0x61b0b430b130)) = box27034_14_gram487_run0 := by decide +kernel

private theorem box27034_14_gram487_run : box27034_14_gram486_left.bind (run row27034Orientation.signs 3 0x61b0b430b130) = box27034_14_gram487_run0 :=
  box27034_14_gram487_run0_eq

private def box27034_14_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram487_run0 0 0 0 6 (186760539307031) false).map Grid.toRows)
private def box27034_14_gram487_left : Option (Grid 12) := box27034_14_gram487_leftRows.map Grid.ofRows
private theorem box27034_14_gram487_left_eq : splitChild? row27034Orientation.signs box27034_14_gram487_run0 0 0 0 6 (186760539307031) false = box27034_14_gram487_left := by decide +kernel

private def box27034_14_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram487_run0 0 0 0 6 (186760539307031) true).map Grid.toRows)
private def box27034_14_gram487_right : Option (Grid 12) := box27034_14_gram487_rightRows.map Grid.ofRows
private theorem box27034_14_gram487_right_eq : splitChild? row27034Orientation.signs box27034_14_gram487_run0 0 0 0 6 (186760539307031) true = box27034_14_gram487_right := by decide +kernel

private def box27034_14_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram487_left.bind (run row27034Orientation.signs 16 0xb294b96492b3b96364b042b0b460b260b410b31063109364b160634061406310))).map Grid.toRows)
private def box27034_14_gram488_run0 : Option (Grid 12) := box27034_14_gram488_run0Rows.map Grid.ofRows
private theorem box27034_14_gram488_run0_eq : (box27034_14_gram487_left.bind (run row27034Orientation.signs 16 0xb294b96492b3b96364b042b0b460b260b410b31063109364b160634061406310)) = box27034_14_gram488_run0 := by decide +kernel

private theorem box27034_14_gram488_run : box27034_14_gram487_left.bind (run row27034Orientation.signs 16 0xb294b96492b3b96364b042b0b460b260b410b31063109364b160634061406310) = box27034_14_gram488_run0 :=
  box27034_14_gram488_run0_eq

def box27034_14_gram488 : Tree 12 := .close 16 0xb294b96492b3b96364b042b0b460b260b410b31063109364b160634061406310
private theorem box27034_14_gram488_checked : box27034_14_gram488.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram487_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram488_run (by decide +kernel)

private def box27034_14_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram487_right.bind (run row27034Orientation.signs 32 0x429692b4b96442312140b42064203210429692b34231214064204296b96492b34231b410b3103210b964936421b04230b120b410631061b021b0b260b16063406120))).map Grid.toRows)
private def box27034_14_gram489_run0 : Option (Grid 12) := box27034_14_gram489_run0Rows.map Grid.ofRows
private theorem box27034_14_gram489_run0_eq : (box27034_14_gram487_right.bind (run row27034Orientation.signs 32 0x429692b4b96442312140b42064203210429692b34231214064204296b96492b34231b410b3103210b964936421b04230b120b410631061b021b0b260b16063406120)) = box27034_14_gram489_run0 := by decide +kernel

private def box27034_14_gram489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram489_run0.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_14_gram489_run32 : Option (Grid 12) := box27034_14_gram489_run32Rows.map Grid.ofRows
private theorem box27034_14_gram489_run32_eq : (box27034_14_gram489_run0.bind (run row27034Orientation.signs 1 0x4296)) = box27034_14_gram489_run32 := by decide +kernel

private theorem box27034_14_gram489_run : box27034_14_gram487_right.bind (run row27034Orientation.signs 33 0x429692b4b96442312140b42064203210429692b34231214064204296b96492b34231b410b3103210b964936421b04230b120b410631061b021b0b260b16063406120) = box27034_14_gram489_run32 :=
  run_from_eq row27034Orientation.signs 32 1 0x429692b4b96442312140b42064203210429692b34231214064204296b96492b34231b410b3103210b964936421b04230b120b410631061b021b0b260b16063406120 box27034_14_gram489_run0_eq (box27034_14_gram489_run32_eq)

def box27034_14_gram489 : Tree 12 := .close 33 0x429692b4b96442312140b42064203210429692b34231214064204296b96492b34231b410b3103210b964936421b04230b120b410631061b021b0b260b16063406120
private theorem box27034_14_gram489_checked : box27034_14_gram489.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram487_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram489_run (by decide +kernel)

def box27034_14_gram487 : Tree 12 := .split 3 0x61b0b430b130 0 6 (186760539307031) box27034_14_gram488 box27034_14_gram489
private theorem box27034_14_gram487_checked : box27034_14_gram487.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram486_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram487_run box27034_14_gram487_left_eq box27034_14_gram487_right_eq box27034_14_gram488_checked box27034_14_gram489_checked

private def box27034_14_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram486_right.bind (run row27034Orientation.signs 15 0x324042b6423132b021b0b120b410b310b210321021b0b260b430b130b120))).map Grid.toRows)
private def box27034_14_gram490_run0 : Option (Grid 12) := box27034_14_gram490_run0Rows.map Grid.ofRows
private theorem box27034_14_gram490_run0_eq : (box27034_14_gram486_right.bind (run row27034Orientation.signs 15 0x324042b6423132b021b0b120b410b310b210321021b0b260b430b130b120)) = box27034_14_gram490_run0 := by decide +kernel

private theorem box27034_14_gram490_run : box27034_14_gram486_right.bind (run row27034Orientation.signs 15 0x324042b6423132b021b0b120b410b310b210321021b0b260b430b130b120) = box27034_14_gram490_run0 :=
  box27034_14_gram490_run0_eq

def box27034_14_gram490 : Tree 12 := .close 15 0x324042b6423132b021b0b120b410b310b210321021b0b260b430b130b120
private theorem box27034_14_gram490_checked : box27034_14_gram490.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram486_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram490_run (by decide +kernel)

def box27034_14_gram486 : Tree 12 := .split 0 0x0 0 11 (139638479733341) box27034_14_gram487 box27034_14_gram490
private theorem box27034_14_gram486_checked : box27034_14_gram486.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram485_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram486_run box27034_14_gram486_left_eq box27034_14_gram486_right_eq box27034_14_gram487_checked box27034_14_gram490_checked

private def box27034_14_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram485_right.bind (run row27034Orientation.signs 10 0x20646042423132406420421042b621b0b143b460))).map Grid.toRows)
private def box27034_14_gram491_run0 : Option (Grid 12) := box27034_14_gram491_run0Rows.map Grid.ofRows
private theorem box27034_14_gram491_run0_eq : (box27034_14_gram485_right.bind (run row27034Orientation.signs 10 0x20646042423132406420421042b621b0b143b460)) = box27034_14_gram491_run0 := by decide +kernel

private theorem box27034_14_gram491_run : box27034_14_gram485_right.bind (run row27034Orientation.signs 10 0x20646042423132406420421042b621b0b143b460) = box27034_14_gram491_run0 :=
  box27034_14_gram491_run0_eq

def box27034_14_gram491 : Tree 12 := .close 10 0x20646042423132406420421042b621b0b143b460
private theorem box27034_14_gram491_checked : box27034_14_gram491.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram485_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram491_run (by decide +kernel)

def box27034_14_gram485 : Tree 12 := .split 5 0x321021b0b120b2606120 4 6 (-73916127129659) box27034_14_gram486 box27034_14_gram491
private theorem box27034_14_gram485_checked : box27034_14_gram485.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram479_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram485_run box27034_14_gram485_left_eq box27034_14_gram485_right_eq box27034_14_gram486_checked box27034_14_gram491_checked

def box27034_14_gram479 : Tree 12 := .split 3 0xb430b130b310 0 6 (164191656871557) box27034_14_gram480 box27034_14_gram485
private theorem box27034_14_gram479_checked : box27034_14_gram479.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram478_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram479_run box27034_14_gram479_left_eq box27034_14_gram479_right_eq box27034_14_gram480_checked box27034_14_gram485_checked

private def box27034_14_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram478_right.bind (run row27034Orientation.signs 22 0x54205210421042b621b6b14352b061b021b0b480b380b1805410b21054b350b3b1438043804184b0b430b310))).map Grid.toRows)
private def box27034_14_gram492_run0 : Option (Grid 12) := box27034_14_gram492_run0Rows.map Grid.ofRows
private theorem box27034_14_gram492_run0_eq : (box27034_14_gram478_right.bind (run row27034Orientation.signs 22 0x54205210421042b621b6b14352b061b021b0b480b380b1805410b21054b350b3b1438043804184b0b430b310)) = box27034_14_gram492_run0 := by decide +kernel

private theorem box27034_14_gram492_run : box27034_14_gram478_right.bind (run row27034Orientation.signs 22 0x54205210421042b621b6b14352b061b021b0b480b380b1805410b21054b350b3b1438043804184b0b430b310) = box27034_14_gram492_run0 :=
  box27034_14_gram492_run0_eq

def box27034_14_gram492 : Tree 12 := .close 22 0x54205210421042b621b6b14352b061b021b0b480b380b1805410b21054b350b3b1438043804184b0b430b310
private theorem box27034_14_gram492_checked : box27034_14_gram492.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram478_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram492_run (by decide +kernel)

def box27034_14_gram478 : Tree 12 := .split 0 0x0 0 11 (162868793736396) box27034_14_gram479 box27034_14_gram492
private theorem box27034_14_gram478_checked : box27034_14_gram478.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram444_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram478_run box27034_14_gram478_left_eq box27034_14_gram478_right_eq box27034_14_gram479_checked box27034_14_gram492_checked

def box27034_14_gram444 : Tree 12 := .split 1 0x6120 4 6 (-119053892000608) box27034_14_gram445 box27034_14_gram478
theorem box27034_14_gram444_checked : box27034_14_gram444.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram388_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram444_run box27034_14_gram444_left_eq box27034_14_gram444_right_eq box27034_14_gram445_checked box27034_14_gram478_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
