module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

/-! # Gram checks for row 12112 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_21_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram766_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12112_21_gram767_run0 : Option (Grid 12) := box12112_21_gram767_run0Rows.map Grid.ofRows
private theorem box12112_21_gram767_run0_eq : (box12112_21_gram766_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_21_gram767_run0 := by decide +kernel

private theorem box12112_21_gram767_run : box12112_21_gram766_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_21_gram767_run0 :=
  box12112_21_gram767_run0_eq

private def box12112_21_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram767_run0 0 0 2 8 (-70675871172964) false).map Grid.toRows)
private def box12112_21_gram767_left : Option (Grid 12) := box12112_21_gram767_leftRows.map Grid.ofRows
private theorem box12112_21_gram767_left_eq : splitChild? row12112Orientation.signs box12112_21_gram767_run0 0 0 2 8 (-70675871172964) false = box12112_21_gram767_left := by decide +kernel

private def box12112_21_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram767_run0 0 0 2 8 (-70675871172964) true).map Grid.toRows)
private def box12112_21_gram767_right : Option (Grid 12) := box12112_21_gram767_rightRows.map Grid.ofRows
private theorem box12112_21_gram767_right_eq : splitChild? row12112Orientation.signs box12112_21_gram767_run0 0 0 2 8 (-70675871172964) true = box12112_21_gram767_right := by decide +kernel

private theorem box12112_21_gram768_run : box12112_21_gram767_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram767_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram767_left

private def box12112_21_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram767_left 0 0 2 3 (57135100879880) false).map Grid.toRows)
private def box12112_21_gram768_left : Option (Grid 12) := box12112_21_gram768_leftRows.map Grid.ofRows
private theorem box12112_21_gram768_left_eq : splitChild? row12112Orientation.signs box12112_21_gram767_left 0 0 2 3 (57135100879880) false = box12112_21_gram768_left := by decide +kernel

private def box12112_21_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram767_left 0 0 2 3 (57135100879880) true).map Grid.toRows)
private def box12112_21_gram768_right : Option (Grid 12) := box12112_21_gram768_rightRows.map Grid.ofRows
private theorem box12112_21_gram768_right_eq : splitChild? row12112Orientation.signs box12112_21_gram767_left 0 0 2 3 (57135100879880) true = box12112_21_gram768_right := by decide +kernel

private def box12112_21_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram768_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_21_gram769_run0 : Option (Grid 12) := box12112_21_gram769_run0Rows.map Grid.ofRows
private theorem box12112_21_gram769_run0_eq : (box12112_21_gram768_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_21_gram769_run0 := by decide +kernel

private theorem box12112_21_gram769_run : box12112_21_gram768_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_21_gram769_run0 :=
  box12112_21_gram769_run0_eq

private def box12112_21_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram769_run0 0 0 3 6 (41735373854520) false).map Grid.toRows)
private def box12112_21_gram769_left : Option (Grid 12) := box12112_21_gram769_leftRows.map Grid.ofRows
private theorem box12112_21_gram769_left_eq : splitChild? row12112Orientation.signs box12112_21_gram769_run0 0 0 3 6 (41735373854520) false = box12112_21_gram769_left := by decide +kernel

private def box12112_21_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram769_run0 0 0 3 6 (41735373854520) true).map Grid.toRows)
private def box12112_21_gram769_right : Option (Grid 12) := box12112_21_gram769_rightRows.map Grid.ofRows
private theorem box12112_21_gram769_right_eq : splitChild? row12112Orientation.signs box12112_21_gram769_run0 0 0 3 6 (41735373854520) true = box12112_21_gram769_right := by decide +kernel

private def box12112_21_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram769_left.bind (run row12112Orientation.signs 32 0xb1a5b563a1826532b132813251322130b38753863286a8b5a265b873b863b563b263826381638632653253863286b376b1657683b56363828632513251635162865265326132))).map Grid.toRows)
private def box12112_21_gram770_run0 : Option (Grid 12) := box12112_21_gram770_run0Rows.map Grid.ofRows
private theorem box12112_21_gram770_run0_eq : (box12112_21_gram769_left.bind (run row12112Orientation.signs 32 0xb1a5b563a1826532b132813251322130b38753863286a8b5a265b873b863b563b263826381638632653253863286b376b1657683b56363828632513251635162865265326132)) = box12112_21_gram770_run0 := by decide +kernel

private def box12112_21_gram770_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram770_run0.bind (run row12112Orientation.signs 3 0xb1a5b563a182))).map Grid.toRows)
private def box12112_21_gram770_run32 : Option (Grid 12) := box12112_21_gram770_run32Rows.map Grid.ofRows
private theorem box12112_21_gram770_run32_eq : (box12112_21_gram770_run0.bind (run row12112Orientation.signs 3 0xb1a5b563a182)) = box12112_21_gram770_run32 := by decide +kernel

private theorem box12112_21_gram770_run : box12112_21_gram769_left.bind (run row12112Orientation.signs 35 0xb1a5b563a1826532b132813251322130b38753863286a8b5a265b873b863b563b263826381638632653253863286b376b1657683b56363828632513251635162865265326132) = box12112_21_gram770_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a5b563a1826532b132813251322130b38753863286a8b5a265b873b863b563b263826381638632653253863286b376b1657683b56363828632513251635162865265326132 box12112_21_gram770_run0_eq (box12112_21_gram770_run32_eq)

def box12112_21_gram770 : Tree 12 := .close 35 0xb1a5b563a1826532b132813251322130b38753863286a8b5a265b873b863b563b263826381638632653253863286b376b1657683b56363828632513251635162865265326132
private theorem box12112_21_gram770_checked : box12112_21_gram770.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram769_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram770_run (by decide +kernel)

private def box12112_21_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram769_right.bind (run row12112Orientation.signs 4 0x8362865286326532))).map Grid.toRows)
private def box12112_21_gram771_run0 : Option (Grid 12) := box12112_21_gram771_run0Rows.map Grid.ofRows
private theorem box12112_21_gram771_run0_eq : (box12112_21_gram769_right.bind (run row12112Orientation.signs 4 0x8362865286326532)) = box12112_21_gram771_run0 := by decide +kernel

private theorem box12112_21_gram771_run : box12112_21_gram769_right.bind (run row12112Orientation.signs 4 0x8362865286326532) = box12112_21_gram771_run0 :=
  box12112_21_gram771_run0_eq

def box12112_21_gram771 : Tree 12 := .close 4 0x8362865286326532
private theorem box12112_21_gram771_checked : box12112_21_gram771.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram769_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram771_run (by decide +kernel)

def box12112_21_gram769 : Tree 12 := .split 1 0x2130 3 6 (41735373854520) box12112_21_gram770 box12112_21_gram771
private theorem box12112_21_gram769_checked : box12112_21_gram769.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram768_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram769_run box12112_21_gram769_left_eq box12112_21_gram769_right_eq box12112_21_gram770_checked box12112_21_gram771_checked

private theorem box12112_21_gram772_run : box12112_21_gram768_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram768_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram768_right

private def box12112_21_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram768_right 0 0 3 6 (41735373854520) false).map Grid.toRows)
private def box12112_21_gram772_left : Option (Grid 12) := box12112_21_gram772_leftRows.map Grid.ofRows
private theorem box12112_21_gram772_left_eq : splitChild? row12112Orientation.signs box12112_21_gram768_right 0 0 3 6 (41735373854520) false = box12112_21_gram772_left := by decide +kernel

private def box12112_21_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram768_right 0 0 3 6 (41735373854520) true).map Grid.toRows)
private def box12112_21_gram772_right : Option (Grid 12) := box12112_21_gram772_rightRows.map Grid.ofRows
private theorem box12112_21_gram772_right_eq : splitChild? row12112Orientation.signs box12112_21_gram768_right 0 0 3 6 (41735373854520) true = box12112_21_gram772_right := by decide +kernel

private def box12112_21_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram772_left.bind (run row12112Orientation.signs 4 0x5120506365326032))).map Grid.toRows)
private def box12112_21_gram773_run0 : Option (Grid 12) := box12112_21_gram773_run0Rows.map Grid.ofRows
private theorem box12112_21_gram773_run0_eq : (box12112_21_gram772_left.bind (run row12112Orientation.signs 4 0x5120506365326032)) = box12112_21_gram773_run0 := by decide +kernel

private theorem box12112_21_gram773_run : box12112_21_gram772_left.bind (run row12112Orientation.signs 4 0x5120506365326032) = box12112_21_gram773_run0 :=
  box12112_21_gram773_run0_eq

private def box12112_21_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram773_run0 0 0 2 8 (-93538505663266) false).map Grid.toRows)
private def box12112_21_gram773_left : Option (Grid 12) := box12112_21_gram773_leftRows.map Grid.ofRows
private theorem box12112_21_gram773_left_eq : splitChild? row12112Orientation.signs box12112_21_gram773_run0 0 0 2 8 (-93538505663266) false = box12112_21_gram773_left := by decide +kernel

private def box12112_21_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram773_run0 0 0 2 8 (-93538505663266) true).map Grid.toRows)
private def box12112_21_gram773_right : Option (Grid 12) := box12112_21_gram773_rightRows.map Grid.ofRows
private theorem box12112_21_gram773_right_eq : splitChild? row12112Orientation.signs box12112_21_gram773_run0 0 0 2 8 (-93538505663266) true = box12112_21_gram773_right := by decide +kernel

private theorem box12112_21_gram774_run : box12112_21_gram773_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram773_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram773_left

private def box12112_21_gram774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram773_left 0 0 2 3 (73227350223640) false).map Grid.toRows)
private def box12112_21_gram774_left : Option (Grid 12) := box12112_21_gram774_leftRows.map Grid.ofRows
private theorem box12112_21_gram774_left_eq : splitChild? row12112Orientation.signs box12112_21_gram773_left 0 0 2 3 (73227350223640) false = box12112_21_gram774_left := by decide +kernel

private def box12112_21_gram774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram773_left 0 0 2 3 (73227350223640) true).map Grid.toRows)
private def box12112_21_gram774_right : Option (Grid 12) := box12112_21_gram774_rightRows.map Grid.ofRows
private theorem box12112_21_gram774_right_eq : splitChild? row12112Orientation.signs box12112_21_gram773_left 0 0 2 3 (73227350223640) true = box12112_21_gram774_right := by decide +kernel

private def box12112_21_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram774_left.bind (run row12112Orientation.signs 20 0x76b3b37286328673b263b37276327283b263b37272818132815251327283b2635382b16261322130))).map Grid.toRows)
private def box12112_21_gram775_run0 : Option (Grid 12) := box12112_21_gram775_run0Rows.map Grid.ofRows
private theorem box12112_21_gram775_run0_eq : (box12112_21_gram774_left.bind (run row12112Orientation.signs 20 0x76b3b37286328673b263b37276327283b263b37272818132815251327283b2635382b16261322130)) = box12112_21_gram775_run0 := by decide +kernel

private theorem box12112_21_gram775_run : box12112_21_gram774_left.bind (run row12112Orientation.signs 20 0x76b3b37286328673b263b37276327283b263b37272818132815251327283b2635382b16261322130) = box12112_21_gram775_run0 :=
  box12112_21_gram775_run0_eq

private def box12112_21_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram775_run0 0 0 3 6 (29869923550216) false).map Grid.toRows)
private def box12112_21_gram775_left : Option (Grid 12) := box12112_21_gram775_leftRows.map Grid.ofRows
private theorem box12112_21_gram775_left_eq : splitChild? row12112Orientation.signs box12112_21_gram775_run0 0 0 3 6 (29869923550216) false = box12112_21_gram775_left := by decide +kernel

private def box12112_21_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram775_run0 0 0 3 6 (29869923550216) true).map Grid.toRows)
private def box12112_21_gram775_right : Option (Grid 12) := box12112_21_gram775_rightRows.map Grid.ofRows
private theorem box12112_21_gram775_right_eq : splitChild? row12112Orientation.signs box12112_21_gram775_run0 0 0 3 6 (29869923550216) true = box12112_21_gram775_right := by decide +kernel

private def box12112_21_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram775_left.bind (run row12112Orientation.signs 32 0xa2b8a8b5b873b863b563b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b3725132538676b3b2637263b3726532538676b3b2637263b3726532538676b3b263b372b26372636532538676b3816365326132))).map Grid.toRows)
private def box12112_21_gram776_run0 : Option (Grid 12) := box12112_21_gram776_run0Rows.map Grid.ofRows
private theorem box12112_21_gram776_run0_eq : (box12112_21_gram775_left.bind (run row12112Orientation.signs 32 0xa2b8a8b5b873b863b563b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b3725132538676b3b2637263b3726532538676b3b2637263b3726532538676b3b263b372b26372636532538676b3816365326132)) = box12112_21_gram776_run0 := by decide +kernel

private def box12112_21_gram776_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram776_run0.bind (run row12112Orientation.signs 13 0xa2b8a8b5b873b863b563b2637263b37276b3b2637263b37276b3))).map Grid.toRows)
private def box12112_21_gram776_run32 : Option (Grid 12) := box12112_21_gram776_run32Rows.map Grid.ofRows
private theorem box12112_21_gram776_run32_eq : (box12112_21_gram776_run0.bind (run row12112Orientation.signs 13 0xa2b8a8b5b873b863b563b2637263b37276b3b2637263b37276b3)) = box12112_21_gram776_run32 := by decide +kernel

private theorem box12112_21_gram776_run : box12112_21_gram775_left.bind (run row12112Orientation.signs 45 0xa2b8a8b5b873b863b563b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b3725132538676b3b2637263b3726532538676b3b2637263b3726532538676b3b263b372b26372636532538676b3816365326132) = box12112_21_gram776_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xa2b8a8b5b873b863b563b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b3725132538676b3b2637263b3726532538676b3b2637263b3726532538676b3b263b372b26372636532538676b3816365326132 box12112_21_gram776_run0_eq (box12112_21_gram776_run32_eq)

private def box12112_21_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram776_run32 0 0 2 8 (-104969822908417) false).map Grid.toRows)
private def box12112_21_gram776_left : Option (Grid 12) := box12112_21_gram776_leftRows.map Grid.ofRows
private theorem box12112_21_gram776_left_eq : splitChild? row12112Orientation.signs box12112_21_gram776_run32 0 0 2 8 (-104969822908417) false = box12112_21_gram776_left := by decide +kernel

private def box12112_21_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram776_run32 0 0 2 8 (-104969822908417) true).map Grid.toRows)
private def box12112_21_gram776_right : Option (Grid 12) := box12112_21_gram776_rightRows.map Grid.ofRows
private theorem box12112_21_gram776_right_eq : splitChild? row12112Orientation.signs box12112_21_gram776_run32 0 0 2 8 (-104969822908417) true = box12112_21_gram776_right := by decide +kernel

private def box12112_21_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram776_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183815251bab1a5a194918251829362a152b13281329271))).map Grid.toRows)
private def box12112_21_gram777_run0 : Option (Grid 12) := box12112_21_gram777_run0Rows.map Grid.ofRows
private theorem box12112_21_gram777_run0_eq : (box12112_21_gram776_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183815251bab1a5a194918251829362a152b13281329271)) = box12112_21_gram777_run0 := by decide +kernel

private theorem box12112_21_gram777_run : box12112_21_gram776_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183815251bab1a5a194918251829362a152b13281329271) = box12112_21_gram777_run0 :=
  box12112_21_gram777_run0_eq

def box12112_21_gram777 : Tree 12 := .close 14 0xb1a5a1949183815251bab1a5a194918251829362a152b13281329271
private theorem box12112_21_gram777_checked : box12112_21_gram777.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram776_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram777_run (by decide +kernel)

private def box12112_21_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram776_right.bind (run row12112Orientation.signs 16 0x523151ba5386a1b5b1a5a194b5636582538291825182b372a1528632b1328132))).map Grid.toRows)
private def box12112_21_gram778_run0 : Option (Grid 12) := box12112_21_gram778_run0Rows.map Grid.ofRows
private theorem box12112_21_gram778_run0_eq : (box12112_21_gram776_right.bind (run row12112Orientation.signs 16 0x523151ba5386a1b5b1a5a194b5636582538291825182b372a1528632b1328132)) = box12112_21_gram778_run0 := by decide +kernel

private theorem box12112_21_gram778_run : box12112_21_gram776_right.bind (run row12112Orientation.signs 16 0x523151ba5386a1b5b1a5a194b5636582538291825182b372a1528632b1328132) = box12112_21_gram778_run0 :=
  box12112_21_gram778_run0_eq

def box12112_21_gram778 : Tree 12 := .close 16 0x523151ba5386a1b5b1a5a194b5636582538291825182b372a1528632b1328132
private theorem box12112_21_gram778_checked : box12112_21_gram778.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram776_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram778_run (by decide +kernel)

def box12112_21_gram776 : Tree 12 := .split 45 0xa2b8a8b5b873b863b563b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b3725132538676b3b2637263b3726532538676b3b2637263b3726532538676b3b263b372b26372636532538676b3816365326132 2 8 (-104969822908417) box12112_21_gram777 box12112_21_gram778
private theorem box12112_21_gram776_checked : box12112_21_gram776.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram775_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram776_run box12112_21_gram776_left_eq box12112_21_gram776_right_eq box12112_21_gram777_checked box12112_21_gram778_checked

private def box12112_21_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram775_right.bind (run row12112Orientation.signs 32 0xb1a551a4a154546151ba5496a1b5b1a5a152b13251baa2b8b1a5b873b563b263b372a1526532b1325132a2b895865386a8b5b873b863b563b2637263b372653253867683b2637263863265326132))).map Grid.toRows)
private def box12112_21_gram779_run0 : Option (Grid 12) := box12112_21_gram779_run0Rows.map Grid.ofRows
private theorem box12112_21_gram779_run0_eq : (box12112_21_gram775_right.bind (run row12112Orientation.signs 32 0xb1a551a4a154546151ba5496a1b5b1a5a152b13251baa2b8b1a5b873b563b263b372a1526532b1325132a2b895865386a8b5b873b863b563b2637263b372653253867683b2637263863265326132)) = box12112_21_gram779_run0 := by decide +kernel

private def box12112_21_gram779_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram779_run0.bind (run row12112Orientation.signs 7 0xb1a551a4a154546151ba5496a1b5))).map Grid.toRows)
private def box12112_21_gram779_run32 : Option (Grid 12) := box12112_21_gram779_run32Rows.map Grid.ofRows
private theorem box12112_21_gram779_run32_eq : (box12112_21_gram779_run0.bind (run row12112Orientation.signs 7 0xb1a551a4a154546151ba5496a1b5)) = box12112_21_gram779_run32 := by decide +kernel

private theorem box12112_21_gram779_run : box12112_21_gram775_right.bind (run row12112Orientation.signs 39 0xb1a551a4a154546151ba5496a1b5b1a5a152b13251baa2b8b1a5b873b563b263b372a1526532b1325132a2b895865386a8b5b873b863b563b2637263b372653253867683b2637263863265326132) = box12112_21_gram779_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb1a551a4a154546151ba5496a1b5b1a5a152b13251baa2b8b1a5b873b563b263b372a1526532b1325132a2b895865386a8b5b873b863b563b2637263b372653253867683b2637263863265326132 box12112_21_gram779_run0_eq (box12112_21_gram779_run32_eq)

def box12112_21_gram779 : Tree 12 := .close 39 0xb1a551a4a154546151ba5496a1b5b1a5a152b13251baa2b8b1a5b873b563b263b372a1526532b1325132a2b895865386a8b5b873b863b563b2637263b372653253867683b2637263863265326132
private theorem box12112_21_gram779_checked : box12112_21_gram779.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram775_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram779_run (by decide +kernel)

def box12112_21_gram775 : Tree 12 := .split 20 0x76b3b37286328673b263b37276327283b263b37272818132815251327283b2635382b16261322130 3 6 (29869923550216) box12112_21_gram776 box12112_21_gram779
private theorem box12112_21_gram775_checked : box12112_21_gram775.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram774_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram775_run box12112_21_gram775_left_eq box12112_21_gram775_right_eq box12112_21_gram776_checked box12112_21_gram779_checked

private def box12112_21_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram774_right.bind (run row12112Orientation.signs 5 0xb1626132513272302130))).map Grid.toRows)
private def box12112_21_gram780_run0 : Option (Grid 12) := box12112_21_gram780_run0Rows.map Grid.ofRows
private theorem box12112_21_gram780_run0_eq : (box12112_21_gram774_right.bind (run row12112Orientation.signs 5 0xb1626132513272302130)) = box12112_21_gram780_run0 := by decide +kernel

private theorem box12112_21_gram780_run : box12112_21_gram774_right.bind (run row12112Orientation.signs 5 0xb1626132513272302130) = box12112_21_gram780_run0 :=
  box12112_21_gram780_run0_eq

private def box12112_21_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram780_run0 0 0 3 6 (29869923550216) false).map Grid.toRows)
private def box12112_21_gram780_left : Option (Grid 12) := box12112_21_gram780_leftRows.map Grid.ofRows
private theorem box12112_21_gram780_left_eq : splitChild? row12112Orientation.signs box12112_21_gram780_run0 0 0 3 6 (29869923550216) false = box12112_21_gram780_left := by decide +kernel

private def box12112_21_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram780_run0 0 0 3 6 (29869923550216) true).map Grid.toRows)
private def box12112_21_gram780_right : Option (Grid 12) := box12112_21_gram780_rightRows.map Grid.ofRows
private theorem box12112_21_gram780_right_eq : splitChild? row12112Orientation.signs box12112_21_gram780_run0 0 0 3 6 (29869923550216) true = box12112_21_gram780_right := by decide +kernel

private theorem box12112_21_gram781_run : box12112_21_gram780_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram780_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram780_left

private def box12112_21_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram780_left 0 0 2 8 (-104969822908417) false).map Grid.toRows)
private def box12112_21_gram781_left : Option (Grid 12) := box12112_21_gram781_leftRows.map Grid.ofRows
private theorem box12112_21_gram781_left_eq : splitChild? row12112Orientation.signs box12112_21_gram780_left 0 0 2 8 (-104969822908417) false = box12112_21_gram781_left := by decide +kernel

private def box12112_21_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram780_left 0 0 2 8 (-104969822908417) true).map Grid.toRows)
private def box12112_21_gram781_right : Option (Grid 12) := box12112_21_gram781_rightRows.map Grid.ofRows
private theorem box12112_21_gram781_right_eq : splitChild? row12112Orientation.signs box12112_21_gram780_left 0 0 2 8 (-104969822908417) true = box12112_21_gram781_right := by decide +kernel

private def box12112_21_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram781_left.bind (run row12112Orientation.signs 3 0x728575217283))).map Grid.toRows)
private def box12112_21_gram782_run0 : Option (Grid 12) := box12112_21_gram782_run0Rows.map Grid.ofRows
private theorem box12112_21_gram782_run0_eq : (box12112_21_gram781_left.bind (run row12112Orientation.signs 3 0x728575217283)) = box12112_21_gram782_run0 := by decide +kernel

private theorem box12112_21_gram782_run : box12112_21_gram781_left.bind (run row12112Orientation.signs 3 0x728575217283) = box12112_21_gram782_run0 :=
  box12112_21_gram782_run0_eq

private def box12112_21_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram782_run0 0 0 2 3 (81273474895520) false).map Grid.toRows)
private def box12112_21_gram782_left : Option (Grid 12) := box12112_21_gram782_leftRows.map Grid.ofRows
private theorem box12112_21_gram782_left_eq : splitChild? row12112Orientation.signs box12112_21_gram782_run0 0 0 2 3 (81273474895520) false = box12112_21_gram782_left := by decide +kernel

private def box12112_21_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram782_run0 0 0 2 3 (81273474895520) true).map Grid.toRows)
private def box12112_21_gram782_right : Option (Grid 12) := box12112_21_gram782_rightRows.map Grid.ofRows
private theorem box12112_21_gram782_right_eq : splitChild? row12112Orientation.signs box12112_21_gram782_run0 0 0 2 3 (81273474895520) true = box12112_21_gram782_right := by decide +kernel

private def box12112_21_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram782_left.bind (run row12112Orientation.signs 22 0xb1a5a194b563a982b372b1729271a251b263b372653271325132a19472839183b26353829362813292712130))).map Grid.toRows)
private def box12112_21_gram783_run0 : Option (Grid 12) := box12112_21_gram783_run0Rows.map Grid.ofRows
private theorem box12112_21_gram783_run0_eq : (box12112_21_gram782_left.bind (run row12112Orientation.signs 22 0xb1a5a194b563a982b372b1729271a251b263b372653271325132a19472839183b26353829362813292712130)) = box12112_21_gram783_run0 := by decide +kernel

private theorem box12112_21_gram783_run : box12112_21_gram782_left.bind (run row12112Orientation.signs 22 0xb1a5a194b563a982b372b1729271a251b263b372653271325132a19472839183b26353829362813292712130) = box12112_21_gram783_run0 :=
  box12112_21_gram783_run0_eq

def box12112_21_gram783 : Tree 12 := .close 22 0xb1a5a194b563a982b372b1729271a251b263b372653271325132a19472839183b26353829362813292712130
private theorem box12112_21_gram783_checked : box12112_21_gram783.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram782_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram783_run (by decide +kernel)

private def box12112_21_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram782_right.bind (run row12112Orientation.signs 14 0x61946430403143214391425142109183936281325132603292712130))).map Grid.toRows)
private def box12112_21_gram784_run0 : Option (Grid 12) := box12112_21_gram784_run0Rows.map Grid.ofRows
private theorem box12112_21_gram784_run0_eq : (box12112_21_gram782_right.bind (run row12112Orientation.signs 14 0x61946430403143214391425142109183936281325132603292712130)) = box12112_21_gram784_run0 := by decide +kernel

private theorem box12112_21_gram784_run : box12112_21_gram782_right.bind (run row12112Orientation.signs 14 0x61946430403143214391425142109183936281325132603292712130) = box12112_21_gram784_run0 :=
  box12112_21_gram784_run0_eq

def box12112_21_gram784 : Tree 12 := .close 14 0x61946430403143214391425142109183936281325132603292712130
private theorem box12112_21_gram784_checked : box12112_21_gram784.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram782_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram784_run (by decide +kernel)

def box12112_21_gram782 : Tree 12 := .split 3 0x728575217283 2 3 (81273474895520) box12112_21_gram783 box12112_21_gram784
private theorem box12112_21_gram782_checked : box12112_21_gram782.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram781_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram782_run box12112_21_gram782_left_eq box12112_21_gram782_right_eq box12112_21_gram783_checked box12112_21_gram784_checked

private def box12112_21_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram781_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b26372837263768386528152653251325382))).map Grid.toRows)
private def box12112_21_gram785_run0 : Option (Grid 12) := box12112_21_gram785_run0Rows.map Grid.ofRows
private theorem box12112_21_gram785_run0_eq : (box12112_21_gram781_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b26372837263768386528152653251325382)) = box12112_21_gram785_run0 := by decide +kernel

private theorem box12112_21_gram785_run : box12112_21_gram781_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b26372837263768386528152653251325382) = box12112_21_gram785_run0 :=
  box12112_21_gram785_run0_eq

private def box12112_21_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram785_run0 0 0 2 3 (81273474895520) false).map Grid.toRows)
private def box12112_21_gram785_left : Option (Grid 12) := box12112_21_gram785_leftRows.map Grid.ofRows
private theorem box12112_21_gram785_left_eq : splitChild? row12112Orientation.signs box12112_21_gram785_run0 0 0 2 3 (81273474895520) false = box12112_21_gram785_left := by decide +kernel

private def box12112_21_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram785_run0 0 0 2 3 (81273474895520) true).map Grid.toRows)
private def box12112_21_gram785_right : Option (Grid 12) := box12112_21_gram785_rightRows.map Grid.ofRows
private theorem box12112_21_gram785_right_eq : splitChild? row12112Orientation.signs box12112_21_gram785_run0 0 0 2 3 (81273474895520) true = box12112_21_gram785_right := by decide +kernel

private def box12112_21_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram785_left.bind (run row12112Orientation.signs 14 0xb1a5a194b5636582538291825182b372b17286326532813271322130))).map Grid.toRows)
private def box12112_21_gram786_run0 : Option (Grid 12) := box12112_21_gram786_run0Rows.map Grid.ofRows
private theorem box12112_21_gram786_run0_eq : (box12112_21_gram785_left.bind (run row12112Orientation.signs 14 0xb1a5a194b5636582538291825182b372b17286326532813271322130)) = box12112_21_gram786_run0 := by decide +kernel

private theorem box12112_21_gram786_run : box12112_21_gram785_left.bind (run row12112Orientation.signs 14 0xb1a5a194b5636582538291825182b372b17286326532813271322130) = box12112_21_gram786_run0 :=
  box12112_21_gram786_run0_eq

def box12112_21_gram786 : Tree 12 := .close 14 0xb1a5a194b5636582538291825182b372b17286326532813271322130
private theorem box12112_21_gram786_checked : box12112_21_gram786.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram785_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram786_run (by decide +kernel)

private def box12112_21_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram785_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b263538291825182b3728132513292712130))).map Grid.toRows)
private def box12112_21_gram787_run0 : Option (Grid 12) := box12112_21_gram787_run0Rows.map Grid.ofRows
private theorem box12112_21_gram787_run0_eq : (box12112_21_gram785_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b263538291825182b3728132513292712130)) = box12112_21_gram787_run0 := by decide +kernel

private theorem box12112_21_gram787_run : box12112_21_gram785_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b263538291825182b3728132513292712130) = box12112_21_gram787_run0 :=
  box12112_21_gram787_run0_eq

def box12112_21_gram787 : Tree 12 := .close 15 0x21b7b1a5a19472837183b563b263538291825182b3728132513292712130
private theorem box12112_21_gram787_checked : box12112_21_gram787.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram785_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram787_run (by decide +kernel)

def box12112_21_gram785 : Tree 12 := .split 13 0xb263b372b263b372b26372837263768386528152653251325382 2 3 (81273474895520) box12112_21_gram786 box12112_21_gram787
private theorem box12112_21_gram785_checked : box12112_21_gram785.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram781_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram785_run box12112_21_gram785_left_eq box12112_21_gram785_right_eq box12112_21_gram786_checked box12112_21_gram787_checked

def box12112_21_gram781 : Tree 12 := .split 0 0x0 2 8 (-104969822908417) box12112_21_gram782 box12112_21_gram785
private theorem box12112_21_gram781_checked : box12112_21_gram781.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram780_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram781_run box12112_21_gram781_left_eq box12112_21_gram781_right_eq box12112_21_gram782_checked box12112_21_gram785_checked

private theorem box12112_21_gram788_run : box12112_21_gram780_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram780_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram780_right

private def box12112_21_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram780_right 0 0 2 8 (-104969822908417) false).map Grid.toRows)
private def box12112_21_gram788_left : Option (Grid 12) := box12112_21_gram788_leftRows.map Grid.ofRows
private theorem box12112_21_gram788_left_eq : splitChild? row12112Orientation.signs box12112_21_gram780_right 0 0 2 8 (-104969822908417) false = box12112_21_gram788_left := by decide +kernel

private def box12112_21_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram780_right 0 0 2 8 (-104969822908417) true).map Grid.toRows)
private def box12112_21_gram788_right : Option (Grid 12) := box12112_21_gram788_rightRows.map Grid.ofRows
private theorem box12112_21_gram788_right_eq : splitChild? row12112Orientation.signs box12112_21_gram780_right 0 0 2 8 (-104969822908417) true = box12112_21_gram788_right := by decide +kernel

private def box12112_21_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram788_left.bind (run row12112Orientation.signs 3 0x728575217283))).map Grid.toRows)
private def box12112_21_gram789_run0 : Option (Grid 12) := box12112_21_gram789_run0Rows.map Grid.ofRows
private theorem box12112_21_gram789_run0_eq : (box12112_21_gram788_left.bind (run row12112Orientation.signs 3 0x728575217283)) = box12112_21_gram789_run0 := by decide +kernel

private theorem box12112_21_gram789_run : box12112_21_gram788_left.bind (run row12112Orientation.signs 3 0x728575217283) = box12112_21_gram789_run0 :=
  box12112_21_gram789_run0_eq

private def box12112_21_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram789_run0 0 0 2 3 (81273474895520) false).map Grid.toRows)
private def box12112_21_gram789_left : Option (Grid 12) := box12112_21_gram789_leftRows.map Grid.ofRows
private theorem box12112_21_gram789_left_eq : splitChild? row12112Orientation.signs box12112_21_gram789_run0 0 0 2 3 (81273474895520) false = box12112_21_gram789_left := by decide +kernel

private def box12112_21_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram789_run0 0 0 2 3 (81273474895520) true).map Grid.toRows)
private def box12112_21_gram789_right : Option (Grid 12) := box12112_21_gram789_rightRows.map Grid.ofRows
private theorem box12112_21_gram789_right_eq : splitChild? row12112Orientation.signs box12112_21_gram789_run0 0 0 2 3 (81273474895520) true = box12112_21_gram789_right := by decide +kernel

private def box12112_21_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram789_left.bind (run row12112Orientation.signs 18 0x72b1b1a5b563b263b372b172653271325132a19472839183b26353829362813292712130))).map Grid.toRows)
private def box12112_21_gram790_run0 : Option (Grid 12) := box12112_21_gram790_run0Rows.map Grid.ofRows
private theorem box12112_21_gram790_run0_eq : (box12112_21_gram789_left.bind (run row12112Orientation.signs 18 0x72b1b1a5b563b263b372b172653271325132a19472839183b26353829362813292712130)) = box12112_21_gram790_run0 := by decide +kernel

private theorem box12112_21_gram790_run : box12112_21_gram789_left.bind (run row12112Orientation.signs 18 0x72b1b1a5b563b263b372b172653271325132a19472839183b26353829362813292712130) = box12112_21_gram790_run0 :=
  box12112_21_gram790_run0_eq

def box12112_21_gram790 : Tree 12 := .close 18 0x72b1b1a5b563b263b372b172653271325132a19472839183b26353829362813292712130
private theorem box12112_21_gram790_checked : box12112_21_gram790.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram789_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram790_run (by decide +kernel)

private def box12112_21_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram789_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918393628132603292712130))).map Grid.toRows)
private def box12112_21_gram791_run0 : Option (Grid 12) := box12112_21_gram791_run0Rows.map Grid.ofRows
private theorem box12112_21_gram791_run0_eq : (box12112_21_gram789_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918393628132603292712130)) = box12112_21_gram791_run0 := by decide +kernel

private theorem box12112_21_gram791_run : box12112_21_gram789_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918393628132603292712130) = box12112_21_gram791_run0 :=
  box12112_21_gram791_run0_eq

def box12112_21_gram791 : Tree 12 := .close 12 0x619464304031432143914210918393628132603292712130
private theorem box12112_21_gram791_checked : box12112_21_gram791.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram789_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram791_run (by decide +kernel)

def box12112_21_gram789 : Tree 12 := .split 3 0x728575217283 2 3 (81273474895520) box12112_21_gram790 box12112_21_gram791
private theorem box12112_21_gram789_checked : box12112_21_gram789.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram788_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram789_run box12112_21_gram789_left_eq box12112_21_gram789_right_eq box12112_21_gram790_checked box12112_21_gram791_checked

private def box12112_21_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram788_right.bind (run row12112Orientation.signs 11 0xb263b372b26372837263768386528152653251325382))).map Grid.toRows)
private def box12112_21_gram792_run0 : Option (Grid 12) := box12112_21_gram792_run0Rows.map Grid.ofRows
private theorem box12112_21_gram792_run0_eq : (box12112_21_gram788_right.bind (run row12112Orientation.signs 11 0xb263b372b26372837263768386528152653251325382)) = box12112_21_gram792_run0 := by decide +kernel

private theorem box12112_21_gram792_run : box12112_21_gram788_right.bind (run row12112Orientation.signs 11 0xb263b372b26372837263768386528152653251325382) = box12112_21_gram792_run0 :=
  box12112_21_gram792_run0_eq

private def box12112_21_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram792_run0 0 0 2 3 (81273474895520) false).map Grid.toRows)
private def box12112_21_gram792_left : Option (Grid 12) := box12112_21_gram792_leftRows.map Grid.ofRows
private theorem box12112_21_gram792_left_eq : splitChild? row12112Orientation.signs box12112_21_gram792_run0 0 0 2 3 (81273474895520) false = box12112_21_gram792_left := by decide +kernel

private def box12112_21_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram792_run0 0 0 2 3 (81273474895520) true).map Grid.toRows)
private def box12112_21_gram792_right : Option (Grid 12) := box12112_21_gram792_rightRows.map Grid.ofRows
private theorem box12112_21_gram792_right_eq : splitChild? row12112Orientation.signs box12112_21_gram792_run0 0 0 2 3 (81273474895520) true = box12112_21_gram792_right := by decide +kernel

private def box12112_21_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram792_left.bind (run row12112Orientation.signs 14 0xb1a5a194b5636582538291825182b372b17286328132713251322130))).map Grid.toRows)
private def box12112_21_gram793_run0 : Option (Grid 12) := box12112_21_gram793_run0Rows.map Grid.ofRows
private theorem box12112_21_gram793_run0_eq : (box12112_21_gram792_left.bind (run row12112Orientation.signs 14 0xb1a5a194b5636582538291825182b372b17286328132713251322130)) = box12112_21_gram793_run0 := by decide +kernel

private theorem box12112_21_gram793_run : box12112_21_gram792_left.bind (run row12112Orientation.signs 14 0xb1a5a194b5636582538291825182b372b17286328132713251322130) = box12112_21_gram793_run0 :=
  box12112_21_gram793_run0_eq

def box12112_21_gram793 : Tree 12 := .close 14 0xb1a5a194b5636582538291825182b372b17286328132713251322130
private theorem box12112_21_gram793_checked : box12112_21_gram793.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram792_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram793_run (by decide +kernel)

private def box12112_21_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram792_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b263538291825182b3726532813292712130))).map Grid.toRows)
private def box12112_21_gram794_run0 : Option (Grid 12) := box12112_21_gram794_run0Rows.map Grid.ofRows
private theorem box12112_21_gram794_run0_eq : (box12112_21_gram792_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b263538291825182b3726532813292712130)) = box12112_21_gram794_run0 := by decide +kernel

private theorem box12112_21_gram794_run : box12112_21_gram792_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b263538291825182b3726532813292712130) = box12112_21_gram794_run0 :=
  box12112_21_gram794_run0_eq

def box12112_21_gram794 : Tree 12 := .close 15 0x21b7b1a5a19472837183b563b263538291825182b3726532813292712130
private theorem box12112_21_gram794_checked : box12112_21_gram794.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram792_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram794_run (by decide +kernel)

def box12112_21_gram792 : Tree 12 := .split 11 0xb263b372b26372837263768386528152653251325382 2 3 (81273474895520) box12112_21_gram793 box12112_21_gram794
private theorem box12112_21_gram792_checked : box12112_21_gram792.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram788_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram792_run box12112_21_gram792_left_eq box12112_21_gram792_right_eq box12112_21_gram793_checked box12112_21_gram794_checked

def box12112_21_gram788 : Tree 12 := .split 0 0x0 2 8 (-104969822908417) box12112_21_gram789 box12112_21_gram792
private theorem box12112_21_gram788_checked : box12112_21_gram788.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram780_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram788_run box12112_21_gram788_left_eq box12112_21_gram788_right_eq box12112_21_gram789_checked box12112_21_gram792_checked

def box12112_21_gram780 : Tree 12 := .split 5 0xb1626132513272302130 3 6 (29869923550216) box12112_21_gram781 box12112_21_gram788
private theorem box12112_21_gram780_checked : box12112_21_gram780.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram774_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram780_run box12112_21_gram780_left_eq box12112_21_gram780_right_eq box12112_21_gram781_checked box12112_21_gram788_checked

def box12112_21_gram774 : Tree 12 := .split 0 0x0 2 3 (73227350223640) box12112_21_gram775 box12112_21_gram780
private theorem box12112_21_gram774_checked : box12112_21_gram774.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram773_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram774_run box12112_21_gram774_left_eq box12112_21_gram774_right_eq box12112_21_gram775_checked box12112_21_gram780_checked

private def box12112_21_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram773_right.bind (run row12112Orientation.signs 3 0x428576838652))).map Grid.toRows)
private def box12112_21_gram795_run0 : Option (Grid 12) := box12112_21_gram795_run0Rows.map Grid.ofRows
private theorem box12112_21_gram795_run0_eq : (box12112_21_gram773_right.bind (run row12112Orientation.signs 3 0x428576838652)) = box12112_21_gram795_run0 := by decide +kernel

private theorem box12112_21_gram795_run : box12112_21_gram773_right.bind (run row12112Orientation.signs 3 0x428576838652) = box12112_21_gram795_run0 :=
  box12112_21_gram795_run0_eq

private def box12112_21_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram795_run0 0 0 2 3 (73227350223640) false).map Grid.toRows)
private def box12112_21_gram795_left : Option (Grid 12) := box12112_21_gram795_leftRows.map Grid.ofRows
private theorem box12112_21_gram795_left_eq : splitChild? row12112Orientation.signs box12112_21_gram795_run0 0 0 2 3 (73227350223640) false = box12112_21_gram795_left := by decide +kernel

private def box12112_21_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram795_run0 0 0 2 3 (73227350223640) true).map Grid.toRows)
private def box12112_21_gram795_right : Option (Grid 12) := box12112_21_gram795_rightRows.map Grid.ofRows
private theorem box12112_21_gram795_right_eq : splitChild? row12112Orientation.signs box12112_21_gram795_run0 0 0 2 3 (73227350223640) true = box12112_21_gram795_right := by decide +kernel

private def box12112_21_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram795_left.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_21_gram796_run0 : Option (Grid 12) := box12112_21_gram796_run0Rows.map Grid.ofRows
private theorem box12112_21_gram796_run0_eq : (box12112_21_gram795_left.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_21_gram796_run0 := by decide +kernel

private theorem box12112_21_gram796_run : box12112_21_gram795_left.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_21_gram796_run0 :=
  box12112_21_gram796_run0_eq

def box12112_21_gram796 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_21_gram796_checked : box12112_21_gram796.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram795_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram796_run (by decide +kernel)

private def box12112_21_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram795_right.bind (run row12112Orientation.signs 32 0xb387b873b26343b2b83251324251b38754965386b873b263b83265325132b38795865386b873b263b8326532b3875386b873b263b832b387b873b263b8326532b387b263b832b3875386b873b263b8326532b3875386b873b863b2636532b3875386b873b8636532b3875386b873b863b372b263b37286327283b26372638652653281322130))).map Grid.toRows)
private def box12112_21_gram797_run0 : Option (Grid 12) := box12112_21_gram797_run0Rows.map Grid.ofRows
private theorem box12112_21_gram797_run0_eq : (box12112_21_gram795_right.bind (run row12112Orientation.signs 32 0xb387b873b26343b2b83251324251b38754965386b873b263b83265325132b38795865386b873b263b8326532b3875386b873b263b832b387b873b263b8326532b387b263b832b3875386b873b263b8326532b3875386b873b863b2636532b3875386b873b8636532b3875386b873b863b372b263b37286327283b26372638652653281322130)) = box12112_21_gram797_run0 := by decide +kernel

private def box12112_21_gram797_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram797_run0.bind (run row12112Orientation.signs 32 0xb387b873b26343b2b83251324251b38754965386b873b263b83265325132b38795865386b873b263b8326532b3875386b873b263b832b387b873b263b8326532b387b263b832))).map Grid.toRows)
private def box12112_21_gram797_run32 : Option (Grid 12) := box12112_21_gram797_run32Rows.map Grid.ofRows
private theorem box12112_21_gram797_run32_eq : (box12112_21_gram797_run0.bind (run row12112Orientation.signs 32 0xb387b873b26343b2b83251324251b38754965386b873b263b83265325132b38795865386b873b263b8326532b3875386b873b263b832b387b873b263b8326532b387b263b832)) = box12112_21_gram797_run32 := by decide +kernel

private def box12112_21_gram797_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram797_run32.bind (run row12112Orientation.signs 3 0xb387b873b263))).map Grid.toRows)
private def box12112_21_gram797_run64 : Option (Grid 12) := box12112_21_gram797_run64Rows.map Grid.ofRows
private theorem box12112_21_gram797_run64_eq : (box12112_21_gram797_run32.bind (run row12112Orientation.signs 3 0xb387b873b263)) = box12112_21_gram797_run64 := by decide +kernel

private theorem box12112_21_gram797_run : box12112_21_gram795_right.bind (run row12112Orientation.signs 67 0xb387b873b26343b2b83251324251b38754965386b873b263b83265325132b38795865386b873b263b8326532b3875386b873b263b832b387b873b263b8326532b387b263b832b3875386b873b263b8326532b3875386b873b863b2636532b3875386b873b8636532b3875386b873b863b372b263b37286327283b26372638652653281322130) = box12112_21_gram797_run64 :=
  run_from_eq row12112Orientation.signs 32 35 0xb387b873b26343b2b83251324251b38754965386b873b263b83265325132b38795865386b873b263b8326532b3875386b873b263b832b387b873b263b8326532b387b263b832b3875386b873b263b8326532b3875386b873b863b2636532b3875386b873b8636532b3875386b873b863b372b263b37286327283b26372638652653281322130 box12112_21_gram797_run0_eq (run_from_eq row12112Orientation.signs 32 3 0xb387b873b26343b2b83251324251b38754965386b873b263b83265325132b38795865386b873b263b8326532b3875386b873b263b832b387b873b263b8326532b387b263b832 box12112_21_gram797_run32_eq (box12112_21_gram797_run64_eq))

private def box12112_21_gram797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram797_run64 0 0 3 6 (29869923550216) false).map Grid.toRows)
private def box12112_21_gram797_left : Option (Grid 12) := box12112_21_gram797_leftRows.map Grid.ofRows
private theorem box12112_21_gram797_left_eq : splitChild? row12112Orientation.signs box12112_21_gram797_run64 0 0 3 6 (29869923550216) false = box12112_21_gram797_left := by decide +kernel

private def box12112_21_gram797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram797_run64 0 0 3 6 (29869923550216) true).map Grid.toRows)
private def box12112_21_gram797_right : Option (Grid 12) := box12112_21_gram797_rightRows.map Grid.ofRows
private theorem box12112_21_gram797_right_eq : splitChild? row12112Orientation.signs box12112_21_gram797_run64 0 0 3 6 (29869923550216) true = box12112_21_gram797_right := by decide +kernel

private def box12112_21_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram797_left.bind (run row12112Orientation.signs 26 0x6432428184618641843143214310421042a5403164804310a2b8a8b5b873b863b563b2638163806343b265326132603242514031))).map Grid.toRows)
private def box12112_21_gram798_run0 : Option (Grid 12) := box12112_21_gram798_run0Rows.map Grid.ofRows
private theorem box12112_21_gram798_run0_eq : (box12112_21_gram797_left.bind (run row12112Orientation.signs 26 0x6432428184618641843143214310421042a5403164804310a2b8a8b5b873b863b563b2638163806343b265326132603242514031)) = box12112_21_gram798_run0 := by decide +kernel

private theorem box12112_21_gram798_run : box12112_21_gram797_left.bind (run row12112Orientation.signs 26 0x6432428184618641843143214310421042a5403164804310a2b8a8b5b873b863b563b2638163806343b265326132603242514031) = box12112_21_gram798_run0 :=
  box12112_21_gram798_run0_eq

def box12112_21_gram798 : Tree 12 := .close 26 0x6432428184618641843143214310421042a5403164804310a2b8a8b5b873b863b563b2638163806343b265326132603242514031
private theorem box12112_21_gram798_checked : box12112_21_gram798.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram797_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram798_run (by decide +kernel)

private def box12112_21_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram797_right.bind (run row12112Orientation.signs 14 0x61949184918284616480928684658163806386326532613260324031))).map Grid.toRows)
private def box12112_21_gram799_run0 : Option (Grid 12) := box12112_21_gram799_run0Rows.map Grid.ofRows
private theorem box12112_21_gram799_run0_eq : (box12112_21_gram797_right.bind (run row12112Orientation.signs 14 0x61949184918284616480928684658163806386326532613260324031)) = box12112_21_gram799_run0 := by decide +kernel

private theorem box12112_21_gram799_run : box12112_21_gram797_right.bind (run row12112Orientation.signs 14 0x61949184918284616480928684658163806386326532613260324031) = box12112_21_gram799_run0 :=
  box12112_21_gram799_run0_eq

def box12112_21_gram799 : Tree 12 := .close 14 0x61949184918284616480928684658163806386326532613260324031
private theorem box12112_21_gram799_checked : box12112_21_gram799.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram797_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram799_run (by decide +kernel)

def box12112_21_gram797 : Tree 12 := .split 67 0xb387b873b26343b2b83251324251b38754965386b873b263b83265325132b38795865386b873b263b8326532b3875386b873b263b832b387b873b263b8326532b387b263b832b3875386b873b263b8326532b3875386b873b863b2636532b3875386b873b8636532b3875386b873b863b372b263b37286327283b26372638652653281322130 3 6 (29869923550216) box12112_21_gram798 box12112_21_gram799
private theorem box12112_21_gram797_checked : box12112_21_gram797.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram795_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram797_run box12112_21_gram797_left_eq box12112_21_gram797_right_eq box12112_21_gram798_checked box12112_21_gram799_checked

def box12112_21_gram795 : Tree 12 := .split 3 0x428576838652 2 3 (73227350223640) box12112_21_gram796 box12112_21_gram797
private theorem box12112_21_gram795_checked : box12112_21_gram795.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram773_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram795_run box12112_21_gram795_left_eq box12112_21_gram795_right_eq box12112_21_gram796_checked box12112_21_gram797_checked

def box12112_21_gram773 : Tree 12 := .split 4 0x5120506365326032 2 8 (-93538505663266) box12112_21_gram774 box12112_21_gram795
private theorem box12112_21_gram773_checked : box12112_21_gram773.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram772_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram773_run box12112_21_gram773_left_eq box12112_21_gram773_right_eq box12112_21_gram774_checked box12112_21_gram795_checked

private def box12112_21_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram772_right.bind (run row12112Orientation.signs 5 0x51207683506365326032))).map Grid.toRows)
private def box12112_21_gram800_run0 : Option (Grid 12) := box12112_21_gram800_run0Rows.map Grid.ofRows
private theorem box12112_21_gram800_run0_eq : (box12112_21_gram772_right.bind (run row12112Orientation.signs 5 0x51207683506365326032)) = box12112_21_gram800_run0 := by decide +kernel

private theorem box12112_21_gram800_run : box12112_21_gram772_right.bind (run row12112Orientation.signs 5 0x51207683506365326032) = box12112_21_gram800_run0 :=
  box12112_21_gram800_run0_eq

private def box12112_21_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram800_run0 0 0 2 8 (-93538505663266) false).map Grid.toRows)
private def box12112_21_gram800_left : Option (Grid 12) := box12112_21_gram800_leftRows.map Grid.ofRows
private theorem box12112_21_gram800_left_eq : splitChild? row12112Orientation.signs box12112_21_gram800_run0 0 0 2 8 (-93538505663266) false = box12112_21_gram800_left := by decide +kernel

private def box12112_21_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram800_run0 0 0 2 8 (-93538505663266) true).map Grid.toRows)
private def box12112_21_gram800_right : Option (Grid 12) := box12112_21_gram800_rightRows.map Grid.ofRows
private theorem box12112_21_gram800_right_eq : splitChild? row12112Orientation.signs box12112_21_gram800_run0 0 0 2 8 (-93538505663266) true = box12112_21_gram800_right := by decide +kernel

private theorem box12112_21_gram801_run : box12112_21_gram800_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram800_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram800_left

private def box12112_21_gram801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram800_left 0 0 2 3 (73227350223640) false).map Grid.toRows)
private def box12112_21_gram801_left : Option (Grid 12) := box12112_21_gram801_leftRows.map Grid.ofRows
private theorem box12112_21_gram801_left_eq : splitChild? row12112Orientation.signs box12112_21_gram800_left 0 0 2 3 (73227350223640) false = box12112_21_gram801_left := by decide +kernel

private def box12112_21_gram801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram800_left 0 0 2 3 (73227350223640) true).map Grid.toRows)
private def box12112_21_gram801_right : Option (Grid 12) := box12112_21_gram801_rightRows.map Grid.ofRows
private theorem box12112_21_gram801_right_eq : splitChild? row12112Orientation.signs box12112_21_gram800_left 0 0 2 3 (73227350223640) true = box12112_21_gram801_right := by decide +kernel

private def box12112_21_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram801_left.bind (run row12112Orientation.signs 32 0xa152b132a285b37251325386a8b5b563b263b372b83265325386b873b263b372863292718673b2639182b3727632813271327283815265325132927172857563b26372635382b162653261322130))).map Grid.toRows)
private def box12112_21_gram802_run0 : Option (Grid 12) := box12112_21_gram802_run0Rows.map Grid.ofRows
private theorem box12112_21_gram802_run0_eq : (box12112_21_gram801_left.bind (run row12112Orientation.signs 32 0xa152b132a285b37251325386a8b5b563b263b372b83265325386b873b263b372863292718673b2639182b3727632813271327283815265325132927172857563b26372635382b162653261322130)) = box12112_21_gram802_run0 := by decide +kernel

private def box12112_21_gram802_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram802_run0.bind (run row12112Orientation.signs 7 0xa152b132a285b37251325386a8b5))).map Grid.toRows)
private def box12112_21_gram802_run32 : Option (Grid 12) := box12112_21_gram802_run32Rows.map Grid.ofRows
private theorem box12112_21_gram802_run32_eq : (box12112_21_gram802_run0.bind (run row12112Orientation.signs 7 0xa152b132a285b37251325386a8b5)) = box12112_21_gram802_run32 := by decide +kernel

private theorem box12112_21_gram802_run : box12112_21_gram801_left.bind (run row12112Orientation.signs 39 0xa152b132a285b37251325386a8b5b563b263b372b83265325386b873b263b372863292718673b2639182b3727632813271327283815265325132927172857563b26372635382b162653261322130) = box12112_21_gram802_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xa152b132a285b37251325386a8b5b563b263b372b83265325386b873b263b372863292718673b2639182b3727632813271327283815265325132927172857563b26372635382b162653261322130 box12112_21_gram802_run0_eq (box12112_21_gram802_run32_eq)

private def box12112_21_gram802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram802_run32 0 0 3 6 (53600824158824) false).map Grid.toRows)
private def box12112_21_gram802_left : Option (Grid 12) := box12112_21_gram802_leftRows.map Grid.ofRows
private theorem box12112_21_gram802_left_eq : splitChild? row12112Orientation.signs box12112_21_gram802_run32 0 0 3 6 (53600824158824) false = box12112_21_gram802_left := by decide +kernel

private def box12112_21_gram802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram802_run32 0 0 3 6 (53600824158824) true).map Grid.toRows)
private def box12112_21_gram802_right : Option (Grid 12) := box12112_21_gram802_rightRows.map Grid.ofRows
private theorem box12112_21_gram802_right_eq : splitChild? row12112Orientation.signs box12112_21_gram802_run32 0 0 3 6 (53600824158824) true = box12112_21_gram802_right := by decide +kernel

private def box12112_21_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram802_left.bind (run row12112Orientation.signs 28 0x71b2b1a2a1527132a2b1a25151baa1b5b1a5b563b2637263b372a15265325132a2b85386a8b5a1947683b863b563b2637263916286326132))).map Grid.toRows)
private def box12112_21_gram803_run0 : Option (Grid 12) := box12112_21_gram803_run0Rows.map Grid.ofRows
private theorem box12112_21_gram803_run0_eq : (box12112_21_gram802_left.bind (run row12112Orientation.signs 28 0x71b2b1a2a1527132a2b1a25151baa1b5b1a5b563b2637263b372a15265325132a2b85386a8b5a1947683b863b563b2637263916286326132)) = box12112_21_gram803_run0 := by decide +kernel

private theorem box12112_21_gram803_run : box12112_21_gram802_left.bind (run row12112Orientation.signs 28 0x71b2b1a2a1527132a2b1a25151baa1b5b1a5b563b2637263b372a15265325132a2b85386a8b5a1947683b863b563b2637263916286326132) = box12112_21_gram803_run0 :=
  box12112_21_gram803_run0_eq

def box12112_21_gram803 : Tree 12 := .close 28 0x71b2b1a2a1527132a2b1a25151baa1b5b1a5b563b2637263b372a15265325132a2b85386a8b5a1947683b863b563b2637263916286326132
private theorem box12112_21_gram803_checked : box12112_21_gram803.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram802_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram803_run (by decide +kernel)

private def box12112_21_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram802_right.bind (run row12112Orientation.signs 21 0xb1a2a152b1325132a2b1a251325151bab38753865186b1a5a194b863b563b26381639162863265326132))).map Grid.toRows)
private def box12112_21_gram804_run0 : Option (Grid 12) := box12112_21_gram804_run0Rows.map Grid.ofRows
private theorem box12112_21_gram804_run0_eq : (box12112_21_gram802_right.bind (run row12112Orientation.signs 21 0xb1a2a152b1325132a2b1a251325151bab38753865186b1a5a194b863b563b26381639162863265326132)) = box12112_21_gram804_run0 := by decide +kernel

private theorem box12112_21_gram804_run : box12112_21_gram802_right.bind (run row12112Orientation.signs 21 0xb1a2a152b1325132a2b1a251325151bab38753865186b1a5a194b863b563b26381639162863265326132) = box12112_21_gram804_run0 :=
  box12112_21_gram804_run0_eq

def box12112_21_gram804 : Tree 12 := .close 21 0xb1a2a152b1325132a2b1a251325151bab38753865186b1a5a194b863b563b26381639162863265326132
private theorem box12112_21_gram804_checked : box12112_21_gram804.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram802_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram804_run (by decide +kernel)

def box12112_21_gram802 : Tree 12 := .split 39 0xa152b132a285b37251325386a8b5b563b263b372b83265325386b873b263b372863292718673b2639182b3727632813271327283815265325132927172857563b26372635382b162653261322130 3 6 (53600824158824) box12112_21_gram803 box12112_21_gram804
private theorem box12112_21_gram802_checked : box12112_21_gram802.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram801_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram802_run box12112_21_gram802_left_eq box12112_21_gram802_right_eq box12112_21_gram803_checked box12112_21_gram804_checked

private def box12112_21_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram801_right.bind (run row12112Orientation.signs 9 0x9163936292717283b1626132513272302130))).map Grid.toRows)
private def box12112_21_gram805_run0 : Option (Grid 12) := box12112_21_gram805_run0Rows.map Grid.ofRows
private theorem box12112_21_gram805_run0_eq : (box12112_21_gram801_right.bind (run row12112Orientation.signs 9 0x9163936292717283b1626132513272302130)) = box12112_21_gram805_run0 := by decide +kernel

private theorem box12112_21_gram805_run : box12112_21_gram801_right.bind (run row12112Orientation.signs 9 0x9163936292717283b1626132513272302130) = box12112_21_gram805_run0 :=
  box12112_21_gram805_run0_eq

private def box12112_21_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram805_run0 0 0 3 6 (53600824158824) false).map Grid.toRows)
private def box12112_21_gram805_left : Option (Grid 12) := box12112_21_gram805_leftRows.map Grid.ofRows
private theorem box12112_21_gram805_left_eq : splitChild? row12112Orientation.signs box12112_21_gram805_run0 0 0 3 6 (53600824158824) false = box12112_21_gram805_left := by decide +kernel

private def box12112_21_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram805_run0 0 0 3 6 (53600824158824) true).map Grid.toRows)
private def box12112_21_gram805_right : Option (Grid 12) := box12112_21_gram805_rightRows.map Grid.ofRows
private theorem box12112_21_gram805_right_eq : splitChild? row12112Orientation.signs box12112_21_gram805_run0 0 0 3 6 (53600824158824) true = box12112_21_gram805_right := by decide +kernel

private def box12112_21_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram805_left.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_21_gram806_run0 : Option (Grid 12) := box12112_21_gram806_run0Rows.map Grid.ofRows
private theorem box12112_21_gram806_run0_eq : (box12112_21_gram805_left.bind (run row12112Orientation.signs 1 0x7683)) = box12112_21_gram806_run0 := by decide +kernel

private theorem box12112_21_gram806_run : box12112_21_gram805_left.bind (run row12112Orientation.signs 1 0x7683) = box12112_21_gram806_run0 :=
  box12112_21_gram806_run0_eq

private def box12112_21_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram806_run0 0 0 2 8 (-104969822908417) false).map Grid.toRows)
private def box12112_21_gram806_left : Option (Grid 12) := box12112_21_gram806_leftRows.map Grid.ofRows
private theorem box12112_21_gram806_left_eq : splitChild? row12112Orientation.signs box12112_21_gram806_run0 0 0 2 8 (-104969822908417) false = box12112_21_gram806_left := by decide +kernel

private def box12112_21_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram806_run0 0 0 2 8 (-104969822908417) true).map Grid.toRows)
private def box12112_21_gram806_right : Option (Grid 12) := box12112_21_gram806_rightRows.map Grid.ofRows
private theorem box12112_21_gram806_right_eq : splitChild? row12112Orientation.signs box12112_21_gram806_run0 0 0 2 8 (-104969822908417) true = box12112_21_gram806_right := by decide +kernel

private def box12112_21_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram806_left.bind (run row12112Orientation.signs 3 0x728575217283))).map Grid.toRows)
private def box12112_21_gram807_run0 : Option (Grid 12) := box12112_21_gram807_run0Rows.map Grid.ofRows
private theorem box12112_21_gram807_run0_eq : (box12112_21_gram806_left.bind (run row12112Orientation.signs 3 0x728575217283)) = box12112_21_gram807_run0 := by decide +kernel

private theorem box12112_21_gram807_run : box12112_21_gram806_left.bind (run row12112Orientation.signs 3 0x728575217283) = box12112_21_gram807_run0 :=
  box12112_21_gram807_run0_eq

private def box12112_21_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram807_run0 0 0 2 3 (81273474895520) false).map Grid.toRows)
private def box12112_21_gram807_left : Option (Grid 12) := box12112_21_gram807_leftRows.map Grid.ofRows
private theorem box12112_21_gram807_left_eq : splitChild? row12112Orientation.signs box12112_21_gram807_run0 0 0 2 3 (81273474895520) false = box12112_21_gram807_left := by decide +kernel

private def box12112_21_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram807_run0 0 0 2 3 (81273474895520) true).map Grid.toRows)
private def box12112_21_gram807_right : Option (Grid 12) := box12112_21_gram807_rightRows.map Grid.ofRows
private theorem box12112_21_gram807_right_eq : splitChild? row12112Orientation.signs box12112_21_gram807_run0 0 0 2 3 (81273474895520) true = box12112_21_gram807_right := by decide +kernel

private def box12112_21_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram807_left.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372653271325132a1947283b2635382916261322130))).map Grid.toRows)
private def box12112_21_gram808_run0 : Option (Grid 12) := box12112_21_gram808_run0Rows.map Grid.ofRows
private theorem box12112_21_gram808_run0_eq : (box12112_21_gram807_left.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372653271325132a1947283b2635382916261322130)) = box12112_21_gram808_run0 := by decide +kernel

private theorem box12112_21_gram808_run : box12112_21_gram807_left.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372653271325132a1947283b2635382916261322130) = box12112_21_gram808_run0 :=
  box12112_21_gram808_run0_eq

def box12112_21_gram808 : Tree 12 := .close 15 0x21b7b1a5b563b263b372653271325132a1947283b2635382916261322130
private theorem box12112_21_gram808_checked : box12112_21_gram808.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram807_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram808_run (by decide +kernel)

private def box12112_21_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram807_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183425393628132613260322130))).map Grid.toRows)
private def box12112_21_gram809_run0 : Option (Grid 12) := box12112_21_gram809_run0Rows.map Grid.ofRows
private theorem box12112_21_gram809_run0_eq : (box12112_21_gram807_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183425393628132613260322130)) = box12112_21_gram809_run0 := by decide +kernel

private theorem box12112_21_gram809_run : box12112_21_gram807_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183425393628132613260322130) = box12112_21_gram809_run0 :=
  box12112_21_gram809_run0_eq

def box12112_21_gram809 : Tree 12 := .close 13 0x6194643040314321439142109183425393628132613260322130
private theorem box12112_21_gram809_checked : box12112_21_gram809.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram807_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram809_run (by decide +kernel)

def box12112_21_gram807 : Tree 12 := .split 3 0x728575217283 2 3 (81273474895520) box12112_21_gram808 box12112_21_gram809
private theorem box12112_21_gram807_checked : box12112_21_gram807.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram806_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram807_run box12112_21_gram807_left_eq box12112_21_gram807_right_eq box12112_21_gram808_checked box12112_21_gram809_checked

private def box12112_21_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram806_right.bind (run row12112Orientation.signs 13 0xb372b263b372b263b37676327283815251327285758375635382))).map Grid.toRows)
private def box12112_21_gram810_run0 : Option (Grid 12) := box12112_21_gram810_run0Rows.map Grid.ofRows
private theorem box12112_21_gram810_run0_eq : (box12112_21_gram806_right.bind (run row12112Orientation.signs 13 0xb372b263b372b263b37676327283815251327285758375635382)) = box12112_21_gram810_run0 := by decide +kernel

private theorem box12112_21_gram810_run : box12112_21_gram806_right.bind (run row12112Orientation.signs 13 0xb372b263b372b263b37676327283815251327285758375635382) = box12112_21_gram810_run0 :=
  box12112_21_gram810_run0_eq

private def box12112_21_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram810_run0 0 0 2 3 (81273474895520) false).map Grid.toRows)
private def box12112_21_gram810_left : Option (Grid 12) := box12112_21_gram810_leftRows.map Grid.ofRows
private theorem box12112_21_gram810_left_eq : splitChild? row12112Orientation.signs box12112_21_gram810_run0 0 0 2 3 (81273474895520) false = box12112_21_gram810_left := by decide +kernel

private def box12112_21_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram810_run0 0 0 2 3 (81273474895520) true).map Grid.toRows)
private def box12112_21_gram810_right : Option (Grid 12) := box12112_21_gram810_rightRows.map Grid.ofRows
private theorem box12112_21_gram810_right_eq : splitChild? row12112Orientation.signs box12112_21_gram810_run0 0 0 2 3 (81273474895520) true = box12112_21_gram810_right := by decide +kernel

private def box12112_21_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram810_left.bind (run row12112Orientation.signs 9 0xb1a5a194b563518291626532b13281326132))).map Grid.toRows)
private def box12112_21_gram811_run0 : Option (Grid 12) := box12112_21_gram811_run0Rows.map Grid.ofRows
private theorem box12112_21_gram811_run0_eq : (box12112_21_gram810_left.bind (run row12112Orientation.signs 9 0xb1a5a194b563518291626532b13281326132)) = box12112_21_gram811_run0 := by decide +kernel

private theorem box12112_21_gram811_run : box12112_21_gram810_left.bind (run row12112Orientation.signs 9 0xb1a5a194b563518291626532b13281326132) = box12112_21_gram811_run0 :=
  box12112_21_gram811_run0_eq

def box12112_21_gram811 : Tree 12 := .close 9 0xb1a5a194b563518291626532b13281326132
private theorem box12112_21_gram811_checked : box12112_21_gram811.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram810_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram811_run (by decide +kernel)

private def box12112_21_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram810_right.bind (run row12112Orientation.signs 12 0xb1a5a194b5635382518291626532b1328132613251322130))).map Grid.toRows)
private def box12112_21_gram812_run0 : Option (Grid 12) := box12112_21_gram812_run0Rows.map Grid.ofRows
private theorem box12112_21_gram812_run0_eq : (box12112_21_gram810_right.bind (run row12112Orientation.signs 12 0xb1a5a194b5635382518291626532b1328132613251322130)) = box12112_21_gram812_run0 := by decide +kernel

private theorem box12112_21_gram812_run : box12112_21_gram810_right.bind (run row12112Orientation.signs 12 0xb1a5a194b5635382518291626532b1328132613251322130) = box12112_21_gram812_run0 :=
  box12112_21_gram812_run0_eq

def box12112_21_gram812 : Tree 12 := .close 12 0xb1a5a194b5635382518291626532b1328132613251322130
private theorem box12112_21_gram812_checked : box12112_21_gram812.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram810_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram812_run (by decide +kernel)

def box12112_21_gram810 : Tree 12 := .split 13 0xb372b263b372b263b37676327283815251327285758375635382 2 3 (81273474895520) box12112_21_gram811 box12112_21_gram812
private theorem box12112_21_gram810_checked : box12112_21_gram810.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram806_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram810_run box12112_21_gram810_left_eq box12112_21_gram810_right_eq box12112_21_gram811_checked box12112_21_gram812_checked

def box12112_21_gram806 : Tree 12 := .split 1 0x7683 2 8 (-104969822908417) box12112_21_gram807 box12112_21_gram810
private theorem box12112_21_gram806_checked : box12112_21_gram806.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram805_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram806_run box12112_21_gram806_left_eq box12112_21_gram806_right_eq box12112_21_gram807_checked box12112_21_gram810_checked

private def box12112_21_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram805_right.bind (run row12112Orientation.signs 11 0x7285756372637063a1947683b2639162653261326032))).map Grid.toRows)
private def box12112_21_gram813_run0 : Option (Grid 12) := box12112_21_gram813_run0Rows.map Grid.ofRows
private theorem box12112_21_gram813_run0_eq : (box12112_21_gram805_right.bind (run row12112Orientation.signs 11 0x7285756372637063a1947683b2639162653261326032)) = box12112_21_gram813_run0 := by decide +kernel

private theorem box12112_21_gram813_run : box12112_21_gram805_right.bind (run row12112Orientation.signs 11 0x7285756372637063a1947683b2639162653261326032) = box12112_21_gram813_run0 :=
  box12112_21_gram813_run0_eq

private def box12112_21_gram813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram813_run0 0 0 2 8 (-104969822908417) false).map Grid.toRows)
private def box12112_21_gram813_left : Option (Grid 12) := box12112_21_gram813_leftRows.map Grid.ofRows
private theorem box12112_21_gram813_left_eq : splitChild? row12112Orientation.signs box12112_21_gram813_run0 0 0 2 8 (-104969822908417) false = box12112_21_gram813_left := by decide +kernel

private def box12112_21_gram813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram813_run0 0 0 2 8 (-104969822908417) true).map Grid.toRows)
private def box12112_21_gram813_right : Option (Grid 12) := box12112_21_gram813_rightRows.map Grid.ofRows
private theorem box12112_21_gram813_right_eq : splitChild? row12112Orientation.signs box12112_21_gram813_run0 0 0 2 8 (-104969822908417) true = box12112_21_gram813_right := by decide +kernel

private def box12112_21_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram813_left.bind (run row12112Orientation.signs 3 0x728575217283))).map Grid.toRows)
private def box12112_21_gram814_run0 : Option (Grid 12) := box12112_21_gram814_run0Rows.map Grid.ofRows
private theorem box12112_21_gram814_run0_eq : (box12112_21_gram813_left.bind (run row12112Orientation.signs 3 0x728575217283)) = box12112_21_gram814_run0 := by decide +kernel

private theorem box12112_21_gram814_run : box12112_21_gram813_left.bind (run row12112Orientation.signs 3 0x728575217283) = box12112_21_gram814_run0 :=
  box12112_21_gram814_run0_eq

private def box12112_21_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram814_run0 0 0 2 3 (81273474895520) false).map Grid.toRows)
private def box12112_21_gram814_left : Option (Grid 12) := box12112_21_gram814_leftRows.map Grid.ofRows
private theorem box12112_21_gram814_left_eq : splitChild? row12112Orientation.signs box12112_21_gram814_run0 0 0 2 3 (81273474895520) false = box12112_21_gram814_left := by decide +kernel

private def box12112_21_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram814_run0 0 0 2 3 (81273474895520) true).map Grid.toRows)
private def box12112_21_gram814_right : Option (Grid 12) := box12112_21_gram814_rightRows.map Grid.ofRows
private theorem box12112_21_gram814_right_eq : splitChild? row12112Orientation.signs box12112_21_gram814_run0 0 0 2 3 (81273474895520) true = box12112_21_gram814_right := by decide +kernel

private def box12112_21_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram814_left.bind (run row12112Orientation.signs 22 0x71b6b1a5a194b563a982b372b17276326532713251329261a251a1947283b2635382b3729162613251322130))).map Grid.toRows)
private def box12112_21_gram815_run0 : Option (Grid 12) := box12112_21_gram815_run0Rows.map Grid.ofRows
private theorem box12112_21_gram815_run0_eq : (box12112_21_gram814_left.bind (run row12112Orientation.signs 22 0x71b6b1a5a194b563a982b372b17276326532713251329261a251a1947283b2635382b3729162613251322130)) = box12112_21_gram815_run0 := by decide +kernel

private theorem box12112_21_gram815_run : box12112_21_gram814_left.bind (run row12112Orientation.signs 22 0x71b6b1a5a194b563a982b372b17276326532713251329261a251a1947283b2635382b3729162613251322130) = box12112_21_gram815_run0 :=
  box12112_21_gram815_run0_eq

def box12112_21_gram815 : Tree 12 := .close 22 0x71b6b1a5a194b563a982b372b17276326532713251329261a251a1947283b2635382b3729162613251322130
private theorem box12112_21_gram815_checked : box12112_21_gram815.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram814_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram815_run (by decide +kernel)

private def box12112_21_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram814_right.bind (run row12112Orientation.signs 14 0x61946430406340314321439142514210936291626132513260322130))).map Grid.toRows)
private def box12112_21_gram816_run0 : Option (Grid 12) := box12112_21_gram816_run0Rows.map Grid.ofRows
private theorem box12112_21_gram816_run0_eq : (box12112_21_gram814_right.bind (run row12112Orientation.signs 14 0x61946430406340314321439142514210936291626132513260322130)) = box12112_21_gram816_run0 := by decide +kernel

private theorem box12112_21_gram816_run : box12112_21_gram814_right.bind (run row12112Orientation.signs 14 0x61946430406340314321439142514210936291626132513260322130) = box12112_21_gram816_run0 :=
  box12112_21_gram816_run0_eq

def box12112_21_gram816 : Tree 12 := .close 14 0x61946430406340314321439142514210936291626132513260322130
private theorem box12112_21_gram816_checked : box12112_21_gram816.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram814_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram816_run (by decide +kernel)

def box12112_21_gram814 : Tree 12 := .split 3 0x728575217283 2 3 (81273474895520) box12112_21_gram815 box12112_21_gram816
private theorem box12112_21_gram814_checked : box12112_21_gram814.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram813_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram814_run box12112_21_gram814_left_eq box12112_21_gram814_right_eq box12112_21_gram815_checked box12112_21_gram816_checked

private def box12112_21_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram813_right.bind (run row12112Orientation.signs 32 0xa154a1b254828462a152a2b142b15461a251425151ba5496b1a5b563b263958265825182b372b1728632813292718173b263b372865265327132728353827280))).map Grid.toRows)
private def box12112_21_gram817_run0 : Option (Grid 12) := box12112_21_gram817_run0Rows.map Grid.ofRows
private theorem box12112_21_gram817_run0_eq : (box12112_21_gram813_right.bind (run row12112Orientation.signs 32 0xa154a1b254828462a152a2b142b15461a251425151ba5496b1a5b563b263958265825182b372b1728632813292718173b263b372865265327132728353827280)) = box12112_21_gram817_run0 := by decide +kernel

private theorem box12112_21_gram817_run : box12112_21_gram813_right.bind (run row12112Orientation.signs 32 0xa154a1b254828462a152a2b142b15461a251425151ba5496b1a5b563b263958265825182b372b1728632813292718173b263b372865265327132728353827280) = box12112_21_gram817_run0 :=
  box12112_21_gram817_run0_eq

def box12112_21_gram817 : Tree 12 := .close 32 0xa154a1b254828462a152a2b142b15461a251425151ba5496b1a5b563b263958265825182b372b1728632813292718173b263b372865265327132728353827280
private theorem box12112_21_gram817_checked : box12112_21_gram817.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram813_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram817_run (by decide +kernel)

def box12112_21_gram813 : Tree 12 := .split 11 0x7285756372637063a1947683b2639162653261326032 2 8 (-104969822908417) box12112_21_gram814 box12112_21_gram817
private theorem box12112_21_gram813_checked : box12112_21_gram813.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram805_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram813_run box12112_21_gram813_left_eq box12112_21_gram813_right_eq box12112_21_gram814_checked box12112_21_gram817_checked

def box12112_21_gram805 : Tree 12 := .split 9 0x9163936292717283b1626132513272302130 3 6 (53600824158824) box12112_21_gram806 box12112_21_gram813
private theorem box12112_21_gram805_checked : box12112_21_gram805.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram801_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram805_run box12112_21_gram805_left_eq box12112_21_gram805_right_eq box12112_21_gram806_checked box12112_21_gram813_checked

def box12112_21_gram801 : Tree 12 := .split 0 0x0 2 3 (73227350223640) box12112_21_gram802 box12112_21_gram805
private theorem box12112_21_gram801_checked : box12112_21_gram801.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram800_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram801_run box12112_21_gram801_left_eq box12112_21_gram801_right_eq box12112_21_gram802_checked box12112_21_gram805_checked

private def box12112_21_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram800_right.bind (run row12112Orientation.signs 2 0x42858652))).map Grid.toRows)
private def box12112_21_gram818_run0 : Option (Grid 12) := box12112_21_gram818_run0Rows.map Grid.ofRows
private theorem box12112_21_gram818_run0_eq : (box12112_21_gram800_right.bind (run row12112Orientation.signs 2 0x42858652)) = box12112_21_gram818_run0 := by decide +kernel

private theorem box12112_21_gram818_run : box12112_21_gram800_right.bind (run row12112Orientation.signs 2 0x42858652) = box12112_21_gram818_run0 :=
  box12112_21_gram818_run0_eq

private def box12112_21_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram818_run0 0 0 2 3 (73227350223640) false).map Grid.toRows)
private def box12112_21_gram818_left : Option (Grid 12) := box12112_21_gram818_leftRows.map Grid.ofRows
private theorem box12112_21_gram818_left_eq : splitChild? row12112Orientation.signs box12112_21_gram818_run0 0 0 2 3 (73227350223640) false = box12112_21_gram818_left := by decide +kernel

private def box12112_21_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram818_run0 0 0 2 3 (73227350223640) true).map Grid.toRows)
private def box12112_21_gram818_right : Option (Grid 12) := box12112_21_gram818_rightRows.map Grid.ofRows
private theorem box12112_21_gram818_right_eq : splitChild? row12112Orientation.signs box12112_21_gram818_run0 0 0 2 3 (73227350223640) true = box12112_21_gram818_right := by decide +kernel

private def box12112_21_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram818_left.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_21_gram819_run0 : Option (Grid 12) := box12112_21_gram819_run0Rows.map Grid.ofRows
private theorem box12112_21_gram819_run0_eq : (box12112_21_gram818_left.bind (run row12112Orientation.signs 1 0x8632)) = box12112_21_gram819_run0 := by decide +kernel

private theorem box12112_21_gram819_run : box12112_21_gram818_left.bind (run row12112Orientation.signs 1 0x8632) = box12112_21_gram819_run0 :=
  box12112_21_gram819_run0_eq

def box12112_21_gram819 : Tree 12 := .close 1 0x8632
private theorem box12112_21_gram819_checked : box12112_21_gram819.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram818_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram819_run (by decide +kernel)

private def box12112_21_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram818_right.bind (run row12112Orientation.signs 16 0x8142428184614251549695868465618381636582618251828632813251322130))).map Grid.toRows)
private def box12112_21_gram820_run0 : Option (Grid 12) := box12112_21_gram820_run0Rows.map Grid.ofRows
private theorem box12112_21_gram820_run0_eq : (box12112_21_gram818_right.bind (run row12112Orientation.signs 16 0x8142428184614251549695868465618381636582618251828632813251322130)) = box12112_21_gram820_run0 := by decide +kernel

private theorem box12112_21_gram820_run : box12112_21_gram818_right.bind (run row12112Orientation.signs 16 0x8142428184614251549695868465618381636582618251828632813251322130) = box12112_21_gram820_run0 :=
  box12112_21_gram820_run0_eq

def box12112_21_gram820 : Tree 12 := .close 16 0x8142428184614251549695868465618381636582618251828632813251322130
private theorem box12112_21_gram820_checked : box12112_21_gram820.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram818_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram820_run (by decide +kernel)

def box12112_21_gram818 : Tree 12 := .split 2 0x42858652 2 3 (73227350223640) box12112_21_gram819 box12112_21_gram820
private theorem box12112_21_gram818_checked : box12112_21_gram818.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram800_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram818_run box12112_21_gram818_left_eq box12112_21_gram818_right_eq box12112_21_gram819_checked box12112_21_gram820_checked

def box12112_21_gram800 : Tree 12 := .split 5 0x51207683506365326032 2 8 (-93538505663266) box12112_21_gram801 box12112_21_gram818
private theorem box12112_21_gram800_checked : box12112_21_gram800.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram772_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram800_run box12112_21_gram800_left_eq box12112_21_gram800_right_eq box12112_21_gram801_checked box12112_21_gram818_checked

def box12112_21_gram772 : Tree 12 := .split 0 0x0 3 6 (41735373854520) box12112_21_gram773 box12112_21_gram800
private theorem box12112_21_gram772_checked : box12112_21_gram772.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram768_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram772_run box12112_21_gram772_left_eq box12112_21_gram772_right_eq box12112_21_gram773_checked box12112_21_gram800_checked

def box12112_21_gram768 : Tree 12 := .split 0 0x0 2 3 (57135100879880) box12112_21_gram769 box12112_21_gram772
private theorem box12112_21_gram768_checked : box12112_21_gram768.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram767_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram768_run box12112_21_gram768_left_eq box12112_21_gram768_right_eq box12112_21_gram769_checked box12112_21_gram772_checked

private def box12112_21_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram767_right.bind (run row12112Orientation.signs 2 0x65828632))).map Grid.toRows)
private def box12112_21_gram821_run0 : Option (Grid 12) := box12112_21_gram821_run0Rows.map Grid.ofRows
private theorem box12112_21_gram821_run0_eq : (box12112_21_gram767_right.bind (run row12112Orientation.signs 2 0x65828632)) = box12112_21_gram821_run0 := by decide +kernel

private theorem box12112_21_gram821_run : box12112_21_gram767_right.bind (run row12112Orientation.signs 2 0x65828632) = box12112_21_gram821_run0 :=
  box12112_21_gram821_run0_eq

private def box12112_21_gram821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram821_run0 0 0 2 3 (57135100879880) false).map Grid.toRows)
private def box12112_21_gram821_left : Option (Grid 12) := box12112_21_gram821_leftRows.map Grid.ofRows
private theorem box12112_21_gram821_left_eq : splitChild? row12112Orientation.signs box12112_21_gram821_run0 0 0 2 3 (57135100879880) false = box12112_21_gram821_left := by decide +kernel

private def box12112_21_gram821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram821_run0 0 0 2 3 (57135100879880) true).map Grid.toRows)
private def box12112_21_gram821_right : Option (Grid 12) := box12112_21_gram821_rightRows.map Grid.ofRows
private theorem box12112_21_gram821_right_eq : splitChild? row12112Orientation.signs box12112_21_gram821_run0 0 0 2 3 (57135100879880) true = box12112_21_gram821_right := by decide +kernel

private def box12112_21_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram821_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_21_gram822_run0 : Option (Grid 12) := box12112_21_gram822_run0Rows.map Grid.ofRows
private theorem box12112_21_gram822_run0_eq : (box12112_21_gram821_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_21_gram822_run0 := by decide +kernel

private theorem box12112_21_gram822_run : box12112_21_gram821_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_21_gram822_run0 :=
  box12112_21_gram822_run0_eq

def box12112_21_gram822 : Tree 12 := .close 1 0x6532
private theorem box12112_21_gram822_checked : box12112_21_gram822.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram821_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram822_run (by decide +kernel)

private def box12112_21_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram821_right.bind (run row12112Orientation.signs 4 0x8362865263526532))).map Grid.toRows)
private def box12112_21_gram823_run0 : Option (Grid 12) := box12112_21_gram823_run0Rows.map Grid.ofRows
private theorem box12112_21_gram823_run0_eq : (box12112_21_gram821_right.bind (run row12112Orientation.signs 4 0x8362865263526532)) = box12112_21_gram823_run0 := by decide +kernel

private theorem box12112_21_gram823_run : box12112_21_gram821_right.bind (run row12112Orientation.signs 4 0x8362865263526532) = box12112_21_gram823_run0 :=
  box12112_21_gram823_run0_eq

def box12112_21_gram823 : Tree 12 := .close 4 0x8362865263526532
private theorem box12112_21_gram823_checked : box12112_21_gram823.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram821_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram823_run (by decide +kernel)

def box12112_21_gram821 : Tree 12 := .split 2 0x65828632 2 3 (57135100879880) box12112_21_gram822 box12112_21_gram823
private theorem box12112_21_gram821_checked : box12112_21_gram821.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram767_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram821_run box12112_21_gram821_left_eq box12112_21_gram821_right_eq box12112_21_gram822_checked box12112_21_gram823_checked

def box12112_21_gram767 : Tree 12 := .split 2 0x61306032 2 8 (-70675871172964) box12112_21_gram768 box12112_21_gram821
theorem box12112_21_gram767_checked : box12112_21_gram767.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram766_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram767_run box12112_21_gram767_left_eq box12112_21_gram767_right_eq box12112_21_gram768_checked box12112_21_gram821_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
