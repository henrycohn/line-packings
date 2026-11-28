module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

/-! # Gram checks for row 12112 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_16_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram341_left.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_16_gram342_run0 : Option (Grid 12) := box12112_16_gram342_run0Rows.map Grid.ofRows
private theorem box12112_16_gram342_run0_eq : (box12112_16_gram341_left.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_16_gram342_run0 := by decide +kernel

private theorem box12112_16_gram342_run : box12112_16_gram341_left.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_16_gram342_run0 :=
  box12112_16_gram342_run0_eq

private def box12112_16_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram342_run0 0 0 3 6 (-7946248382199) false).map Grid.toRows)
private def box12112_16_gram342_left : Option (Grid 12) := box12112_16_gram342_leftRows.map Grid.ofRows
private theorem box12112_16_gram342_left_eq : splitChild? row12112Orientation.signs box12112_16_gram342_run0 0 0 3 6 (-7946248382199) false = box12112_16_gram342_left := by decide +kernel

private def box12112_16_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram342_run0 0 0 3 6 (-7946248382199) true).map Grid.toRows)
private def box12112_16_gram342_right : Option (Grid 12) := box12112_16_gram342_rightRows.map Grid.ofRows
private theorem box12112_16_gram342_right_eq : splitChild? row12112Orientation.signs box12112_16_gram342_run0 0 0 3 6 (-7946248382199) true = box12112_16_gram342_right := by decide +kernel

private def box12112_16_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram342_left.bind (run row12112Orientation.signs 7 0x5183813276837263816386326132))).map Grid.toRows)
private def box12112_16_gram343_run0 : Option (Grid 12) := box12112_16_gram343_run0Rows.map Grid.ofRows
private theorem box12112_16_gram343_run0_eq : (box12112_16_gram342_left.bind (run row12112Orientation.signs 7 0x5183813276837263816386326132)) = box12112_16_gram343_run0 := by decide +kernel

private theorem box12112_16_gram343_run : box12112_16_gram342_left.bind (run row12112Orientation.signs 7 0x5183813276837263816386326132) = box12112_16_gram343_run0 :=
  box12112_16_gram343_run0_eq

private def box12112_16_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram343_run0 0 0 2 8 (-91492429629099) false).map Grid.toRows)
private def box12112_16_gram343_left : Option (Grid 12) := box12112_16_gram343_leftRows.map Grid.ofRows
private theorem box12112_16_gram343_left_eq : splitChild? row12112Orientation.signs box12112_16_gram343_run0 0 0 2 8 (-91492429629099) false = box12112_16_gram343_left := by decide +kernel

private def box12112_16_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram343_run0 0 0 2 8 (-91492429629099) true).map Grid.toRows)
private def box12112_16_gram343_right : Option (Grid 12) := box12112_16_gram343_rightRows.map Grid.ofRows
private theorem box12112_16_gram343_right_eq : splitChild? row12112Orientation.signs box12112_16_gram343_run0 0 0 2 8 (-91492429629099) true = box12112_16_gram343_right := by decide +kernel

private def box12112_16_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram343_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873b563a1526532b132813251322130a2b832b8b3875386a8b586b382b3b873b563b263b832b387b873b2635163b8326532b3875386b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b173b863b372b263b372b2767283))).map Grid.toRows)
private def box12112_16_gram344_run0 : Option (Grid 12) := box12112_16_gram344_run0Rows.map Grid.ofRows
private theorem box12112_16_gram344_run0_eq : (box12112_16_gram343_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873b563a1526532b132813251322130a2b832b8b3875386a8b586b382b3b873b563b263b832b387b873b2635163b8326532b3875386b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b173b863b372b263b372b2767283)) = box12112_16_gram344_run0 := by decide +kernel

private def box12112_16_gram344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram344_run0.bind (run row12112Orientation.signs 25 0x51baa1b8a8b5b1a5b873b563a1526532b132813251322130a2b832b8b3875386a8b586b382b3b873b563b263b832b387b873))).map Grid.toRows)
private def box12112_16_gram344_run32 : Option (Grid 12) := box12112_16_gram344_run32Rows.map Grid.ofRows
private theorem box12112_16_gram344_run32_eq : (box12112_16_gram344_run0.bind (run row12112Orientation.signs 25 0x51baa1b8a8b5b1a5b873b563a1526532b132813251322130a2b832b8b3875386a8b586b382b3b873b563b263b832b387b873)) = box12112_16_gram344_run32 := by decide +kernel

private theorem box12112_16_gram344_run : box12112_16_gram343_left.bind (run row12112Orientation.signs 57 0x51baa1b8a8b5b1a5b873b563a1526532b132813251322130a2b832b8b3875386a8b586b382b3b873b563b263b832b387b873b2635163b8326532b3875386b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b173b863b372b263b372b2767283) = box12112_16_gram344_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0x51baa1b8a8b5b1a5b873b563a1526532b132813251322130a2b832b8b3875386a8b586b382b3b873b563b263b832b387b873b2635163b8326532b3875386b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b173b863b372b263b372b2767283 box12112_16_gram344_run0_eq (box12112_16_gram344_run32_eq)

def box12112_16_gram344 : Tree 12 := .close 57 0x51baa1b8a8b5b1a5b873b563a1526532b132813251322130a2b832b8b3875386a8b586b382b3b873b563b263b832b387b873b2635163b8326532b3875386b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b173b863b372b263b372b2767283
private theorem box12112_16_gram344_checked : box12112_16_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram343_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram344_run (by decide +kernel)

private def box12112_16_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram343_right.bind (run row12112Orientation.signs 13 0x32b7b3877286b876b27676837263863263b77683728363828632))).map Grid.toRows)
private def box12112_16_gram345_run0 : Option (Grid 12) := box12112_16_gram345_run0Rows.map Grid.ofRows
private theorem box12112_16_gram345_run0_eq : (box12112_16_gram343_right.bind (run row12112Orientation.signs 13 0x32b7b3877286b876b27676837263863263b77683728363828632)) = box12112_16_gram345_run0 := by decide +kernel

private theorem box12112_16_gram345_run : box12112_16_gram343_right.bind (run row12112Orientation.signs 13 0x32b7b3877286b876b27676837263863263b77683728363828632) = box12112_16_gram345_run0 :=
  box12112_16_gram345_run0_eq

def box12112_16_gram345 : Tree 12 := .close 13 0x32b7b3877286b876b27676837263863263b77683728363828632
private theorem box12112_16_gram345_checked : box12112_16_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram343_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram345_run (by decide +kernel)

def box12112_16_gram343 : Tree 12 := .split 7 0x5183813276837263816386326132 2 8 (-91492429629099) box12112_16_gram344 box12112_16_gram345
private theorem box12112_16_gram343_checked : box12112_16_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram342_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram343_run box12112_16_gram343_left_eq box12112_16_gram343_right_eq box12112_16_gram344_checked box12112_16_gram345_checked

private def box12112_16_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram342_right.bind (run row12112Orientation.signs 32 0x21a55132a2312130a3b832b8b387a1875386a8b5a7b5a3b5b873b5637563b263b832753265328132b387a38576b382b3b873b863b2635163b3875386a8b5b873b863b5636532b3875386b873b863b3767683728372638163863276835162865265326132))).map Grid.toRows)
private def box12112_16_gram346_run0 : Option (Grid 12) := box12112_16_gram346_run0Rows.map Grid.ofRows
private theorem box12112_16_gram346_run0_eq : (box12112_16_gram342_right.bind (run row12112Orientation.signs 32 0x21a55132a2312130a3b832b8b387a1875386a8b5a7b5a3b5b873b5637563b263b832753265328132b387a38576b382b3b873b863b2635163b3875386a8b5b873b863b5636532b3875386b873b863b3767683728372638163863276835162865265326132)) = box12112_16_gram346_run0 := by decide +kernel

private def box12112_16_gram346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram346_run0.bind (run row12112Orientation.signs 18 0x21a55132a2312130a3b832b8b387a1875386a8b5a7b5a3b5b873b5637563b263b8327532))).map Grid.toRows)
private def box12112_16_gram346_run32 : Option (Grid 12) := box12112_16_gram346_run32Rows.map Grid.ofRows
private theorem box12112_16_gram346_run32_eq : (box12112_16_gram346_run0.bind (run row12112Orientation.signs 18 0x21a55132a2312130a3b832b8b387a1875386a8b5a7b5a3b5b873b5637563b263b8327532)) = box12112_16_gram346_run32 := by decide +kernel

private theorem box12112_16_gram346_run : box12112_16_gram342_right.bind (run row12112Orientation.signs 50 0x21a55132a2312130a3b832b8b387a1875386a8b5a7b5a3b5b873b5637563b263b832753265328132b387a38576b382b3b873b863b2635163b3875386a8b5b873b863b5636532b3875386b873b863b3767683728372638163863276835162865265326132) = box12112_16_gram346_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x21a55132a2312130a3b832b8b387a1875386a8b5a7b5a3b5b873b5637563b263b832753265328132b387a38576b382b3b873b863b2635163b3875386a8b5b873b863b5636532b3875386b873b863b3767683728372638163863276835162865265326132 box12112_16_gram346_run0_eq (box12112_16_gram346_run32_eq)

def box12112_16_gram346 : Tree 12 := .close 50 0x21a55132a2312130a3b832b8b387a1875386a8b5a7b5a3b5b873b5637563b263b832753265328132b387a38576b382b3b873b863b2635163b3875386a8b5b873b863b5636532b3875386b873b863b3767683728372638163863276835162865265326132
private theorem box12112_16_gram346_checked : box12112_16_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram342_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram346_run (by decide +kernel)

def box12112_16_gram342 : Tree 12 := .split 3 0x865265322130 3 6 (-7946248382199) box12112_16_gram343 box12112_16_gram346
theorem box12112_16_gram342_checked : box12112_16_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram341_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram342_run box12112_16_gram342_left_eq box12112_16_gram342_right_eq box12112_16_gram343_checked box12112_16_gram346_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
