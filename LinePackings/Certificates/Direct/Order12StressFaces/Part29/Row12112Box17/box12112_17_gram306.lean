module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

/-! # Gram checks for row 12112 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_17_gram306_run : box12112_17_gram284_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram284_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram284_right

private def box12112_17_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram284_right 0 0 3 6 (-55197468148198) false).map Grid.toRows)
private def box12112_17_gram306_left : Option (Grid 12) := box12112_17_gram306_leftRows.map Grid.ofRows
private theorem box12112_17_gram306_left_eq : splitChild? row12112Orientation.signs box12112_17_gram284_right 0 0 3 6 (-55197468148198) false = box12112_17_gram306_left := by decide +kernel

private def box12112_17_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram284_right 0 0 3 6 (-55197468148198) true).map Grid.toRows)
private def box12112_17_gram306_right : Option (Grid 12) := box12112_17_gram306_rightRows.map Grid.ofRows
private theorem box12112_17_gram306_right_eq : splitChild? row12112Orientation.signs box12112_17_gram284_right 0 0 3 6 (-55197468148198) true = box12112_17_gram306_right := by decide +kernel

private def box12112_17_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram306_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_17_gram307_run0 : Option (Grid 12) := box12112_17_gram307_run0Rows.map Grid.ofRows
private theorem box12112_17_gram307_run0_eq : (box12112_17_gram306_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_17_gram307_run0 := by decide +kernel

private theorem box12112_17_gram307_run : box12112_17_gram306_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_17_gram307_run0 :=
  box12112_17_gram307_run0_eq

private def box12112_17_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram307_run0 0 0 2 8 (-91901038730147) false).map Grid.toRows)
private def box12112_17_gram307_left : Option (Grid 12) := box12112_17_gram307_leftRows.map Grid.ofRows
private theorem box12112_17_gram307_left_eq : splitChild? row12112Orientation.signs box12112_17_gram307_run0 0 0 2 8 (-91901038730147) false = box12112_17_gram307_left := by decide +kernel

private def box12112_17_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram307_run0 0 0 2 8 (-91901038730147) true).map Grid.toRows)
private def box12112_17_gram307_right : Option (Grid 12) := box12112_17_gram307_rightRows.map Grid.ofRows
private theorem box12112_17_gram307_right_eq : splitChild? row12112Orientation.signs box12112_17_gram307_run0 0 0 2 8 (-91901038730147) true = box12112_17_gram307_right := by decide +kernel

private def box12112_17_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram307_left.bind (run row12112Orientation.signs 2 0x72838632))).map Grid.toRows)
private def box12112_17_gram308_run0 : Option (Grid 12) := box12112_17_gram308_run0Rows.map Grid.ofRows
private theorem box12112_17_gram308_run0_eq : (box12112_17_gram307_left.bind (run row12112Orientation.signs 2 0x72838632)) = box12112_17_gram308_run0 := by decide +kernel

private theorem box12112_17_gram308_run : box12112_17_gram307_left.bind (run row12112Orientation.signs 2 0x72838632) = box12112_17_gram308_run0 :=
  box12112_17_gram308_run0_eq

private def box12112_17_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram308_run0 0 0 2 3 (71331312363068) false).map Grid.toRows)
private def box12112_17_gram308_left : Option (Grid 12) := box12112_17_gram308_leftRows.map Grid.ofRows
private theorem box12112_17_gram308_left_eq : splitChild? row12112Orientation.signs box12112_17_gram308_run0 0 0 2 3 (71331312363068) false = box12112_17_gram308_left := by decide +kernel

private def box12112_17_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram308_run0 0 0 2 3 (71331312363068) true).map Grid.toRows)
private def box12112_17_gram308_right : Option (Grid 12) := box12112_17_gram308_rightRows.map Grid.ofRows
private theorem box12112_17_gram308_right_eq : splitChild? row12112Orientation.signs box12112_17_gram308_run0 0 0 2 3 (71331312363068) true = box12112_17_gram308_right := by decide +kernel

private def box12112_17_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram308_left.bind (run row12112Orientation.signs 7 0x9562927165327132728353822130))).map Grid.toRows)
private def box12112_17_gram309_run0 : Option (Grid 12) := box12112_17_gram309_run0Rows.map Grid.ofRows
private theorem box12112_17_gram309_run0_eq : (box12112_17_gram308_left.bind (run row12112Orientation.signs 7 0x9562927165327132728353822130)) = box12112_17_gram309_run0 := by decide +kernel

private theorem box12112_17_gram309_run : box12112_17_gram308_left.bind (run row12112Orientation.signs 7 0x9562927165327132728353822130) = box12112_17_gram309_run0 :=
  box12112_17_gram309_run0_eq

private def box12112_17_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram309_run0 0 0 3 6 (-67120662441339) false).map Grid.toRows)
private def box12112_17_gram309_left : Option (Grid 12) := box12112_17_gram309_leftRows.map Grid.ofRows
private theorem box12112_17_gram309_left_eq : splitChild? row12112Orientation.signs box12112_17_gram309_run0 0 0 3 6 (-67120662441339) false = box12112_17_gram309_left := by decide +kernel

private def box12112_17_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram309_run0 0 0 3 6 (-67120662441339) true).map Grid.toRows)
private def box12112_17_gram309_right : Option (Grid 12) := box12112_17_gram309_rightRows.map Grid.ofRows
private theorem box12112_17_gram309_right_eq : splitChild? row12112Orientation.signs box12112_17_gram309_run0 0 0 3 6 (-67120662441339) true = box12112_17_gram309_right := by decide +kernel

private def box12112_17_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram309_left.bind (run row12112Orientation.signs 4 0x8296926393628632))).map Grid.toRows)
private def box12112_17_gram310_run0 : Option (Grid 12) := box12112_17_gram310_run0Rows.map Grid.ofRows
private theorem box12112_17_gram310_run0_eq : (box12112_17_gram309_left.bind (run row12112Orientation.signs 4 0x8296926393628632)) = box12112_17_gram310_run0 := by decide +kernel

private theorem box12112_17_gram310_run : box12112_17_gram309_left.bind (run row12112Orientation.signs 4 0x8296926393628632) = box12112_17_gram310_run0 :=
  box12112_17_gram310_run0_eq

def box12112_17_gram310 : Tree 12 := .close 4 0x8296926393628632
private theorem box12112_17_gram310_checked : box12112_17_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram309_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram310_run (by decide +kernel)

private def box12112_17_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram309_right.bind (run row12112Orientation.signs 13 0x9685958265829562865286326598829692858673956393626532))).map Grid.toRows)
private def box12112_17_gram311_run0 : Option (Grid 12) := box12112_17_gram311_run0Rows.map Grid.ofRows
private theorem box12112_17_gram311_run0_eq : (box12112_17_gram309_right.bind (run row12112Orientation.signs 13 0x9685958265829562865286326598829692858673956393626532)) = box12112_17_gram311_run0 := by decide +kernel

private theorem box12112_17_gram311_run : box12112_17_gram309_right.bind (run row12112Orientation.signs 13 0x9685958265829562865286326598829692858673956393626532) = box12112_17_gram311_run0 :=
  box12112_17_gram311_run0_eq

def box12112_17_gram311 : Tree 12 := .close 13 0x9685958265829562865286326598829692858673956393626532
private theorem box12112_17_gram311_checked : box12112_17_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram309_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram311_run (by decide +kernel)

def box12112_17_gram309 : Tree 12 := .split 7 0x9562927165327132728353822130 3 6 (-67120662441339) box12112_17_gram310 box12112_17_gram311
private theorem box12112_17_gram309_checked : box12112_17_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram308_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram309_run box12112_17_gram309_left_eq box12112_17_gram309_right_eq box12112_17_gram310_checked box12112_17_gram311_checked

private def box12112_17_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram308_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130))).map Grid.toRows)
private def box12112_17_gram312_run0 : Option (Grid 12) := box12112_17_gram312_run0Rows.map Grid.ofRows
private theorem box12112_17_gram312_run0_eq : (box12112_17_gram308_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130)) = box12112_17_gram312_run0 := by decide +kernel

private theorem box12112_17_gram312_run : box12112_17_gram308_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130) = box12112_17_gram312_run0 :=
  box12112_17_gram312_run0_eq

def box12112_17_gram312 : Tree 12 := .close 7 0x8296928595628632653292712130
private theorem box12112_17_gram312_checked : box12112_17_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram308_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram312_run (by decide +kernel)

def box12112_17_gram308 : Tree 12 := .split 2 0x72838632 2 3 (71331312363068) box12112_17_gram309 box12112_17_gram312
private theorem box12112_17_gram308_checked : box12112_17_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram307_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram308_run box12112_17_gram308_left_eq box12112_17_gram308_right_eq box12112_17_gram309_checked box12112_17_gram312_checked

private def box12112_17_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram307_right.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_17_gram313_run0 : Option (Grid 12) := box12112_17_gram313_run0Rows.map Grid.ofRows
private theorem box12112_17_gram313_run0_eq : (box12112_17_gram307_right.bind (run row12112Orientation.signs 1 0x7283)) = box12112_17_gram313_run0 := by decide +kernel

private theorem box12112_17_gram313_run : box12112_17_gram307_right.bind (run row12112Orientation.signs 1 0x7283) = box12112_17_gram313_run0 :=
  box12112_17_gram313_run0_eq

private def box12112_17_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram313_run0 0 0 2 3 (71331312363068) false).map Grid.toRows)
private def box12112_17_gram313_left : Option (Grid 12) := box12112_17_gram313_leftRows.map Grid.ofRows
private theorem box12112_17_gram313_left_eq : splitChild? row12112Orientation.signs box12112_17_gram313_run0 0 0 2 3 (71331312363068) false = box12112_17_gram313_left := by decide +kernel

private def box12112_17_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram313_run0 0 0 2 3 (71331312363068) true).map Grid.toRows)
private def box12112_17_gram313_right : Option (Grid 12) := box12112_17_gram313_rightRows.map Grid.ofRows
private theorem box12112_17_gram313_right_eq : splitChild? row12112Orientation.signs box12112_17_gram313_run0 0 0 2 3 (71331312363068) true = box12112_17_gram313_right := by decide +kernel

private def box12112_17_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram313_left.bind (run row12112Orientation.signs 20 0x40314310403143104031431040318632438161309283918293628652653281328032603292712130))).map Grid.toRows)
private def box12112_17_gram314_run0 : Option (Grid 12) := box12112_17_gram314_run0Rows.map Grid.ofRows
private theorem box12112_17_gram314_run0_eq : (box12112_17_gram313_left.bind (run row12112Orientation.signs 20 0x40314310403143104031431040318632438161309283918293628652653281328032603292712130)) = box12112_17_gram314_run0 := by decide +kernel

private theorem box12112_17_gram314_run : box12112_17_gram313_left.bind (run row12112Orientation.signs 20 0x40314310403143104031431040318632438161309283918293628652653281328032603292712130) = box12112_17_gram314_run0 :=
  box12112_17_gram314_run0_eq

private def box12112_17_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram314_run0 0 0 3 6 (-67120662441339) false).map Grid.toRows)
private def box12112_17_gram314_left : Option (Grid 12) := box12112_17_gram314_leftRows.map Grid.ofRows
private theorem box12112_17_gram314_left_eq : splitChild? row12112Orientation.signs box12112_17_gram314_run0 0 0 3 6 (-67120662441339) false = box12112_17_gram314_left := by decide +kernel

private def box12112_17_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram314_run0 0 0 3 6 (-67120662441339) true).map Grid.toRows)
private def box12112_17_gram314_right : Option (Grid 12) := box12112_17_gram314_rightRows.map Grid.ofRows
private theorem box12112_17_gram314_right_eq : splitChild? row12112Orientation.signs box12112_17_gram314_run0 0 0 3 6 (-67120662441339) true = box12112_17_gram314_right := by decide +kernel

private def box12112_17_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram314_left.bind (run row12112Orientation.signs 11 0x42818431842143214210429692869263936286326480))).map Grid.toRows)
private def box12112_17_gram315_run0 : Option (Grid 12) := box12112_17_gram315_run0Rows.map Grid.ofRows
private theorem box12112_17_gram315_run0_eq : (box12112_17_gram314_left.bind (run row12112Orientation.signs 11 0x42818431842143214210429692869263936286326480)) = box12112_17_gram315_run0 := by decide +kernel

private theorem box12112_17_gram315_run : box12112_17_gram314_left.bind (run row12112Orientation.signs 11 0x42818431842143214210429692869263936286326480) = box12112_17_gram315_run0 :=
  box12112_17_gram315_run0_eq

def box12112_17_gram315 : Tree 12 := .close 11 0x42818431842143214210429692869263936286326480
private theorem box12112_17_gram315_checked : box12112_17_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram314_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram315_run (by decide +kernel)

private def box12112_17_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram314_right.bind (run row12112Orientation.signs 8 0x61949184846164806194863261326480))).map Grid.toRows)
private def box12112_17_gram316_run0 : Option (Grid 12) := box12112_17_gram316_run0Rows.map Grid.ofRows
private theorem box12112_17_gram316_run0_eq : (box12112_17_gram314_right.bind (run row12112Orientation.signs 8 0x61949184846164806194863261326480)) = box12112_17_gram316_run0 := by decide +kernel

private theorem box12112_17_gram316_run : box12112_17_gram314_right.bind (run row12112Orientation.signs 8 0x61949184846164806194863261326480) = box12112_17_gram316_run0 :=
  box12112_17_gram316_run0_eq

def box12112_17_gram316 : Tree 12 := .close 8 0x61949184846164806194863261326480
private theorem box12112_17_gram316_checked : box12112_17_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram314_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram316_run (by decide +kernel)

def box12112_17_gram314 : Tree 12 := .split 20 0x40314310403143104031431040318632438161309283918293628652653281328032603292712130 3 6 (-67120662441339) box12112_17_gram315 box12112_17_gram316
private theorem box12112_17_gram314_checked : box12112_17_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram313_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram314_run box12112_17_gram314_left_eq box12112_17_gram314_right_eq box12112_17_gram315_checked box12112_17_gram316_checked

private def box12112_17_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram313_right.bind (run row12112Orientation.signs 8 0x95629271728371835382653281322130))).map Grid.toRows)
private def box12112_17_gram317_run0 : Option (Grid 12) := box12112_17_gram317_run0Rows.map Grid.ofRows
private theorem box12112_17_gram317_run0_eq : (box12112_17_gram313_right.bind (run row12112Orientation.signs 8 0x95629271728371835382653281322130)) = box12112_17_gram317_run0 := by decide +kernel

private theorem box12112_17_gram317_run : box12112_17_gram313_right.bind (run row12112Orientation.signs 8 0x95629271728371835382653281322130) = box12112_17_gram317_run0 :=
  box12112_17_gram317_run0_eq

private def box12112_17_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram317_run0 0 0 3 6 (-67120662441339) false).map Grid.toRows)
private def box12112_17_gram317_left : Option (Grid 12) := box12112_17_gram317_leftRows.map Grid.ofRows
private theorem box12112_17_gram317_left_eq : splitChild? row12112Orientation.signs box12112_17_gram317_run0 0 0 3 6 (-67120662441339) false = box12112_17_gram317_left := by decide +kernel

private def box12112_17_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram317_run0 0 0 3 6 (-67120662441339) true).map Grid.toRows)
private def box12112_17_gram317_right : Option (Grid 12) := box12112_17_gram317_rightRows.map Grid.ofRows
private theorem box12112_17_gram317_right_eq : splitChild? row12112Orientation.signs box12112_17_gram317_run0 0 0 3 6 (-67120662441339) true = box12112_17_gram317_right := by decide +kernel

private def box12112_17_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram317_left.bind (run row12112Orientation.signs 6 0x829692859563956286326532))).map Grid.toRows)
private def box12112_17_gram318_run0 : Option (Grid 12) := box12112_17_gram318_run0Rows.map Grid.ofRows
private theorem box12112_17_gram318_run0_eq : (box12112_17_gram317_left.bind (run row12112Orientation.signs 6 0x829692859563956286326532)) = box12112_17_gram318_run0 := by decide +kernel

private theorem box12112_17_gram318_run : box12112_17_gram317_left.bind (run row12112Orientation.signs 6 0x829692859563956286326532) = box12112_17_gram318_run0 :=
  box12112_17_gram318_run0_eq

def box12112_17_gram318 : Tree 12 := .close 6 0x829692859563956286326532
private theorem box12112_17_gram318_checked : box12112_17_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram317_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram318_run (by decide +kernel)

private def box12112_17_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram317_right.bind (run row12112Orientation.signs 24 0x928692769285768372839563869295829362865265985398829692859563958293629286928595639362863286526532))).map Grid.toRows)
private def box12112_17_gram319_run0 : Option (Grid 12) := box12112_17_gram319_run0Rows.map Grid.ofRows
private theorem box12112_17_gram319_run0_eq : (box12112_17_gram317_right.bind (run row12112Orientation.signs 24 0x928692769285768372839563869295829362865265985398829692859563958293629286928595639362863286526532)) = box12112_17_gram319_run0 := by decide +kernel

private theorem box12112_17_gram319_run : box12112_17_gram317_right.bind (run row12112Orientation.signs 24 0x928692769285768372839563869295829362865265985398829692859563958293629286928595639362863286526532) = box12112_17_gram319_run0 :=
  box12112_17_gram319_run0_eq

def box12112_17_gram319 : Tree 12 := .close 24 0x928692769285768372839563869295829362865265985398829692859563958293629286928595639362863286526532
private theorem box12112_17_gram319_checked : box12112_17_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram317_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram319_run (by decide +kernel)

def box12112_17_gram317 : Tree 12 := .split 8 0x95629271728371835382653281322130 3 6 (-67120662441339) box12112_17_gram318 box12112_17_gram319
private theorem box12112_17_gram317_checked : box12112_17_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram313_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram317_run box12112_17_gram317_left_eq box12112_17_gram317_right_eq box12112_17_gram318_checked box12112_17_gram319_checked

def box12112_17_gram313 : Tree 12 := .split 1 0x7283 2 3 (71331312363068) box12112_17_gram314 box12112_17_gram317
private theorem box12112_17_gram313_checked : box12112_17_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram307_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram313_run box12112_17_gram313_left_eq box12112_17_gram313_right_eq box12112_17_gram314_checked box12112_17_gram317_checked

def box12112_17_gram307 : Tree 12 := .split 1 0x7263 2 8 (-91901038730147) box12112_17_gram308 box12112_17_gram313
private theorem box12112_17_gram307_checked : box12112_17_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram306_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram307_run box12112_17_gram307_left_eq box12112_17_gram307_right_eq box12112_17_gram308_checked box12112_17_gram313_checked

private def box12112_17_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram306_right.bind (run row12112Orientation.signs 6 0x613051207263506365326032))).map Grid.toRows)
private def box12112_17_gram320_run0 : Option (Grid 12) := box12112_17_gram320_run0Rows.map Grid.ofRows
private theorem box12112_17_gram320_run0_eq : (box12112_17_gram306_right.bind (run row12112Orientation.signs 6 0x613051207263506365326032)) = box12112_17_gram320_run0 := by decide +kernel

private theorem box12112_17_gram320_run : box12112_17_gram306_right.bind (run row12112Orientation.signs 6 0x613051207263506365326032) = box12112_17_gram320_run0 :=
  box12112_17_gram320_run0_eq

private def box12112_17_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram320_run0 0 0 2 8 (-91901038730147) false).map Grid.toRows)
private def box12112_17_gram320_left : Option (Grid 12) := box12112_17_gram320_leftRows.map Grid.ofRows
private theorem box12112_17_gram320_left_eq : splitChild? row12112Orientation.signs box12112_17_gram320_run0 0 0 2 8 (-91901038730147) false = box12112_17_gram320_left := by decide +kernel

private def box12112_17_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram320_run0 0 0 2 8 (-91901038730147) true).map Grid.toRows)
private def box12112_17_gram320_right : Option (Grid 12) := box12112_17_gram320_rightRows.map Grid.ofRows
private theorem box12112_17_gram320_right_eq : splitChild? row12112Orientation.signs box12112_17_gram320_run0 0 0 2 8 (-91901038730147) true = box12112_17_gram320_right := by decide +kernel

private theorem box12112_17_gram321_run : box12112_17_gram320_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram320_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram320_left

private def box12112_17_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram320_left 0 0 2 3 (71331312363068) false).map Grid.toRows)
private def box12112_17_gram321_left : Option (Grid 12) := box12112_17_gram321_leftRows.map Grid.ofRows
private theorem box12112_17_gram321_left_eq : splitChild? row12112Orientation.signs box12112_17_gram320_left 0 0 2 3 (71331312363068) false = box12112_17_gram321_left := by decide +kernel

private def box12112_17_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram320_left 0 0 2 3 (71331312363068) true).map Grid.toRows)
private def box12112_17_gram321_right : Option (Grid 12) := box12112_17_gram321_rightRows.map Grid.ofRows
private theorem box12112_17_gram321_right_eq : splitChild? row12112Orientation.signs box12112_17_gram320_left 0 0 2 3 (71331312363068) true = box12112_17_gram321_right := by decide +kernel

private def box12112_17_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram321_left.bind (run row12112Orientation.signs 8 0x92718673813271327283815251322130))).map Grid.toRows)
private def box12112_17_gram322_run0 : Option (Grid 12) := box12112_17_gram322_run0Rows.map Grid.ofRows
private theorem box12112_17_gram322_run0_eq : (box12112_17_gram321_left.bind (run row12112Orientation.signs 8 0x92718673813271327283815251322130)) = box12112_17_gram322_run0 := by decide +kernel

private theorem box12112_17_gram322_run : box12112_17_gram321_left.bind (run row12112Orientation.signs 8 0x92718673813271327283815251322130) = box12112_17_gram322_run0 :=
  box12112_17_gram322_run0_eq

private def box12112_17_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram322_run0 0 0 3 6 (-43274273855057) false).map Grid.toRows)
private def box12112_17_gram322_left : Option (Grid 12) := box12112_17_gram322_leftRows.map Grid.ofRows
private theorem box12112_17_gram322_left_eq : splitChild? row12112Orientation.signs box12112_17_gram322_run0 0 0 3 6 (-43274273855057) false = box12112_17_gram322_left := by decide +kernel

private def box12112_17_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram322_run0 0 0 3 6 (-43274273855057) true).map Grid.toRows)
private def box12112_17_gram322_right : Option (Grid 12) := box12112_17_gram322_rightRows.map Grid.ofRows
private theorem box12112_17_gram322_right_eq : splitChild? row12112Orientation.signs box12112_17_gram322_run0 0 0 3 6 (-43274273855057) true = box12112_17_gram322_right := by decide +kernel

private def box12112_17_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram322_left.bind (run row12112Orientation.signs 4 0x9562936265326132))).map Grid.toRows)
private def box12112_17_gram323_run0 : Option (Grid 12) := box12112_17_gram323_run0Rows.map Grid.ofRows
private theorem box12112_17_gram323_run0_eq : (box12112_17_gram322_left.bind (run row12112Orientation.signs 4 0x9562936265326132)) = box12112_17_gram323_run0 := by decide +kernel

private theorem box12112_17_gram323_run : box12112_17_gram322_left.bind (run row12112Orientation.signs 4 0x9562936265326132) = box12112_17_gram323_run0 :=
  box12112_17_gram323_run0_eq

private def box12112_17_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram323_run0 0 0 2 8 (-103422215487223) false).map Grid.toRows)
private def box12112_17_gram323_left : Option (Grid 12) := box12112_17_gram323_leftRows.map Grid.ofRows
private theorem box12112_17_gram323_left_eq : splitChild? row12112Orientation.signs box12112_17_gram323_run0 0 0 2 8 (-103422215487223) false = box12112_17_gram323_left := by decide +kernel

private def box12112_17_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram323_run0 0 0 2 8 (-103422215487223) true).map Grid.toRows)
private def box12112_17_gram323_right : Option (Grid 12) := box12112_17_gram323_rightRows.map Grid.ofRows
private theorem box12112_17_gram323_right_eq : splitChild? row12112Orientation.signs box12112_17_gram323_run0 0 0 2 8 (-103422215487223) true = box12112_17_gram323_right := by decide +kernel

private def box12112_17_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram323_left.bind (run row12112Orientation.signs 6 0x829692859563658253828632))).map Grid.toRows)
private def box12112_17_gram324_run0 : Option (Grid 12) := box12112_17_gram324_run0Rows.map Grid.ofRows
private theorem box12112_17_gram324_run0_eq : (box12112_17_gram323_left.bind (run row12112Orientation.signs 6 0x829692859563658253828632)) = box12112_17_gram324_run0 := by decide +kernel

private theorem box12112_17_gram324_run : box12112_17_gram323_left.bind (run row12112Orientation.signs 6 0x829692859563658253828632) = box12112_17_gram324_run0 :=
  box12112_17_gram324_run0_eq

def box12112_17_gram324 : Tree 12 := .close 6 0x829692859563658253828632
private theorem box12112_17_gram324_checked : box12112_17_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram323_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram324_run (by decide +kernel)

private def box12112_17_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram323_right.bind (run row12112Orientation.signs 19 0x6194648284914251549695638692918293629286928542859563958265825382518286328132))).map Grid.toRows)
private def box12112_17_gram325_run0 : Option (Grid 12) := box12112_17_gram325_run0Rows.map Grid.ofRows
private theorem box12112_17_gram325_run0_eq : (box12112_17_gram323_right.bind (run row12112Orientation.signs 19 0x6194648284914251549695638692918293629286928542859563958265825382518286328132)) = box12112_17_gram325_run0 := by decide +kernel

private theorem box12112_17_gram325_run : box12112_17_gram323_right.bind (run row12112Orientation.signs 19 0x6194648284914251549695638692918293629286928542859563958265825382518286328132) = box12112_17_gram325_run0 :=
  box12112_17_gram325_run0_eq

def box12112_17_gram325 : Tree 12 := .close 19 0x6194648284914251549695638692918293629286928542859563958265825382518286328132
private theorem box12112_17_gram325_checked : box12112_17_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram323_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram325_run (by decide +kernel)

def box12112_17_gram323 : Tree 12 := .split 4 0x9562936265326132 2 8 (-103422215487223) box12112_17_gram324 box12112_17_gram325
private theorem box12112_17_gram323_checked : box12112_17_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram322_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram323_run box12112_17_gram323_left_eq box12112_17_gram323_right_eq box12112_17_gram324_checked box12112_17_gram325_checked

private def box12112_17_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram322_right.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b376768380638632b16586737632653261326032))).map Grid.toRows)
private def box12112_17_gram326_run0 : Option (Grid 12) := box12112_17_gram326_run0Rows.map Grid.ofRows
private theorem box12112_17_gram326_run0_eq : (box12112_17_gram322_right.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b376768380638632b16586737632653261326032)) = box12112_17_gram326_run0 := by decide +kernel

private theorem box12112_17_gram326_run : box12112_17_gram322_right.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b376768380638632b16586737632653261326032) = box12112_17_gram326_run0 :=
  box12112_17_gram326_run0_eq

private def box12112_17_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram326_run0 0 0 2 8 (-103422215487223) false).map Grid.toRows)
private def box12112_17_gram326_left : Option (Grid 12) := box12112_17_gram326_leftRows.map Grid.ofRows
private theorem box12112_17_gram326_left_eq : splitChild? row12112Orientation.signs box12112_17_gram326_run0 0 0 2 8 (-103422215487223) false = box12112_17_gram326_left := by decide +kernel

private def box12112_17_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram326_run0 0 0 2 8 (-103422215487223) true).map Grid.toRows)
private def box12112_17_gram326_right : Option (Grid 12) := box12112_17_gram326_rightRows.map Grid.ofRows
private theorem box12112_17_gram326_right_eq : splitChild? row12112Orientation.signs box12112_17_gram326_run0 0 0 2 8 (-103422215487223) true = box12112_17_gram326_right := by decide +kernel

private def box12112_17_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram326_left.bind (run row12112Orientation.signs 8 0x61946480849191829286863281328032))).map Grid.toRows)
private def box12112_17_gram327_run0 : Option (Grid 12) := box12112_17_gram327_run0Rows.map Grid.ofRows
private theorem box12112_17_gram327_run0_eq : (box12112_17_gram326_left.bind (run row12112Orientation.signs 8 0x61946480849191829286863281328032)) = box12112_17_gram327_run0 := by decide +kernel

private theorem box12112_17_gram327_run : box12112_17_gram326_left.bind (run row12112Orientation.signs 8 0x61946480849191829286863281328032) = box12112_17_gram327_run0 :=
  box12112_17_gram327_run0_eq

def box12112_17_gram327 : Tree 12 := .close 8 0x61946480849191829286863281328032
private theorem box12112_17_gram327_checked : box12112_17_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram326_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram327_run (by decide +kernel)

private def box12112_17_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram326_right.bind (run row12112Orientation.signs 31 0xb762763272b1b271b1a5b563b263a182b372b172a251a821a194b2639182b3727132a2519286a19476837283b2636582538291825182b372863281327281))).map Grid.toRows)
private def box12112_17_gram328_run0 : Option (Grid 12) := box12112_17_gram328_run0Rows.map Grid.ofRows
private theorem box12112_17_gram328_run0_eq : (box12112_17_gram326_right.bind (run row12112Orientation.signs 31 0xb762763272b1b271b1a5b563b263a182b372b172a251a821a194b2639182b3727132a2519286a19476837283b2636582538291825182b372863281327281)) = box12112_17_gram328_run0 := by decide +kernel

private theorem box12112_17_gram328_run : box12112_17_gram326_right.bind (run row12112Orientation.signs 31 0xb762763272b1b271b1a5b563b263a182b372b172a251a821a194b2639182b3727132a2519286a19476837283b2636582538291825182b372863281327281) = box12112_17_gram328_run0 :=
  box12112_17_gram328_run0_eq

def box12112_17_gram328 : Tree 12 := .close 31 0xb762763272b1b271b1a5b563b263a182b372b172a251a821a194b2639182b3727132a2519286a19476837283b2636582538291825182b372863281327281
private theorem box12112_17_gram328_checked : box12112_17_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram326_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram328_run (by decide +kernel)

def box12112_17_gram326 : Tree 12 := .split 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b376768380638632b16586737632653261326032 2 8 (-103422215487223) box12112_17_gram327 box12112_17_gram328
private theorem box12112_17_gram326_checked : box12112_17_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram322_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram326_run box12112_17_gram326_left_eq box12112_17_gram326_right_eq box12112_17_gram327_checked box12112_17_gram328_checked

def box12112_17_gram322 : Tree 12 := .split 8 0x92718673813271327283815251322130 3 6 (-43274273855057) box12112_17_gram323 box12112_17_gram326
private theorem box12112_17_gram322_checked : box12112_17_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram321_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram322_run box12112_17_gram322_left_eq box12112_17_gram322_right_eq box12112_17_gram323_checked box12112_17_gram326_checked

private def box12112_17_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram321_right.bind (run row12112Orientation.signs 8 0x92719183936292717283863281322130))).map Grid.toRows)
private def box12112_17_gram329_run0 : Option (Grid 12) := box12112_17_gram329_run0Rows.map Grid.ofRows
private theorem box12112_17_gram329_run0_eq : (box12112_17_gram321_right.bind (run row12112Orientation.signs 8 0x92719183936292717283863281322130)) = box12112_17_gram329_run0 := by decide +kernel

private theorem box12112_17_gram329_run : box12112_17_gram321_right.bind (run row12112Orientation.signs 8 0x92719183936292717283863281322130) = box12112_17_gram329_run0 :=
  box12112_17_gram329_run0_eq

private def box12112_17_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram329_run0 0 0 3 6 (-43274273855057) false).map Grid.toRows)
private def box12112_17_gram329_left : Option (Grid 12) := box12112_17_gram329_leftRows.map Grid.ofRows
private theorem box12112_17_gram329_left_eq : splitChild? row12112Orientation.signs box12112_17_gram329_run0 0 0 3 6 (-43274273855057) false = box12112_17_gram329_left := by decide +kernel

private def box12112_17_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram329_run0 0 0 3 6 (-43274273855057) true).map Grid.toRows)
private def box12112_17_gram329_right : Option (Grid 12) := box12112_17_gram329_rightRows.map Grid.ofRows
private theorem box12112_17_gram329_right_eq : splitChild? row12112Orientation.signs box12112_17_gram329_run0 0 0 3 6 (-43274273855057) true = box12112_17_gram329_right := by decide +kernel

private def box12112_17_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram329_left.bind (run row12112Orientation.signs 13 0x9276768372838652659882969286928586737263956286326532))).map Grid.toRows)
private def box12112_17_gram330_run0 : Option (Grid 12) := box12112_17_gram330_run0Rows.map Grid.ofRows
private theorem box12112_17_gram330_run0_eq : (box12112_17_gram329_left.bind (run row12112Orientation.signs 13 0x9276768372838652659882969286928586737263956286326532)) = box12112_17_gram330_run0 := by decide +kernel

private theorem box12112_17_gram330_run : box12112_17_gram329_left.bind (run row12112Orientation.signs 13 0x9276768372838652659882969286928586737263956286326532) = box12112_17_gram330_run0 :=
  box12112_17_gram330_run0_eq

def box12112_17_gram330 : Tree 12 := .close 13 0x9276768372838652659882969286928586737263956286326532
private theorem box12112_17_gram330_checked : box12112_17_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram329_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram330_run (by decide +kernel)

private def box12112_17_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram329_right.bind (run row12112Orientation.signs 5 0x70639021768386736032))).map Grid.toRows)
private def box12112_17_gram331_run0 : Option (Grid 12) := box12112_17_gram331_run0Rows.map Grid.ofRows
private theorem box12112_17_gram331_run0_eq : (box12112_17_gram329_right.bind (run row12112Orientation.signs 5 0x70639021768386736032)) = box12112_17_gram331_run0 := by decide +kernel

private theorem box12112_17_gram331_run : box12112_17_gram329_right.bind (run row12112Orientation.signs 5 0x70639021768386736032) = box12112_17_gram331_run0 :=
  box12112_17_gram331_run0_eq

private def box12112_17_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram331_run0 0 0 2 8 (-103422215487223) false).map Grid.toRows)
private def box12112_17_gram331_left : Option (Grid 12) := box12112_17_gram331_leftRows.map Grid.ofRows
private theorem box12112_17_gram331_left_eq : splitChild? row12112Orientation.signs box12112_17_gram331_run0 0 0 2 8 (-103422215487223) false = box12112_17_gram331_left := by decide +kernel

private def box12112_17_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram331_run0 0 0 2 8 (-103422215487223) true).map Grid.toRows)
private def box12112_17_gram331_right : Option (Grid 12) := box12112_17_gram331_rightRows.map Grid.ofRows
private theorem box12112_17_gram331_right_eq : splitChild? row12112Orientation.signs box12112_17_gram331_run0 0 0 2 8 (-103422215487223) true = box12112_17_gram331_right := by decide +kernel

private def box12112_17_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram331_left.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_17_gram332_run0 : Option (Grid 12) := box12112_17_gram332_run0Rows.map Grid.ofRows
private theorem box12112_17_gram332_run0_eq : (box12112_17_gram331_left.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_17_gram332_run0 := by decide +kernel

private theorem box12112_17_gram332_run : box12112_17_gram331_left.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_17_gram332_run0 :=
  box12112_17_gram332_run0_eq

def box12112_17_gram332 : Tree 12 := .close 3 0x829692868632
private theorem box12112_17_gram332_checked : box12112_17_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram331_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram332_run (by decide +kernel)

private def box12112_17_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram331_right.bind (run row12112Orientation.signs 22 0x9286928586929562863282969286927186908673907391829362763265328132713290718130928672838032))).map Grid.toRows)
private def box12112_17_gram333_run0 : Option (Grid 12) := box12112_17_gram333_run0Rows.map Grid.ofRows
private theorem box12112_17_gram333_run0_eq : (box12112_17_gram331_right.bind (run row12112Orientation.signs 22 0x9286928586929562863282969286927186908673907391829362763265328132713290718130928672838032)) = box12112_17_gram333_run0 := by decide +kernel

private theorem box12112_17_gram333_run : box12112_17_gram331_right.bind (run row12112Orientation.signs 22 0x9286928586929562863282969286927186908673907391829362763265328132713290718130928672838032) = box12112_17_gram333_run0 :=
  box12112_17_gram333_run0_eq

def box12112_17_gram333 : Tree 12 := .close 22 0x9286928586929562863282969286927186908673907391829362763265328132713290718130928672838032
private theorem box12112_17_gram333_checked : box12112_17_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram331_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram333_run (by decide +kernel)

def box12112_17_gram331 : Tree 12 := .split 5 0x70639021768386736032 2 8 (-103422215487223) box12112_17_gram332 box12112_17_gram333
private theorem box12112_17_gram331_checked : box12112_17_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram329_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram331_run box12112_17_gram331_left_eq box12112_17_gram331_right_eq box12112_17_gram332_checked box12112_17_gram333_checked

def box12112_17_gram329 : Tree 12 := .split 8 0x92719183936292717283863281322130 3 6 (-43274273855057) box12112_17_gram330 box12112_17_gram331
private theorem box12112_17_gram329_checked : box12112_17_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram321_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram329_run box12112_17_gram329_left_eq box12112_17_gram329_right_eq box12112_17_gram330_checked box12112_17_gram331_checked

def box12112_17_gram321 : Tree 12 := .split 0 0x0 2 3 (71331312363068) box12112_17_gram322 box12112_17_gram329
private theorem box12112_17_gram321_checked : box12112_17_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram320_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram321_run box12112_17_gram321_left_eq box12112_17_gram321_right_eq box12112_17_gram322_checked box12112_17_gram329_checked

private theorem box12112_17_gram334_run : box12112_17_gram320_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram320_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram320_right

private def box12112_17_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram320_right 0 0 2 3 (71331312363068) false).map Grid.toRows)
private def box12112_17_gram334_left : Option (Grid 12) := box12112_17_gram334_leftRows.map Grid.ofRows
private theorem box12112_17_gram334_left_eq : splitChild? row12112Orientation.signs box12112_17_gram320_right 0 0 2 3 (71331312363068) false = box12112_17_gram334_left := by decide +kernel

private def box12112_17_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram320_right 0 0 2 3 (71331312363068) true).map Grid.toRows)
private def box12112_17_gram334_right : Option (Grid 12) := box12112_17_gram334_rightRows.map Grid.ofRows
private theorem box12112_17_gram334_right_eq : splitChild? row12112Orientation.signs box12112_17_gram320_right 0 0 2 3 (71331312363068) true = box12112_17_gram334_right := by decide +kernel

private def box12112_17_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram334_left.bind (run row12112Orientation.signs 12 0x403143104031863243819182865265328132803260322130))).map Grid.toRows)
private def box12112_17_gram335_run0 : Option (Grid 12) := box12112_17_gram335_run0Rows.map Grid.ofRows
private theorem box12112_17_gram335_run0_eq : (box12112_17_gram334_left.bind (run row12112Orientation.signs 12 0x403143104031863243819182865265328132803260322130)) = box12112_17_gram335_run0 := by decide +kernel

private theorem box12112_17_gram335_run : box12112_17_gram334_left.bind (run row12112Orientation.signs 12 0x403143104031863243819182865265328132803260322130) = box12112_17_gram335_run0 :=
  box12112_17_gram335_run0_eq

private def box12112_17_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram335_run0 0 0 3 6 (-43274273855057) false).map Grid.toRows)
private def box12112_17_gram335_left : Option (Grid 12) := box12112_17_gram335_leftRows.map Grid.ofRows
private theorem box12112_17_gram335_left_eq : splitChild? row12112Orientation.signs box12112_17_gram335_run0 0 0 3 6 (-43274273855057) false = box12112_17_gram335_left := by decide +kernel

private def box12112_17_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram335_run0 0 0 3 6 (-43274273855057) true).map Grid.toRows)
private def box12112_17_gram335_right : Option (Grid 12) := box12112_17_gram335_rightRows.map Grid.ofRows
private theorem box12112_17_gram335_right_eq : splitChild? row12112Orientation.signs box12112_17_gram335_run0 0 0 3 6 (-43274273855057) true = box12112_17_gram335_right := by decide +kernel

private def box12112_17_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram335_left.bind (run row12112Orientation.signs 8 0x61949184846164806194613260326480))).map Grid.toRows)
private def box12112_17_gram336_run0 : Option (Grid 12) := box12112_17_gram336_run0Rows.map Grid.ofRows
private theorem box12112_17_gram336_run0_eq : (box12112_17_gram335_left.bind (run row12112Orientation.signs 8 0x61949184846164806194613260326480)) = box12112_17_gram336_run0 := by decide +kernel

private theorem box12112_17_gram336_run : box12112_17_gram335_left.bind (run row12112Orientation.signs 8 0x61949184846164806194613260326480) = box12112_17_gram336_run0 :=
  box12112_17_gram336_run0_eq

def box12112_17_gram336 : Tree 12 := .close 8 0x61949184846164806194613260326480
private theorem box12112_17_gram336_checked : box12112_17_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram335_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram336_run (by decide +kernel)

private def box12112_17_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram335_right.bind (run row12112Orientation.signs 8 0x61949184846164808063863261326032))).map Grid.toRows)
private def box12112_17_gram337_run0 : Option (Grid 12) := box12112_17_gram337_run0Rows.map Grid.ofRows
private theorem box12112_17_gram337_run0_eq : (box12112_17_gram335_right.bind (run row12112Orientation.signs 8 0x61949184846164808063863261326032)) = box12112_17_gram337_run0 := by decide +kernel

private theorem box12112_17_gram337_run : box12112_17_gram335_right.bind (run row12112Orientation.signs 8 0x61949184846164808063863261326032) = box12112_17_gram337_run0 :=
  box12112_17_gram337_run0_eq

def box12112_17_gram337 : Tree 12 := .close 8 0x61949184846164808063863261326032
private theorem box12112_17_gram337_checked : box12112_17_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram335_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram337_run (by decide +kernel)

def box12112_17_gram335 : Tree 12 := .split 12 0x403143104031863243819182865265328132803260322130 3 6 (-43274273855057) box12112_17_gram336 box12112_17_gram337
private theorem box12112_17_gram335_checked : box12112_17_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram334_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram335_run box12112_17_gram335_left_eq box12112_17_gram335_right_eq box12112_17_gram336_checked box12112_17_gram337_checked

private def box12112_17_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram334_right.bind (run row12112Orientation.signs 9 0x865265327132703242107283538281322130))).map Grid.toRows)
private def box12112_17_gram338_run0 : Option (Grid 12) := box12112_17_gram338_run0Rows.map Grid.ofRows
private theorem box12112_17_gram338_run0_eq : (box12112_17_gram334_right.bind (run row12112Orientation.signs 9 0x865265327132703242107283538281322130)) = box12112_17_gram338_run0 := by decide +kernel

private theorem box12112_17_gram338_run : box12112_17_gram334_right.bind (run row12112Orientation.signs 9 0x865265327132703242107283538281322130) = box12112_17_gram338_run0 :=
  box12112_17_gram338_run0_eq

private def box12112_17_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram338_run0 0 0 3 6 (-43274273855057) false).map Grid.toRows)
private def box12112_17_gram338_left : Option (Grid 12) := box12112_17_gram338_leftRows.map Grid.ofRows
private theorem box12112_17_gram338_left_eq : splitChild? row12112Orientation.signs box12112_17_gram338_run0 0 0 3 6 (-43274273855057) false = box12112_17_gram338_left := by decide +kernel

private def box12112_17_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram338_run0 0 0 3 6 (-43274273855057) true).map Grid.toRows)
private def box12112_17_gram338_right : Option (Grid 12) := box12112_17_gram338_rightRows.map Grid.ofRows
private theorem box12112_17_gram338_right_eq : splitChild? row12112Orientation.signs box12112_17_gram338_run0 0 0 3 6 (-43274273855057) true = box12112_17_gram338_right := by decide +kernel

private def box12112_17_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram338_left.bind (run row12112Orientation.signs 7 0x9562936292719182928686326532))).map Grid.toRows)
private def box12112_17_gram339_run0 : Option (Grid 12) := box12112_17_gram339_run0Rows.map Grid.ofRows
private theorem box12112_17_gram339_run0_eq : (box12112_17_gram338_left.bind (run row12112Orientation.signs 7 0x9562936292719182928686326532)) = box12112_17_gram339_run0 := by decide +kernel

private theorem box12112_17_gram339_run : box12112_17_gram338_left.bind (run row12112Orientation.signs 7 0x9562936292719182928686326532) = box12112_17_gram339_run0 :=
  box12112_17_gram339_run0_eq

private def box12112_17_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram339_run0 0 0 2 8 (-80379861973071) false).map Grid.toRows)
private def box12112_17_gram339_left : Option (Grid 12) := box12112_17_gram339_leftRows.map Grid.ofRows
private theorem box12112_17_gram339_left_eq : splitChild? row12112Orientation.signs box12112_17_gram339_run0 0 0 2 8 (-80379861973071) false = box12112_17_gram339_left := by decide +kernel

private def box12112_17_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram339_run0 0 0 2 8 (-80379861973071) true).map Grid.toRows)
private def box12112_17_gram339_right : Option (Grid 12) := box12112_17_gram339_rightRows.map Grid.ofRows
private theorem box12112_17_gram339_right_eq : splitChild? row12112Orientation.signs box12112_17_gram339_run0 0 0 2 8 (-80379861973071) true = box12112_17_gram339_right := by decide +kernel

private def box12112_17_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram339_left.bind (run row12112Orientation.signs 16 0x8296928595639362927165989586928672837183956365825382918286328132))).map Grid.toRows)
private def box12112_17_gram340_run0 : Option (Grid 12) := box12112_17_gram340_run0Rows.map Grid.ofRows
private theorem box12112_17_gram340_run0_eq : (box12112_17_gram339_left.bind (run row12112Orientation.signs 16 0x8296928595639362927165989586928672837183956365825382918286328132)) = box12112_17_gram340_run0 := by decide +kernel

private theorem box12112_17_gram340_run : box12112_17_gram339_left.bind (run row12112Orientation.signs 16 0x8296928595639362927165989586928672837183956365825382918286328132) = box12112_17_gram340_run0 :=
  box12112_17_gram340_run0_eq

def box12112_17_gram340 : Tree 12 := .close 16 0x8296928595639362927165989586928672837183956365825382918286328132
private theorem box12112_17_gram340_checked : box12112_17_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram339_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram340_run (by decide +kernel)

private def box12112_17_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram339_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132))).map Grid.toRows)
private def box12112_17_gram341_run0 : Option (Grid 12) := box12112_17_gram341_run0Rows.map Grid.ofRows
private theorem box12112_17_gram341_run0_eq : (box12112_17_gram339_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132)) = box12112_17_gram341_run0 := by decide +kernel

private theorem box12112_17_gram341_run : box12112_17_gram339_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132) = box12112_17_gram341_run0 :=
  box12112_17_gram341_run0_eq

def box12112_17_gram341 : Tree 12 := .close 7 0x9184918284219286428586328132
private theorem box12112_17_gram341_checked : box12112_17_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram339_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram341_run (by decide +kernel)

def box12112_17_gram339 : Tree 12 := .split 7 0x9562936292719182928686326532 2 8 (-80379861973071) box12112_17_gram340 box12112_17_gram341
private theorem box12112_17_gram339_checked : box12112_17_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram338_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram339_run box12112_17_gram339_left_eq box12112_17_gram339_right_eq box12112_17_gram340_checked box12112_17_gram341_checked

private def box12112_17_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram338_right.bind (run row12112Orientation.signs 3 0x927161326032))).map Grid.toRows)
private def box12112_17_gram342_run0 : Option (Grid 12) := box12112_17_gram342_run0Rows.map Grid.ofRows
private theorem box12112_17_gram342_run0_eq : (box12112_17_gram338_right.bind (run row12112Orientation.signs 3 0x927161326032)) = box12112_17_gram342_run0 := by decide +kernel

private theorem box12112_17_gram342_run : box12112_17_gram338_right.bind (run row12112Orientation.signs 3 0x927161326032) = box12112_17_gram342_run0 :=
  box12112_17_gram342_run0_eq

private def box12112_17_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram342_run0 0 0 2 8 (-80379861973071) false).map Grid.toRows)
private def box12112_17_gram342_left : Option (Grid 12) := box12112_17_gram342_leftRows.map Grid.ofRows
private theorem box12112_17_gram342_left_eq : splitChild? row12112Orientation.signs box12112_17_gram342_run0 0 0 2 8 (-80379861973071) false = box12112_17_gram342_left := by decide +kernel

private def box12112_17_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram342_run0 0 0 2 8 (-80379861973071) true).map Grid.toRows)
private def box12112_17_gram342_right : Option (Grid 12) := box12112_17_gram342_rightRows.map Grid.ofRows
private theorem box12112_17_gram342_right_eq : splitChild? row12112Orientation.signs box12112_17_gram342_run0 0 0 2 8 (-80379861973071) true = box12112_17_gram342_right := by decide +kernel

private def box12112_17_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram342_left.bind (run row12112Orientation.signs 17 0x61946483849143918690918290829362906290719021928671839182863281328032))).map Grid.toRows)
private def box12112_17_gram343_run0 : Option (Grid 12) := box12112_17_gram343_run0Rows.map Grid.ofRows
private theorem box12112_17_gram343_run0_eq : (box12112_17_gram342_left.bind (run row12112Orientation.signs 17 0x61946483849143918690918290829362906290719021928671839182863281328032)) = box12112_17_gram343_run0 := by decide +kernel

private theorem box12112_17_gram343_run : box12112_17_gram342_left.bind (run row12112Orientation.signs 17 0x61946483849143918690918290829362906290719021928671839182863281328032) = box12112_17_gram343_run0 :=
  box12112_17_gram343_run0_eq

def box12112_17_gram343 : Tree 12 := .close 17 0x61946483849143918690918290829362906290719021928671839182863281328032
private theorem box12112_17_gram343_checked : box12112_17_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram342_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram343_run (by decide +kernel)

private def box12112_17_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram342_right.bind (run row12112Orientation.signs 9 0x619491849182842164804285806386328132))).map Grid.toRows)
private def box12112_17_gram344_run0 : Option (Grid 12) := box12112_17_gram344_run0Rows.map Grid.ofRows
private theorem box12112_17_gram344_run0_eq : (box12112_17_gram342_right.bind (run row12112Orientation.signs 9 0x619491849182842164804285806386328132)) = box12112_17_gram344_run0 := by decide +kernel

private theorem box12112_17_gram344_run : box12112_17_gram342_right.bind (run row12112Orientation.signs 9 0x619491849182842164804285806386328132) = box12112_17_gram344_run0 :=
  box12112_17_gram344_run0_eq

def box12112_17_gram344 : Tree 12 := .close 9 0x619491849182842164804285806386328132
private theorem box12112_17_gram344_checked : box12112_17_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram342_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram344_run (by decide +kernel)

def box12112_17_gram342 : Tree 12 := .split 3 0x927161326032 2 8 (-80379861973071) box12112_17_gram343 box12112_17_gram344
private theorem box12112_17_gram342_checked : box12112_17_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram338_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram342_run box12112_17_gram342_left_eq box12112_17_gram342_right_eq box12112_17_gram343_checked box12112_17_gram344_checked

def box12112_17_gram338 : Tree 12 := .split 9 0x865265327132703242107283538281322130 3 6 (-43274273855057) box12112_17_gram339 box12112_17_gram342
private theorem box12112_17_gram338_checked : box12112_17_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram334_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram338_run box12112_17_gram338_left_eq box12112_17_gram338_right_eq box12112_17_gram339_checked box12112_17_gram342_checked

def box12112_17_gram334 : Tree 12 := .split 0 0x0 2 3 (71331312363068) box12112_17_gram335 box12112_17_gram338
private theorem box12112_17_gram334_checked : box12112_17_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram320_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram334_run box12112_17_gram334_left_eq box12112_17_gram334_right_eq box12112_17_gram335_checked box12112_17_gram338_checked

def box12112_17_gram320 : Tree 12 := .split 6 0x613051207263506365326032 2 8 (-91901038730147) box12112_17_gram321 box12112_17_gram334
private theorem box12112_17_gram320_checked : box12112_17_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram306_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram320_run box12112_17_gram320_left_eq box12112_17_gram320_right_eq box12112_17_gram321_checked box12112_17_gram334_checked

def box12112_17_gram306 : Tree 12 := .split 0 0x0 3 6 (-55197468148198) box12112_17_gram307 box12112_17_gram320
theorem box12112_17_gram306_checked : box12112_17_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram284_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram306_run box12112_17_gram306_left_eq box12112_17_gram306_right_eq box12112_17_gram307_checked box12112_17_gram320_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
