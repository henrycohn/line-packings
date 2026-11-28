module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_27_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram628_right.bind (run row12112Orientation.signs 13 0x7283917251322130321072836130213032104253603272302130))).map Grid.toRows)
private def box12112_27_gram886_run0 : Option (Grid 12) := box12112_27_gram886_run0Rows.map Grid.ofRows
private theorem box12112_27_gram886_run0_eq : (box12112_27_gram628_right.bind (run row12112Orientation.signs 13 0x7283917251322130321072836130213032104253603272302130)) = box12112_27_gram886_run0 := by decide +kernel

private theorem box12112_27_gram886_run : box12112_27_gram628_right.bind (run row12112Orientation.signs 13 0x7283917251322130321072836130213032104253603272302130) = box12112_27_gram886_run0 :=
  box12112_27_gram886_run0_eq

private def box12112_27_gram886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram886_run0 0 0 3 6 (67638120694270) false).map Grid.toRows)
private def box12112_27_gram886_left : Option (Grid 12) := box12112_27_gram886_leftRows.map Grid.ofRows
private theorem box12112_27_gram886_left_eq : splitChild? row12112Orientation.signs box12112_27_gram886_run0 0 0 3 6 (67638120694270) false = box12112_27_gram886_left := by decide +kernel

private def box12112_27_gram886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram886_run0 0 0 3 6 (67638120694270) true).map Grid.toRows)
private def box12112_27_gram886_right : Option (Grid 12) := box12112_27_gram886_rightRows.map Grid.ofRows
private theorem box12112_27_gram886_right_eq : splitChild? row12112Orientation.signs box12112_27_gram886_run0 0 0 3 6 (67638120694270) true = box12112_27_gram886_right := by decide +kernel

private theorem box12112_27_gram887_run : box12112_27_gram886_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram886_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram886_left

private def box12112_27_gram887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram886_left 0 0 3 6 (44084476504053) false).map Grid.toRows)
private def box12112_27_gram887_left : Option (Grid 12) := box12112_27_gram887_leftRows.map Grid.ofRows
private theorem box12112_27_gram887_left_eq : splitChild? row12112Orientation.signs box12112_27_gram886_left 0 0 3 6 (44084476504053) false = box12112_27_gram887_left := by decide +kernel

private def box12112_27_gram887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram886_left 0 0 3 6 (44084476504053) true).map Grid.toRows)
private def box12112_27_gram887_right : Option (Grid 12) := box12112_27_gram887_rightRows.map Grid.ofRows
private theorem box12112_27_gram887_right_eq : splitChild? row12112Orientation.signs box12112_27_gram886_left 0 0 3 6 (44084476504053) true = box12112_27_gram887_right := by decide +kernel

private def box12112_27_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram887_left.bind (run row12112Orientation.signs 2 0x86736032))).map Grid.toRows)
private def box12112_27_gram888_run0 : Option (Grid 12) := box12112_27_gram888_run0Rows.map Grid.ofRows
private theorem box12112_27_gram888_run0_eq : (box12112_27_gram887_left.bind (run row12112Orientation.signs 2 0x86736032)) = box12112_27_gram888_run0 := by decide +kernel

private theorem box12112_27_gram888_run : box12112_27_gram887_left.bind (run row12112Orientation.signs 2 0x86736032) = box12112_27_gram888_run0 :=
  box12112_27_gram888_run0_eq

private def box12112_27_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram888_run0 0 0 2 8 (-134501029272587) false).map Grid.toRows)
private def box12112_27_gram888_left : Option (Grid 12) := box12112_27_gram888_leftRows.map Grid.ofRows
private theorem box12112_27_gram888_left_eq : splitChild? row12112Orientation.signs box12112_27_gram888_run0 0 0 2 8 (-134501029272587) false = box12112_27_gram888_left := by decide +kernel

private def box12112_27_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram888_run0 0 0 2 8 (-134501029272587) true).map Grid.toRows)
private def box12112_27_gram888_right : Option (Grid 12) := box12112_27_gram888_rightRows.map Grid.ofRows
private theorem box12112_27_gram888_right_eq : splitChild? row12112Orientation.signs box12112_27_gram888_run0 0 0 2 8 (-134501029272587) true = box12112_27_gram888_right := by decide +kernel

private def box12112_27_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram888_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram889_run0 : Option (Grid 12) := box12112_27_gram889_run0Rows.map Grid.ofRows
private theorem box12112_27_gram889_run0_eq : (box12112_27_gram888_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram889_run0 := by decide +kernel

private theorem box12112_27_gram889_run : box12112_27_gram888_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram889_run0 :=
  box12112_27_gram889_run0_eq

def box12112_27_gram889 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram889_checked : box12112_27_gram889.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram888_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram889_run (by decide +kernel)

private def box12112_27_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram888_right.bind (run row12112Orientation.signs 7 0x7285752172857521512050636582))).map Grid.toRows)
private def box12112_27_gram890_run0 : Option (Grid 12) := box12112_27_gram890_run0Rows.map Grid.ofRows
private theorem box12112_27_gram890_run0_eq : (box12112_27_gram888_right.bind (run row12112Orientation.signs 7 0x7285752172857521512050636582)) = box12112_27_gram890_run0 := by decide +kernel

private theorem box12112_27_gram890_run : box12112_27_gram888_right.bind (run row12112Orientation.signs 7 0x7285752172857521512050636582) = box12112_27_gram890_run0 :=
  box12112_27_gram890_run0_eq

private def box12112_27_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram890_run0 0 0 2 3 (93286471108234) false).map Grid.toRows)
private def box12112_27_gram890_left : Option (Grid 12) := box12112_27_gram890_leftRows.map Grid.ofRows
private theorem box12112_27_gram890_left_eq : splitChild? row12112Orientation.signs box12112_27_gram890_run0 0 0 2 3 (93286471108234) false = box12112_27_gram890_left := by decide +kernel

private def box12112_27_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram890_run0 0 0 2 3 (93286471108234) true).map Grid.toRows)
private def box12112_27_gram890_right : Option (Grid 12) := box12112_27_gram890_rightRows.map Grid.ofRows
private theorem box12112_27_gram890_right_eq : splitChild? row12112Orientation.signs box12112_27_gram890_run0 0 0 2 3 (93286471108234) true = box12112_27_gram890_right := by decide +kernel

private def box12112_27_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram890_left.bind (run row12112Orientation.signs 22 0x6194613232616321643061944063432164304210403143214391421091839382936281326132603292712130))).map Grid.toRows)
private def box12112_27_gram891_run0 : Option (Grid 12) := box12112_27_gram891_run0Rows.map Grid.ofRows
private theorem box12112_27_gram891_run0_eq : (box12112_27_gram890_left.bind (run row12112Orientation.signs 22 0x6194613232616321643061944063432164304210403143214391421091839382936281326132603292712130)) = box12112_27_gram891_run0 := by decide +kernel

private theorem box12112_27_gram891_run : box12112_27_gram890_left.bind (run row12112Orientation.signs 22 0x6194613232616321643061944063432164304210403143214391421091839382936281326132603292712130) = box12112_27_gram891_run0 :=
  box12112_27_gram891_run0_eq

def box12112_27_gram891 : Tree 12 := .close 22 0x6194613232616321643061944063432164304210403143214391421091839382936281326132603292712130
private theorem box12112_27_gram891_checked : box12112_27_gram891.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram890_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram891_run (by decide +kernel)

private def box12112_27_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram890_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram892_run0 : Option (Grid 12) := box12112_27_gram892_run0Rows.map Grid.ofRows
private theorem box12112_27_gram892_run0_eq : (box12112_27_gram890_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram892_run0 := by decide +kernel

private theorem box12112_27_gram892_run : box12112_27_gram890_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram892_run0 :=
  box12112_27_gram892_run0_eq

def box12112_27_gram892 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram892_checked : box12112_27_gram892.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram890_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram892_run (by decide +kernel)

def box12112_27_gram890 : Tree 12 := .split 7 0x7285752172857521512050636582 2 3 (93286471108234) box12112_27_gram891 box12112_27_gram892
private theorem box12112_27_gram890_checked : box12112_27_gram890.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram888_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram890_run box12112_27_gram890_left_eq box12112_27_gram890_right_eq box12112_27_gram891_checked box12112_27_gram892_checked

def box12112_27_gram888 : Tree 12 := .split 2 0x86736032 2 8 (-134501029272587) box12112_27_gram889 box12112_27_gram890
private theorem box12112_27_gram888_checked : box12112_27_gram888.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram887_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram888_run box12112_27_gram888_left_eq box12112_27_gram888_right_eq box12112_27_gram889_checked box12112_27_gram890_checked

private def box12112_27_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram887_right.bind (run row12112Orientation.signs 2 0x86736032))).map Grid.toRows)
private def box12112_27_gram893_run0 : Option (Grid 12) := box12112_27_gram893_run0Rows.map Grid.ofRows
private theorem box12112_27_gram893_run0_eq : (box12112_27_gram887_right.bind (run row12112Orientation.signs 2 0x86736032)) = box12112_27_gram893_run0 := by decide +kernel

private theorem box12112_27_gram893_run : box12112_27_gram887_right.bind (run row12112Orientation.signs 2 0x86736032) = box12112_27_gram893_run0 :=
  box12112_27_gram893_run0_eq

private def box12112_27_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram893_run0 0 0 2 8 (-134501029272587) false).map Grid.toRows)
private def box12112_27_gram893_left : Option (Grid 12) := box12112_27_gram893_leftRows.map Grid.ofRows
private theorem box12112_27_gram893_left_eq : splitChild? row12112Orientation.signs box12112_27_gram893_run0 0 0 2 8 (-134501029272587) false = box12112_27_gram893_left := by decide +kernel

private def box12112_27_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram893_run0 0 0 2 8 (-134501029272587) true).map Grid.toRows)
private def box12112_27_gram893_right : Option (Grid 12) := box12112_27_gram893_rightRows.map Grid.ofRows
private theorem box12112_27_gram893_right_eq : splitChild? row12112Orientation.signs box12112_27_gram893_run0 0 0 2 8 (-134501029272587) true = box12112_27_gram893_right := by decide +kernel

private def box12112_27_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram893_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram894_run0 : Option (Grid 12) := box12112_27_gram894_run0Rows.map Grid.ofRows
private theorem box12112_27_gram894_run0_eq : (box12112_27_gram893_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram894_run0 := by decide +kernel

private theorem box12112_27_gram894_run : box12112_27_gram893_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram894_run0 :=
  box12112_27_gram894_run0_eq

def box12112_27_gram894 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram894_checked : box12112_27_gram894.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram893_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram894_run (by decide +kernel)

private def box12112_27_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram893_right.bind (run row12112Orientation.signs 3 0x512050636582))).map Grid.toRows)
private def box12112_27_gram895_run0 : Option (Grid 12) := box12112_27_gram895_run0Rows.map Grid.ofRows
private theorem box12112_27_gram895_run0_eq : (box12112_27_gram893_right.bind (run row12112Orientation.signs 3 0x512050636582)) = box12112_27_gram895_run0 := by decide +kernel

private theorem box12112_27_gram895_run : box12112_27_gram893_right.bind (run row12112Orientation.signs 3 0x512050636582) = box12112_27_gram895_run0 :=
  box12112_27_gram895_run0_eq

private def box12112_27_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram895_run0 0 0 2 3 (93286471108234) false).map Grid.toRows)
private def box12112_27_gram895_left : Option (Grid 12) := box12112_27_gram895_leftRows.map Grid.ofRows
private theorem box12112_27_gram895_left_eq : splitChild? row12112Orientation.signs box12112_27_gram895_run0 0 0 2 3 (93286471108234) false = box12112_27_gram895_left := by decide +kernel

private def box12112_27_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram895_run0 0 0 2 3 (93286471108234) true).map Grid.toRows)
private def box12112_27_gram895_right : Option (Grid 12) := box12112_27_gram895_rightRows.map Grid.ofRows
private theorem box12112_27_gram895_right_eq : splitChild? row12112Orientation.signs box12112_27_gram895_run0 0 0 2 3 (93286471108234) true = box12112_27_gram895_right := by decide +kernel

private def box12112_27_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram895_left.bind (run row12112Orientation.signs 15 0x42104031439175217285728391839362b162813261325132927175212130))).map Grid.toRows)
private def box12112_27_gram896_run0 : Option (Grid 12) := box12112_27_gram896_run0Rows.map Grid.ofRows
private theorem box12112_27_gram896_run0_eq : (box12112_27_gram895_left.bind (run row12112Orientation.signs 15 0x42104031439175217285728391839362b162813261325132927175212130)) = box12112_27_gram896_run0 := by decide +kernel

private theorem box12112_27_gram896_run : box12112_27_gram895_left.bind (run row12112Orientation.signs 15 0x42104031439175217285728391839362b162813261325132927175212130) = box12112_27_gram896_run0 :=
  box12112_27_gram896_run0_eq

private def box12112_27_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram896_run0 0 0 3 6 (55861298599161) false).map Grid.toRows)
private def box12112_27_gram896_left : Option (Grid 12) := box12112_27_gram896_leftRows.map Grid.ofRows
private theorem box12112_27_gram896_left_eq : splitChild? row12112Orientation.signs box12112_27_gram896_run0 0 0 3 6 (55861298599161) false = box12112_27_gram896_left := by decide +kernel

private def box12112_27_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram896_run0 0 0 3 6 (55861298599161) true).map Grid.toRows)
private def box12112_27_gram896_right : Option (Grid 12) := box12112_27_gram896_rightRows.map Grid.ofRows
private theorem box12112_27_gram896_right_eq : splitChild? row12112Orientation.signs box12112_27_gram896_run0 0 0 3 6 (55861298599161) true = box12112_27_gram896_right := by decide +kernel

private def box12112_27_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram896_left.bind (run row12112Orientation.signs 20 0x63106194603232616031643061944063403143216430423042104031432143919183936261326032))).map Grid.toRows)
private def box12112_27_gram897_run0 : Option (Grid 12) := box12112_27_gram897_run0Rows.map Grid.ofRows
private theorem box12112_27_gram897_run0_eq : (box12112_27_gram896_left.bind (run row12112Orientation.signs 20 0x63106194603232616031643061944063403143216430423042104031432143919183936261326032)) = box12112_27_gram897_run0 := by decide +kernel

private theorem box12112_27_gram897_run : box12112_27_gram896_left.bind (run row12112Orientation.signs 20 0x63106194603232616031643061944063403143216430423042104031432143919183936261326032) = box12112_27_gram897_run0 :=
  box12112_27_gram897_run0_eq

def box12112_27_gram897 : Tree 12 := .close 20 0x63106194603232616031643061944063403143216430423042104031432143919183936261326032
private theorem box12112_27_gram897_checked : box12112_27_gram897.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram896_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram897_run (by decide +kernel)

private def box12112_27_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram896_right.bind (run row12112Orientation.signs 7 0x4210936292714031439193626032))).map Grid.toRows)
private def box12112_27_gram898_run0 : Option (Grid 12) := box12112_27_gram898_run0Rows.map Grid.ofRows
private theorem box12112_27_gram898_run0_eq : (box12112_27_gram896_right.bind (run row12112Orientation.signs 7 0x4210936292714031439193626032)) = box12112_27_gram898_run0 := by decide +kernel

private theorem box12112_27_gram898_run : box12112_27_gram896_right.bind (run row12112Orientation.signs 7 0x4210936292714031439193626032) = box12112_27_gram898_run0 :=
  box12112_27_gram898_run0_eq

private def box12112_27_gram898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram898_run0 0 0 2 8 (-126548032279738) false).map Grid.toRows)
private def box12112_27_gram898_left : Option (Grid 12) := box12112_27_gram898_leftRows.map Grid.ofRows
private theorem box12112_27_gram898_left_eq : splitChild? row12112Orientation.signs box12112_27_gram898_run0 0 0 2 8 (-126548032279738) false = box12112_27_gram898_left := by decide +kernel

private def box12112_27_gram898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram898_run0 0 0 2 8 (-126548032279738) true).map Grid.toRows)
private def box12112_27_gram898_right : Option (Grid 12) := box12112_27_gram898_rightRows.map Grid.ofRows
private theorem box12112_27_gram898_right_eq : splitChild? row12112Orientation.signs box12112_27_gram898_run0 0 0 2 8 (-126548032279738) true = box12112_27_gram898_right := by decide +kernel

private def box12112_27_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram898_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram899_run0 : Option (Grid 12) := box12112_27_gram899_run0Rows.map Grid.ofRows
private theorem box12112_27_gram899_run0_eq : (box12112_27_gram898_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram899_run0 := by decide +kernel

private theorem box12112_27_gram899_run : box12112_27_gram898_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram899_run0 :=
  box12112_27_gram899_run0_eq

def box12112_27_gram899 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram899_checked : box12112_27_gram899.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram898_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram899_run (by decide +kernel)

private def box12112_27_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram898_right.bind (run row12112Orientation.signs 32 0xb241b4214230b2634263b372b172b342432142304296b263b372b43240314321643042304210b263b37240314321b263b37243914251728591837183b26351828132))).map Grid.toRows)
private def box12112_27_gram900_run0 : Option (Grid 12) := box12112_27_gram900_run0Rows.map Grid.ofRows
private theorem box12112_27_gram900_run0_eq : (box12112_27_gram898_right.bind (run row12112Orientation.signs 32 0xb241b4214230b2634263b372b172b342432142304296b263b372b43240314321643042304210b263b37240314321b263b37243914251728591837183b26351828132)) = box12112_27_gram900_run0 := by decide +kernel

private def box12112_27_gram900_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram900_run0.bind (run row12112Orientation.signs 1 0xb241))).map Grid.toRows)
private def box12112_27_gram900_run32 : Option (Grid 12) := box12112_27_gram900_run32Rows.map Grid.ofRows
private theorem box12112_27_gram900_run32_eq : (box12112_27_gram900_run0.bind (run row12112Orientation.signs 1 0xb241)) = box12112_27_gram900_run32 := by decide +kernel

private theorem box12112_27_gram900_run : box12112_27_gram898_right.bind (run row12112Orientation.signs 33 0xb241b4214230b2634263b372b172b342432142304296b263b372b43240314321643042304210b263b37240314321b263b37243914251728591837183b26351828132) = box12112_27_gram900_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb241b4214230b2634263b372b172b342432142304296b263b372b43240314321643042304210b263b37240314321b263b37243914251728591837183b26351828132 box12112_27_gram900_run0_eq (box12112_27_gram900_run32_eq)

def box12112_27_gram900 : Tree 12 := .close 33 0xb241b4214230b2634263b372b172b342432142304296b263b372b43240314321643042304210b263b37240314321b263b37243914251728591837183b26351828132
private theorem box12112_27_gram900_checked : box12112_27_gram900.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram898_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram900_run (by decide +kernel)

def box12112_27_gram898 : Tree 12 := .split 7 0x4210936292714031439193626032 2 8 (-126548032279738) box12112_27_gram899 box12112_27_gram900
private theorem box12112_27_gram898_checked : box12112_27_gram898.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram896_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram898_run box12112_27_gram898_left_eq box12112_27_gram898_right_eq box12112_27_gram899_checked box12112_27_gram900_checked

def box12112_27_gram896 : Tree 12 := .split 15 0x42104031439175217285728391839362b162813261325132927175212130 3 6 (55861298599161) box12112_27_gram897 box12112_27_gram898
private theorem box12112_27_gram896_checked : box12112_27_gram896.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram895_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram896_run box12112_27_gram896_left_eq box12112_27_gram896_right_eq box12112_27_gram897_checked box12112_27_gram898_checked

private def box12112_27_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram895_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram901_run0 : Option (Grid 12) := box12112_27_gram901_run0Rows.map Grid.ofRows
private theorem box12112_27_gram901_run0_eq : (box12112_27_gram895_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram901_run0 := by decide +kernel

private theorem box12112_27_gram901_run : box12112_27_gram895_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram901_run0 :=
  box12112_27_gram901_run0_eq

def box12112_27_gram901 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram901_checked : box12112_27_gram901.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram895_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram901_run (by decide +kernel)

def box12112_27_gram895 : Tree 12 := .split 3 0x512050636582 2 3 (93286471108234) box12112_27_gram896 box12112_27_gram901
private theorem box12112_27_gram895_checked : box12112_27_gram895.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram893_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram895_run box12112_27_gram895_left_eq box12112_27_gram895_right_eq box12112_27_gram896_checked box12112_27_gram901_checked

def box12112_27_gram893 : Tree 12 := .split 2 0x86736032 2 8 (-134501029272587) box12112_27_gram894 box12112_27_gram895
private theorem box12112_27_gram893_checked : box12112_27_gram893.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram887_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram893_run box12112_27_gram893_left_eq box12112_27_gram893_right_eq box12112_27_gram894_checked box12112_27_gram895_checked

def box12112_27_gram887 : Tree 12 := .split 0 0x0 3 6 (44084476504053) box12112_27_gram888 box12112_27_gram893
private theorem box12112_27_gram887_checked : box12112_27_gram887.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram886_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram887_run box12112_27_gram887_left_eq box12112_27_gram887_right_eq box12112_27_gram888_checked box12112_27_gram893_checked

private theorem box12112_27_gram902_run : box12112_27_gram886_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram886_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram886_right

private def box12112_27_gram902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram886_right 0 0 3 6 (91191764884487) false).map Grid.toRows)
private def box12112_27_gram902_left : Option (Grid 12) := box12112_27_gram902_leftRows.map Grid.ofRows
private theorem box12112_27_gram902_left_eq : splitChild? row12112Orientation.signs box12112_27_gram886_right 0 0 3 6 (91191764884487) false = box12112_27_gram902_left := by decide +kernel

private def box12112_27_gram902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram886_right 0 0 3 6 (91191764884487) true).map Grid.toRows)
private def box12112_27_gram902_right : Option (Grid 12) := box12112_27_gram902_rightRows.map Grid.ofRows
private theorem box12112_27_gram902_right_eq : splitChild? row12112Orientation.signs box12112_27_gram886_right 0 0 3 6 (91191764884487) true = box12112_27_gram902_right := by decide +kernel

private def box12112_27_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram902_left.bind (run row12112Orientation.signs 2 0x86736032))).map Grid.toRows)
private def box12112_27_gram903_run0 : Option (Grid 12) := box12112_27_gram903_run0Rows.map Grid.ofRows
private theorem box12112_27_gram903_run0_eq : (box12112_27_gram902_left.bind (run row12112Orientation.signs 2 0x86736032)) = box12112_27_gram903_run0 := by decide +kernel

private theorem box12112_27_gram903_run : box12112_27_gram902_left.bind (run row12112Orientation.signs 2 0x86736032) = box12112_27_gram903_run0 :=
  box12112_27_gram903_run0_eq

private def box12112_27_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram903_run0 0 0 2 8 (-134501029272587) false).map Grid.toRows)
private def box12112_27_gram903_left : Option (Grid 12) := box12112_27_gram903_leftRows.map Grid.ofRows
private theorem box12112_27_gram903_left_eq : splitChild? row12112Orientation.signs box12112_27_gram903_run0 0 0 2 8 (-134501029272587) false = box12112_27_gram903_left := by decide +kernel

private def box12112_27_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram903_run0 0 0 2 8 (-134501029272587) true).map Grid.toRows)
private def box12112_27_gram903_right : Option (Grid 12) := box12112_27_gram903_rightRows.map Grid.ofRows
private theorem box12112_27_gram903_right_eq : splitChild? row12112Orientation.signs box12112_27_gram903_run0 0 0 2 8 (-134501029272587) true = box12112_27_gram903_right := by decide +kernel

private def box12112_27_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram903_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram904_run0 : Option (Grid 12) := box12112_27_gram904_run0Rows.map Grid.ofRows
private theorem box12112_27_gram904_run0_eq : (box12112_27_gram903_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram904_run0 := by decide +kernel

private theorem box12112_27_gram904_run : box12112_27_gram903_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram904_run0 :=
  box12112_27_gram904_run0_eq

def box12112_27_gram904 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram904_checked : box12112_27_gram904.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram903_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram904_run (by decide +kernel)

private def box12112_27_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram903_right.bind (run row12112Orientation.signs 3 0x512050636582))).map Grid.toRows)
private def box12112_27_gram905_run0 : Option (Grid 12) := box12112_27_gram905_run0Rows.map Grid.ofRows
private theorem box12112_27_gram905_run0_eq : (box12112_27_gram903_right.bind (run row12112Orientation.signs 3 0x512050636582)) = box12112_27_gram905_run0 := by decide +kernel

private theorem box12112_27_gram905_run : box12112_27_gram903_right.bind (run row12112Orientation.signs 3 0x512050636582) = box12112_27_gram905_run0 :=
  box12112_27_gram905_run0_eq

private def box12112_27_gram905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram905_run0 0 0 2 3 (93286471108234) false).map Grid.toRows)
private def box12112_27_gram905_left : Option (Grid 12) := box12112_27_gram905_leftRows.map Grid.ofRows
private theorem box12112_27_gram905_left_eq : splitChild? row12112Orientation.signs box12112_27_gram905_run0 0 0 2 3 (93286471108234) false = box12112_27_gram905_left := by decide +kernel

private def box12112_27_gram905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram905_run0 0 0 2 3 (93286471108234) true).map Grid.toRows)
private def box12112_27_gram905_right : Option (Grid 12) := box12112_27_gram905_rightRows.map Grid.ofRows
private theorem box12112_27_gram905_right_eq : splitChild? row12112Orientation.signs box12112_27_gram905_run0 0 0 2 3 (93286471108234) true = box12112_27_gram905_right := by decide +kernel

private def box12112_27_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram905_left.bind (run row12112Orientation.signs 19 0xb263b37292714210b263b37240317285439175217283b2639362b16291626132513292712130))).map Grid.toRows)
private def box12112_27_gram906_run0 : Option (Grid 12) := box12112_27_gram906_run0Rows.map Grid.ofRows
private theorem box12112_27_gram906_run0_eq : (box12112_27_gram905_left.bind (run row12112Orientation.signs 19 0xb263b37292714210b263b37240317285439175217283b2639362b16291626132513292712130)) = box12112_27_gram906_run0 := by decide +kernel

private theorem box12112_27_gram906_run : box12112_27_gram905_left.bind (run row12112Orientation.signs 19 0xb263b37292714210b263b37240317285439175217283b2639362b16291626132513292712130) = box12112_27_gram906_run0 :=
  box12112_27_gram906_run0_eq

private def box12112_27_gram906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram906_run0 0 0 3 6 (79414942789378) false).map Grid.toRows)
private def box12112_27_gram906_left : Option (Grid 12) := box12112_27_gram906_leftRows.map Grid.ofRows
private theorem box12112_27_gram906_left_eq : splitChild? row12112Orientation.signs box12112_27_gram906_run0 0 0 3 6 (79414942789378) false = box12112_27_gram906_left := by decide +kernel

private def box12112_27_gram906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram906_run0 0 0 3 6 (79414942789378) true).map Grid.toRows)
private def box12112_27_gram906_right : Option (Grid 12) := box12112_27_gram906_rightRows.map Grid.ofRows
private theorem box12112_27_gram906_right_eq : splitChild? row12112Orientation.signs box12112_27_gram906_run0 0 0 3 6 (79414942789378) true = box12112_27_gram906_right := by decide +kernel

private def box12112_27_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram906_left.bind (run row12112Orientation.signs 2 0x91626132))).map Grid.toRows)
private def box12112_27_gram907_run0 : Option (Grid 12) := box12112_27_gram907_run0Rows.map Grid.ofRows
private theorem box12112_27_gram907_run0_eq : (box12112_27_gram906_left.bind (run row12112Orientation.signs 2 0x91626132)) = box12112_27_gram907_run0 := by decide +kernel

private theorem box12112_27_gram907_run : box12112_27_gram906_left.bind (run row12112Orientation.signs 2 0x91626132) = box12112_27_gram907_run0 :=
  box12112_27_gram907_run0_eq

private def box12112_27_gram907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram907_run0 0 0 2 8 (-126548032279738) false).map Grid.toRows)
private def box12112_27_gram907_left : Option (Grid 12) := box12112_27_gram907_leftRows.map Grid.ofRows
private theorem box12112_27_gram907_left_eq : splitChild? row12112Orientation.signs box12112_27_gram907_run0 0 0 2 8 (-126548032279738) false = box12112_27_gram907_left := by decide +kernel

private def box12112_27_gram907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram907_run0 0 0 2 8 (-126548032279738) true).map Grid.toRows)
private def box12112_27_gram907_right : Option (Grid 12) := box12112_27_gram907_rightRows.map Grid.ofRows
private theorem box12112_27_gram907_right_eq : splitChild? row12112Orientation.signs box12112_27_gram907_run0 0 0 2 8 (-126548032279738) true = box12112_27_gram907_right := by decide +kernel

private def box12112_27_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram907_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram908_run0 : Option (Grid 12) := box12112_27_gram908_run0Rows.map Grid.ofRows
private theorem box12112_27_gram908_run0_eq : (box12112_27_gram907_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram908_run0 := by decide +kernel

private theorem box12112_27_gram908_run : box12112_27_gram907_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram908_run0 :=
  box12112_27_gram908_run0_eq

def box12112_27_gram908 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram908_checked : box12112_27_gram908.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram907_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram908_run (by decide +kernel)

private def box12112_27_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram907_right.bind (run row12112Orientation.signs 9 0xb263b3724391936242517285b26351828132))).map Grid.toRows)
private def box12112_27_gram909_run0 : Option (Grid 12) := box12112_27_gram909_run0Rows.map Grid.ofRows
private theorem box12112_27_gram909_run0_eq : (box12112_27_gram907_right.bind (run row12112Orientation.signs 9 0xb263b3724391936242517285b26351828132)) = box12112_27_gram909_run0 := by decide +kernel

private theorem box12112_27_gram909_run : box12112_27_gram907_right.bind (run row12112Orientation.signs 9 0xb263b3724391936242517285b26351828132) = box12112_27_gram909_run0 :=
  box12112_27_gram909_run0_eq

private def box12112_27_gram909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram909_run0 0 0 2 3 (85521105544671) false).map Grid.toRows)
private def box12112_27_gram909_left : Option (Grid 12) := box12112_27_gram909_leftRows.map Grid.ofRows
private theorem box12112_27_gram909_left_eq : splitChild? row12112Orientation.signs box12112_27_gram909_run0 0 0 2 3 (85521105544671) false = box12112_27_gram909_left := by decide +kernel

private def box12112_27_gram909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram909_run0 0 0 2 3 (85521105544671) true).map Grid.toRows)
private def box12112_27_gram909_right : Option (Grid 12) := box12112_27_gram909_rightRows.map Grid.ofRows
private theorem box12112_27_gram909_right_eq : splitChild? row12112Orientation.signs box12112_27_gram909_run0 0 0 2 3 (85521105544671) true = box12112_27_gram909_right := by decide +kernel

private def box12112_27_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram909_left.bind (run row12112Orientation.signs 18 0xb241b42142304296b172b4324321643042107183b263b372815251326032403143212130))).map Grid.toRows)
private def box12112_27_gram910_run0 : Option (Grid 12) := box12112_27_gram910_run0Rows.map Grid.ofRows
private theorem box12112_27_gram910_run0_eq : (box12112_27_gram909_left.bind (run row12112Orientation.signs 18 0xb241b42142304296b172b4324321643042107183b263b372815251326032403143212130)) = box12112_27_gram910_run0 := by decide +kernel

private theorem box12112_27_gram910_run : box12112_27_gram909_left.bind (run row12112Orientation.signs 18 0xb241b42142304296b172b4324321643042107183b263b372815251326032403143212130) = box12112_27_gram910_run0 :=
  box12112_27_gram910_run0_eq

def box12112_27_gram910 : Tree 12 := .close 18 0xb241b42142304296b172b4324321643042107183b263b372815251326032403143212130
private theorem box12112_27_gram910_checked : box12112_27_gram910.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram909_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram910_run (by decide +kernel)

private def box12112_27_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram909_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram911_run0 : Option (Grid 12) := box12112_27_gram911_run0Rows.map Grid.ofRows
private theorem box12112_27_gram911_run0_eq : (box12112_27_gram909_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram911_run0 := by decide +kernel

private theorem box12112_27_gram911_run : box12112_27_gram909_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram911_run0 :=
  box12112_27_gram911_run0_eq

def box12112_27_gram911 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram911_checked : box12112_27_gram911.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram909_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram911_run (by decide +kernel)

def box12112_27_gram909 : Tree 12 := .split 9 0xb263b3724391936242517285b26351828132 2 3 (85521105544671) box12112_27_gram910 box12112_27_gram911
private theorem box12112_27_gram909_checked : box12112_27_gram909.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram907_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram909_run box12112_27_gram909_left_eq box12112_27_gram909_right_eq box12112_27_gram910_checked box12112_27_gram911_checked

def box12112_27_gram907 : Tree 12 := .split 2 0x91626132 2 8 (-126548032279738) box12112_27_gram908 box12112_27_gram909
private theorem box12112_27_gram907_checked : box12112_27_gram907.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram906_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram907_run box12112_27_gram907_left_eq box12112_27_gram907_right_eq box12112_27_gram908_checked box12112_27_gram909_checked

private def box12112_27_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram906_right.bind (run row12112Orientation.signs 32 0x6194917474b2b241b421643042304296b172b4324031742143216430423042967483b2638453b3724031432164304210b263b37240314321b263b3724391b263b3729362916261326032))).map Grid.toRows)
private def box12112_27_gram912_run0 : Option (Grid 12) := box12112_27_gram912_run0Rows.map Grid.ofRows
private theorem box12112_27_gram912_run0_eq : (box12112_27_gram906_right.bind (run row12112Orientation.signs 32 0x6194917474b2b241b421643042304296b172b4324031742143216430423042967483b2638453b3724031432164304210b263b37240314321b263b3724391b263b3729362916261326032)) = box12112_27_gram912_run0 := by decide +kernel

private def box12112_27_gram912_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram912_run0.bind (run row12112Orientation.signs 5 0x6194917474b2b241b421))).map Grid.toRows)
private def box12112_27_gram912_run32 : Option (Grid 12) := box12112_27_gram912_run32Rows.map Grid.ofRows
private theorem box12112_27_gram912_run32_eq : (box12112_27_gram912_run0.bind (run row12112Orientation.signs 5 0x6194917474b2b241b421)) = box12112_27_gram912_run32 := by decide +kernel

private theorem box12112_27_gram912_run : box12112_27_gram906_right.bind (run row12112Orientation.signs 37 0x6194917474b2b241b421643042304296b172b4324031742143216430423042967483b2638453b3724031432164304210b263b37240314321b263b3724391b263b3729362916261326032) = box12112_27_gram912_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x6194917474b2b241b421643042304296b172b4324031742143216430423042967483b2638453b3724031432164304210b263b37240314321b263b3724391b263b3729362916261326032 box12112_27_gram912_run0_eq (box12112_27_gram912_run32_eq)

def box12112_27_gram912 : Tree 12 := .close 37 0x6194917474b2b241b421643042304296b172b4324031742143216430423042967483b2638453b3724031432164304210b263b37240314321b263b3724391b263b3729362916261326032
private theorem box12112_27_gram912_checked : box12112_27_gram912.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram906_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram912_run (by decide +kernel)

def box12112_27_gram906 : Tree 12 := .split 19 0xb263b37292714210b263b37240317285439175217283b2639362b16291626132513292712130 3 6 (79414942789378) box12112_27_gram907 box12112_27_gram912
private theorem box12112_27_gram906_checked : box12112_27_gram906.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram905_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram906_run box12112_27_gram906_left_eq box12112_27_gram906_right_eq box12112_27_gram907_checked box12112_27_gram912_checked

private def box12112_27_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram905_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram913_run0 : Option (Grid 12) := box12112_27_gram913_run0Rows.map Grid.ofRows
private theorem box12112_27_gram913_run0_eq : (box12112_27_gram905_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram913_run0 := by decide +kernel

private theorem box12112_27_gram913_run : box12112_27_gram905_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram913_run0 :=
  box12112_27_gram913_run0_eq

def box12112_27_gram913 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram913_checked : box12112_27_gram913.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram905_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram913_run (by decide +kernel)

def box12112_27_gram905 : Tree 12 := .split 3 0x512050636582 2 3 (93286471108234) box12112_27_gram906 box12112_27_gram913
private theorem box12112_27_gram905_checked : box12112_27_gram905.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram903_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram905_run box12112_27_gram905_left_eq box12112_27_gram905_right_eq box12112_27_gram906_checked box12112_27_gram913_checked

def box12112_27_gram903 : Tree 12 := .split 2 0x86736032 2 8 (-134501029272587) box12112_27_gram904 box12112_27_gram905
private theorem box12112_27_gram903_checked : box12112_27_gram903.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram902_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram903_run box12112_27_gram903_left_eq box12112_27_gram903_right_eq box12112_27_gram904_checked box12112_27_gram905_checked

private def box12112_27_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram902_right.bind (run row12112Orientation.signs 2 0xb120b063))).map Grid.toRows)
private def box12112_27_gram914_run0 : Option (Grid 12) := box12112_27_gram914_run0Rows.map Grid.ofRows
private theorem box12112_27_gram914_run0_eq : (box12112_27_gram902_right.bind (run row12112Orientation.signs 2 0xb120b063)) = box12112_27_gram914_run0 := by decide +kernel

private theorem box12112_27_gram914_run : box12112_27_gram902_right.bind (run row12112Orientation.signs 2 0xb120b063) = box12112_27_gram914_run0 :=
  box12112_27_gram914_run0_eq

private def box12112_27_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram914_run0 0 0 2 8 (-134501029272587) false).map Grid.toRows)
private def box12112_27_gram914_left : Option (Grid 12) := box12112_27_gram914_leftRows.map Grid.ofRows
private theorem box12112_27_gram914_left_eq : splitChild? row12112Orientation.signs box12112_27_gram914_run0 0 0 2 8 (-134501029272587) false = box12112_27_gram914_left := by decide +kernel

private def box12112_27_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram914_run0 0 0 2 8 (-134501029272587) true).map Grid.toRows)
private def box12112_27_gram914_right : Option (Grid 12) := box12112_27_gram914_rightRows.map Grid.ofRows
private theorem box12112_27_gram914_right_eq : splitChild? row12112Orientation.signs box12112_27_gram914_run0 0 0 2 8 (-134501029272587) true = box12112_27_gram914_right := by decide +kernel

private def box12112_27_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram914_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram915_run0 : Option (Grid 12) := box12112_27_gram915_run0Rows.map Grid.ofRows
private theorem box12112_27_gram915_run0_eq : (box12112_27_gram914_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram915_run0 := by decide +kernel

private theorem box12112_27_gram915_run : box12112_27_gram914_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram915_run0 :=
  box12112_27_gram915_run0_eq

def box12112_27_gram915 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram915_checked : box12112_27_gram915.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram914_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram915_run (by decide +kernel)

private def box12112_27_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram914_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_27_gram916_run0 : Option (Grid 12) := box12112_27_gram916_run0Rows.map Grid.ofRows
private theorem box12112_27_gram916_run0_eq : (box12112_27_gram914_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_27_gram916_run0 := by decide +kernel

private theorem box12112_27_gram916_run : box12112_27_gram914_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_27_gram916_run0 :=
  box12112_27_gram916_run0_eq

private def box12112_27_gram916_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram916_run0 0 0 2 3 (93286471108234) false).map Grid.toRows)
private def box12112_27_gram916_left : Option (Grid 12) := box12112_27_gram916_leftRows.map Grid.ofRows
private theorem box12112_27_gram916_left_eq : splitChild? row12112Orientation.signs box12112_27_gram916_run0 0 0 2 3 (93286471108234) false = box12112_27_gram916_left := by decide +kernel

private def box12112_27_gram916_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram916_run0 0 0 2 3 (93286471108234) true).map Grid.toRows)
private def box12112_27_gram916_right : Option (Grid 12) := box12112_27_gram916_rightRows.map Grid.ofRows
private theorem box12112_27_gram916_right_eq : splitChild? row12112Orientation.signs box12112_27_gram916_run0 0 0 2 3 (93286471108234) true = box12112_27_gram916_right := by decide +kernel

private def box12112_27_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram916_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b362b263b372b263b372b362b263b3724210b263b372403143917285b263b3729362927175217285b263513275217283718391625162653281326132513292712130))).map Grid.toRows)
private def box12112_27_gram917_run0 : Option (Grid 12) := box12112_27_gram917_run0Rows.map Grid.ofRows
private theorem box12112_27_gram917_run0_eq : (box12112_27_gram916_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b362b263b372b263b372b362b263b3724210b263b372403143917285b263b3729362927175217285b263513275217283718391625162653281326132513292712130)) = box12112_27_gram917_run0 := by decide +kernel

private def box12112_27_gram917_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram917_run0.bind (run row12112Orientation.signs 5 0xb263b372b263b372b362))).map Grid.toRows)
private def box12112_27_gram917_run32 : Option (Grid 12) := box12112_27_gram917_run32Rows.map Grid.ofRows
private theorem box12112_27_gram917_run32_eq : (box12112_27_gram917_run0.bind (run row12112Orientation.signs 5 0xb263b372b263b372b362)) = box12112_27_gram917_run32 := by decide +kernel

private theorem box12112_27_gram917_run : box12112_27_gram916_left.bind (run row12112Orientation.signs 37 0xb263b372b263b372b362b263b372b263b372b362b263b3724210b263b372403143917285b263b3729362927175217285b263513275217283718391625162653281326132513292712130) = box12112_27_gram917_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb263b372b263b372b362b263b372b263b372b362b263b3724210b263b372403143917285b263b3729362927175217285b263513275217283718391625162653281326132513292712130 box12112_27_gram917_run0_eq (box12112_27_gram917_run32_eq)

private def box12112_27_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram917_run32 0 0 3 6 (102968586979595) false).map Grid.toRows)
private def box12112_27_gram917_left : Option (Grid 12) := box12112_27_gram917_leftRows.map Grid.ofRows
private theorem box12112_27_gram917_left_eq : splitChild? row12112Orientation.signs box12112_27_gram917_run32 0 0 3 6 (102968586979595) false = box12112_27_gram917_left := by decide +kernel

private def box12112_27_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram917_run32 0 0 3 6 (102968586979595) true).map Grid.toRows)
private def box12112_27_gram917_right : Option (Grid 12) := box12112_27_gram917_rightRows.map Grid.ofRows
private theorem box12112_27_gram917_right_eq : splitChild? row12112Orientation.signs box12112_27_gram917_run32 0 0 3 6 (102968586979595) true = box12112_27_gram917_right := by decide +kernel

private def box12112_27_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram917_left.bind (run row12112Orientation.signs 32 0xb2414296b172b241b421643042304296b172b43240314321643042304296b263b372b36240314321643042304210b263b37240314321b26343919362916261326032))).map Grid.toRows)
private def box12112_27_gram918_run0 : Option (Grid 12) := box12112_27_gram918_run0Rows.map Grid.ofRows
private theorem box12112_27_gram918_run0_eq : (box12112_27_gram917_left.bind (run row12112Orientation.signs 32 0xb2414296b172b241b421643042304296b172b43240314321643042304296b263b372b36240314321643042304210b263b37240314321b26343919362916261326032)) = box12112_27_gram918_run0 := by decide +kernel

private def box12112_27_gram918_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram918_run0.bind (run row12112Orientation.signs 1 0xb241))).map Grid.toRows)
private def box12112_27_gram918_run32 : Option (Grid 12) := box12112_27_gram918_run32Rows.map Grid.ofRows
private theorem box12112_27_gram918_run32_eq : (box12112_27_gram918_run0.bind (run row12112Orientation.signs 1 0xb241)) = box12112_27_gram918_run32 := by decide +kernel

private theorem box12112_27_gram918_run : box12112_27_gram917_left.bind (run row12112Orientation.signs 33 0xb2414296b172b241b421643042304296b172b43240314321643042304296b263b372b36240314321643042304210b263b37240314321b26343919362916261326032) = box12112_27_gram918_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb2414296b172b241b421643042304296b172b43240314321643042304296b263b372b36240314321643042304210b263b37240314321b26343919362916261326032 box12112_27_gram918_run0_eq (box12112_27_gram918_run32_eq)

def box12112_27_gram918 : Tree 12 := .close 33 0xb2414296b172b241b421643042304296b172b43240314321643042304296b263b372b36240314321643042304210b263b37240314321b26343919362916261326032
private theorem box12112_27_gram918_checked : box12112_27_gram918.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram917_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram918_run (by decide +kernel)

private def box12112_27_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram917_right.bind (run row12112Orientation.signs 32 0xb1a5a1b4a1545183817371b2b172b1424251b241b421423054ba4296b263b582b372b172b432b132645140314321423054bab873b263b582b372b362b4324031432142304210b873b263b372b36240314321b263b372b3624391b263b372b3629362916265326132))).map Grid.toRows)
private def box12112_27_gram919_run0 : Option (Grid 12) := box12112_27_gram919_run0Rows.map Grid.ofRows
private theorem box12112_27_gram919_run0_eq : (box12112_27_gram917_right.bind (run row12112Orientation.signs 32 0xb1a5a1b4a1545183817371b2b172b1424251b241b421423054ba4296b263b582b372b172b432b132645140314321423054bab873b263b582b372b362b4324031432142304210b873b263b372b36240314321b263b372b3624391b263b372b3629362916265326132)) = box12112_27_gram919_run0 := by decide +kernel

private def box12112_27_gram919_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram919_run0.bind (run row12112Orientation.signs 20 0xb1a5a1b4a1545183817371b2b172b1424251b241b421423054ba4296b263b582b372b172b432b132))).map Grid.toRows)
private def box12112_27_gram919_run32 : Option (Grid 12) := box12112_27_gram919_run32Rows.map Grid.ofRows
private theorem box12112_27_gram919_run32_eq : (box12112_27_gram919_run0.bind (run row12112Orientation.signs 20 0xb1a5a1b4a1545183817371b2b172b1424251b241b421423054ba4296b263b582b372b172b432b132)) = box12112_27_gram919_run32 := by decide +kernel

private theorem box12112_27_gram919_run : box12112_27_gram917_right.bind (run row12112Orientation.signs 52 0xb1a5a1b4a1545183817371b2b172b1424251b241b421423054ba4296b263b582b372b172b432b132645140314321423054bab873b263b582b372b362b4324031432142304210b873b263b372b36240314321b263b372b3624391b263b372b3629362916265326132) = box12112_27_gram919_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xb1a5a1b4a1545183817371b2b172b1424251b241b421423054ba4296b263b582b372b172b432b132645140314321423054bab873b263b582b372b362b4324031432142304210b873b263b372b36240314321b263b372b3624391b263b372b3629362916265326132 box12112_27_gram919_run0_eq (box12112_27_gram919_run32_eq)

def box12112_27_gram919 : Tree 12 := .close 52 0xb1a5a1b4a1545183817371b2b172b1424251b241b421423054ba4296b263b582b372b172b432b132645140314321423054bab873b263b582b372b362b4324031432142304210b873b263b372b36240314321b263b372b3624391b263b372b3629362916265326132
private theorem box12112_27_gram919_checked : box12112_27_gram919.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram917_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram919_run (by decide +kernel)

def box12112_27_gram917 : Tree 12 := .split 37 0xb263b372b263b372b362b263b372b263b372b362b263b3724210b263b372403143917285b263b3729362927175217285b263513275217283718391625162653281326132513292712130 3 6 (102968586979595) box12112_27_gram918 box12112_27_gram919
private theorem box12112_27_gram917_checked : box12112_27_gram917.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram916_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram917_run box12112_27_gram917_left_eq box12112_27_gram917_right_eq box12112_27_gram918_checked box12112_27_gram919_checked

private def box12112_27_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram916_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram920_run0 : Option (Grid 12) := box12112_27_gram920_run0Rows.map Grid.ofRows
private theorem box12112_27_gram920_run0_eq : (box12112_27_gram916_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram920_run0 := by decide +kernel

private theorem box12112_27_gram920_run : box12112_27_gram916_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram920_run0 :=
  box12112_27_gram920_run0_eq

def box12112_27_gram920 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram920_checked : box12112_27_gram920.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram916_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram920_run (by decide +kernel)

def box12112_27_gram916 : Tree 12 := .split 1 0x6582 2 3 (93286471108234) box12112_27_gram917 box12112_27_gram920
private theorem box12112_27_gram916_checked : box12112_27_gram916.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram914_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram916_run box12112_27_gram916_left_eq box12112_27_gram916_right_eq box12112_27_gram917_checked box12112_27_gram920_checked

def box12112_27_gram914 : Tree 12 := .split 2 0xb120b063 2 8 (-134501029272587) box12112_27_gram915 box12112_27_gram916
private theorem box12112_27_gram914_checked : box12112_27_gram914.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram902_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram914_run box12112_27_gram914_left_eq box12112_27_gram914_right_eq box12112_27_gram915_checked box12112_27_gram916_checked

def box12112_27_gram902 : Tree 12 := .split 0 0x0 3 6 (91191764884487) box12112_27_gram903 box12112_27_gram914
private theorem box12112_27_gram902_checked : box12112_27_gram902.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram886_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram902_run box12112_27_gram902_left_eq box12112_27_gram902_right_eq box12112_27_gram903_checked box12112_27_gram914_checked

def box12112_27_gram886 : Tree 12 := .split 13 0x7283917251322130321072836130213032104253603272302130 3 6 (67638120694270) box12112_27_gram887 box12112_27_gram902
theorem box12112_27_gram886_checked : box12112_27_gram886.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram628_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram886_run box12112_27_gram886_left_eq box12112_27_gram886_right_eq box12112_27_gram887_checked box12112_27_gram902_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
