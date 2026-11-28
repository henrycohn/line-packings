module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_24_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram886_left.bind (run row12112Orientation.signs 3 0x506365326032))).map Grid.toRows)
private def box12112_24_gram887_run0 : Option (Grid 12) := box12112_24_gram887_run0Rows.map Grid.ofRows
private theorem box12112_24_gram887_run0_eq : (box12112_24_gram886_left.bind (run row12112Orientation.signs 3 0x506365326032)) = box12112_24_gram887_run0 := by decide +kernel

private theorem box12112_24_gram887_run : box12112_24_gram886_left.bind (run row12112Orientation.signs 3 0x506365326032) = box12112_24_gram887_run0 :=
  box12112_24_gram887_run0_eq

private def box12112_24_gram887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram887_run0 0 0 2 8 (-94769787918477) false).map Grid.toRows)
private def box12112_24_gram887_left : Option (Grid 12) := box12112_24_gram887_leftRows.map Grid.ofRows
private theorem box12112_24_gram887_left_eq : splitChild? row12112Orientation.signs box12112_24_gram887_run0 0 0 2 8 (-94769787918477) false = box12112_24_gram887_left := by decide +kernel

private def box12112_24_gram887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram887_run0 0 0 2 8 (-94769787918477) true).map Grid.toRows)
private def box12112_24_gram887_right : Option (Grid 12) := box12112_24_gram887_rightRows.map Grid.ofRows
private theorem box12112_24_gram887_right_eq : splitChild? row12112Orientation.signs box12112_24_gram887_run0 0 0 2 8 (-94769787918477) true = box12112_24_gram887_right := by decide +kernel

private def box12112_24_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram887_left.bind (run row12112Orientation.signs 1 0x5120))).map Grid.toRows)
private def box12112_24_gram888_run0 : Option (Grid 12) := box12112_24_gram888_run0Rows.map Grid.ofRows
private theorem box12112_24_gram888_run0_eq : (box12112_24_gram887_left.bind (run row12112Orientation.signs 1 0x5120)) = box12112_24_gram888_run0 := by decide +kernel

private theorem box12112_24_gram888_run : box12112_24_gram887_left.bind (run row12112Orientation.signs 1 0x5120) = box12112_24_gram888_run0 :=
  box12112_24_gram888_run0_eq

private def box12112_24_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram888_run0 0 0 2 3 (74558552520078) false).map Grid.toRows)
private def box12112_24_gram888_left : Option (Grid 12) := box12112_24_gram888_leftRows.map Grid.ofRows
private theorem box12112_24_gram888_left_eq : splitChild? row12112Orientation.signs box12112_24_gram888_run0 0 0 2 3 (74558552520078) false = box12112_24_gram888_left := by decide +kernel

private def box12112_24_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram888_run0 0 0 2 3 (74558552520078) true).map Grid.toRows)
private def box12112_24_gram888_right : Option (Grid 12) := box12112_24_gram888_rightRows.map Grid.ofRows
private theorem box12112_24_gram888_right_eq : splitChild? row12112Orientation.signs box12112_24_gram888_run0 0 0 2 3 (74558552520078) true = box12112_24_gram888_right := by decide +kernel

private def box12112_24_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram888_left.bind (run row12112Orientation.signs 5 0xb1628652653261322130))).map Grid.toRows)
private def box12112_24_gram889_run0 : Option (Grid 12) := box12112_24_gram889_run0Rows.map Grid.ofRows
private theorem box12112_24_gram889_run0_eq : (box12112_24_gram888_left.bind (run row12112Orientation.signs 5 0xb1628652653261322130)) = box12112_24_gram889_run0 := by decide +kernel

private theorem box12112_24_gram889_run : box12112_24_gram888_left.bind (run row12112Orientation.signs 5 0xb1628652653261322130) = box12112_24_gram889_run0 :=
  box12112_24_gram889_run0_eq

private def box12112_24_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram889_run0 0 0 3 6 (31084252076401) false).map Grid.toRows)
private def box12112_24_gram889_left : Option (Grid 12) := box12112_24_gram889_leftRows.map Grid.ofRows
private theorem box12112_24_gram889_left_eq : splitChild? row12112Orientation.signs box12112_24_gram889_run0 0 0 3 6 (31084252076401) false = box12112_24_gram889_left := by decide +kernel

private def box12112_24_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram889_run0 0 0 3 6 (31084252076401) true).map Grid.toRows)
private def box12112_24_gram889_right : Option (Grid 12) := box12112_24_gram889_rightRows.map Grid.ofRows
private theorem box12112_24_gram889_right_eq : splitChild? row12112Orientation.signs box12112_24_gram889_run0 0 0 3 6 (31084252076401) true = box12112_24_gram889_right := by decide +kernel

private def box12112_24_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram889_left.bind (run row12112Orientation.signs 4 0x7263768381636132))).map Grid.toRows)
private def box12112_24_gram890_run0 : Option (Grid 12) := box12112_24_gram890_run0Rows.map Grid.ofRows
private theorem box12112_24_gram890_run0_eq : (box12112_24_gram889_left.bind (run row12112Orientation.signs 4 0x7263768381636132)) = box12112_24_gram890_run0 := by decide +kernel

private theorem box12112_24_gram890_run : box12112_24_gram889_left.bind (run row12112Orientation.signs 4 0x7263768381636132) = box12112_24_gram890_run0 :=
  box12112_24_gram890_run0_eq

private def box12112_24_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram890_run0 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram890_left : Option (Grid 12) := box12112_24_gram890_leftRows.map Grid.ofRows
private theorem box12112_24_gram890_left_eq : splitChild? row12112Orientation.signs box12112_24_gram890_run0 0 0 2 8 (-106133392324147) false = box12112_24_gram890_left := by decide +kernel

private def box12112_24_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram890_run0 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram890_right : Option (Grid 12) := box12112_24_gram890_rightRows.map Grid.ofRows
private theorem box12112_24_gram890_right_eq : splitChild? row12112Orientation.signs box12112_24_gram890_run0 0 0 2 8 (-106133392324147) true = box12112_24_gram890_right := by decide +kernel

private def box12112_24_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram890_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b27676837283816353828632))).map Grid.toRows)
private def box12112_24_gram891_run0 : Option (Grid 12) := box12112_24_gram891_run0Rows.map Grid.ofRows
private theorem box12112_24_gram891_run0_eq : (box12112_24_gram890_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b27676837283816353828632)) = box12112_24_gram891_run0 := by decide +kernel

private theorem box12112_24_gram891_run : box12112_24_gram890_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b27676837283816353828632) = box12112_24_gram891_run0 :=
  box12112_24_gram891_run0_eq

private def box12112_24_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram891_run0 0 0 2 3 (66563487347474) false).map Grid.toRows)
private def box12112_24_gram891_left : Option (Grid 12) := box12112_24_gram891_leftRows.map Grid.ofRows
private theorem box12112_24_gram891_left_eq : splitChild? row12112Orientation.signs box12112_24_gram891_run0 0 0 2 3 (66563487347474) false = box12112_24_gram891_left := by decide +kernel

private def box12112_24_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram891_run0 0 0 2 3 (66563487347474) true).map Grid.toRows)
private def box12112_24_gram891_right : Option (Grid 12) := box12112_24_gram891_rightRows.map Grid.ofRows
private theorem box12112_24_gram891_right_eq : splitChild? row12112Orientation.signs box12112_24_gram891_run0 0 0 2 3 (66563487347474) true = box12112_24_gram891_right := by decide +kernel

private def box12112_24_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram891_left.bind (run row12112Orientation.signs 11 0xb1a5a194b5635382918251826532b132813251322130))).map Grid.toRows)
private def box12112_24_gram892_run0 : Option (Grid 12) := box12112_24_gram892_run0Rows.map Grid.ofRows
private theorem box12112_24_gram892_run0_eq : (box12112_24_gram891_left.bind (run row12112Orientation.signs 11 0xb1a5a194b5635382918251826532b132813251322130)) = box12112_24_gram892_run0 := by decide +kernel

private theorem box12112_24_gram892_run : box12112_24_gram891_left.bind (run row12112Orientation.signs 11 0xb1a5a194b5635382918251826532b132813251322130) = box12112_24_gram892_run0 :=
  box12112_24_gram892_run0_eq

def box12112_24_gram892 : Tree 12 := .close 11 0xb1a5a194b5635382918251826532b132813251322130
private theorem box12112_24_gram892_checked : box12112_24_gram892.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram891_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram892_run (by decide +kernel)

private def box12112_24_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram891_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635182b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_24_gram893_run0 : Option (Grid 12) := box12112_24_gram893_run0Rows.map Grid.ofRows
private theorem box12112_24_gram893_run0_eq : (box12112_24_gram891_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635182b37293626532b1328132513292712130)) = box12112_24_gram893_run0 := by decide +kernel

private theorem box12112_24_gram893_run : box12112_24_gram891_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635182b37293626532b1328132513292712130) = box12112_24_gram893_run0 :=
  box12112_24_gram893_run0_eq

def box12112_24_gram893 : Tree 12 := .close 13 0xb1a5a1949183b5635182b37293626532b1328132513292712130
private theorem box12112_24_gram893_checked : box12112_24_gram893.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram891_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram893_run (by decide +kernel)

def box12112_24_gram891 : Tree 12 := .split 10 0xb263b372b263b372b27676837283816353828632 2 3 (66563487347474) box12112_24_gram892 box12112_24_gram893
private theorem box12112_24_gram891_checked : box12112_24_gram891.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram890_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram891_run box12112_24_gram891_left_eq box12112_24_gram891_right_eq box12112_24_gram892_checked box12112_24_gram893_checked

private def box12112_24_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram890_right.bind (run row12112Orientation.signs 5 0x81948461918286328132))).map Grid.toRows)
private def box12112_24_gram894_run0 : Option (Grid 12) := box12112_24_gram894_run0Rows.map Grid.ofRows
private theorem box12112_24_gram894_run0_eq : (box12112_24_gram890_right.bind (run row12112Orientation.signs 5 0x81948461918286328132)) = box12112_24_gram894_run0 := by decide +kernel

private theorem box12112_24_gram894_run : box12112_24_gram890_right.bind (run row12112Orientation.signs 5 0x81948461918286328132) = box12112_24_gram894_run0 :=
  box12112_24_gram894_run0_eq

def box12112_24_gram894 : Tree 12 := .close 5 0x81948461918286328132
private theorem box12112_24_gram894_checked : box12112_24_gram894.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram890_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram894_run (by decide +kernel)

def box12112_24_gram890 : Tree 12 := .split 4 0x7263768381636132 2 8 (-106133392324147) box12112_24_gram891 box12112_24_gram894
private theorem box12112_24_gram890_checked : box12112_24_gram890.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram889_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram890_run box12112_24_gram890_left_eq box12112_24_gram890_right_eq box12112_24_gram891_checked box12112_24_gram894_checked

private def box12112_24_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram889_right.bind (run row12112Orientation.signs 21 0x5386b372b263b372863286738173b263b37276327132927172837285756372637683b263816365326132))).map Grid.toRows)
private def box12112_24_gram895_run0 : Option (Grid 12) := box12112_24_gram895_run0Rows.map Grid.ofRows
private theorem box12112_24_gram895_run0_eq : (box12112_24_gram889_right.bind (run row12112Orientation.signs 21 0x5386b372b263b372863286738173b263b37276327132927172837285756372637683b263816365326132)) = box12112_24_gram895_run0 := by decide +kernel

private theorem box12112_24_gram895_run : box12112_24_gram889_right.bind (run row12112Orientation.signs 21 0x5386b372b263b372863286738173b263b37276327132927172837285756372637683b263816365326132) = box12112_24_gram895_run0 :=
  box12112_24_gram895_run0_eq

private def box12112_24_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram895_run0 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram895_left : Option (Grid 12) := box12112_24_gram895_leftRows.map Grid.ofRows
private theorem box12112_24_gram895_left_eq : splitChild? row12112Orientation.signs box12112_24_gram895_run0 0 0 2 8 (-106133392324147) false = box12112_24_gram895_left := by decide +kernel

private def box12112_24_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram895_run0 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram895_right : Option (Grid 12) := box12112_24_gram895_rightRows.map Grid.ofRows
private theorem box12112_24_gram895_right_eq : splitChild? row12112Orientation.signs box12112_24_gram895_run0 0 0 2 8 (-106133392324147) true = box12112_24_gram895_right := by decide +kernel

private def box12112_24_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram895_left.bind (run row12112Orientation.signs 3 0x928691828132))).map Grid.toRows)
private def box12112_24_gram896_run0 : Option (Grid 12) := box12112_24_gram896_run0Rows.map Grid.ofRows
private theorem box12112_24_gram896_run0_eq : (box12112_24_gram895_left.bind (run row12112Orientation.signs 3 0x928691828132)) = box12112_24_gram896_run0 := by decide +kernel

private theorem box12112_24_gram896_run : box12112_24_gram895_left.bind (run row12112Orientation.signs 3 0x928691828132) = box12112_24_gram896_run0 :=
  box12112_24_gram896_run0_eq

private def box12112_24_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram896_run0 0 0 2 3 (66563487347474) false).map Grid.toRows)
private def box12112_24_gram896_left : Option (Grid 12) := box12112_24_gram896_leftRows.map Grid.ofRows
private theorem box12112_24_gram896_left_eq : splitChild? row12112Orientation.signs box12112_24_gram896_run0 0 0 2 3 (66563487347474) false = box12112_24_gram896_left := by decide +kernel

private def box12112_24_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram896_run0 0 0 2 3 (66563487347474) true).map Grid.toRows)
private def box12112_24_gram896_right : Option (Grid 12) := box12112_24_gram896_rightRows.map Grid.ofRows
private theorem box12112_24_gram896_right_eq : splitChild? row12112Orientation.signs box12112_24_gram896_run0 0 0 2 3 (66563487347474) true = box12112_24_gram896_right := by decide +kernel

private def box12112_24_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram896_left.bind (run row12112Orientation.signs 11 0xb1a5a194b563518291626532b1328132613251322130))).map Grid.toRows)
private def box12112_24_gram897_run0 : Option (Grid 12) := box12112_24_gram897_run0Rows.map Grid.ofRows
private theorem box12112_24_gram897_run0_eq : (box12112_24_gram896_left.bind (run row12112Orientation.signs 11 0xb1a5a194b563518291626532b1328132613251322130)) = box12112_24_gram897_run0 := by decide +kernel

private theorem box12112_24_gram897_run : box12112_24_gram896_left.bind (run row12112Orientation.signs 11 0xb1a5a194b563518291626532b1328132613251322130) = box12112_24_gram897_run0 :=
  box12112_24_gram897_run0_eq

def box12112_24_gram897 : Tree 12 := .close 11 0xb1a5a194b563518291626532b1328132613251322130
private theorem box12112_24_gram897_checked : box12112_24_gram897.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram896_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram897_run (by decide +kernel)

private def box12112_24_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram896_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b5635382518293626532b132813251322130))).map Grid.toRows)
private def box12112_24_gram898_run0 : Option (Grid 12) := box12112_24_gram898_run0Rows.map Grid.ofRows
private theorem box12112_24_gram898_run0_eq : (box12112_24_gram896_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b5635382518293626532b132813251322130)) = box12112_24_gram898_run0 := by decide +kernel

private theorem box12112_24_gram898_run : box12112_24_gram896_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b5635382518293626532b132813251322130) = box12112_24_gram898_run0 :=
  box12112_24_gram898_run0_eq

def box12112_24_gram898 : Tree 12 := .close 12 0xb1a5a1949183b5635382518293626532b132813251322130
private theorem box12112_24_gram898_checked : box12112_24_gram898.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram896_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram898_run (by decide +kernel)

def box12112_24_gram896 : Tree 12 := .split 3 0x928691828132 2 3 (66563487347474) box12112_24_gram897 box12112_24_gram898
private theorem box12112_24_gram896_checked : box12112_24_gram896.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram895_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram896_run box12112_24_gram896_left_eq box12112_24_gram896_right_eq box12112_24_gram897_checked box12112_24_gram898_checked

private def box12112_24_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram895_right.bind (run row12112Orientation.signs 24 0x8452428184615461425151ba54969586a186a8b5b1a5a6858465a194b863b56365825382918251828632b13281325132))).map Grid.toRows)
private def box12112_24_gram899_run0 : Option (Grid 12) := box12112_24_gram899_run0Rows.map Grid.ofRows
private theorem box12112_24_gram899_run0_eq : (box12112_24_gram895_right.bind (run row12112Orientation.signs 24 0x8452428184615461425151ba54969586a186a8b5b1a5a6858465a194b863b56365825382918251828632b13281325132)) = box12112_24_gram899_run0 := by decide +kernel

private theorem box12112_24_gram899_run : box12112_24_gram895_right.bind (run row12112Orientation.signs 24 0x8452428184615461425151ba54969586a186a8b5b1a5a6858465a194b863b56365825382918251828632b13281325132) = box12112_24_gram899_run0 :=
  box12112_24_gram899_run0_eq

def box12112_24_gram899 : Tree 12 := .close 24 0x8452428184615461425151ba54969586a186a8b5b1a5a6858465a194b863b56365825382918251828632b13281325132
private theorem box12112_24_gram899_checked : box12112_24_gram899.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram895_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram899_run (by decide +kernel)

def box12112_24_gram895 : Tree 12 := .split 21 0x5386b372b263b372863286738173b263b37276327132927172837285756372637683b263816365326132 2 8 (-106133392324147) box12112_24_gram896 box12112_24_gram899
private theorem box12112_24_gram895_checked : box12112_24_gram895.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram889_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram895_run box12112_24_gram895_left_eq box12112_24_gram895_right_eq box12112_24_gram896_checked box12112_24_gram899_checked

def box12112_24_gram889 : Tree 12 := .split 5 0xb1628652653261322130 3 6 (31084252076401) box12112_24_gram890 box12112_24_gram895
private theorem box12112_24_gram889_checked : box12112_24_gram889.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram888_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram889_run box12112_24_gram889_left_eq box12112_24_gram889_right_eq box12112_24_gram890_checked box12112_24_gram895_checked

private def box12112_24_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram888_right.bind (run row12112Orientation.signs 6 0x927172834253865251322130))).map Grid.toRows)
private def box12112_24_gram900_run0 : Option (Grid 12) := box12112_24_gram900_run0Rows.map Grid.ofRows
private theorem box12112_24_gram900_run0_eq : (box12112_24_gram888_right.bind (run row12112Orientation.signs 6 0x927172834253865251322130)) = box12112_24_gram900_run0 := by decide +kernel

private theorem box12112_24_gram900_run : box12112_24_gram888_right.bind (run row12112Orientation.signs 6 0x927172834253865251322130) = box12112_24_gram900_run0 :=
  box12112_24_gram900_run0_eq

private def box12112_24_gram900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram900_run0 0 0 3 6 (31084252076401) false).map Grid.toRows)
private def box12112_24_gram900_left : Option (Grid 12) := box12112_24_gram900_leftRows.map Grid.ofRows
private theorem box12112_24_gram900_left_eq : splitChild? row12112Orientation.signs box12112_24_gram900_run0 0 0 3 6 (31084252076401) false = box12112_24_gram900_left := by decide +kernel

private def box12112_24_gram900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram900_run0 0 0 3 6 (31084252076401) true).map Grid.toRows)
private def box12112_24_gram900_right : Option (Grid 12) := box12112_24_gram900_rightRows.map Grid.ofRows
private theorem box12112_24_gram900_right_eq : splitChild? row12112Orientation.signs box12112_24_gram900_run0 0 0 3 6 (31084252076401) true = box12112_24_gram900_right := by decide +kernel

private def box12112_24_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram900_left.bind (run row12112Orientation.signs 3 0x936290626032))).map Grid.toRows)
private def box12112_24_gram901_run0 : Option (Grid 12) := box12112_24_gram901_run0Rows.map Grid.ofRows
private theorem box12112_24_gram901_run0_eq : (box12112_24_gram900_left.bind (run row12112Orientation.signs 3 0x936290626032)) = box12112_24_gram901_run0 := by decide +kernel

private theorem box12112_24_gram901_run : box12112_24_gram900_left.bind (run row12112Orientation.signs 3 0x936290626032) = box12112_24_gram901_run0 :=
  box12112_24_gram901_run0_eq

private def box12112_24_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram901_run0 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram901_left : Option (Grid 12) := box12112_24_gram901_leftRows.map Grid.ofRows
private theorem box12112_24_gram901_left_eq : splitChild? row12112Orientation.signs box12112_24_gram901_run0 0 0 2 8 (-106133392324147) false = box12112_24_gram901_left := by decide +kernel

private def box12112_24_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram901_run0 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram901_right : Option (Grid 12) := box12112_24_gram901_rightRows.map Grid.ofRows
private theorem box12112_24_gram901_right_eq : splitChild? row12112Orientation.signs box12112_24_gram901_run0 0 0 2 8 (-106133392324147) true = box12112_24_gram901_right := by decide +kernel

private def box12112_24_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram901_left.bind (run row12112Orientation.signs 6 0x907170637683918386328132))).map Grid.toRows)
private def box12112_24_gram902_run0 : Option (Grid 12) := box12112_24_gram902_run0Rows.map Grid.ofRows
private theorem box12112_24_gram902_run0_eq : (box12112_24_gram901_left.bind (run row12112Orientation.signs 6 0x907170637683918386328132)) = box12112_24_gram902_run0 := by decide +kernel

private theorem box12112_24_gram902_run : box12112_24_gram901_left.bind (run row12112Orientation.signs 6 0x907170637683918386328132) = box12112_24_gram902_run0 :=
  box12112_24_gram902_run0_eq

private def box12112_24_gram902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram902_run0 0 0 2 3 (82553617692681) false).map Grid.toRows)
private def box12112_24_gram902_left : Option (Grid 12) := box12112_24_gram902_leftRows.map Grid.ofRows
private theorem box12112_24_gram902_left_eq : splitChild? row12112Orientation.signs box12112_24_gram902_run0 0 0 2 3 (82553617692681) false = box12112_24_gram902_left := by decide +kernel

private def box12112_24_gram902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram902_run0 0 0 2 3 (82553617692681) true).map Grid.toRows)
private def box12112_24_gram902_right : Option (Grid 12) := box12112_24_gram902_rightRows.map Grid.ofRows
private theorem box12112_24_gram902_right_eq : splitChild? row12112Orientation.signs box12112_24_gram902_run0 0 0 2 3 (82553617692681) true = box12112_24_gram902_right := by decide +kernel

private def box12112_24_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram902_left.bind (run row12112Orientation.signs 18 0x421040314391907170639362927172839183718393629062815281325132603292712130))).map Grid.toRows)
private def box12112_24_gram903_run0 : Option (Grid 12) := box12112_24_gram903_run0Rows.map Grid.ofRows
private theorem box12112_24_gram903_run0_eq : (box12112_24_gram902_left.bind (run row12112Orientation.signs 18 0x421040314391907170639362927172839183718393629062815281325132603292712130)) = box12112_24_gram903_run0 := by decide +kernel

private theorem box12112_24_gram903_run : box12112_24_gram902_left.bind (run row12112Orientation.signs 18 0x421040314391907170639362927172839183718393629062815281325132603292712130) = box12112_24_gram903_run0 :=
  box12112_24_gram903_run0_eq

private def box12112_24_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram903_run0 0 0 3 6 (25173532746442) false).map Grid.toRows)
private def box12112_24_gram903_left : Option (Grid 12) := box12112_24_gram903_leftRows.map Grid.ofRows
private theorem box12112_24_gram903_left_eq : splitChild? row12112Orientation.signs box12112_24_gram903_run0 0 0 3 6 (25173532746442) false = box12112_24_gram903_left := by decide +kernel

private def box12112_24_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram903_run0 0 0 3 6 (25173532746442) true).map Grid.toRows)
private def box12112_24_gram903_right : Option (Grid 12) := box12112_24_gram903_rightRows.map Grid.ofRows
private theorem box12112_24_gram903_right_eq : splitChild? row12112Orientation.signs box12112_24_gram903_run0 0 0 3 6 (25173532746442) true = box12112_24_gram903_right := by decide +kernel

private def box12112_24_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram903_left.bind (run row12112Orientation.signs 19 0x6194648186906480906281328491907192869183718381638063706393628632613260328690))).map Grid.toRows)
private def box12112_24_gram904_run0 : Option (Grid 12) := box12112_24_gram904_run0Rows.map Grid.ofRows
private theorem box12112_24_gram904_run0_eq : (box12112_24_gram903_left.bind (run row12112Orientation.signs 19 0x6194648186906480906281328491907192869183718381638063706393628632613260328690)) = box12112_24_gram904_run0 := by decide +kernel

private theorem box12112_24_gram904_run : box12112_24_gram903_left.bind (run row12112Orientation.signs 19 0x6194648186906480906281328491907192869183718381638063706393628632613260328690) = box12112_24_gram904_run0 :=
  box12112_24_gram904_run0_eq

def box12112_24_gram904 : Tree 12 := .close 19 0x6194648186906480906281328491907192869183718381638063706393628632613260328690
private theorem box12112_24_gram904_checked : box12112_24_gram904.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram903_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram904_run (by decide +kernel)

private def box12112_24_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram903_right.bind (run row12112Orientation.signs 25 0x42b3b2634263b37243216430423042107283b2637263406340314321b3767683863243918690918380639362906260328690))).map Grid.toRows)
private def box12112_24_gram905_run0 : Option (Grid 12) := box12112_24_gram905_run0Rows.map Grid.ofRows
private theorem box12112_24_gram905_run0_eq : (box12112_24_gram903_right.bind (run row12112Orientation.signs 25 0x42b3b2634263b37243216430423042107283b2637263406340314321b3767683863243918690918380639362906260328690)) = box12112_24_gram905_run0 := by decide +kernel

private theorem box12112_24_gram905_run : box12112_24_gram903_right.bind (run row12112Orientation.signs 25 0x42b3b2634263b37243216430423042107283b2637263406340314321b3767683863243918690918380639362906260328690) = box12112_24_gram905_run0 :=
  box12112_24_gram905_run0_eq

def box12112_24_gram905 : Tree 12 := .close 25 0x42b3b2634263b37243216430423042107283b2637263406340314321b3767683863243918690918380639362906260328690
private theorem box12112_24_gram905_checked : box12112_24_gram905.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram903_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram905_run (by decide +kernel)

def box12112_24_gram903 : Tree 12 := .split 18 0x421040314391907170639362927172839183718393629062815281325132603292712130 3 6 (25173532746442) box12112_24_gram904 box12112_24_gram905
private theorem box12112_24_gram903_checked : box12112_24_gram903.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram902_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram903_run box12112_24_gram903_left_eq box12112_24_gram903_right_eq box12112_24_gram904_checked box12112_24_gram905_checked

private def box12112_24_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram902_right.bind (run row12112Orientation.signs 25 0x9164649164309183936240314321928643919271425186904210728591839362906286328132613251326032927175212130))).map Grid.toRows)
private def box12112_24_gram906_run0 : Option (Grid 12) := box12112_24_gram906_run0Rows.map Grid.ofRows
private theorem box12112_24_gram906_run0_eq : (box12112_24_gram902_right.bind (run row12112Orientation.signs 25 0x9164649164309183936240314321928643919271425186904210728591839362906286328132613251326032927175212130)) = box12112_24_gram906_run0 := by decide +kernel

private theorem box12112_24_gram906_run : box12112_24_gram902_right.bind (run row12112Orientation.signs 25 0x9164649164309183936240314321928643919271425186904210728591839362906286328132613251326032927175212130) = box12112_24_gram906_run0 :=
  box12112_24_gram906_run0_eq

def box12112_24_gram906 : Tree 12 := .close 25 0x9164649164309183936240314321928643919271425186904210728591839362906286328132613251326032927175212130
private theorem box12112_24_gram906_checked : box12112_24_gram906.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram902_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram906_run (by decide +kernel)

def box12112_24_gram902 : Tree 12 := .split 6 0x907170637683918386328132 2 3 (82553617692681) box12112_24_gram903 box12112_24_gram906
private theorem box12112_24_gram902_checked : box12112_24_gram902.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram901_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram902_run box12112_24_gram902_left_eq box12112_24_gram902_right_eq box12112_24_gram903_checked box12112_24_gram906_checked

private def box12112_24_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram901_right.bind (run row12112Orientation.signs 7 0x7263768386528152653251325382))).map Grid.toRows)
private def box12112_24_gram907_run0 : Option (Grid 12) := box12112_24_gram907_run0Rows.map Grid.ofRows
private theorem box12112_24_gram907_run0_eq : (box12112_24_gram901_right.bind (run row12112Orientation.signs 7 0x7263768386528152653251325382)) = box12112_24_gram907_run0 := by decide +kernel

private theorem box12112_24_gram907_run : box12112_24_gram901_right.bind (run row12112Orientation.signs 7 0x7263768386528152653251325382) = box12112_24_gram907_run0 :=
  box12112_24_gram907_run0_eq

private def box12112_24_gram907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram907_run0 0 0 2 3 (82553617692681) false).map Grid.toRows)
private def box12112_24_gram907_left : Option (Grid 12) := box12112_24_gram907_leftRows.map Grid.ofRows
private theorem box12112_24_gram907_left_eq : splitChild? row12112Orientation.signs box12112_24_gram907_run0 0 0 2 3 (82553617692681) false = box12112_24_gram907_left := by decide +kernel

private def box12112_24_gram907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram907_run0 0 0 2 3 (82553617692681) true).map Grid.toRows)
private def box12112_24_gram907_right : Option (Grid 12) := box12112_24_gram907_rightRows.map Grid.ofRows
private theorem box12112_24_gram907_right_eq : splitChild? row12112Orientation.signs box12112_24_gram907_run0 0 0 2 3 (82553617692681) true = box12112_24_gram907_right := by decide +kernel

private def box12112_24_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram907_left.bind (run row12112Orientation.signs 10 0x6194918464834381846191828632813261322130))).map Grid.toRows)
private def box12112_24_gram908_run0 : Option (Grid 12) := box12112_24_gram908_run0Rows.map Grid.ofRows
private theorem box12112_24_gram908_run0_eq : (box12112_24_gram907_left.bind (run row12112Orientation.signs 10 0x6194918464834381846191828632813261322130)) = box12112_24_gram908_run0 := by decide +kernel

private theorem box12112_24_gram908_run : box12112_24_gram907_left.bind (run row12112Orientation.signs 10 0x6194918464834381846191828632813261322130) = box12112_24_gram908_run0 :=
  box12112_24_gram908_run0_eq

def box12112_24_gram908 : Tree 12 := .close 10 0x6194918464834381846191828632813261322130
private theorem box12112_24_gram908_checked : box12112_24_gram908.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram907_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram908_run (by decide +kernel)

private def box12112_24_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram907_right.bind (run row12112Orientation.signs 32 0xb4a3a3b2b3a2b372b432a2b1a2514321421051baa3b6b1a54285b563b263a653b372b17243815461a321a3b7b263b372a35265328491a251b276a19476837283918371837263b163538251829362863281326132513292712130))).map Grid.toRows)
private def box12112_24_gram909_run0 : Option (Grid 12) := box12112_24_gram909_run0Rows.map Grid.ofRows
private theorem box12112_24_gram909_run0_eq : (box12112_24_gram907_right.bind (run row12112Orientation.signs 32 0xb4a3a3b2b3a2b372b432a2b1a2514321421051baa3b6b1a54285b563b263a653b372b17243815461a321a3b7b263b372a35265328491a251b276a19476837283918371837263b163538251829362863281326132513292712130)) = box12112_24_gram909_run0 := by decide +kernel

private def box12112_24_gram909_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram909_run0.bind (run row12112Orientation.signs 13 0xb4a3a3b2b3a2b372b432a2b1a2514321421051baa3b6b1a54285))).map Grid.toRows)
private def box12112_24_gram909_run32 : Option (Grid 12) := box12112_24_gram909_run32Rows.map Grid.ofRows
private theorem box12112_24_gram909_run32_eq : (box12112_24_gram909_run0.bind (run row12112Orientation.signs 13 0xb4a3a3b2b3a2b372b432a2b1a2514321421051baa3b6b1a54285)) = box12112_24_gram909_run32 := by decide +kernel

private theorem box12112_24_gram909_run : box12112_24_gram907_right.bind (run row12112Orientation.signs 45 0xb4a3a3b2b3a2b372b432a2b1a2514321421051baa3b6b1a54285b563b263a653b372b17243815461a321a3b7b263b372a35265328491a251b276a19476837283918371837263b163538251829362863281326132513292712130) = box12112_24_gram909_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb4a3a3b2b3a2b372b432a2b1a2514321421051baa3b6b1a54285b563b263a653b372b17243815461a321a3b7b263b372a35265328491a251b276a19476837283918371837263b163538251829362863281326132513292712130 box12112_24_gram909_run0_eq (box12112_24_gram909_run32_eq)

def box12112_24_gram909 : Tree 12 := .close 45 0xb4a3a3b2b3a2b372b432a2b1a2514321421051baa3b6b1a54285b563b263a653b372b17243815461a321a3b7b263b372a35265328491a251b276a19476837283918371837263b163538251829362863281326132513292712130
private theorem box12112_24_gram909_checked : box12112_24_gram909.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram907_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram909_run (by decide +kernel)

def box12112_24_gram907 : Tree 12 := .split 7 0x7263768386528152653251325382 2 3 (82553617692681) box12112_24_gram908 box12112_24_gram909
private theorem box12112_24_gram907_checked : box12112_24_gram907.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram901_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram907_run box12112_24_gram907_left_eq box12112_24_gram907_right_eq box12112_24_gram908_checked box12112_24_gram909_checked

def box12112_24_gram901 : Tree 12 := .split 3 0x936290626032 2 8 (-106133392324147) box12112_24_gram902 box12112_24_gram907
private theorem box12112_24_gram901_checked : box12112_24_gram901.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram900_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram901_run box12112_24_gram901_left_eq box12112_24_gram901_right_eq box12112_24_gram902_checked box12112_24_gram907_checked

private theorem box12112_24_gram910_run : box12112_24_gram900_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram900_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram900_right

private def box12112_24_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram900_right 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram910_left : Option (Grid 12) := box12112_24_gram910_leftRows.map Grid.ofRows
private theorem box12112_24_gram910_left_eq : splitChild? row12112Orientation.signs box12112_24_gram900_right 0 0 2 8 (-106133392324147) false = box12112_24_gram910_left := by decide +kernel

private def box12112_24_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram900_right 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram910_right : Option (Grid 12) := box12112_24_gram910_rightRows.map Grid.ofRows
private theorem box12112_24_gram910_right_eq : splitChild? row12112Orientation.signs box12112_24_gram900_right 0 0 2 8 (-106133392324147) true = box12112_24_gram910_right := by decide +kernel

private def box12112_24_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram910_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_24_gram911_run0 : Option (Grid 12) := box12112_24_gram911_run0Rows.map Grid.ofRows
private theorem box12112_24_gram911_run0_eq : (box12112_24_gram910_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_24_gram911_run0 := by decide +kernel

private theorem box12112_24_gram911_run : box12112_24_gram910_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_24_gram911_run0 :=
  box12112_24_gram911_run0_eq

private def box12112_24_gram911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram911_run0 0 0 2 3 (82553617692681) false).map Grid.toRows)
private def box12112_24_gram911_left : Option (Grid 12) := box12112_24_gram911_leftRows.map Grid.ofRows
private theorem box12112_24_gram911_left_eq : splitChild? row12112Orientation.signs box12112_24_gram911_run0 0 0 2 3 (82553617692681) false = box12112_24_gram911_left := by decide +kernel

private def box12112_24_gram911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram911_run0 0 0 2 3 (82553617692681) true).map Grid.toRows)
private def box12112_24_gram911_right : Option (Grid 12) := box12112_24_gram911_rightRows.map Grid.ofRows
private theorem box12112_24_gram911_right_eq : splitChild? row12112Orientation.signs box12112_24_gram911_run0 0 0 2 3 (82553617692681) true = box12112_24_gram911_right := by decide +kernel

private def box12112_24_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram911_left.bind (run row12112Orientation.signs 21 0x619464304031432142104391936292717285728391837183936281528132613251326032927175212130))).map Grid.toRows)
private def box12112_24_gram912_run0 : Option (Grid 12) := box12112_24_gram912_run0Rows.map Grid.ofRows
private theorem box12112_24_gram912_run0_eq : (box12112_24_gram911_left.bind (run row12112Orientation.signs 21 0x619464304031432142104391936292717285728391837183936281528132613251326032927175212130)) = box12112_24_gram912_run0 := by decide +kernel

private theorem box12112_24_gram912_run : box12112_24_gram911_left.bind (run row12112Orientation.signs 21 0x619464304031432142104391936292717285728391837183936281528132613251326032927175212130) = box12112_24_gram912_run0 :=
  box12112_24_gram912_run0_eq

def box12112_24_gram912 : Tree 12 := .close 21 0x619464304031432142104391936292717285728391837183936281528132613251326032927175212130
private theorem box12112_24_gram912_checked : box12112_24_gram912.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram911_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram912_run (by decide +kernel)

private def box12112_24_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram911_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183936281326132603292712130))).map Grid.toRows)
private def box12112_24_gram913_run0 : Option (Grid 12) := box12112_24_gram913_run0Rows.map Grid.ofRows
private theorem box12112_24_gram913_run0_eq : (box12112_24_gram911_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183936281326132603292712130)) = box12112_24_gram913_run0 := by decide +kernel

private theorem box12112_24_gram913_run : box12112_24_gram911_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183936281326132603292712130) = box12112_24_gram913_run0 :=
  box12112_24_gram913_run0_eq

def box12112_24_gram913 : Tree 12 := .close 13 0x6194643040314321439142109183936281326132603292712130
private theorem box12112_24_gram913_checked : box12112_24_gram913.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram911_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram913_run (by decide +kernel)

def box12112_24_gram911 : Tree 12 := .split 1 0x7283 2 3 (82553617692681) box12112_24_gram912 box12112_24_gram913
private theorem box12112_24_gram911_checked : box12112_24_gram911.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram910_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram911_run box12112_24_gram911_left_eq box12112_24_gram911_right_eq box12112_24_gram912_checked box12112_24_gram913_checked

private def box12112_24_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram910_right.bind (run row12112Orientation.signs 7 0x7263768386528152653251325382))).map Grid.toRows)
private def box12112_24_gram914_run0 : Option (Grid 12) := box12112_24_gram914_run0Rows.map Grid.ofRows
private theorem box12112_24_gram914_run0_eq : (box12112_24_gram910_right.bind (run row12112Orientation.signs 7 0x7263768386528152653251325382)) = box12112_24_gram914_run0 := by decide +kernel

private theorem box12112_24_gram914_run : box12112_24_gram910_right.bind (run row12112Orientation.signs 7 0x7263768386528152653251325382) = box12112_24_gram914_run0 :=
  box12112_24_gram914_run0_eq

private def box12112_24_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram914_run0 0 0 2 3 (82553617692681) false).map Grid.toRows)
private def box12112_24_gram914_left : Option (Grid 12) := box12112_24_gram914_leftRows.map Grid.ofRows
private theorem box12112_24_gram914_left_eq : splitChild? row12112Orientation.signs box12112_24_gram914_run0 0 0 2 3 (82553617692681) false = box12112_24_gram914_left := by decide +kernel

private def box12112_24_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram914_run0 0 0 2 3 (82553617692681) true).map Grid.toRows)
private def box12112_24_gram914_right : Option (Grid 12) := box12112_24_gram914_rightRows.map Grid.ofRows
private theorem box12112_24_gram914_right_eq : splitChild? row12112Orientation.signs box12112_24_gram914_run0 0 0 2 3 (82553617692681) true = box12112_24_gram914_right := by decide +kernel

private def box12112_24_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram914_left.bind (run row12112Orientation.signs 14 0x86548461546164515496958665825182863265328132613251322130))).map Grid.toRows)
private def box12112_24_gram915_run0 : Option (Grid 12) := box12112_24_gram915_run0Rows.map Grid.ofRows
private theorem box12112_24_gram915_run0_eq : (box12112_24_gram914_left.bind (run row12112Orientation.signs 14 0x86548461546164515496958665825182863265328132613251322130)) = box12112_24_gram915_run0 := by decide +kernel

private theorem box12112_24_gram915_run : box12112_24_gram914_left.bind (run row12112Orientation.signs 14 0x86548461546164515496958665825182863265328132613251322130) = box12112_24_gram915_run0 :=
  box12112_24_gram915_run0_eq

def box12112_24_gram915 : Tree 12 := .close 14 0x86548461546164515496958665825182863265328132613251322130
private theorem box12112_24_gram915_checked : box12112_24_gram915.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram914_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram915_run (by decide +kernel)

private def box12112_24_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram914_right.bind (run row12112Orientation.signs 32 0xb142b43242b142514321421051bab1a54285b563b263b372b172439154615496b2639582b372936265329271b276a19476837283918371837263b163538251829362863281326132513292712130))).map Grid.toRows)
private def box12112_24_gram916_run0 : Option (Grid 12) := box12112_24_gram916_run0Rows.map Grid.ofRows
private theorem box12112_24_gram916_run0_eq : (box12112_24_gram914_right.bind (run row12112Orientation.signs 32 0xb142b43242b142514321421051bab1a54285b563b263b372b172439154615496b2639582b372936265329271b276a19476837283918371837263b163538251829362863281326132513292712130)) = box12112_24_gram916_run0 := by decide +kernel

private def box12112_24_gram916_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram916_run0.bind (run row12112Orientation.signs 7 0xb142b43242b142514321421051ba))).map Grid.toRows)
private def box12112_24_gram916_run32 : Option (Grid 12) := box12112_24_gram916_run32Rows.map Grid.ofRows
private theorem box12112_24_gram916_run32_eq : (box12112_24_gram916_run0.bind (run row12112Orientation.signs 7 0xb142b43242b142514321421051ba)) = box12112_24_gram916_run32 := by decide +kernel

private theorem box12112_24_gram916_run : box12112_24_gram914_right.bind (run row12112Orientation.signs 39 0xb142b43242b142514321421051bab1a54285b563b263b372b172439154615496b2639582b372936265329271b276a19476837283918371837263b163538251829362863281326132513292712130) = box12112_24_gram916_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb142b43242b142514321421051bab1a54285b563b263b372b172439154615496b2639582b372936265329271b276a19476837283918371837263b163538251829362863281326132513292712130 box12112_24_gram916_run0_eq (box12112_24_gram916_run32_eq)

def box12112_24_gram916 : Tree 12 := .close 39 0xb142b43242b142514321421051bab1a54285b563b263b372b172439154615496b2639582b372936265329271b276a19476837283918371837263b163538251829362863281326132513292712130
private theorem box12112_24_gram916_checked : box12112_24_gram916.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram914_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram916_run (by decide +kernel)

def box12112_24_gram914 : Tree 12 := .split 7 0x7263768386528152653251325382 2 3 (82553617692681) box12112_24_gram915 box12112_24_gram916
private theorem box12112_24_gram914_checked : box12112_24_gram914.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram910_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram914_run box12112_24_gram914_left_eq box12112_24_gram914_right_eq box12112_24_gram915_checked box12112_24_gram916_checked

def box12112_24_gram910 : Tree 12 := .split 0 0x0 2 8 (-106133392324147) box12112_24_gram911 box12112_24_gram914
private theorem box12112_24_gram910_checked : box12112_24_gram910.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram900_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram910_run box12112_24_gram910_left_eq box12112_24_gram910_right_eq box12112_24_gram911_checked box12112_24_gram914_checked

def box12112_24_gram900 : Tree 12 := .split 6 0x927172834253865251322130 3 6 (31084252076401) box12112_24_gram901 box12112_24_gram910
private theorem box12112_24_gram900_checked : box12112_24_gram900.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram888_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram900_run box12112_24_gram900_left_eq box12112_24_gram900_right_eq box12112_24_gram901_checked box12112_24_gram910_checked

def box12112_24_gram888 : Tree 12 := .split 1 0x5120 2 3 (74558552520078) box12112_24_gram889 box12112_24_gram900
private theorem box12112_24_gram888_checked : box12112_24_gram888.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram887_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram888_run box12112_24_gram888_left_eq box12112_24_gram888_right_eq box12112_24_gram889_checked box12112_24_gram900_checked

private def box12112_24_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram887_right.bind (run row12112Orientation.signs 2 0x51204285))).map Grid.toRows)
private def box12112_24_gram917_run0 : Option (Grid 12) := box12112_24_gram917_run0Rows.map Grid.ofRows
private theorem box12112_24_gram917_run0_eq : (box12112_24_gram887_right.bind (run row12112Orientation.signs 2 0x51204285)) = box12112_24_gram917_run0 := by decide +kernel

private theorem box12112_24_gram917_run : box12112_24_gram887_right.bind (run row12112Orientation.signs 2 0x51204285) = box12112_24_gram917_run0 :=
  box12112_24_gram917_run0_eq

private def box12112_24_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram917_run0 0 0 2 3 (74558552520078) false).map Grid.toRows)
private def box12112_24_gram917_left : Option (Grid 12) := box12112_24_gram917_leftRows.map Grid.ofRows
private theorem box12112_24_gram917_left_eq : splitChild? row12112Orientation.signs box12112_24_gram917_run0 0 0 2 3 (74558552520078) false = box12112_24_gram917_left := by decide +kernel

private def box12112_24_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram917_run0 0 0 2 3 (74558552520078) true).map Grid.toRows)
private def box12112_24_gram917_right : Option (Grid 12) := box12112_24_gram917_rightRows.map Grid.ofRows
private theorem box12112_24_gram917_right_eq : splitChild? row12112Orientation.signs box12112_24_gram917_run0 0 0 2 3 (74558552520078) true = box12112_24_gram917_right := by decide +kernel

private def box12112_24_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram917_left.bind (run row12112Orientation.signs 11 0x81949182846186218163618286526532813261322130))).map Grid.toRows)
private def box12112_24_gram918_run0 : Option (Grid 12) := box12112_24_gram918_run0Rows.map Grid.ofRows
private theorem box12112_24_gram918_run0_eq : (box12112_24_gram917_left.bind (run row12112Orientation.signs 11 0x81949182846186218163618286526532813261322130)) = box12112_24_gram918_run0 := by decide +kernel

private theorem box12112_24_gram918_run : box12112_24_gram917_left.bind (run row12112Orientation.signs 11 0x81949182846186218163618286526532813261322130) = box12112_24_gram918_run0 :=
  box12112_24_gram918_run0_eq

def box12112_24_gram918 : Tree 12 := .close 11 0x81949182846186218163618286526532813261322130
private theorem box12112_24_gram918_checked : box12112_24_gram918.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram917_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram918_run (by decide +kernel)

private def box12112_24_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram917_right.bind (run row12112Orientation.signs 24 0xb3875386b8736532b3875386b87365325386b863b372b263b372863272838673b263b372763272817283b26381322130))).map Grid.toRows)
private def box12112_24_gram919_run0 : Option (Grid 12) := box12112_24_gram919_run0Rows.map Grid.ofRows
private theorem box12112_24_gram919_run0_eq : (box12112_24_gram917_right.bind (run row12112Orientation.signs 24 0xb3875386b8736532b3875386b87365325386b863b372b263b372863272838673b263b372763272817283b26381322130)) = box12112_24_gram919_run0 := by decide +kernel

private theorem box12112_24_gram919_run : box12112_24_gram917_right.bind (run row12112Orientation.signs 24 0xb3875386b8736532b3875386b87365325386b863b372b263b372863272838673b263b372763272817283b26381322130) = box12112_24_gram919_run0 :=
  box12112_24_gram919_run0_eq

private def box12112_24_gram919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram919_run0 0 0 3 6 (31084252076401) false).map Grid.toRows)
private def box12112_24_gram919_left : Option (Grid 12) := box12112_24_gram919_leftRows.map Grid.ofRows
private theorem box12112_24_gram919_left_eq : splitChild? row12112Orientation.signs box12112_24_gram919_run0 0 0 3 6 (31084252076401) false = box12112_24_gram919_left := by decide +kernel

private def box12112_24_gram919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram919_run0 0 0 3 6 (31084252076401) true).map Grid.toRows)
private def box12112_24_gram919_right : Option (Grid 12) := box12112_24_gram919_rightRows.map Grid.ofRows
private theorem box12112_24_gram919_right_eq : splitChild? row12112Orientation.signs box12112_24_gram919_run0 0 0 3 6 (31084252076401) true = box12112_24_gram919_right := by decide +kernel

private def box12112_24_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram919_left.bind (run row12112Orientation.signs 11 0xb387b873b8634251b3875132549695865386b873b863))).map Grid.toRows)
private def box12112_24_gram920_run0 : Option (Grid 12) := box12112_24_gram920_run0Rows.map Grid.ofRows
private theorem box12112_24_gram920_run0_eq : (box12112_24_gram919_left.bind (run row12112Orientation.signs 11 0xb387b873b8634251b3875132549695865386b873b863)) = box12112_24_gram920_run0 := by decide +kernel

private theorem box12112_24_gram920_run : box12112_24_gram919_left.bind (run row12112Orientation.signs 11 0xb387b873b8634251b3875132549695865386b873b863) = box12112_24_gram920_run0 :=
  box12112_24_gram920_run0_eq

private def box12112_24_gram920_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram920_run0 0 0 2 8 (-83406183512807) false).map Grid.toRows)
private def box12112_24_gram920_left : Option (Grid 12) := box12112_24_gram920_leftRows.map Grid.ofRows
private theorem box12112_24_gram920_left_eq : splitChild? row12112Orientation.signs box12112_24_gram920_run0 0 0 2 8 (-83406183512807) false = box12112_24_gram920_left := by decide +kernel

private def box12112_24_gram920_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram920_run0 0 0 2 8 (-83406183512807) true).map Grid.toRows)
private def box12112_24_gram920_right : Option (Grid 12) := box12112_24_gram920_rightRows.map Grid.ofRows
private theorem box12112_24_gram920_right_eq : splitChild? row12112Orientation.signs box12112_24_gram920_run0 0 0 2 8 (-83406183512807) true = box12112_24_gram920_right := by decide +kernel

private def box12112_24_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram920_left.bind (run row12112Orientation.signs 20 0x43626432428184314321431042104081403143b24251b38754969586b873b863b263658251828132))).map Grid.toRows)
private def box12112_24_gram921_run0 : Option (Grid 12) := box12112_24_gram921_run0Rows.map Grid.ofRows
private theorem box12112_24_gram921_run0_eq : (box12112_24_gram920_left.bind (run row12112Orientation.signs 20 0x43626432428184314321431042104081403143b24251b38754969586b873b863b263658251828132)) = box12112_24_gram921_run0 := by decide +kernel

private theorem box12112_24_gram921_run : box12112_24_gram920_left.bind (run row12112Orientation.signs 20 0x43626432428184314321431042104081403143b24251b38754969586b873b863b263658251828132) = box12112_24_gram921_run0 :=
  box12112_24_gram921_run0_eq

def box12112_24_gram921 : Tree 12 := .close 20 0x43626432428184314321431042104081403143b24251b38754969586b873b863b263658251828132
private theorem box12112_24_gram921_checked : box12112_24_gram921.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram920_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram921_run (by decide +kernel)

private def box12112_24_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram920_right.bind (run row12112Orientation.signs 18 0x543243814281546142518421213054963286428584656183816365826182518286328132))).map Grid.toRows)
private def box12112_24_gram922_run0 : Option (Grid 12) := box12112_24_gram922_run0Rows.map Grid.ofRows
private theorem box12112_24_gram922_run0_eq : (box12112_24_gram920_right.bind (run row12112Orientation.signs 18 0x543243814281546142518421213054963286428584656183816365826182518286328132)) = box12112_24_gram922_run0 := by decide +kernel

private theorem box12112_24_gram922_run : box12112_24_gram920_right.bind (run row12112Orientation.signs 18 0x543243814281546142518421213054963286428584656183816365826182518286328132) = box12112_24_gram922_run0 :=
  box12112_24_gram922_run0_eq

def box12112_24_gram922 : Tree 12 := .close 18 0x543243814281546142518421213054963286428584656183816365826182518286328132
private theorem box12112_24_gram922_checked : box12112_24_gram922.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram920_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram922_run (by decide +kernel)

def box12112_24_gram920 : Tree 12 := .split 11 0xb387b873b8634251b3875132549695865386b873b863 2 8 (-83406183512807) box12112_24_gram921 box12112_24_gram922
private theorem box12112_24_gram920_checked : box12112_24_gram920.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram919_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram920_run box12112_24_gram920_left_eq box12112_24_gram920_right_eq box12112_24_gram921_checked box12112_24_gram922_checked

private def box12112_24_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram919_right.bind (run row12112Orientation.signs 32 0x864184314321643043104210816343b260824031b387b873b263806343b24251b38754969586b873b863b26365325132b3875386b873b8638632653261326032))).map Grid.toRows)
private def box12112_24_gram923_run0 : Option (Grid 12) := box12112_24_gram923_run0Rows.map Grid.ofRows
private theorem box12112_24_gram923_run0_eq : (box12112_24_gram919_right.bind (run row12112Orientation.signs 32 0x864184314321643043104210816343b260824031b387b873b263806343b24251b38754969586b873b863b26365325132b3875386b873b8638632653261326032)) = box12112_24_gram923_run0 := by decide +kernel

private theorem box12112_24_gram923_run : box12112_24_gram919_right.bind (run row12112Orientation.signs 32 0x864184314321643043104210816343b260824031b387b873b263806343b24251b38754969586b873b863b26365325132b3875386b873b8638632653261326032) = box12112_24_gram923_run0 :=
  box12112_24_gram923_run0_eq

def box12112_24_gram923 : Tree 12 := .close 32 0x864184314321643043104210816343b260824031b387b873b263806343b24251b38754969586b873b863b26365325132b3875386b873b8638632653261326032
private theorem box12112_24_gram923_checked : box12112_24_gram923.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram919_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram923_run (by decide +kernel)

def box12112_24_gram919 : Tree 12 := .split 24 0xb3875386b8736532b3875386b87365325386b863b372b263b372863272838673b263b372763272817283b26381322130 3 6 (31084252076401) box12112_24_gram920 box12112_24_gram923
private theorem box12112_24_gram919_checked : box12112_24_gram919.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram917_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram919_run box12112_24_gram919_left_eq box12112_24_gram919_right_eq box12112_24_gram920_checked box12112_24_gram923_checked

def box12112_24_gram917 : Tree 12 := .split 2 0x51204285 2 3 (74558552520078) box12112_24_gram918 box12112_24_gram919
private theorem box12112_24_gram917_checked : box12112_24_gram917.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram887_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram917_run box12112_24_gram917_left_eq box12112_24_gram917_right_eq box12112_24_gram918_checked box12112_24_gram919_checked

def box12112_24_gram887 : Tree 12 := .split 3 0x506365326032 2 8 (-94769787918477) box12112_24_gram888 box12112_24_gram917
theorem box12112_24_gram887_checked : box12112_24_gram887.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram886_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram887_run box12112_24_gram887_left_eq box12112_24_gram887_right_eq box12112_24_gram888_checked box12112_24_gram917_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
