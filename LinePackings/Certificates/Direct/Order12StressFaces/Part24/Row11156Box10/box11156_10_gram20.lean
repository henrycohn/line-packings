module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box10.Bounds

/-! # Gram checks for row 11156 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11156_10_gram20_run : box11156_10_gram2_right.bind (run row11156Orientation.signs 0 0x0) = box11156_10_gram2_right :=
  run_from_zero row11156Orientation.signs 0 box11156_10_gram2_right

private def box11156_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram2_right 0 0 3 4 (64032788332378) false).map Grid.toRows)
private def box11156_10_gram20_left : Option (Grid 12) := box11156_10_gram20_leftRows.map Grid.ofRows
private theorem box11156_10_gram20_left_eq : splitChild? row11156Orientation.signs box11156_10_gram2_right 0 0 3 4 (64032788332378) false = box11156_10_gram20_left := by decide +kernel

private def box11156_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram2_right 0 0 3 4 (64032788332378) true).map Grid.toRows)
private def box11156_10_gram20_right : Option (Grid 12) := box11156_10_gram20_rightRows.map Grid.ofRows
private theorem box11156_10_gram20_right_eq : splitChild? row11156Orientation.signs box11156_10_gram2_right 0 0 3 4 (64032788332378) true = box11156_10_gram20_right := by decide +kernel

private theorem box11156_10_gram21_run : box11156_10_gram20_left.bind (run row11156Orientation.signs 0 0x0) = box11156_10_gram20_left :=
  run_from_zero row11156Orientation.signs 0 box11156_10_gram20_left

private def box11156_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram20_left 0 0 3 6 (91071540737206) false).map Grid.toRows)
private def box11156_10_gram21_left : Option (Grid 12) := box11156_10_gram21_leftRows.map Grid.ofRows
private theorem box11156_10_gram21_left_eq : splitChild? row11156Orientation.signs box11156_10_gram20_left 0 0 3 6 (91071540737206) false = box11156_10_gram21_left := by decide +kernel

private def box11156_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram20_left 0 0 3 6 (91071540737206) true).map Grid.toRows)
private def box11156_10_gram21_right : Option (Grid 12) := box11156_10_gram21_rightRows.map Grid.ofRows
private theorem box11156_10_gram21_right_eq : splitChild? row11156Orientation.signs box11156_10_gram20_left 0 0 3 6 (91071540737206) true = box11156_10_gram21_right := by decide +kernel

private theorem box11156_10_gram22_run : box11156_10_gram21_left.bind (run row11156Orientation.signs 0 0x0) = box11156_10_gram21_left :=
  run_from_zero row11156Orientation.signs 0 box11156_10_gram21_left

private def box11156_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram21_left 0 0 3 4 (44219253598314) false).map Grid.toRows)
private def box11156_10_gram22_left : Option (Grid 12) := box11156_10_gram22_leftRows.map Grid.ofRows
private theorem box11156_10_gram22_left_eq : splitChild? row11156Orientation.signs box11156_10_gram21_left 0 0 3 4 (44219253598314) false = box11156_10_gram22_left := by decide +kernel

private def box11156_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram21_left 0 0 3 4 (44219253598314) true).map Grid.toRows)
private def box11156_10_gram22_right : Option (Grid 12) := box11156_10_gram22_rightRows.map Grid.ofRows
private theorem box11156_10_gram22_right_eq : splitChild? row11156Orientation.signs box11156_10_gram21_left 0 0 3 4 (44219253598314) true = box11156_10_gram22_right := by decide +kernel

private def box11156_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram22_left.bind (run row11156Orientation.signs 6 0xa09890439364a34190414031))).map Grid.toRows)
private def box11156_10_gram23_run0 : Option (Grid 12) := box11156_10_gram23_run0Rows.map Grid.ofRows
private theorem box11156_10_gram23_run0_eq : (box11156_10_gram22_left.bind (run row11156Orientation.signs 6 0xa09890439364a34190414031)) = box11156_10_gram23_run0 := by decide +kernel

private theorem box11156_10_gram23_run : box11156_10_gram22_left.bind (run row11156Orientation.signs 6 0xa09890439364a34190414031) = box11156_10_gram23_run0 :=
  box11156_10_gram23_run0_eq

private def box11156_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram23_run0 0 0 3 6 (79960570425046) false).map Grid.toRows)
private def box11156_10_gram23_left : Option (Grid 12) := box11156_10_gram23_leftRows.map Grid.ofRows
private theorem box11156_10_gram23_left_eq : splitChild? row11156Orientation.signs box11156_10_gram23_run0 0 0 3 6 (79960570425046) false = box11156_10_gram23_left := by decide +kernel

private def box11156_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram23_run0 0 0 3 6 (79960570425046) true).map Grid.toRows)
private def box11156_10_gram23_right : Option (Grid 12) := box11156_10_gram23_rightRows.map Grid.ofRows
private theorem box11156_10_gram23_right_eq : splitChild? row11156Orientation.signs box11156_10_gram23_run0 0 0 3 6 (79960570425046) true = box11156_10_gram23_right := by decide +kernel

private def box11156_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram23_left.bind (run row11156Orientation.signs 32 0x40a54085a0638043504360b25062405165ba54bab4a5b2a5b485a254b673b073a2637063a643514360b2b0625062b342a36165ba54bab4a5b2a5b485b3a451a45384a254b054b673b07384635062b34265ba54bab8a6b4a6b4a5b2a5a254b673b34254ba86a9b4a6b4a5b2a5b6a4b3a450a4a25454bab4a653a6b4a5b6a4a263a163a643a043a36154bab4a6b6a4a163a643a6933260a3986031a3406194a084849370639143b4a59364546360436031))).map Grid.toRows)
private def box11156_10_gram24_run0 : Option (Grid 12) := box11156_10_gram24_run0Rows.map Grid.ofRows
private theorem box11156_10_gram24_run0_eq : (box11156_10_gram23_left.bind (run row11156Orientation.signs 32 0x40a54085a0638043504360b25062405165ba54bab4a5b2a5b485a254b673b073a2637063a643514360b2b0625062b342a36165ba54bab4a5b2a5b485b3a451a45384a254b054b673b07384635062b34265ba54bab8a6b4a6b4a5b2a5a254b673b34254ba86a9b4a6b4a5b2a5b6a4b3a450a4a25454bab4a653a6b4a5b6a4a263a163a643a043a36154bab4a6b6a4a163a643a6933260a3986031a3406194a084849370639143b4a59364546360436031)) = box11156_10_gram24_run0 := by decide +kernel

private def box11156_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram24_run0.bind (run row11156Orientation.signs 32 0x40a54085a0638043504360b25062405165ba54bab4a5b2a5b485a254b673b073a2637063a643514360b2b0625062b342a36165ba54bab4a5b2a5b485b3a451a45384a254b054b673b07384635062b34265ba54bab8a6b4a6b4a5b2a5a254b673b34254ba86a9b4a6b4a5b2a5b6a4b3a4))).map Grid.toRows)
private def box11156_10_gram24_run32 : Option (Grid 12) := box11156_10_gram24_run32Rows.map Grid.ofRows
private theorem box11156_10_gram24_run32_eq : (box11156_10_gram24_run0.bind (run row11156Orientation.signs 32 0x40a54085a0638043504360b25062405165ba54bab4a5b2a5b485a254b673b073a2637063a643514360b2b0625062b342a36165ba54bab4a5b2a5b485b3a451a45384a254b054b673b07384635062b34265ba54bab8a6b4a6b4a5b2a5a254b673b34254ba86a9b4a6b4a5b2a5b6a4b3a4)) = box11156_10_gram24_run32 := by decide +kernel

private def box11156_10_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram24_run32.bind (run row11156Orientation.signs 24 0x40a54085a0638043504360b25062405165ba54bab4a5b2a5b485a254b673b073a2637063a643514360b2b0625062b342))).map Grid.toRows)
private def box11156_10_gram24_run64 : Option (Grid 12) := box11156_10_gram24_run64Rows.map Grid.ofRows
private theorem box11156_10_gram24_run64_eq : (box11156_10_gram24_run32.bind (run row11156Orientation.signs 24 0x40a54085a0638043504360b25062405165ba54bab4a5b2a5b485a254b673b073a2637063a643514360b2b0625062b342)) = box11156_10_gram24_run64 := by decide +kernel

private theorem box11156_10_gram24_run : box11156_10_gram23_left.bind (run row11156Orientation.signs 88 0x40a54085a0638043504360b25062405165ba54bab4a5b2a5b485a254b673b073a2637063a643514360b2b0625062b342a36165ba54bab4a5b2a5b485b3a451a45384a254b054b673b07384635062b34265ba54bab8a6b4a6b4a5b2a5a254b673b34254ba86a9b4a6b4a5b2a5b6a4b3a450a4a25454bab4a653a6b4a5b6a4a263a163a643a043a36154bab4a6b6a4a163a643a6933260a3986031a3406194a084849370639143b4a59364546360436031) = box11156_10_gram24_run64 :=
  run_from_eq row11156Orientation.signs 32 56 0x40a54085a0638043504360b25062405165ba54bab4a5b2a5b485a254b673b073a2637063a643514360b2b0625062b342a36165ba54bab4a5b2a5b485b3a451a45384a254b054b673b07384635062b34265ba54bab8a6b4a6b4a5b2a5a254b673b34254ba86a9b4a6b4a5b2a5b6a4b3a450a4a25454bab4a653a6b4a5b6a4a263a163a643a043a36154bab4a6b6a4a163a643a6933260a3986031a3406194a084849370639143b4a59364546360436031 box11156_10_gram24_run0_eq (run_from_eq row11156Orientation.signs 32 24 0x40a54085a0638043504360b25062405165ba54bab4a5b2a5b485a254b673b073a2637063a643514360b2b0625062b342a36165ba54bab4a5b2a5b485b3a451a45384a254b054b673b07384635062b34265ba54bab8a6b4a6b4a5b2a5a254b673b34254ba86a9b4a6b4a5b2a5b6a4b3a4 box11156_10_gram24_run32_eq (box11156_10_gram24_run64_eq))

def box11156_10_gram24 : Tree 12 := .close 88 0x40a54085a0638043504360b25062405165ba54bab4a5b2a5b485a254b673b073a2637063a643514360b2b0625062b342a36165ba54bab4a5b2a5b485b3a451a45384a254b054b673b07384635062b34265ba54bab8a6b4a6b4a5b2a5a254b673b34254ba86a9b4a6b4a5b2a5b6a4b3a450a4a25454bab4a653a6b4a5b6a4a263a163a643a043a36154bab4a6b6a4a163a643a6933260a3986031a3406194a084849370639143b4a59364546360436031
private theorem box11156_10_gram24_checked : box11156_10_gram24.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box11156_10_gram24_run (by decide +kernel)

private def box11156_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram23_right.bind (run row11156Orientation.signs 7 0xa340a0848493b4a5936454637163))).map Grid.toRows)
private def box11156_10_gram25_run0 : Option (Grid 12) := box11156_10_gram25_run0Rows.map Grid.ofRows
private theorem box11156_10_gram25_run0_eq : (box11156_10_gram23_right.bind (run row11156Orientation.signs 7 0xa340a0848493b4a5936454637163)) = box11156_10_gram25_run0 := by decide +kernel

private theorem box11156_10_gram25_run : box11156_10_gram23_right.bind (run row11156Orientation.signs 7 0xa340a0848493b4a5936454637163) = box11156_10_gram25_run0 :=
  box11156_10_gram25_run0_eq

private def box11156_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram25_run0 0 0 3 4 (34312486231282) false).map Grid.toRows)
private def box11156_10_gram25_left : Option (Grid 12) := box11156_10_gram25_leftRows.map Grid.ofRows
private theorem box11156_10_gram25_left_eq : splitChild? row11156Orientation.signs box11156_10_gram25_run0 0 0 3 4 (34312486231282) false = box11156_10_gram25_left := by decide +kernel

private def box11156_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram25_run0 0 0 3 4 (34312486231282) true).map Grid.toRows)
private def box11156_10_gram25_right : Option (Grid 12) := box11156_10_gram25_rightRows.map Grid.ofRows
private theorem box11156_10_gram25_right_eq : splitChild? row11156Orientation.signs box11156_10_gram25_run0 0 0 3 4 (34312486231282) true = box11156_10_gram25_right := by decide +kernel

private def box11156_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram25_left.bind (run row11156Orientation.signs 32 0x40a5408550a4a043506265ba54bab4a5b485b673b34254bab4a6b4a5b2a5b3a4a254b873b6738763a643b342a36154bab4a6b4a5b2a5b3a48764a254b673a643a2438043b342a361326054ba86a9b4a6b3a4a1648493b673a643b34260313240a398a6749364746361436043a34174314031))).map Grid.toRows)
private def box11156_10_gram26_run0 : Option (Grid 12) := box11156_10_gram26_run0Rows.map Grid.ofRows
private theorem box11156_10_gram26_run0_eq : (box11156_10_gram25_left.bind (run row11156Orientation.signs 32 0x40a5408550a4a043506265ba54bab4a5b485b673b34254bab4a6b4a5b2a5b3a4a254b873b6738763a643b342a36154bab4a6b4a5b2a5b3a48764a254b673a643a2438043b342a361326054ba86a9b4a6b3a4a1648493b673a643b34260313240a398a6749364746361436043a34174314031)) = box11156_10_gram26_run0 := by decide +kernel

private def box11156_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram26_run0.bind (run row11156Orientation.signs 25 0x40a5408550a4a043506265ba54bab4a5b485b673b34254bab4a6b4a5b2a5b3a4a254b873b6738763a643b342a36154bab4a6))).map Grid.toRows)
private def box11156_10_gram26_run32 : Option (Grid 12) := box11156_10_gram26_run32Rows.map Grid.ofRows
private theorem box11156_10_gram26_run32_eq : (box11156_10_gram26_run0.bind (run row11156Orientation.signs 25 0x40a5408550a4a043506265ba54bab4a5b485b673b34254bab4a6b4a5b2a5b3a4a254b873b6738763a643b342a36154bab4a6)) = box11156_10_gram26_run32 := by decide +kernel

private theorem box11156_10_gram26_run : box11156_10_gram25_left.bind (run row11156Orientation.signs 57 0x40a5408550a4a043506265ba54bab4a5b485b673b34254bab4a6b4a5b2a5b3a4a254b873b6738763a643b342a36154bab4a6b4a5b2a5b3a48764a254b673a643a2438043b342a361326054ba86a9b4a6b3a4a1648493b673a643b34260313240a398a6749364746361436043a34174314031) = box11156_10_gram26_run32 :=
  run_from_eq row11156Orientation.signs 32 25 0x40a5408550a4a043506265ba54bab4a5b485b673b34254bab4a6b4a5b2a5b3a4a254b873b6738763a643b342a36154bab4a6b4a5b2a5b3a48764a254b673a643a2438043b342a361326054ba86a9b4a6b3a4a1648493b673a643b34260313240a398a6749364746361436043a34174314031 box11156_10_gram26_run0_eq (box11156_10_gram26_run32_eq)

def box11156_10_gram26 : Tree 12 := .close 57 0x40a5408550a4a043506265ba54bab4a5b485b673b34254bab4a6b4a5b2a5b3a4a254b873b6738763a643b342a36154bab4a6b4a5b2a5b3a48764a254b673a643a2438043b342a361326054ba86a9b4a6b3a4a1648493b673a643b34260313240a398a6749364746361436043a34174314031
private theorem box11156_10_gram26_checked : box11156_10_gram26.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box11156_10_gram26_run (by decide +kernel)

private def box11156_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram25_right.bind (run row11156Orientation.signs 16 0x32b7b2a5a2637263a243b342a3413240a140a398b4a5a0849364849354634031))).map Grid.toRows)
private def box11156_10_gram27_run0 : Option (Grid 12) := box11156_10_gram27_run0Rows.map Grid.ofRows
private theorem box11156_10_gram27_run0_eq : (box11156_10_gram25_right.bind (run row11156Orientation.signs 16 0x32b7b2a5a2637263a243b342a3413240a140a398b4a5a0849364849354634031)) = box11156_10_gram27_run0 := by decide +kernel

private theorem box11156_10_gram27_run : box11156_10_gram25_right.bind (run row11156Orientation.signs 16 0x32b7b2a5a2637263a243b342a3413240a140a398b4a5a0849364849354634031) = box11156_10_gram27_run0 :=
  box11156_10_gram27_run0_eq

def box11156_10_gram27 : Tree 12 := .close 16 0x32b7b2a5a2637263a243b342a3413240a140a398b4a5a0849364849354634031
private theorem box11156_10_gram27_checked : box11156_10_gram27.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box11156_10_gram27_run (by decide +kernel)

def box11156_10_gram25 : Tree 12 := .split 7 0xa340a0848493b4a5936454637163 3 4 (34312486231282) box11156_10_gram26 box11156_10_gram27
private theorem box11156_10_gram25_checked : box11156_10_gram25.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box11156_10_gram25_run box11156_10_gram25_left_eq box11156_10_gram25_right_eq box11156_10_gram26_checked box11156_10_gram27_checked

def box11156_10_gram23 : Tree 12 := .split 6 0xa09890439364a34190414031 3 6 (79960570425046) box11156_10_gram24 box11156_10_gram25
private theorem box11156_10_gram23_checked : box11156_10_gram23.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box11156_10_gram23_run box11156_10_gram23_left_eq box11156_10_gram23_right_eq box11156_10_gram24_checked box11156_10_gram25_checked

private def box11156_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram22_right.bind (run row11156Orientation.signs 21 0x32b7b376b673b342b632b376b4a5b67372634263b342b63254bab4a554bab342b4323240b4a554634031))).map Grid.toRows)
private def box11156_10_gram28_run0 : Option (Grid 12) := box11156_10_gram28_run0Rows.map Grid.ofRows
private theorem box11156_10_gram28_run0_eq : (box11156_10_gram22_right.bind (run row11156Orientation.signs 21 0x32b7b376b673b342b632b376b4a5b67372634263b342b63254bab4a554bab342b4323240b4a554634031)) = box11156_10_gram28_run0 := by decide +kernel

private theorem box11156_10_gram28_run : box11156_10_gram22_right.bind (run row11156Orientation.signs 21 0x32b7b376b673b342b632b376b4a5b67372634263b342b63254bab4a554bab342b4323240b4a554634031) = box11156_10_gram28_run0 :=
  box11156_10_gram28_run0_eq

def box11156_10_gram28 : Tree 12 := .close 21 0x32b7b376b673b342b632b376b4a5b67372634263b342b63254bab4a554bab342b4323240b4a554634031
private theorem box11156_10_gram28_checked : box11156_10_gram28.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box11156_10_gram28_run (by decide +kernel)

def box11156_10_gram22 : Tree 12 := .split 0 0x0 3 4 (44219253598314) box11156_10_gram23 box11156_10_gram28
private theorem box11156_10_gram22_checked : box11156_10_gram22.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box11156_10_gram22_run box11156_10_gram22_left_eq box11156_10_gram22_right_eq box11156_10_gram23_checked box11156_10_gram28_checked

private theorem box11156_10_gram29_run : box11156_10_gram21_right.bind (run row11156Orientation.signs 0 0x0) = box11156_10_gram21_right :=
  run_from_zero row11156Orientation.signs 0 box11156_10_gram21_right

private def box11156_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram21_right 0 0 3 4 (44219253598314) false).map Grid.toRows)
private def box11156_10_gram29_left : Option (Grid 12) := box11156_10_gram29_leftRows.map Grid.ofRows
private theorem box11156_10_gram29_left_eq : splitChild? row11156Orientation.signs box11156_10_gram21_right 0 0 3 4 (44219253598314) false = box11156_10_gram29_left := by decide +kernel

private def box11156_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram21_right 0 0 3 4 (44219253598314) true).map Grid.toRows)
private def box11156_10_gram29_right : Option (Grid 12) := box11156_10_gram29_rightRows.map Grid.ofRows
private theorem box11156_10_gram29_right_eq : splitChild? row11156Orientation.signs box11156_10_gram21_right 0 0 3 4 (44219253598314) true = box11156_10_gram29_right := by decide +kernel

private def box11156_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram29_left.bind (run row11156Orientation.signs 2 0x90414031))).map Grid.toRows)
private def box11156_10_gram30_run0 : Option (Grid 12) := box11156_10_gram30_run0Rows.map Grid.ofRows
private theorem box11156_10_gram30_run0_eq : (box11156_10_gram29_left.bind (run row11156Orientation.signs 2 0x90414031)) = box11156_10_gram30_run0 := by decide +kernel

private theorem box11156_10_gram30_run : box11156_10_gram29_left.bind (run row11156Orientation.signs 2 0x90414031) = box11156_10_gram30_run0 :=
  box11156_10_gram30_run0_eq

private def box11156_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram30_run0 0 0 3 6 (102182511049365) false).map Grid.toRows)
private def box11156_10_gram30_left : Option (Grid 12) := box11156_10_gram30_leftRows.map Grid.ofRows
private theorem box11156_10_gram30_left_eq : splitChild? row11156Orientation.signs box11156_10_gram30_run0 0 0 3 6 (102182511049365) false = box11156_10_gram30_left := by decide +kernel

private def box11156_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram30_run0 0 0 3 6 (102182511049365) true).map Grid.toRows)
private def box11156_10_gram30_right : Option (Grid 12) := box11156_10_gram30_rightRows.map Grid.ofRows
private theorem box11156_10_gram30_right_eq : splitChild? row11156Orientation.signs box11156_10_gram30_run0 0 0 3 6 (102182511049365) true = box11156_10_gram30_right := by decide +kernel

private theorem box11156_10_gram31_run : box11156_10_gram30_left.bind (run row11156Orientation.signs 0 0x0) = box11156_10_gram30_left :=
  run_from_zero row11156Orientation.signs 0 box11156_10_gram30_left

private def box11156_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram30_left 0 0 3 4 (34312486231282) false).map Grid.toRows)
private def box11156_10_gram31_left : Option (Grid 12) := box11156_10_gram31_leftRows.map Grid.ofRows
private theorem box11156_10_gram31_left_eq : splitChild? row11156Orientation.signs box11156_10_gram30_left 0 0 3 4 (34312486231282) false = box11156_10_gram31_left := by decide +kernel

private def box11156_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram30_left 0 0 3 4 (34312486231282) true).map Grid.toRows)
private def box11156_10_gram31_right : Option (Grid 12) := box11156_10_gram31_rightRows.map Grid.ofRows
private theorem box11156_10_gram31_right_eq : splitChild? row11156Orientation.signs box11156_10_gram30_left 0 0 3 4 (34312486231282) true = box11156_10_gram31_right := by decide +kernel

private def box11156_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram31_left.bind (run row11156Orientation.signs 16 0xa398a364924390433240a097a674a76493647463706390436043a34174314031))).map Grid.toRows)
private def box11156_10_gram32_run0 : Option (Grid 12) := box11156_10_gram32_run0Rows.map Grid.ofRows
private theorem box11156_10_gram32_run0_eq : (box11156_10_gram31_left.bind (run row11156Orientation.signs 16 0xa398a364924390433240a097a674a76493647463706390436043a34174314031)) = box11156_10_gram32_run0 := by decide +kernel

private theorem box11156_10_gram32_run : box11156_10_gram31_left.bind (run row11156Orientation.signs 16 0xa398a364924390433240a097a674a76493647463706390436043a34174314031) = box11156_10_gram32_run0 :=
  box11156_10_gram32_run0_eq

private def box11156_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram32_run0 0 0 3 6 (96627025893285) false).map Grid.toRows)
private def box11156_10_gram32_left : Option (Grid 12) := box11156_10_gram32_leftRows.map Grid.ofRows
private theorem box11156_10_gram32_left_eq : splitChild? row11156Orientation.signs box11156_10_gram32_run0 0 0 3 6 (96627025893285) false = box11156_10_gram32_left := by decide +kernel

private def box11156_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram32_run0 0 0 3 6 (96627025893285) true).map Grid.toRows)
private def box11156_10_gram32_right : Option (Grid 12) := box11156_10_gram32_rightRows.map Grid.ofRows
private theorem box11156_10_gram32_right_eq : splitChild? row11156Orientation.signs box11156_10_gram32_run0 0 0 3 6 (96627025893285) true = box11156_10_gram32_right := by decide +kernel

private def box11156_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram32_left.bind (run row11156Orientation.signs 32 0xb052b04250425032b271726153403240213054ba42b732b732b6b376b4a5b2a5b685b48553845084a254b673b073b342b14272b1652165ba54bab1a6b476b376b4a5b2a5b685a254b67351435062b342b142652165ba54bab476b4a5b2a5b6855384a254b873b6735163b342652165ba54bab4a6b4a5b2a5a254b67387635163b34265ba54bab4a6b4a5b2a551a4a254b673b34254ba86a9b4a6b1a6a296b4a5b2a5a164a254b673b342217054bab4a6b4a5b2a5a254b6737263a6438043b342a361326054bab4a653a6a296b174a1648493b6737063a643b342a361726160318790a398b4a597649364a1647463546371637063a64361436043))).map Grid.toRows)
private def box11156_10_gram33_run0 : Option (Grid 12) := box11156_10_gram33_run0Rows.map Grid.ofRows
private theorem box11156_10_gram33_run0_eq : (box11156_10_gram32_left.bind (run row11156Orientation.signs 32 0xb052b04250425032b271726153403240213054ba42b732b732b6b376b4a5b2a5b685b48553845084a254b673b073b342b14272b1652165ba54bab1a6b476b376b4a5b2a5b685a254b67351435062b342b142652165ba54bab476b4a5b2a5b6855384a254b873b6735163b342652165ba54bab4a6b4a5b2a5a254b67387635163b34265ba54bab4a6b4a5b2a551a4a254b673b34254ba86a9b4a6b1a6a296b4a5b2a5a164a254b673b342217054bab4a6b4a5b2a5a254b6737263a6438043b342a361326054bab4a653a6a296b174a1648493b6737063a643b342a361726160318790a398b4a597649364a1647463546371637063a64361436043)) = box11156_10_gram33_run0 := by decide +kernel

private def box11156_10_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram33_run0.bind (run row11156Orientation.signs 32 0xb052b04250425032b271726153403240213054ba42b732b732b6b376b4a5b2a5b685b48553845084a254b673b073b342b14272b1652165ba54bab1a6b476b376b4a5b2a5b685a254b67351435062b342b142652165ba54bab476b4a5b2a5b6855384a254b873b6735163b342652165ba54bab4a6b4a5b2a5a254b67387635163b34265ba54bab4a6b4a5b2a551a4a254b673b34254ba86a9b4a6b1a6a296b4a5b2a5a164a254b673b342217054bab4a6b4a5b2a5a254b6737263))).map Grid.toRows)
private def box11156_10_gram33_run32 : Option (Grid 12) := box11156_10_gram33_run32Rows.map Grid.ofRows
private theorem box11156_10_gram33_run32_eq : (box11156_10_gram33_run0.bind (run row11156Orientation.signs 32 0xb052b04250425032b271726153403240213054ba42b732b732b6b376b4a5b2a5b685b48553845084a254b673b073b342b14272b1652165ba54bab1a6b476b376b4a5b2a5b685a254b67351435062b342b142652165ba54bab476b4a5b2a5b6855384a254b873b6735163b342652165ba54bab4a6b4a5b2a5a254b67387635163b34265ba54bab4a6b4a5b2a551a4a254b673b34254ba86a9b4a6b1a6a296b4a5b2a5a164a254b673b342217054bab4a6b4a5b2a5a254b6737263)) = box11156_10_gram33_run32 := by decide +kernel

private def box11156_10_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram33_run32.bind (run row11156Orientation.signs 32 0xb052b04250425032b271726153403240213054ba42b732b732b6b376b4a5b2a5b685b48553845084a254b673b073b342b14272b1652165ba54bab1a6b476b376b4a5b2a5b685a254b67351435062b342b142652165ba54bab476b4a5b2a5b6855384a254b873b6735163b342652165ba54bab4a6b4a5b2a5a254))).map Grid.toRows)
private def box11156_10_gram33_run64 : Option (Grid 12) := box11156_10_gram33_run64Rows.map Grid.ofRows
private theorem box11156_10_gram33_run64_eq : (box11156_10_gram33_run32.bind (run row11156Orientation.signs 32 0xb052b04250425032b271726153403240213054ba42b732b732b6b376b4a5b2a5b685b48553845084a254b673b073b342b14272b1652165ba54bab1a6b476b376b4a5b2a5b685a254b67351435062b342b142652165ba54bab476b4a5b2a5b6855384a254b873b6735163b342652165ba54bab4a6b4a5b2a5a254)) = box11156_10_gram33_run64 := by decide +kernel

private def box11156_10_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram33_run64.bind (run row11156Orientation.signs 29 0xb052b04250425032b271726153403240213054ba42b732b732b6b376b4a5b2a5b685b48553845084a254b673b073b342b14272b1652165ba54ba))).map Grid.toRows)
private def box11156_10_gram33_run96 : Option (Grid 12) := box11156_10_gram33_run96Rows.map Grid.ofRows
private theorem box11156_10_gram33_run96_eq : (box11156_10_gram33_run64.bind (run row11156Orientation.signs 29 0xb052b04250425032b271726153403240213054ba42b732b732b6b376b4a5b2a5b685b48553845084a254b673b073b342b14272b1652165ba54ba)) = box11156_10_gram33_run96 := by decide +kernel

private theorem box11156_10_gram33_run : box11156_10_gram32_left.bind (run row11156Orientation.signs 125 0xb052b04250425032b271726153403240213054ba42b732b732b6b376b4a5b2a5b685b48553845084a254b673b073b342b14272b1652165ba54bab1a6b476b376b4a5b2a5b685a254b67351435062b342b142652165ba54bab476b4a5b2a5b6855384a254b873b6735163b342652165ba54bab4a6b4a5b2a5a254b67387635163b34265ba54bab4a6b4a5b2a551a4a254b673b34254ba86a9b4a6b1a6a296b4a5b2a5a164a254b673b342217054bab4a6b4a5b2a5a254b6737263a6438043b342a361326054bab4a653a6a296b174a1648493b6737063a643b342a361726160318790a398b4a597649364a1647463546371637063a64361436043) = box11156_10_gram33_run96 :=
  run_from_eq row11156Orientation.signs 32 93 0xb052b04250425032b271726153403240213054ba42b732b732b6b376b4a5b2a5b685b48553845084a254b673b073b342b14272b1652165ba54bab1a6b476b376b4a5b2a5b685a254b67351435062b342b142652165ba54bab476b4a5b2a5b6855384a254b873b6735163b342652165ba54bab4a6b4a5b2a5a254b67387635163b34265ba54bab4a6b4a5b2a551a4a254b673b34254ba86a9b4a6b1a6a296b4a5b2a5a164a254b673b342217054bab4a6b4a5b2a5a254b6737263a6438043b342a361326054bab4a653a6a296b174a1648493b6737063a643b342a361726160318790a398b4a597649364a1647463546371637063a64361436043 box11156_10_gram33_run0_eq (run_from_eq row11156Orientation.signs 32 61 0xb052b04250425032b271726153403240213054ba42b732b732b6b376b4a5b2a5b685b48553845084a254b673b073b342b14272b1652165ba54bab1a6b476b376b4a5b2a5b685a254b67351435062b342b142652165ba54bab476b4a5b2a5b6855384a254b873b6735163b342652165ba54bab4a6b4a5b2a5a254b67387635163b34265ba54bab4a6b4a5b2a551a4a254b673b34254ba86a9b4a6b1a6a296b4a5b2a5a164a254b673b342217054bab4a6b4a5b2a5a254b6737263 box11156_10_gram33_run32_eq (run_from_eq row11156Orientation.signs 32 29 0xb052b04250425032b271726153403240213054ba42b732b732b6b376b4a5b2a5b685b48553845084a254b673b073b342b14272b1652165ba54bab1a6b476b376b4a5b2a5b685a254b67351435062b342b142652165ba54bab476b4a5b2a5b6855384a254b873b6735163b342652165ba54bab4a6b4a5b2a5a254 box11156_10_gram33_run64_eq (box11156_10_gram33_run96_eq)))

def box11156_10_gram33 : Tree 12 := .close 125 0xb052b04250425032b271726153403240213054ba42b732b732b6b376b4a5b2a5b685b48553845084a254b673b073b342b14272b1652165ba54bab1a6b476b376b4a5b2a5b685a254b67351435062b342b142652165ba54bab476b4a5b2a5b6855384a254b873b6735163b342652165ba54bab4a6b4a5b2a5a254b67387635163b34265ba54bab4a6b4a5b2a551a4a254b673b34254ba86a9b4a6b1a6a296b4a5b2a5a164a254b673b342217054bab4a6b4a5b2a5a254b6737263a6438043b342a361326054bab4a653a6a296b174a1648493b6737063a643b342a361726160318790a398b4a597649364a1647463546371637063a64361436043
private theorem box11156_10_gram33_checked : box11156_10_gram33.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box11156_10_gram33_run (by decide +kernel)

private def box11156_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram32_right.bind (run row11156Orientation.signs 12 0x72616194a384849391438790b4a597649364746354637263))).map Grid.toRows)
private def box11156_10_gram34_run0 : Option (Grid 12) := box11156_10_gram34_run0Rows.map Grid.ofRows
private theorem box11156_10_gram34_run0_eq : (box11156_10_gram32_right.bind (run row11156Orientation.signs 12 0x72616194a384849391438790b4a597649364746354637263)) = box11156_10_gram34_run0 := by decide +kernel

private theorem box11156_10_gram34_run : box11156_10_gram32_right.bind (run row11156Orientation.signs 12 0x72616194a384849391438790b4a597649364746354637263) = box11156_10_gram34_run0 :=
  box11156_10_gram34_run0_eq

private def box11156_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram34_run0 0 0 3 4 (29359102547766) false).map Grid.toRows)
private def box11156_10_gram34_left : Option (Grid 12) := box11156_10_gram34_leftRows.map Grid.ofRows
private theorem box11156_10_gram34_left_eq : splitChild? row11156Orientation.signs box11156_10_gram34_run0 0 0 3 4 (29359102547766) false = box11156_10_gram34_left := by decide +kernel

private def box11156_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram34_run0 0 0 3 4 (29359102547766) true).map Grid.toRows)
private def box11156_10_gram34_right : Option (Grid 12) := box11156_10_gram34_rightRows.map Grid.ofRows
private theorem box11156_10_gram34_right_eq : splitChild? row11156Orientation.signs box11156_10_gram34_run0 0 0 3 4 (29359102547766) true = box11156_10_gram34_right := by decide +kernel

private def box11156_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram34_left.bind (run row11156Orientation.signs 32 0xb5a4b4727261217054bab476b2a5b685a254b87387638643a243b67172613261652121703260a34054bab4a6b1a651a4a384a084a1648493b6737463716351637063a6436543b14361436043b342a3414031))).map Grid.toRows)
private def box11156_10_gram35_run0 : Option (Grid 12) := box11156_10_gram35_run0Rows.map Grid.ofRows
private theorem box11156_10_gram35_run0_eq : (box11156_10_gram34_left.bind (run row11156Orientation.signs 32 0xb5a4b4727261217054bab476b2a5b685a254b87387638643a243b67172613261652121703260a34054bab4a6b1a651a4a384a084a1648493b6737463716351637063a6436543b14361436043b342a3414031)) = box11156_10_gram35_run0 := by decide +kernel

private def box11156_10_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram35_run0.bind (run row11156Orientation.signs 9 0xb5a4b4727261217054bab476b2a5b685a254))).map Grid.toRows)
private def box11156_10_gram35_run32 : Option (Grid 12) := box11156_10_gram35_run32Rows.map Grid.ofRows
private theorem box11156_10_gram35_run32_eq : (box11156_10_gram35_run0.bind (run row11156Orientation.signs 9 0xb5a4b4727261217054bab476b2a5b685a254)) = box11156_10_gram35_run32 := by decide +kernel

private theorem box11156_10_gram35_run : box11156_10_gram34_left.bind (run row11156Orientation.signs 41 0xb5a4b4727261217054bab476b2a5b685a254b87387638643a243b67172613261652121703260a34054bab4a6b1a651a4a384a084a1648493b6737463716351637063a6436543b14361436043b342a3414031) = box11156_10_gram35_run32 :=
  run_from_eq row11156Orientation.signs 32 9 0xb5a4b4727261217054bab476b2a5b685a254b87387638643a243b67172613261652121703260a34054bab4a6b1a651a4a384a084a1648493b6737463716351637063a6436543b14361436043b342a3414031 box11156_10_gram35_run0_eq (box11156_10_gram35_run32_eq)

def box11156_10_gram35 : Tree 12 := .close 41 0xb5a4b4727261217054bab476b2a5b685a254b87387638643a243b67172613261652121703260a34054bab4a6b1a651a4a384a084a1648493b6737463716351637063a6436543b14361436043b342a3414031
private theorem box11156_10_gram35_checked : box11156_10_gram35.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box11156_10_gram35_run (by decide +kernel)

private def box11156_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram34_right.bind (run row11156Orientation.signs 22 0x32b6b376b685b285b873b67387638243b34265212170324051a4a16451637063a64386436543614360434031))).map Grid.toRows)
private def box11156_10_gram36_run0 : Option (Grid 12) := box11156_10_gram36_run0Rows.map Grid.ofRows
private theorem box11156_10_gram36_run0_eq : (box11156_10_gram34_right.bind (run row11156Orientation.signs 22 0x32b6b376b685b285b873b67387638243b34265212170324051a4a16451637063a64386436543614360434031)) = box11156_10_gram36_run0 := by decide +kernel

private theorem box11156_10_gram36_run : box11156_10_gram34_right.bind (run row11156Orientation.signs 22 0x32b6b376b685b285b873b67387638243b34265212170324051a4a16451637063a64386436543614360434031) = box11156_10_gram36_run0 :=
  box11156_10_gram36_run0_eq

def box11156_10_gram36 : Tree 12 := .close 22 0x32b6b376b685b285b873b67387638243b34265212170324051a4a16451637063a64386436543614360434031
private theorem box11156_10_gram36_checked : box11156_10_gram36.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box11156_10_gram36_run (by decide +kernel)

def box11156_10_gram34 : Tree 12 := .split 12 0x72616194a384849391438790b4a597649364746354637263 3 4 (29359102547766) box11156_10_gram35 box11156_10_gram36
private theorem box11156_10_gram34_checked : box11156_10_gram34.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram32_right = true :=
  Tree.checkToFrom_split_eq box11156_10_gram34_run box11156_10_gram34_left_eq box11156_10_gram34_right_eq box11156_10_gram35_checked box11156_10_gram36_checked

def box11156_10_gram32 : Tree 12 := .split 16 0xa398a364924390433240a097a674a76493647463706390436043a34174314031 3 6 (96627025893285) box11156_10_gram33 box11156_10_gram34
private theorem box11156_10_gram32_checked : box11156_10_gram32.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box11156_10_gram32_run box11156_10_gram32_left_eq box11156_10_gram32_right_eq box11156_10_gram33_checked box11156_10_gram34_checked

private def box11156_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram31_right.bind (run row11156Orientation.signs 8 0x32b77263b34272613240b4a554634031))).map Grid.toRows)
private def box11156_10_gram37_run0 : Option (Grid 12) := box11156_10_gram37_run0Rows.map Grid.ofRows
private theorem box11156_10_gram37_run0_eq : (box11156_10_gram31_right.bind (run row11156Orientation.signs 8 0x32b77263b34272613240b4a554634031)) = box11156_10_gram37_run0 := by decide +kernel

private theorem box11156_10_gram37_run : box11156_10_gram31_right.bind (run row11156Orientation.signs 8 0x32b77263b34272613240b4a554634031) = box11156_10_gram37_run0 :=
  box11156_10_gram37_run0_eq

def box11156_10_gram37 : Tree 12 := .close 8 0x32b77263b34272613240b4a554634031
private theorem box11156_10_gram37_checked : box11156_10_gram37.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box11156_10_gram37_run (by decide +kernel)

def box11156_10_gram31 : Tree 12 := .split 0 0x0 3 4 (34312486231282) box11156_10_gram32 box11156_10_gram37
private theorem box11156_10_gram31_checked : box11156_10_gram31.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram30_left = true :=
  Tree.checkToFrom_split_eq box11156_10_gram31_run box11156_10_gram31_left_eq box11156_10_gram31_right_eq box11156_10_gram32_checked box11156_10_gram37_checked

private theorem box11156_10_gram38_run : box11156_10_gram30_right.bind (run row11156Orientation.signs 0 0x0) = box11156_10_gram30_right :=
  run_from_zero row11156Orientation.signs 0 box11156_10_gram30_right

private def box11156_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram30_right 0 0 3 4 (34312486231282) false).map Grid.toRows)
private def box11156_10_gram38_left : Option (Grid 12) := box11156_10_gram38_leftRows.map Grid.ofRows
private theorem box11156_10_gram38_left_eq : splitChild? row11156Orientation.signs box11156_10_gram30_right 0 0 3 4 (34312486231282) false = box11156_10_gram38_left := by decide +kernel

private def box11156_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram30_right 0 0 3 4 (34312486231282) true).map Grid.toRows)
private def box11156_10_gram38_right : Option (Grid 12) := box11156_10_gram38_rightRows.map Grid.ofRows
private theorem box11156_10_gram38_right_eq : splitChild? row11156Orientation.signs box11156_10_gram30_right 0 0 3 4 (34312486231282) true = box11156_10_gram38_right := by decide +kernel

private def box11156_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram38_left.bind (run row11156Orientation.signs 13 0xa398a364849390433240a674a764936474636543a34174314031))).map Grid.toRows)
private def box11156_10_gram39_run0 : Option (Grid 12) := box11156_10_gram39_run0Rows.map Grid.ofRows
private theorem box11156_10_gram39_run0_eq : (box11156_10_gram38_left.bind (run row11156Orientation.signs 13 0xa398a364849390433240a674a764936474636543a34174314031)) = box11156_10_gram39_run0 := by decide +kernel

private theorem box11156_10_gram39_run : box11156_10_gram38_left.bind (run row11156Orientation.signs 13 0xa398a364849390433240a674a764936474636543a34174314031) = box11156_10_gram39_run0 :=
  box11156_10_gram39_run0_eq

private def box11156_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram39_run0 0 0 3 6 (107737996205445) false).map Grid.toRows)
private def box11156_10_gram39_left : Option (Grid 12) := box11156_10_gram39_leftRows.map Grid.ofRows
private theorem box11156_10_gram39_left_eq : splitChild? row11156Orientation.signs box11156_10_gram39_run0 0 0 3 6 (107737996205445) false = box11156_10_gram39_left := by decide +kernel

private def box11156_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram39_run0 0 0 3 6 (107737996205445) true).map Grid.toRows)
private def box11156_10_gram39_right : Option (Grid 12) := box11156_10_gram39_rightRows.map Grid.ofRows
private theorem box11156_10_gram39_right_eq : splitChild? row11156Orientation.signs box11156_10_gram39_run0 0 0 3 6 (107737996205445) true = box11156_10_gram39_right := by decide +kernel

private def box11156_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram39_left.bind (run row11156Orientation.signs 32 0x432042b732b732b6b476b376b4a5b2a5b685a254b6737263a243b342321065ba54bab476b376b4a5b2a5b685a254b873b673a243b3422170321054bab4a5b2a5a2547263a24354bab476b685b873b342217032108793a64386437261879021706194a3848493914390437261b4a597649364746354637263706361436043))).map Grid.toRows)
private def box11156_10_gram40_run0 : Option (Grid 12) := box11156_10_gram40_run0Rows.map Grid.ofRows
private theorem box11156_10_gram40_run0_eq : (box11156_10_gram39_left.bind (run row11156Orientation.signs 32 0x432042b732b732b6b476b376b4a5b2a5b685a254b6737263a243b342321065ba54bab476b376b4a5b2a5b685a254b873b673a243b3422170321054bab4a5b2a5a2547263a24354bab476b685b873b342217032108793a64386437261879021706194a3848493914390437261b4a597649364746354637263706361436043)) = box11156_10_gram40_run0 := by decide +kernel

private def box11156_10_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram40_run0.bind (run row11156Orientation.signs 31 0x432042b732b732b6b476b376b4a5b2a5b685a254b6737263a243b342321065ba54bab476b376b4a5b2a5b685a254b873b673a243b3422170321054bab4a5))).map Grid.toRows)
private def box11156_10_gram40_run32 : Option (Grid 12) := box11156_10_gram40_run32Rows.map Grid.ofRows
private theorem box11156_10_gram40_run32_eq : (box11156_10_gram40_run0.bind (run row11156Orientation.signs 31 0x432042b732b732b6b476b376b4a5b2a5b685a254b6737263a243b342321065ba54bab476b376b4a5b2a5b685a254b873b673a243b3422170321054bab4a5)) = box11156_10_gram40_run32 := by decide +kernel

private theorem box11156_10_gram40_run : box11156_10_gram39_left.bind (run row11156Orientation.signs 63 0x432042b732b732b6b476b376b4a5b2a5b685a254b6737263a243b342321065ba54bab476b376b4a5b2a5b685a254b873b673a243b3422170321054bab4a5b2a5a2547263a24354bab476b685b873b342217032108793a64386437261879021706194a3848493914390437261b4a597649364746354637263706361436043) = box11156_10_gram40_run32 :=
  run_from_eq row11156Orientation.signs 32 31 0x432042b732b732b6b476b376b4a5b2a5b685a254b6737263a243b342321065ba54bab476b376b4a5b2a5b685a254b873b673a243b3422170321054bab4a5b2a5a2547263a24354bab476b685b873b342217032108793a64386437261879021706194a3848493914390437261b4a597649364746354637263706361436043 box11156_10_gram40_run0_eq (box11156_10_gram40_run32_eq)

def box11156_10_gram40 : Tree 12 := .close 63 0x432042b732b732b6b476b376b4a5b2a5b685a254b6737263a243b342321065ba54bab476b376b4a5b2a5b685a254b873b673a243b3422170321054bab4a5b2a5a2547263a24354bab476b685b873b342217032108793a64386437261879021706194a3848493914390437261b4a597649364746354637263706361436043
private theorem box11156_10_gram40_checked : box11156_10_gram40.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram39_left = true :=
  Tree.checkToFrom_close_eq box11156_10_gram40_run (by decide +kernel)

private def box11156_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram39_right.bind (run row11156Orientation.signs 31 0x42b7b4a5b2a5a25472634263a243321054bab476b685b87386432170a3848793849387637263b3428790b4a5976493643264746354637063864365436043))).map Grid.toRows)
private def box11156_10_gram41_run0 : Option (Grid 12) := box11156_10_gram41_run0Rows.map Grid.ofRows
private theorem box11156_10_gram41_run0_eq : (box11156_10_gram39_right.bind (run row11156Orientation.signs 31 0x42b7b4a5b2a5a25472634263a243321054bab476b685b87386432170a3848793849387637263b3428790b4a5976493643264746354637063864365436043)) = box11156_10_gram41_run0 := by decide +kernel

private theorem box11156_10_gram41_run : box11156_10_gram39_right.bind (run row11156Orientation.signs 31 0x42b7b4a5b2a5a25472634263a243321054bab476b685b87386432170a3848793849387637263b3428790b4a5976493643264746354637063864365436043) = box11156_10_gram41_run0 :=
  box11156_10_gram41_run0_eq

def box11156_10_gram41 : Tree 12 := .close 31 0x42b7b4a5b2a5a25472634263a243321054bab476b685b87386432170a3848793849387637263b3428790b4a5976493643264746354637063864365436043
private theorem box11156_10_gram41_checked : box11156_10_gram41.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box11156_10_gram41_run (by decide +kernel)

def box11156_10_gram39 : Tree 12 := .split 13 0xa398a364849390433240a674a764936474636543a34174314031 3 6 (107737996205445) box11156_10_gram40 box11156_10_gram41
private theorem box11156_10_gram39_checked : box11156_10_gram39.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram38_left = true :=
  Tree.checkToFrom_split_eq box11156_10_gram39_run box11156_10_gram39_left_eq box11156_10_gram39_right_eq box11156_10_gram40_checked box11156_10_gram41_checked

private def box11156_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram38_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031))).map Grid.toRows)
private def box11156_10_gram42_run0 : Option (Grid 12) := box11156_10_gram42_run0Rows.map Grid.ofRows
private theorem box11156_10_gram42_run0_eq : (box11156_10_gram38_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031)) = box11156_10_gram42_run0 := by decide +kernel

private theorem box11156_10_gram42_run : box11156_10_gram38_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031) = box11156_10_gram42_run0 :=
  box11156_10_gram42_run0_eq

def box11156_10_gram42 : Tree 12 := .close 7 0x32b77263b3423240b4a554634031
private theorem box11156_10_gram42_checked : box11156_10_gram42.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box11156_10_gram42_run (by decide +kernel)

def box11156_10_gram38 : Tree 12 := .split 0 0x0 3 4 (34312486231282) box11156_10_gram39 box11156_10_gram42
private theorem box11156_10_gram38_checked : box11156_10_gram38.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram30_right = true :=
  Tree.checkToFrom_split_eq box11156_10_gram38_run box11156_10_gram38_left_eq box11156_10_gram38_right_eq box11156_10_gram39_checked box11156_10_gram42_checked

def box11156_10_gram30 : Tree 12 := .split 2 0x90414031 3 6 (102182511049365) box11156_10_gram31 box11156_10_gram38
private theorem box11156_10_gram30_checked : box11156_10_gram30.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram29_left = true :=
  Tree.checkToFrom_split_eq box11156_10_gram30_run box11156_10_gram30_left_eq box11156_10_gram30_right_eq box11156_10_gram31_checked box11156_10_gram38_checked

private def box11156_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram29_right.bind (run row11156Orientation.signs 9 0x6321213032b77263b3423240b4a554634031))).map Grid.toRows)
private def box11156_10_gram43_run0 : Option (Grid 12) := box11156_10_gram43_run0Rows.map Grid.ofRows
private theorem box11156_10_gram43_run0_eq : (box11156_10_gram29_right.bind (run row11156Orientation.signs 9 0x6321213032b77263b3423240b4a554634031)) = box11156_10_gram43_run0 := by decide +kernel

private theorem box11156_10_gram43_run : box11156_10_gram29_right.bind (run row11156Orientation.signs 9 0x6321213032b77263b3423240b4a554634031) = box11156_10_gram43_run0 :=
  box11156_10_gram43_run0_eq

def box11156_10_gram43 : Tree 12 := .close 9 0x6321213032b77263b3423240b4a554634031
private theorem box11156_10_gram43_checked : box11156_10_gram43.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box11156_10_gram43_run (by decide +kernel)

def box11156_10_gram29 : Tree 12 := .split 0 0x0 3 4 (44219253598314) box11156_10_gram30 box11156_10_gram43
private theorem box11156_10_gram29_checked : box11156_10_gram29.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box11156_10_gram29_run box11156_10_gram29_left_eq box11156_10_gram29_right_eq box11156_10_gram30_checked box11156_10_gram43_checked

def box11156_10_gram21 : Tree 12 := .split 0 0x0 3 6 (91071540737206) box11156_10_gram22 box11156_10_gram29
private theorem box11156_10_gram21_checked : box11156_10_gram21.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box11156_10_gram21_run box11156_10_gram21_left_eq box11156_10_gram21_right_eq box11156_10_gram22_checked box11156_10_gram29_checked

private def box11156_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram20_right.bind (run row11156Orientation.signs 4 0x9243324093644031))).map Grid.toRows)
private def box11156_10_gram44_run0 : Option (Grid 12) := box11156_10_gram44_run0Rows.map Grid.ofRows
private theorem box11156_10_gram44_run0_eq : (box11156_10_gram20_right.bind (run row11156Orientation.signs 4 0x9243324093644031)) = box11156_10_gram44_run0 := by decide +kernel

private theorem box11156_10_gram44_run : box11156_10_gram20_right.bind (run row11156Orientation.signs 4 0x9243324093644031) = box11156_10_gram44_run0 :=
  box11156_10_gram44_run0_eq

private def box11156_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram44_run0 0 0 3 6 (91071540737206) false).map Grid.toRows)
private def box11156_10_gram44_left : Option (Grid 12) := box11156_10_gram44_leftRows.map Grid.ofRows
private theorem box11156_10_gram44_left_eq : splitChild? row11156Orientation.signs box11156_10_gram44_run0 0 0 3 6 (91071540737206) false = box11156_10_gram44_left := by decide +kernel

private def box11156_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram44_run0 0 0 3 6 (91071540737206) true).map Grid.toRows)
private def box11156_10_gram44_right : Option (Grid 12) := box11156_10_gram44_rightRows.map Grid.ofRows
private theorem box11156_10_gram44_right_eq : splitChild? row11156Orientation.signs box11156_10_gram44_run0 0 0 3 6 (91071540737206) true = box11156_10_gram44_right := by decide +kernel

private def box11156_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram44_left.bind (run row11156Orientation.signs 5 0xb4a59264546342636031))).map Grid.toRows)
private def box11156_10_gram45_run0 : Option (Grid 12) := box11156_10_gram45_run0Rows.map Grid.ofRows
private theorem box11156_10_gram45_run0_eq : (box11156_10_gram44_left.bind (run row11156Orientation.signs 5 0xb4a59264546342636031)) = box11156_10_gram45_run0 := by decide +kernel

private theorem box11156_10_gram45_run : box11156_10_gram44_left.bind (run row11156Orientation.signs 5 0xb4a59264546342636031) = box11156_10_gram45_run0 :=
  box11156_10_gram45_run0_eq

private def box11156_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram45_run0 0 0 3 4 (83846323066442) false).map Grid.toRows)
private def box11156_10_gram45_left : Option (Grid 12) := box11156_10_gram45_leftRows.map Grid.ofRows
private theorem box11156_10_gram45_left_eq : splitChild? row11156Orientation.signs box11156_10_gram45_run0 0 0 3 4 (83846323066442) false = box11156_10_gram45_left := by decide +kernel

private def box11156_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram45_run0 0 0 3 4 (83846323066442) true).map Grid.toRows)
private def box11156_10_gram45_right : Option (Grid 12) := box11156_10_gram45_rightRows.map Grid.ofRows
private theorem box11156_10_gram45_right_eq : splitChild? row11156Orientation.signs box11156_10_gram45_run0 0 0 3 4 (83846323066442) true = box11156_10_gram45_right := by decide +kernel

private def box11156_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram45_left.bind (run row11156Orientation.signs 29 0xb372b34232b7b376b4a5b2a5a254b67372634263a243b34254baa398b4a5b632b432a340324054baa09893649062b342b4326032a34140313240))).map Grid.toRows)
private def box11156_10_gram46_run0 : Option (Grid 12) := box11156_10_gram46_run0Rows.map Grid.ofRows
private theorem box11156_10_gram46_run0_eq : (box11156_10_gram45_left.bind (run row11156Orientation.signs 29 0xb372b34232b7b376b4a5b2a5a254b67372634263a243b34254baa398b4a5b632b432a340324054baa09893649062b342b4326032a34140313240)) = box11156_10_gram46_run0 := by decide +kernel

private theorem box11156_10_gram46_run : box11156_10_gram45_left.bind (run row11156Orientation.signs 29 0xb372b34232b7b376b4a5b2a5a254b67372634263a243b34254baa398b4a5b632b432a340324054baa09893649062b342b4326032a34140313240) = box11156_10_gram46_run0 :=
  box11156_10_gram46_run0_eq

def box11156_10_gram46 : Tree 12 := .close 29 0xb372b34232b7b376b4a5b2a5a254b67372634263a243b34254baa398b4a5b632b432a340324054baa09893649062b342b4326032a34140313240
private theorem box11156_10_gram46_checked : box11156_10_gram46.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram45_left = true :=
  Tree.checkToFrom_close_eq box11156_10_gram46_run (by decide +kernel)

private def box11156_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram45_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_10_gram47_run0 : Option (Grid 12) := box11156_10_gram47_run0Rows.map Grid.ofRows
private theorem box11156_10_gram47_run0_eq : (box11156_10_gram45_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_10_gram47_run0 := by decide +kernel

private theorem box11156_10_gram47_run : box11156_10_gram45_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_10_gram47_run0 :=
  box11156_10_gram47_run0_eq

def box11156_10_gram47 : Tree 12 := .close 3 0x432032644031
private theorem box11156_10_gram47_checked : box11156_10_gram47.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box11156_10_gram47_run (by decide +kernel)

def box11156_10_gram45 : Tree 12 := .split 5 0xb4a59264546342636031 3 4 (83846323066442) box11156_10_gram46 box11156_10_gram47
private theorem box11156_10_gram45_checked : box11156_10_gram45.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box11156_10_gram45_run box11156_10_gram45_left_eq box11156_10_gram45_right_eq box11156_10_gram46_checked box11156_10_gram47_checked

private def box11156_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram44_right.bind (run row11156Orientation.signs 4 0x3120326421434362))).map Grid.toRows)
private def box11156_10_gram48_run0 : Option (Grid 12) := box11156_10_gram48_run0Rows.map Grid.ofRows
private theorem box11156_10_gram48_run0_eq : (box11156_10_gram44_right.bind (run row11156Orientation.signs 4 0x3120326421434362)) = box11156_10_gram48_run0 := by decide +kernel

private theorem box11156_10_gram48_run : box11156_10_gram44_right.bind (run row11156Orientation.signs 4 0x3120326421434362) = box11156_10_gram48_run0 :=
  box11156_10_gram48_run0_eq

def box11156_10_gram48 : Tree 12 := .close 4 0x3120326421434362
private theorem box11156_10_gram48_checked : box11156_10_gram48.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box11156_10_gram48_run (by decide +kernel)

def box11156_10_gram44 : Tree 12 := .split 4 0x9243324093644031 3 6 (91071540737206) box11156_10_gram45 box11156_10_gram48
private theorem box11156_10_gram44_checked : box11156_10_gram44.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box11156_10_gram44_run box11156_10_gram44_left_eq box11156_10_gram44_right_eq box11156_10_gram45_checked box11156_10_gram48_checked

def box11156_10_gram20 : Tree 12 := .split 0 0x0 3 4 (64032788332378) box11156_10_gram21 box11156_10_gram44
theorem box11156_10_gram20_checked : box11156_10_gram20.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box11156_10_gram20_run box11156_10_gram20_left_eq box11156_10_gram20_right_eq box11156_10_gram21_checked box11156_10_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
