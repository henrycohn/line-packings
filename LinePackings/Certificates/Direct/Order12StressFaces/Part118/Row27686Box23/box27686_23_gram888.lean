module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_23_gram888_run : box27686_23_gram852_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram852_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram852_right

private def box27686_23_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram852_right 0 0 3 7 (42514645235178) false).map Grid.toRows)
private def box27686_23_gram888_left : Option (Grid 12) := box27686_23_gram888_leftRows.map Grid.ofRows
private theorem box27686_23_gram888_left_eq : splitChild? row27686Orientation.signs box27686_23_gram852_right 0 0 3 7 (42514645235178) false = box27686_23_gram888_left := by decide +kernel

private def box27686_23_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram852_right 0 0 3 7 (42514645235178) true).map Grid.toRows)
private def box27686_23_gram888_right : Option (Grid 12) := box27686_23_gram888_rightRows.map Grid.ofRows
private theorem box27686_23_gram888_right_eq : splitChild? row27686Orientation.signs box27686_23_gram852_right 0 0 3 7 (42514645235178) true = box27686_23_gram888_right := by decide +kernel

private theorem box27686_23_gram889_run : box27686_23_gram888_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram888_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram888_left

private def box27686_23_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram888_left 0 0 1 7 (-94359057447180) false).map Grid.toRows)
private def box27686_23_gram889_left : Option (Grid 12) := box27686_23_gram889_leftRows.map Grid.ofRows
private theorem box27686_23_gram889_left_eq : splitChild? row27686Orientation.signs box27686_23_gram888_left 0 0 1 7 (-94359057447180) false = box27686_23_gram889_left := by decide +kernel

private def box27686_23_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram888_left 0 0 1 7 (-94359057447180) true).map Grid.toRows)
private def box27686_23_gram889_right : Option (Grid 12) := box27686_23_gram889_rightRows.map Grid.ofRows
private theorem box27686_23_gram889_right_eq : splitChild? row27686Orientation.signs box27686_23_gram888_left 0 0 1 7 (-94359057447180) true = box27686_23_gram889_right := by decide +kernel

private def box27686_23_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram889_left.bind (run row27686Orientation.signs 2 0xa4717031))).map Grid.toRows)
private def box27686_23_gram890_run0 : Option (Grid 12) := box27686_23_gram890_run0Rows.map Grid.ofRows
private theorem box27686_23_gram890_run0_eq : (box27686_23_gram889_left.bind (run row27686Orientation.signs 2 0xa4717031)) = box27686_23_gram890_run0 := by decide +kernel

private theorem box27686_23_gram890_run : box27686_23_gram889_left.bind (run row27686Orientation.signs 2 0xa4717031) = box27686_23_gram890_run0 :=
  box27686_23_gram890_run0_eq

private def box27686_23_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram890_run0 0 0 1 10 (94359057447178) false).map Grid.toRows)
private def box27686_23_gram890_left : Option (Grid 12) := box27686_23_gram890_leftRows.map Grid.ofRows
private theorem box27686_23_gram890_left_eq : splitChild? row27686Orientation.signs box27686_23_gram890_run0 0 0 1 10 (94359057447178) false = box27686_23_gram890_left := by decide +kernel

private def box27686_23_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram890_run0 0 0 1 10 (94359057447178) true).map Grid.toRows)
private def box27686_23_gram890_right : Option (Grid 12) := box27686_23_gram890_rightRows.map Grid.ofRows
private theorem box27686_23_gram890_right_eq : splitChild? row27686Orientation.signs box27686_23_gram890_run0 0 0 1 10 (94359057447178) true = box27686_23_gram890_right := by decide +kernel

private def box27686_23_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram890_left.bind (run row27686Orientation.signs 14 0x917497839180984084a7807387a187a3a34184934371435154a1a471))).map Grid.toRows)
private def box27686_23_gram891_run0 : Option (Grid 12) := box27686_23_gram891_run0Rows.map Grid.ofRows
private theorem box27686_23_gram891_run0_eq : (box27686_23_gram890_left.bind (run row27686Orientation.signs 14 0x917497839180984084a7807387a187a3a34184934371435154a1a471)) = box27686_23_gram891_run0 := by decide +kernel

private theorem box27686_23_gram891_run : box27686_23_gram890_left.bind (run row27686Orientation.signs 14 0x917497839180984084a7807387a187a3a34184934371435154a1a471) = box27686_23_gram891_run0 :=
  box27686_23_gram891_run0_eq

def box27686_23_gram891 : Tree 12 := .close 14 0x917497839180984084a7807387a187a3a34184934371435154a1a471
private theorem box27686_23_gram891_checked : box27686_23_gram891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram890_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram891_run (by decide +kernel)

private def box27686_23_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram890_right.bind (run row27686Orientation.signs 8 0x87a3a3414371435175a154a1a471a941))).map Grid.toRows)
private def box27686_23_gram892_run0 : Option (Grid 12) := box27686_23_gram892_run0Rows.map Grid.ofRows
private theorem box27686_23_gram892_run0_eq : (box27686_23_gram890_right.bind (run row27686Orientation.signs 8 0x87a3a3414371435175a154a1a471a941)) = box27686_23_gram892_run0 := by decide +kernel

private theorem box27686_23_gram892_run : box27686_23_gram890_right.bind (run row27686Orientation.signs 8 0x87a3a3414371435175a154a1a471a941) = box27686_23_gram892_run0 :=
  box27686_23_gram892_run0_eq

private def box27686_23_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram892_run0 0 0 3 7 (30678468893283) false).map Grid.toRows)
private def box27686_23_gram892_left : Option (Grid 12) := box27686_23_gram892_leftRows.map Grid.ofRows
private theorem box27686_23_gram892_left_eq : splitChild? row27686Orientation.signs box27686_23_gram892_run0 0 0 3 7 (30678468893283) false = box27686_23_gram892_left := by decide +kernel

private def box27686_23_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram892_run0 0 0 3 7 (30678468893283) true).map Grid.toRows)
private def box27686_23_gram892_right : Option (Grid 12) := box27686_23_gram892_rightRows.map Grid.ofRows
private theorem box27686_23_gram892_right_eq : splitChild? row27686Orientation.signs box27686_23_gram892_run0 0 0 3 7 (30678468893283) true = box27686_23_gram892_right := by decide +kernel

private def box27686_23_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram892_left.bind (run row27686Orientation.signs 9 0x97409741403187a391735073914343717031))).map Grid.toRows)
private def box27686_23_gram893_run0 : Option (Grid 12) := box27686_23_gram893_run0Rows.map Grid.ofRows
private theorem box27686_23_gram893_run0_eq : (box27686_23_gram892_left.bind (run row27686Orientation.signs 9 0x97409741403187a391735073914343717031)) = box27686_23_gram893_run0 := by decide +kernel

private theorem box27686_23_gram893_run : box27686_23_gram892_left.bind (run row27686Orientation.signs 9 0x97409741403187a391735073914343717031) = box27686_23_gram893_run0 :=
  box27686_23_gram893_run0_eq

private def box27686_23_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram893_run0 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram893_left : Option (Grid 12) := box27686_23_gram893_leftRows.map Grid.ofRows
private theorem box27686_23_gram893_left_eq : splitChild? row27686Orientation.signs box27686_23_gram893_run0 0 0 1 10 (105745263104631) false = box27686_23_gram893_left := by decide +kernel

private def box27686_23_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram893_run0 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram893_right : Option (Grid 12) := box27686_23_gram893_rightRows.map Grid.ofRows
private theorem box27686_23_gram893_right_eq : splitChild? row27686Orientation.signs box27686_23_gram893_run0 0 0 1 10 (105745263104631) true = box27686_23_gram893_right := by decide +kernel

private def box27686_23_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram893_left.bind (run row27686Orientation.signs 7 0x91749783987391809810807387a1))).map Grid.toRows)
private def box27686_23_gram894_run0 : Option (Grid 12) := box27686_23_gram894_run0Rows.map Grid.ofRows
private theorem box27686_23_gram894_run0_eq : (box27686_23_gram893_left.bind (run row27686Orientation.signs 7 0x91749783987391809810807387a1)) = box27686_23_gram894_run0 := by decide +kernel

private theorem box27686_23_gram894_run : box27686_23_gram893_left.bind (run row27686Orientation.signs 7 0x91749783987391809810807387a1) = box27686_23_gram894_run0 :=
  box27686_23_gram894_run0_eq

def box27686_23_gram894 : Tree 12 := .close 7 0x91749783987391809810807387a1
private theorem box27686_23_gram894_checked : box27686_23_gram894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram893_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram894_run (by decide +kernel)

private def box27686_23_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram893_right.bind (run row27686Orientation.signs 19 0xa980a94080a990a890a4a094a9839873a34198a0a9409810a983a073807387a1a471a051a341))).map Grid.toRows)
private def box27686_23_gram895_run0 : Option (Grid 12) := box27686_23_gram895_run0Rows.map Grid.ofRows
private theorem box27686_23_gram895_run0_eq : (box27686_23_gram893_right.bind (run row27686Orientation.signs 19 0xa980a94080a990a890a4a094a9839873a34198a0a9409810a983a073807387a1a471a051a341)) = box27686_23_gram895_run0 := by decide +kernel

private theorem box27686_23_gram895_run : box27686_23_gram893_right.bind (run row27686Orientation.signs 19 0xa980a94080a990a890a4a094a9839873a34198a0a9409810a983a073807387a1a471a051a341) = box27686_23_gram895_run0 :=
  box27686_23_gram895_run0_eq

def box27686_23_gram895 : Tree 12 := .close 19 0xa980a94080a990a890a4a094a9839873a34198a0a9409810a983a073807387a1a471a051a341
private theorem box27686_23_gram895_checked : box27686_23_gram895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram893_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram895_run (by decide +kernel)

def box27686_23_gram893 : Tree 12 := .split 9 0x97409741403187a391735073914343717031 1 10 (105745263104631) box27686_23_gram894 box27686_23_gram895
private theorem box27686_23_gram893_checked : box27686_23_gram893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram892_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram893_run box27686_23_gram893_left_eq box27686_23_gram893_right_eq box27686_23_gram894_checked box27686_23_gram895_checked

private def box27686_23_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram892_right.bind (run row27686Orientation.signs 29 0x807387a1809181909180917497839873807387a198a09870a940974087a3a983a0738073a0519741a3414031983087a391738073507343717031))).map Grid.toRows)
private def box27686_23_gram896_run0 : Option (Grid 12) := box27686_23_gram896_run0Rows.map Grid.ofRows
private theorem box27686_23_gram896_run0_eq : (box27686_23_gram892_right.bind (run row27686Orientation.signs 29 0x807387a1809181909180917497839873807387a198a09870a940974087a3a983a0738073a0519741a3414031983087a391738073507343717031)) = box27686_23_gram896_run0 := by decide +kernel

private theorem box27686_23_gram896_run : box27686_23_gram892_right.bind (run row27686Orientation.signs 29 0x807387a1809181909180917497839873807387a198a09870a940974087a3a983a0738073a0519741a3414031983087a391738073507343717031) = box27686_23_gram896_run0 :=
  box27686_23_gram896_run0_eq

def box27686_23_gram896 : Tree 12 := .close 29 0x807387a1809181909180917497839873807387a198a09870a940974087a3a983a0738073a0519741a3414031983087a391738073507343717031
private theorem box27686_23_gram896_checked : box27686_23_gram896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram892_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram896_run (by decide +kernel)

def box27686_23_gram892 : Tree 12 := .split 8 0x87a3a3414371435175a154a1a471a941 3 7 (30678468893283) box27686_23_gram893 box27686_23_gram896
private theorem box27686_23_gram892_checked : box27686_23_gram892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram890_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram892_run box27686_23_gram892_left_eq box27686_23_gram892_right_eq box27686_23_gram893_checked box27686_23_gram896_checked

def box27686_23_gram890 : Tree 12 := .split 2 0xa4717031 1 10 (94359057447178) box27686_23_gram891 box27686_23_gram892
private theorem box27686_23_gram890_checked : box27686_23_gram890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram889_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram890_run box27686_23_gram890_left_eq box27686_23_gram890_right_eq box27686_23_gram891_checked box27686_23_gram892_checked

private def box27686_23_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram889_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_23_gram897_run0 : Option (Grid 12) := box27686_23_gram897_run0Rows.map Grid.ofRows
private theorem box27686_23_gram897_run0_eq : (box27686_23_gram889_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_23_gram897_run0 := by decide +kernel

private theorem box27686_23_gram897_run : box27686_23_gram889_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_23_gram897_run0 :=
  box27686_23_gram897_run0_eq

private def box27686_23_gram897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram897_run0 0 0 1 10 (94359057447178) false).map Grid.toRows)
private def box27686_23_gram897_left : Option (Grid 12) := box27686_23_gram897_leftRows.map Grid.ofRows
private theorem box27686_23_gram897_left_eq : splitChild? row27686Orientation.signs box27686_23_gram897_run0 0 0 1 10 (94359057447178) false = box27686_23_gram897_left := by decide +kernel

private def box27686_23_gram897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram897_run0 0 0 1 10 (94359057447178) true).map Grid.toRows)
private def box27686_23_gram897_right : Option (Grid 12) := box27686_23_gram897_rightRows.map Grid.ofRows
private theorem box27686_23_gram897_right_eq : splitChild? row27686Orientation.signs box27686_23_gram897_run0 0 0 1 10 (94359057447178) true = box27686_23_gram897_right := by decide +kernel

private def box27686_23_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram897_left.bind (run row27686Orientation.signs 32 0x719881977194917497839873917387a1874197317194917481939783917387a1849081909810917497839810917497839840983084a7807387a187a3a471a371))).map Grid.toRows)
private def box27686_23_gram898_run0 : Option (Grid 12) := box27686_23_gram898_run0Rows.map Grid.ofRows
private theorem box27686_23_gram898_run0_eq : (box27686_23_gram897_left.bind (run row27686Orientation.signs 32 0x719881977194917497839873917387a1874197317194917481939783917387a1849081909810917497839810917497839840983084a7807387a187a3a471a371)) = box27686_23_gram898_run0 := by decide +kernel

private theorem box27686_23_gram898_run : box27686_23_gram897_left.bind (run row27686Orientation.signs 32 0x719881977194917497839873917387a1874197317194917481939783917387a1849081909810917497839810917497839840983084a7807387a187a3a471a371) = box27686_23_gram898_run0 :=
  box27686_23_gram898_run0_eq

def box27686_23_gram898 : Tree 12 := .close 32 0x719881977194917497839873917387a1874197317194917481939783917387a1849081909810917497839810917497839840983084a7807387a187a3a471a371
private theorem box27686_23_gram898_checked : box27686_23_gram898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram897_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram898_run (by decide +kernel)

private def box27686_23_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram897_right.bind (run row27686Orientation.signs 5 0xa341437143a7a471a371))).map Grid.toRows)
private def box27686_23_gram899_run0 : Option (Grid 12) := box27686_23_gram899_run0Rows.map Grid.ofRows
private theorem box27686_23_gram899_run0_eq : (box27686_23_gram897_right.bind (run row27686Orientation.signs 5 0xa341437143a7a471a371)) = box27686_23_gram899_run0 := by decide +kernel

private theorem box27686_23_gram899_run : box27686_23_gram897_right.bind (run row27686Orientation.signs 5 0xa341437143a7a471a371) = box27686_23_gram899_run0 :=
  box27686_23_gram899_run0_eq

private def box27686_23_gram899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram899_run0 0 0 3 7 (30678468893283) false).map Grid.toRows)
private def box27686_23_gram899_left : Option (Grid 12) := box27686_23_gram899_leftRows.map Grid.ofRows
private theorem box27686_23_gram899_left_eq : splitChild? row27686Orientation.signs box27686_23_gram899_run0 0 0 3 7 (30678468893283) false = box27686_23_gram899_left := by decide +kernel

private def box27686_23_gram899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram899_run0 0 0 3 7 (30678468893283) true).map Grid.toRows)
private def box27686_23_gram899_right : Option (Grid 12) := box27686_23_gram899_rightRows.map Grid.ofRows
private theorem box27686_23_gram899_right_eq : splitChild? row27686Orientation.signs box27686_23_gram899_run0 0 0 3 7 (30678468893283) true = box27686_23_gram899_right := by decide +kernel

private def box27686_23_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram899_left.bind (run row27686Orientation.signs 4 0xa34187a3a3714371))).map Grid.toRows)
private def box27686_23_gram900_run0 : Option (Grid 12) := box27686_23_gram900_run0Rows.map Grid.ofRows
private theorem box27686_23_gram900_run0_eq : (box27686_23_gram899_left.bind (run row27686Orientation.signs 4 0xa34187a3a3714371)) = box27686_23_gram900_run0 := by decide +kernel

private theorem box27686_23_gram900_run : box27686_23_gram899_left.bind (run row27686Orientation.signs 4 0xa34187a3a3714371) = box27686_23_gram900_run0 :=
  box27686_23_gram900_run0_eq

private def box27686_23_gram900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram900_run0 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram900_left : Option (Grid 12) := box27686_23_gram900_leftRows.map Grid.ofRows
private theorem box27686_23_gram900_left_eq : splitChild? row27686Orientation.signs box27686_23_gram900_run0 0 0 1 7 (-82972851789727) false = box27686_23_gram900_left := by decide +kernel

private def box27686_23_gram900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram900_run0 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram900_right : Option (Grid 12) := box27686_23_gram900_rightRows.map Grid.ofRows
private theorem box27686_23_gram900_right_eq : splitChild? row27686Orientation.signs box27686_23_gram900_run0 0 0 1 7 (-82972851789727) true = box27686_23_gram900_right := by decide +kernel

private def box27686_23_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram900_left.bind (run row27686Orientation.signs 28 0x80a4a0848073809184a0a490a940a094917487a38493a98397839873a0738073a34197314031981087a38073914387a1a471a37143717031))).map Grid.toRows)
private def box27686_23_gram901_run0 : Option (Grid 12) := box27686_23_gram901_run0Rows.map Grid.ofRows
private theorem box27686_23_gram901_run0_eq : (box27686_23_gram900_left.bind (run row27686Orientation.signs 28 0x80a4a0848073809184a0a490a940a094917487a38493a98397839873a0738073a34197314031981087a38073914387a1a471a37143717031)) = box27686_23_gram901_run0 := by decide +kernel

private theorem box27686_23_gram901_run : box27686_23_gram900_left.bind (run row27686Orientation.signs 28 0x80a4a0848073809184a0a490a940a094917487a38493a98397839873a0738073a34197314031981087a38073914387a1a471a37143717031) = box27686_23_gram901_run0 :=
  box27686_23_gram901_run0_eq

def box27686_23_gram901 : Tree 12 := .close 28 0x80a4a0848073809184a0a490a940a094917487a38493a98397839873a0738073a34197314031981087a38073914387a1a471a37143717031
private theorem box27686_23_gram901_checked : box27686_23_gram901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram900_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram901_run (by decide +kernel)

private def box27686_23_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram900_right.bind (run row27686Orientation.signs 32 0x52b6b284b573b2738273527387a1b781b48184718741b398b198b794b18491749783b18398739173817387a1847187419731b39891749783817387a1874198408173807384718741423184a087a3849381732173a07380735371a34140313270981087a38073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_23_gram902_run0 : Option (Grid 12) := box27686_23_gram902_run0Rows.map Grid.ofRows
private theorem box27686_23_gram902_run0_eq : (box27686_23_gram900_right.bind (run row27686Orientation.signs 32 0x52b6b284b573b2738273527387a1b781b48184718741b398b198b794b18491749783b18398739173817387a1847187419731b39891749783817387a1874198408173807384718741423184a087a3849381732173a07380735371a34140313270981087a38073914387a175a1a471a37143717031)) = box27686_23_gram902_run0 := by decide +kernel

private def box27686_23_gram902_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram902_run0.bind (run row27686Orientation.signs 26 0x52b6b284b573b2738273527387a1b781b48184718741b398b198b794b18491749783b18398739173817387a1847187419731b398))).map Grid.toRows)
private def box27686_23_gram902_run32 : Option (Grid 12) := box27686_23_gram902_run32Rows.map Grid.ofRows
private theorem box27686_23_gram902_run32_eq : (box27686_23_gram902_run0.bind (run row27686Orientation.signs 26 0x52b6b284b573b2738273527387a1b781b48184718741b398b198b794b18491749783b18398739173817387a1847187419731b398)) = box27686_23_gram902_run32 := by decide +kernel

private theorem box27686_23_gram902_run : box27686_23_gram900_right.bind (run row27686Orientation.signs 58 0x52b6b284b573b2738273527387a1b781b48184718741b398b198b794b18491749783b18398739173817387a1847187419731b39891749783817387a1874198408173807384718741423184a087a3849381732173a07380735371a34140313270981087a38073914387a175a1a471a37143717031) = box27686_23_gram902_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x52b6b284b573b2738273527387a1b781b48184718741b398b198b794b18491749783b18398739173817387a1847187419731b39891749783817387a1874198408173807384718741423184a087a3849381732173a07380735371a34140313270981087a38073914387a175a1a471a37143717031 box27686_23_gram902_run0_eq (box27686_23_gram902_run32_eq)

def box27686_23_gram902 : Tree 12 := .close 58 0x52b6b284b573b2738273527387a1b781b48184718741b398b198b794b18491749783b18398739173817387a1847187419731b39891749783817387a1874198408173807384718741423184a087a3849381732173a07380735371a34140313270981087a38073914387a175a1a471a37143717031
private theorem box27686_23_gram902_checked : box27686_23_gram902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram900_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram902_run (by decide +kernel)

def box27686_23_gram900 : Tree 12 := .split 4 0xa34187a3a3714371 1 7 (-82972851789727) box27686_23_gram901 box27686_23_gram902
private theorem box27686_23_gram900_checked : box27686_23_gram900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram899_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram900_run box27686_23_gram900_left_eq box27686_23_gram900_right_eq box27686_23_gram901_checked box27686_23_gram902_checked

private def box27686_23_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram899_right.bind (run row27686Orientation.signs 14 0x984084939840849398408473807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_23_gram903_run0 : Option (Grid 12) := box27686_23_gram903_run0Rows.map Grid.ofRows
private theorem box27686_23_gram903_run0_eq : (box27686_23_gram899_right.bind (run row27686Orientation.signs 14 0x984084939840849398408473807387a1403187a38493a37143717031)) = box27686_23_gram903_run0 := by decide +kernel

private theorem box27686_23_gram903_run : box27686_23_gram899_right.bind (run row27686Orientation.signs 14 0x984084939840849398408473807387a1403187a38493a37143717031) = box27686_23_gram903_run0 :=
  box27686_23_gram903_run0_eq

private def box27686_23_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram903_run0 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram903_left : Option (Grid 12) := box27686_23_gram903_leftRows.map Grid.ofRows
private theorem box27686_23_gram903_left_eq : splitChild? row27686Orientation.signs box27686_23_gram903_run0 0 0 1 7 (-82972851789727) false = box27686_23_gram903_left := by decide +kernel

private def box27686_23_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram903_run0 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram903_right : Option (Grid 12) := box27686_23_gram903_rightRows.map Grid.ofRows
private theorem box27686_23_gram903_right_eq : splitChild? row27686Orientation.signs box27686_23_gram903_run0 0 0 1 7 (-82972851789727) true = box27686_23_gram903_right := by decide +kernel

private def box27686_23_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram903_left.bind (run row27686Orientation.signs 22 0xa084a083807380918471914091a487a38493a983a341403184a0a9409810a983a0739143a471a37143717031))).map Grid.toRows)
private def box27686_23_gram904_run0 : Option (Grid 12) := box27686_23_gram904_run0Rows.map Grid.ofRows
private theorem box27686_23_gram904_run0_eq : (box27686_23_gram903_left.bind (run row27686Orientation.signs 22 0xa084a083807380918471914091a487a38493a983a341403184a0a9409810a983a0739143a471a37143717031)) = box27686_23_gram904_run0 := by decide +kernel

private theorem box27686_23_gram904_run : box27686_23_gram903_left.bind (run row27686Orientation.signs 22 0xa084a083807380918471914091a487a38493a983a341403184a0a9409810a983a0739143a471a37143717031) = box27686_23_gram904_run0 :=
  box27686_23_gram904_run0_eq

def box27686_23_gram904 : Tree 12 := .close 22 0xa084a083807380918471914091a487a38493a983a341403184a0a9409810a983a0739143a471a37143717031
private theorem box27686_23_gram904_checked : box27686_23_gram904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram903_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram904_run (by decide +kernel)

private def box27686_23_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram903_right.bind (run row27686Orientation.signs 32 0x7193978387a18190981091749783807387a18091903191749783817387a187418193987384719740914087a38493a3419731403184a09810a0739143a471a37143717031))).map Grid.toRows)
private def box27686_23_gram905_run0 : Option (Grid 12) := box27686_23_gram905_run0Rows.map Grid.ofRows
private theorem box27686_23_gram905_run0_eq : (box27686_23_gram903_right.bind (run row27686Orientation.signs 32 0x7193978387a18190981091749783807387a18091903191749783817387a187418193987384719740914087a38493a3419731403184a09810a0739143a471a37143717031)) = box27686_23_gram905_run0 := by decide +kernel

private def box27686_23_gram905_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram905_run0.bind (run row27686Orientation.signs 2 0x71939783))).map Grid.toRows)
private def box27686_23_gram905_run32 : Option (Grid 12) := box27686_23_gram905_run32Rows.map Grid.ofRows
private theorem box27686_23_gram905_run32_eq : (box27686_23_gram905_run0.bind (run row27686Orientation.signs 2 0x71939783)) = box27686_23_gram905_run32 := by decide +kernel

private theorem box27686_23_gram905_run : box27686_23_gram903_right.bind (run row27686Orientation.signs 34 0x7193978387a18190981091749783807387a18091903191749783817387a187418193987384719740914087a38493a3419731403184a09810a0739143a471a37143717031) = box27686_23_gram905_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x7193978387a18190981091749783807387a18091903191749783817387a187418193987384719740914087a38493a3419731403184a09810a0739143a471a37143717031 box27686_23_gram905_run0_eq (box27686_23_gram905_run32_eq)

def box27686_23_gram905 : Tree 12 := .close 34 0x7193978387a18190981091749783807387a18091903191749783817387a187418193987384719740914087a38493a3419731403184a09810a0739143a471a37143717031
private theorem box27686_23_gram905_checked : box27686_23_gram905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram903_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram905_run (by decide +kernel)

def box27686_23_gram903 : Tree 12 := .split 14 0x984084939840849398408473807387a1403187a38493a37143717031 1 7 (-82972851789727) box27686_23_gram904 box27686_23_gram905
private theorem box27686_23_gram903_checked : box27686_23_gram903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram899_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram903_run box27686_23_gram903_left_eq box27686_23_gram903_right_eq box27686_23_gram904_checked box27686_23_gram905_checked

def box27686_23_gram899 : Tree 12 := .split 5 0xa341437143a7a471a371 3 7 (30678468893283) box27686_23_gram900 box27686_23_gram903
private theorem box27686_23_gram899_checked : box27686_23_gram899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram897_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram899_run box27686_23_gram899_left_eq box27686_23_gram899_right_eq box27686_23_gram900_checked box27686_23_gram903_checked

def box27686_23_gram897 : Tree 12 := .split 2 0x84717031 1 10 (94359057447178) box27686_23_gram898 box27686_23_gram899
private theorem box27686_23_gram897_checked : box27686_23_gram897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram889_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram897_run box27686_23_gram897_left_eq box27686_23_gram897_right_eq box27686_23_gram898_checked box27686_23_gram899_checked

def box27686_23_gram889 : Tree 12 := .split 0 0x0 1 7 (-94359057447180) box27686_23_gram890 box27686_23_gram897
private theorem box27686_23_gram889_checked : box27686_23_gram889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram888_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram889_run box27686_23_gram889_left_eq box27686_23_gram889_right_eq box27686_23_gram890_checked box27686_23_gram897_checked

private theorem box27686_23_gram906_run : box27686_23_gram888_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram888_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram888_right

private def box27686_23_gram906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram888_right 0 0 1 7 (-94359057447180) false).map Grid.toRows)
private def box27686_23_gram906_left : Option (Grid 12) := box27686_23_gram906_leftRows.map Grid.ofRows
private theorem box27686_23_gram906_left_eq : splitChild? row27686Orientation.signs box27686_23_gram888_right 0 0 1 7 (-94359057447180) false = box27686_23_gram906_left := by decide +kernel

private def box27686_23_gram906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram888_right 0 0 1 7 (-94359057447180) true).map Grid.toRows)
private def box27686_23_gram906_right : Option (Grid 12) := box27686_23_gram906_rightRows.map Grid.ofRows
private theorem box27686_23_gram906_right_eq : splitChild? row27686Orientation.signs box27686_23_gram888_right 0 0 1 7 (-94359057447180) true = box27686_23_gram906_right := by decide +kernel

private def box27686_23_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram906_left.bind (run row27686Orientation.signs 3 0x917397317031))).map Grid.toRows)
private def box27686_23_gram907_run0 : Option (Grid 12) := box27686_23_gram907_run0Rows.map Grid.ofRows
private theorem box27686_23_gram907_run0_eq : (box27686_23_gram906_left.bind (run row27686Orientation.signs 3 0x917397317031)) = box27686_23_gram907_run0 := by decide +kernel

private theorem box27686_23_gram907_run : box27686_23_gram906_left.bind (run row27686Orientation.signs 3 0x917397317031) = box27686_23_gram907_run0 :=
  box27686_23_gram907_run0_eq

private def box27686_23_gram907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram907_run0 0 0 1 10 (94359057447178) false).map Grid.toRows)
private def box27686_23_gram907_left : Option (Grid 12) := box27686_23_gram907_leftRows.map Grid.ofRows
private theorem box27686_23_gram907_left_eq : splitChild? row27686Orientation.signs box27686_23_gram907_run0 0 0 1 10 (94359057447178) false = box27686_23_gram907_left := by decide +kernel

private def box27686_23_gram907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram907_run0 0 0 1 10 (94359057447178) true).map Grid.toRows)
private def box27686_23_gram907_right : Option (Grid 12) := box27686_23_gram907_rightRows.map Grid.ofRows
private theorem box27686_23_gram907_right_eq : splitChild? row27686Orientation.signs box27686_23_gram907_run0 0 0 1 10 (94359057447178) true = box27686_23_gram907_right := by decide +kernel

private def box27686_23_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram907_left.bind (run row27686Orientation.signs 7 0xa34143714351a94175a154a1a471))).map Grid.toRows)
private def box27686_23_gram908_run0 : Option (Grid 12) := box27686_23_gram908_run0Rows.map Grid.ofRows
private theorem box27686_23_gram908_run0_eq : (box27686_23_gram907_left.bind (run row27686Orientation.signs 7 0xa34143714351a94175a154a1a471)) = box27686_23_gram908_run0 := by decide +kernel

private theorem box27686_23_gram908_run : box27686_23_gram907_left.bind (run row27686Orientation.signs 7 0xa34143714351a94175a154a1a471) = box27686_23_gram908_run0 :=
  box27686_23_gram908_run0_eq

private def box27686_23_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram908_run0 0 0 3 7 (54350821577073) false).map Grid.toRows)
private def box27686_23_gram908_left : Option (Grid 12) := box27686_23_gram908_leftRows.map Grid.ofRows
private theorem box27686_23_gram908_left_eq : splitChild? row27686Orientation.signs box27686_23_gram908_run0 0 0 3 7 (54350821577073) false = box27686_23_gram908_left := by decide +kernel

private def box27686_23_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram908_run0 0 0 3 7 (54350821577073) true).map Grid.toRows)
private def box27686_23_gram908_right : Option (Grid 12) := box27686_23_gram908_rightRows.map Grid.ofRows
private theorem box27686_23_gram908_right_eq : splitChild? row27686Orientation.signs box27686_23_gram908_run0 0 0 3 7 (54350821577073) true = box27686_23_gram908_right := by decide +kernel

private def box27686_23_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram908_left.bind (run row27686Orientation.signs 12 0x9074978340818490983084a7807387a187a38493a3717031))).map Grid.toRows)
private def box27686_23_gram909_run0 : Option (Grid 12) := box27686_23_gram909_run0Rows.map Grid.ofRows
private theorem box27686_23_gram909_run0_eq : (box27686_23_gram908_left.bind (run row27686Orientation.signs 12 0x9074978340818490983084a7807387a187a38493a3717031)) = box27686_23_gram909_run0 := by decide +kernel

private theorem box27686_23_gram909_run : box27686_23_gram908_left.bind (run row27686Orientation.signs 12 0x9074978340818490983084a7807387a187a38493a3717031) = box27686_23_gram909_run0 :=
  box27686_23_gram909_run0_eq

def box27686_23_gram909 : Tree 12 := .close 12 0x9074978340818490983084a7807387a187a38493a3717031
private theorem box27686_23_gram909_checked : box27686_23_gram909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram908_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram909_run (by decide +kernel)

private def box27686_23_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram908_right.bind (run row27686Orientation.signs 9 0xa94098308073a051403187a3a07350737031))).map Grid.toRows)
private def box27686_23_gram910_run0 : Option (Grid 12) := box27686_23_gram910_run0Rows.map Grid.ofRows
private theorem box27686_23_gram910_run0_eq : (box27686_23_gram908_right.bind (run row27686Orientation.signs 9 0xa94098308073a051403187a3a07350737031)) = box27686_23_gram910_run0 := by decide +kernel

private theorem box27686_23_gram910_run : box27686_23_gram908_right.bind (run row27686Orientation.signs 9 0xa94098308073a051403187a3a07350737031) = box27686_23_gram910_run0 :=
  box27686_23_gram910_run0_eq

private def box27686_23_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram910_run0 0 0 1 7 (-105745263104633) false).map Grid.toRows)
private def box27686_23_gram910_left : Option (Grid 12) := box27686_23_gram910_leftRows.map Grid.ofRows
private theorem box27686_23_gram910_left_eq : splitChild? row27686Orientation.signs box27686_23_gram910_run0 0 0 1 7 (-105745263104633) false = box27686_23_gram910_left := by decide +kernel

private def box27686_23_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram910_run0 0 0 1 7 (-105745263104633) true).map Grid.toRows)
private def box27686_23_gram910_right : Option (Grid 12) := box27686_23_gram910_rightRows.map Grid.ofRows
private theorem box27686_23_gram910_right_eq : splitChild? row27686Orientation.signs box27686_23_gram910_run0 0 0 1 7 (-105745263104633) true = box27686_23_gram910_right := by decide +kernel

private def box27686_23_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram910_left.bind (run row27686Orientation.signs 9 0x987387a198a0974087a3a983a073a3717031))).map Grid.toRows)
private def box27686_23_gram911_run0 : Option (Grid 12) := box27686_23_gram911_run0Rows.map Grid.ofRows
private theorem box27686_23_gram911_run0_eq : (box27686_23_gram910_left.bind (run row27686Orientation.signs 9 0x987387a198a0974087a3a983a073a3717031)) = box27686_23_gram911_run0 := by decide +kernel

private theorem box27686_23_gram911_run : box27686_23_gram910_left.bind (run row27686Orientation.signs 9 0x987387a198a0974087a3a983a073a3717031) = box27686_23_gram911_run0 :=
  box27686_23_gram911_run0_eq

def box27686_23_gram911 : Tree 12 := .close 9 0x987387a198a0974087a3a983a073a3717031
private theorem box27686_23_gram911_checked : box27686_23_gram911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram910_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram911_run (by decide +kernel)

private def box27686_23_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram910_right.bind (run row27686Orientation.signs 8 0x913090a89174a9839783807387a1a371))).map Grid.toRows)
private def box27686_23_gram912_run0 : Option (Grid 12) := box27686_23_gram912_run0Rows.map Grid.ofRows
private theorem box27686_23_gram912_run0_eq : (box27686_23_gram910_right.bind (run row27686Orientation.signs 8 0x913090a89174a9839783807387a1a371)) = box27686_23_gram912_run0 := by decide +kernel

private theorem box27686_23_gram912_run : box27686_23_gram910_right.bind (run row27686Orientation.signs 8 0x913090a89174a9839783807387a1a371) = box27686_23_gram912_run0 :=
  box27686_23_gram912_run0_eq

def box27686_23_gram912 : Tree 12 := .close 8 0x913090a89174a9839783807387a1a371
private theorem box27686_23_gram912_checked : box27686_23_gram912.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram910_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram912_run (by decide +kernel)

def box27686_23_gram910 : Tree 12 := .split 9 0xa94098308073a051403187a3a07350737031 1 7 (-105745263104633) box27686_23_gram911 box27686_23_gram912
private theorem box27686_23_gram910_checked : box27686_23_gram910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram908_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram910_run box27686_23_gram910_left_eq box27686_23_gram910_right_eq box27686_23_gram911_checked box27686_23_gram912_checked

def box27686_23_gram908 : Tree 12 := .split 7 0xa34143714351a94175a154a1a471 3 7 (54350821577073) box27686_23_gram909 box27686_23_gram910
private theorem box27686_23_gram908_checked : box27686_23_gram908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram907_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram908_run box27686_23_gram908_left_eq box27686_23_gram908_right_eq box27686_23_gram909_checked box27686_23_gram910_checked

private def box27686_23_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram907_right.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a471a941))).map Grid.toRows)
private def box27686_23_gram913_run0 : Option (Grid 12) := box27686_23_gram913_run0Rows.map Grid.ofRows
private theorem box27686_23_gram913_run0_eq : (box27686_23_gram907_right.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a471a941)) = box27686_23_gram913_run0 := by decide +kernel

private theorem box27686_23_gram913_run : box27686_23_gram907_right.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a471a941) = box27686_23_gram913_run0 :=
  box27686_23_gram913_run0_eq

private def box27686_23_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram913_run0 0 0 3 7 (54350821577073) false).map Grid.toRows)
private def box27686_23_gram913_left : Option (Grid 12) := box27686_23_gram913_leftRows.map Grid.ofRows
private theorem box27686_23_gram913_left_eq : splitChild? row27686Orientation.signs box27686_23_gram913_run0 0 0 3 7 (54350821577073) false = box27686_23_gram913_left := by decide +kernel

private def box27686_23_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram913_run0 0 0 3 7 (54350821577073) true).map Grid.toRows)
private def box27686_23_gram913_right : Option (Grid 12) := box27686_23_gram913_rightRows.map Grid.ofRows
private theorem box27686_23_gram913_right_eq : splitChild? row27686Orientation.signs box27686_23_gram913_run0 0 0 3 7 (54350821577073) true = box27686_23_gram913_right := by decide +kernel

private def box27686_23_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram913_left.bind (run row27686Orientation.signs 21 0x981091749783807387a1819391749783987398a0a98380739871a940974087a3a073a341403143717031))).map Grid.toRows)
private def box27686_23_gram914_run0 : Option (Grid 12) := box27686_23_gram914_run0Rows.map Grid.ofRows
private theorem box27686_23_gram914_run0_eq : (box27686_23_gram913_left.bind (run row27686Orientation.signs 21 0x981091749783807387a1819391749783987398a0a98380739871a940974087a3a073a341403143717031)) = box27686_23_gram914_run0 := by decide +kernel

private theorem box27686_23_gram914_run : box27686_23_gram913_left.bind (run row27686Orientation.signs 21 0x981091749783807387a1819391749783987398a0a98380739871a940974087a3a073a341403143717031) = box27686_23_gram914_run0 :=
  box27686_23_gram914_run0_eq

def box27686_23_gram914 : Tree 12 := .close 21 0x981091749783807387a1819391749783987398a0a98380739871a940974087a3a073a341403143717031
private theorem box27686_23_gram914_checked : box27686_23_gram914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram913_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram914_run (by decide +kernel)

private def box27686_23_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram913_right.bind (run row27686Orientation.signs 5 0x97404031917343717031))).map Grid.toRows)
private def box27686_23_gram915_run0 : Option (Grid 12) := box27686_23_gram915_run0Rows.map Grid.ofRows
private theorem box27686_23_gram915_run0_eq : (box27686_23_gram913_right.bind (run row27686Orientation.signs 5 0x97404031917343717031)) = box27686_23_gram915_run0 := by decide +kernel

private theorem box27686_23_gram915_run : box27686_23_gram913_right.bind (run row27686Orientation.signs 5 0x97404031917343717031) = box27686_23_gram915_run0 :=
  box27686_23_gram915_run0_eq

private def box27686_23_gram915_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram915_run0 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram915_left : Option (Grid 12) := box27686_23_gram915_leftRows.map Grid.ofRows
private theorem box27686_23_gram915_left_eq : splitChild? row27686Orientation.signs box27686_23_gram915_run0 0 0 1 10 (105745263104631) false = box27686_23_gram915_left := by decide +kernel

private def box27686_23_gram915_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram915_run0 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram915_right : Option (Grid 12) := box27686_23_gram915_rightRows.map Grid.ofRows
private theorem box27686_23_gram915_right_eq : splitChild? row27686Orientation.signs box27686_23_gram915_run0 0 0 1 10 (105745263104631) true = box27686_23_gram915_right := by decide +kernel

private def box27686_23_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram915_left.bind (run row27686Orientation.signs 12 0x90a8a983807387a19871a341a94087a3a073a471a051a341))).map Grid.toRows)
private def box27686_23_gram916_run0 : Option (Grid 12) := box27686_23_gram916_run0Rows.map Grid.ofRows
private theorem box27686_23_gram916_run0_eq : (box27686_23_gram915_left.bind (run row27686Orientation.signs 12 0x90a8a983807387a19871a341a94087a3a073a471a051a341)) = box27686_23_gram916_run0 := by decide +kernel

private theorem box27686_23_gram916_run : box27686_23_gram915_left.bind (run row27686Orientation.signs 12 0x90a8a983807387a19871a341a94087a3a073a471a051a341) = box27686_23_gram916_run0 :=
  box27686_23_gram916_run0_eq

def box27686_23_gram916 : Tree 12 := .close 12 0x90a8a983807387a19871a341a94087a3a073a471a051a341
private theorem box27686_23_gram916_checked : box27686_23_gram916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram915_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram916_run (by decide +kernel)

private def box27686_23_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram915_right.bind (run row27686Orientation.signs 29 0xa1949174a983978387a1a34198a0a490a9809870a940974087a3a983a0738073a3414031987087a3807343517051a34187a354a1a471a051a341))).map Grid.toRows)
private def box27686_23_gram917_run0 : Option (Grid 12) := box27686_23_gram917_run0Rows.map Grid.ofRows
private theorem box27686_23_gram917_run0_eq : (box27686_23_gram915_right.bind (run row27686Orientation.signs 29 0xa1949174a983978387a1a34198a0a490a9809870a940974087a3a983a0738073a3414031987087a3807343517051a34187a354a1a471a051a341)) = box27686_23_gram917_run0 := by decide +kernel

private theorem box27686_23_gram917_run : box27686_23_gram915_right.bind (run row27686Orientation.signs 29 0xa1949174a983978387a1a34198a0a490a9809870a940974087a3a983a0738073a3414031987087a3807343517051a34187a354a1a471a051a341) = box27686_23_gram917_run0 :=
  box27686_23_gram917_run0_eq

def box27686_23_gram917 : Tree 12 := .close 29 0xa1949174a983978387a1a34198a0a490a9809870a940974087a3a983a0738073a3414031987087a3807343517051a34187a354a1a471a051a341
private theorem box27686_23_gram917_checked : box27686_23_gram917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram915_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram917_run (by decide +kernel)

def box27686_23_gram915 : Tree 12 := .split 5 0x97404031917343717031 1 10 (105745263104631) box27686_23_gram916 box27686_23_gram917
private theorem box27686_23_gram915_checked : box27686_23_gram915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram913_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram915_run box27686_23_gram915_left_eq box27686_23_gram915_right_eq box27686_23_gram916_checked box27686_23_gram917_checked

def box27686_23_gram913 : Tree 12 := .split 7 0x4351a051507375a154a1a471a941 3 7 (54350821577073) box27686_23_gram914 box27686_23_gram915
private theorem box27686_23_gram913_checked : box27686_23_gram913.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram907_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram913_run box27686_23_gram913_left_eq box27686_23_gram913_right_eq box27686_23_gram914_checked box27686_23_gram915_checked

def box27686_23_gram907 : Tree 12 := .split 3 0x917397317031 1 10 (94359057447178) box27686_23_gram908 box27686_23_gram913
private theorem box27686_23_gram907_checked : box27686_23_gram907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram906_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram907_run box27686_23_gram907_left_eq box27686_23_gram907_right_eq box27686_23_gram908_checked box27686_23_gram913_checked

private def box27686_23_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram906_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_23_gram918_run0 : Option (Grid 12) := box27686_23_gram918_run0Rows.map Grid.ofRows
private theorem box27686_23_gram918_run0_eq : (box27686_23_gram906_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_23_gram918_run0 := by decide +kernel

private theorem box27686_23_gram918_run : box27686_23_gram906_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_23_gram918_run0 :=
  box27686_23_gram918_run0_eq

private def box27686_23_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram918_run0 0 0 1 10 (94359057447178) false).map Grid.toRows)
private def box27686_23_gram918_left : Option (Grid 12) := box27686_23_gram918_leftRows.map Grid.ofRows
private theorem box27686_23_gram918_left_eq : splitChild? row27686Orientation.signs box27686_23_gram918_run0 0 0 1 10 (94359057447178) false = box27686_23_gram918_left := by decide +kernel

private def box27686_23_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram918_run0 0 0 1 10 (94359057447178) true).map Grid.toRows)
private def box27686_23_gram918_right : Option (Grid 12) := box27686_23_gram918_rightRows.map Grid.ofRows
private theorem box27686_23_gram918_right_eq : splitChild? row27686Orientation.signs box27686_23_gram918_run0 0 0 1 10 (94359057447178) true = box27686_23_gram918_right := by decide +kernel

private def box27686_23_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram918_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_23_gram919_run0 : Option (Grid 12) := box27686_23_gram919_run0Rows.map Grid.ofRows
private theorem box27686_23_gram919_run0_eq : (box27686_23_gram918_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_23_gram919_run0 := by decide +kernel

private theorem box27686_23_gram919_run : box27686_23_gram918_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_23_gram919_run0 :=
  box27686_23_gram919_run0_eq

private def box27686_23_gram919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram919_run0 0 0 3 7 (54350821577073) false).map Grid.toRows)
private def box27686_23_gram919_left : Option (Grid 12) := box27686_23_gram919_leftRows.map Grid.ofRows
private theorem box27686_23_gram919_left_eq : splitChild? row27686Orientation.signs box27686_23_gram919_run0 0 0 3 7 (54350821577073) false = box27686_23_gram919_left := by decide +kernel

private def box27686_23_gram919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram919_run0 0 0 3 7 (54350821577073) true).map Grid.toRows)
private def box27686_23_gram919_right : Option (Grid 12) := box27686_23_gram919_rightRows.map Grid.ofRows
private theorem box27686_23_gram919_right_eq : splitChild? row27686Orientation.signs box27686_23_gram919_run0 0 0 3 7 (54350821577073) true = box27686_23_gram919_right := by decide +kernel

private def box27686_23_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram919_left.bind (run row27686Orientation.signs 15 0x97317194917497839180984084a7807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_23_gram920_run0 : Option (Grid 12) := box27686_23_gram920_run0Rows.map Grid.ofRows
private theorem box27686_23_gram920_run0_eq : (box27686_23_gram919_left.bind (run row27686Orientation.signs 15 0x97317194917497839180984084a7807387a1403187a38493a37143717031)) = box27686_23_gram920_run0 := by decide +kernel

private theorem box27686_23_gram920_run : box27686_23_gram919_left.bind (run row27686Orientation.signs 15 0x97317194917497839180984084a7807387a1403187a38493a37143717031) = box27686_23_gram920_run0 :=
  box27686_23_gram920_run0_eq

def box27686_23_gram920 : Tree 12 := .close 15 0x97317194917497839180984084a7807387a1403187a38493a37143717031
private theorem box27686_23_gram920_checked : box27686_23_gram920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram919_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram920_run (by decide +kernel)

private def box27686_23_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram919_right.bind (run row27686Orientation.signs 16 0xa1848174a481847184a084909830807387a1403187a38493a073a37143717031))).map Grid.toRows)
private def box27686_23_gram921_run0 : Option (Grid 12) := box27686_23_gram921_run0Rows.map Grid.ofRows
private theorem box27686_23_gram921_run0_eq : (box27686_23_gram919_right.bind (run row27686Orientation.signs 16 0xa1848174a481847184a084909830807387a1403187a38493a073a37143717031)) = box27686_23_gram921_run0 := by decide +kernel

private theorem box27686_23_gram921_run : box27686_23_gram919_right.bind (run row27686Orientation.signs 16 0xa1848174a481847184a084909830807387a1403187a38493a073a37143717031) = box27686_23_gram921_run0 :=
  box27686_23_gram921_run0_eq

def box27686_23_gram921 : Tree 12 := .close 16 0xa1848174a481847184a084909830807387a1403187a38493a073a37143717031
private theorem box27686_23_gram921_checked : box27686_23_gram921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram919_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram921_run (by decide +kernel)

def box27686_23_gram919 : Tree 12 := .split 3 0x435154a1a471 3 7 (54350821577073) box27686_23_gram920 box27686_23_gram921
private theorem box27686_23_gram919_checked : box27686_23_gram919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram918_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram919_run box27686_23_gram919_left_eq box27686_23_gram919_right_eq box27686_23_gram920_checked box27686_23_gram921_checked

private def box27686_23_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram918_right.bind (run row27686Orientation.signs 5 0x435175a154a1a471a941))).map Grid.toRows)
private def box27686_23_gram922_run0 : Option (Grid 12) := box27686_23_gram922_run0Rows.map Grid.ofRows
private theorem box27686_23_gram922_run0_eq : (box27686_23_gram918_right.bind (run row27686Orientation.signs 5 0x435175a154a1a471a941)) = box27686_23_gram922_run0 := by decide +kernel

private theorem box27686_23_gram922_run : box27686_23_gram918_right.bind (run row27686Orientation.signs 5 0x435175a154a1a471a941) = box27686_23_gram922_run0 :=
  box27686_23_gram922_run0_eq

private def box27686_23_gram922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram922_run0 0 0 3 7 (54350821577073) false).map Grid.toRows)
private def box27686_23_gram922_left : Option (Grid 12) := box27686_23_gram922_leftRows.map Grid.ofRows
private theorem box27686_23_gram922_left_eq : splitChild? row27686Orientation.signs box27686_23_gram922_run0 0 0 3 7 (54350821577073) false = box27686_23_gram922_left := by decide +kernel

private def box27686_23_gram922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram922_run0 0 0 3 7 (54350821577073) true).map Grid.toRows)
private def box27686_23_gram922_right : Option (Grid 12) := box27686_23_gram922_rightRows.map Grid.ofRows
private theorem box27686_23_gram922_right_eq : splitChild? row27686Orientation.signs box27686_23_gram922_run0 0 0 3 7 (54350821577073) true = box27686_23_gram922_right := by decide +kernel

private def box27686_23_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram922_left.bind (run row27686Orientation.signs 6 0x914087a3a3414031a3714371))).map Grid.toRows)
private def box27686_23_gram923_run0 : Option (Grid 12) := box27686_23_gram923_run0Rows.map Grid.ofRows
private theorem box27686_23_gram923_run0_eq : (box27686_23_gram922_left.bind (run row27686Orientation.signs 6 0x914087a3a3414031a3714371)) = box27686_23_gram923_run0 := by decide +kernel

private theorem box27686_23_gram923_run : box27686_23_gram922_left.bind (run row27686Orientation.signs 6 0x914087a3a3414031a3714371) = box27686_23_gram923_run0 :=
  box27686_23_gram923_run0_eq

private def box27686_23_gram923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram923_run0 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram923_left : Option (Grid 12) := box27686_23_gram923_leftRows.map Grid.ofRows
private theorem box27686_23_gram923_left_eq : splitChild? row27686Orientation.signs box27686_23_gram923_run0 0 0 1 7 (-82972851789727) false = box27686_23_gram923_left := by decide +kernel

private def box27686_23_gram923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram923_run0 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram923_right : Option (Grid 12) := box27686_23_gram923_rightRows.map Grid.ofRows
private theorem box27686_23_gram923_right_eq : splitChild? row27686Orientation.signs box27686_23_gram923_run0 0 0 1 7 (-82972851789727) true = box27686_23_gram923_right := by decide +kernel

private def box27686_23_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram923_left.bind (run row27686Orientation.signs 24 0x10a991a490a4a094a08491748493a98397839873a07380739871a341a940974087a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_23_gram924_run0 : Option (Grid 12) := box27686_23_gram924_run0Rows.map Grid.ofRows
private theorem box27686_23_gram924_run0_eq : (box27686_23_gram923_left.bind (run row27686Orientation.signs 24 0x10a991a490a4a094a08491748493a98397839873a07380739871a341a940974087a3a0739143a471a371437197417031)) = box27686_23_gram924_run0 := by decide +kernel

private theorem box27686_23_gram924_run : box27686_23_gram923_left.bind (run row27686Orientation.signs 24 0x10a991a490a4a094a08491748493a98397839873a07380739871a341a940974087a3a0739143a471a371437197417031) = box27686_23_gram924_run0 :=
  box27686_23_gram924_run0_eq

def box27686_23_gram924 : Tree 12 := .close 24 0x10a991a490a4a094a08491748493a98397839873a07380739871a341a940974087a3a0739143a471a371437197417031
private theorem box27686_23_gram924_checked : box27686_23_gram924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram923_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram924_run (by decide +kernel)

private def box27686_23_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram923_right.bind (run row27686Orientation.signs 27 0x983181909180981081a791749783807387a187418193984091409174849397838471403184a084309810a0738073914387a143717031))).map Grid.toRows)
private def box27686_23_gram925_run0 : Option (Grid 12) := box27686_23_gram925_run0Rows.map Grid.ofRows
private theorem box27686_23_gram925_run0_eq : (box27686_23_gram923_right.bind (run row27686Orientation.signs 27 0x983181909180981081a791749783807387a187418193984091409174849397838471403184a084309810a0738073914387a143717031)) = box27686_23_gram925_run0 := by decide +kernel

private theorem box27686_23_gram925_run : box27686_23_gram923_right.bind (run row27686Orientation.signs 27 0x983181909180981081a791749783807387a187418193984091409174849397838471403184a084309810a0738073914387a143717031) = box27686_23_gram925_run0 :=
  box27686_23_gram925_run0_eq

def box27686_23_gram925 : Tree 12 := .close 27 0x983181909180981081a791749783807387a187418193984091409174849397838471403184a084309810a0738073914387a143717031
private theorem box27686_23_gram925_checked : box27686_23_gram925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram923_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram925_run (by decide +kernel)

def box27686_23_gram923 : Tree 12 := .split 6 0x914087a3a3414031a3714371 1 7 (-82972851789727) box27686_23_gram924 box27686_23_gram925
private theorem box27686_23_gram923_checked : box27686_23_gram923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram922_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram923_run box27686_23_gram923_left_eq box27686_23_gram923_right_eq box27686_23_gram924_checked box27686_23_gram925_checked

private def box27686_23_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram922_right.bind (run row27686Orientation.signs 7 0xa051403191735073914343717031))).map Grid.toRows)
private def box27686_23_gram926_run0 : Option (Grid 12) := box27686_23_gram926_run0Rows.map Grid.ofRows
private theorem box27686_23_gram926_run0_eq : (box27686_23_gram922_right.bind (run row27686Orientation.signs 7 0xa051403191735073914343717031)) = box27686_23_gram926_run0 := by decide +kernel

private theorem box27686_23_gram926_run : box27686_23_gram922_right.bind (run row27686Orientation.signs 7 0xa051403191735073914343717031) = box27686_23_gram926_run0 :=
  box27686_23_gram926_run0_eq

private def box27686_23_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram926_run0 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram926_left : Option (Grid 12) := box27686_23_gram926_leftRows.map Grid.ofRows
private theorem box27686_23_gram926_left_eq : splitChild? row27686Orientation.signs box27686_23_gram926_run0 0 0 1 7 (-82972851789727) false = box27686_23_gram926_left := by decide +kernel

private def box27686_23_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram926_run0 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram926_right : Option (Grid 12) := box27686_23_gram926_rightRows.map Grid.ofRows
private theorem box27686_23_gram926_right_eq : splitChild? row27686Orientation.signs box27686_23_gram926_run0 0 0 1 7 (-82972851789727) true = box27686_23_gram926_right := by decide +kernel

private def box27686_23_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram926_left.bind (run row27686Orientation.signs 29 0x987387a1974191a0a1908190981090a4a08491748493a98397838473a073807387a19871a3414031a940974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_23_gram927_run0 : Option (Grid 12) := box27686_23_gram927_run0Rows.map Grid.ofRows
private theorem box27686_23_gram927_run0_eq : (box27686_23_gram926_left.bind (run row27686Orientation.signs 29 0x987387a1974191a0a1908190981090a4a08491748493a98397838473a073807387a19871a3414031a940974087a39143a471a371437197417031)) = box27686_23_gram927_run0 := by decide +kernel

private theorem box27686_23_gram927_run : box27686_23_gram926_left.bind (run row27686Orientation.signs 29 0x987387a1974191a0a1908190981090a4a08491748493a98397838473a073807387a19871a3414031a940974087a39143a471a371437197417031) = box27686_23_gram927_run0 :=
  box27686_23_gram927_run0_eq

def box27686_23_gram927 : Tree 12 := .close 29 0x987387a1974191a0a1908190981090a4a08491748493a98397838473a073807387a19871a3414031a940974087a39143a471a371437197417031
private theorem box27686_23_gram927_checked : box27686_23_gram927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram926_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram927_run (by decide +kernel)

private def box27686_23_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram926_right.bind (run row27686Orientation.signs 32 0x983181909180981081a791749783807387a187419031917484938193978391739843847198a084a0a94084939783a073807387a19871974087a39143a371437197417031))).map Grid.toRows)
private def box27686_23_gram928_run0 : Option (Grid 12) := box27686_23_gram928_run0Rows.map Grid.ofRows
private theorem box27686_23_gram928_run0_eq : (box27686_23_gram926_right.bind (run row27686Orientation.signs 32 0x983181909180981081a791749783807387a187419031917484938193978391739843847198a084a0a94084939783a073807387a19871974087a39143a371437197417031)) = box27686_23_gram928_run0 := by decide +kernel

private def box27686_23_gram928_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram928_run0.bind (run row27686Orientation.signs 2 0x98318190))).map Grid.toRows)
private def box27686_23_gram928_run32 : Option (Grid 12) := box27686_23_gram928_run32Rows.map Grid.ofRows
private theorem box27686_23_gram928_run32_eq : (box27686_23_gram928_run0.bind (run row27686Orientation.signs 2 0x98318190)) = box27686_23_gram928_run32 := by decide +kernel

private theorem box27686_23_gram928_run : box27686_23_gram926_right.bind (run row27686Orientation.signs 34 0x983181909180981081a791749783807387a187419031917484938193978391739843847198a084a0a94084939783a073807387a19871974087a39143a371437197417031) = box27686_23_gram928_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x983181909180981081a791749783807387a187419031917484938193978391739843847198a084a0a94084939783a073807387a19871974087a39143a371437197417031 box27686_23_gram928_run0_eq (box27686_23_gram928_run32_eq)

def box27686_23_gram928 : Tree 12 := .close 34 0x983181909180981081a791749783807387a187419031917484938193978391739843847198a084a0a94084939783a073807387a19871974087a39143a371437197417031
private theorem box27686_23_gram928_checked : box27686_23_gram928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram926_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram928_run (by decide +kernel)

def box27686_23_gram926 : Tree 12 := .split 7 0xa051403191735073914343717031 1 7 (-82972851789727) box27686_23_gram927 box27686_23_gram928
private theorem box27686_23_gram926_checked : box27686_23_gram926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram922_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram926_run box27686_23_gram926_left_eq box27686_23_gram926_right_eq box27686_23_gram927_checked box27686_23_gram928_checked

def box27686_23_gram922 : Tree 12 := .split 5 0x435175a154a1a471a941 3 7 (54350821577073) box27686_23_gram923 box27686_23_gram926
private theorem box27686_23_gram922_checked : box27686_23_gram922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram918_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram922_run box27686_23_gram922_left_eq box27686_23_gram922_right_eq box27686_23_gram923_checked box27686_23_gram926_checked

def box27686_23_gram918 : Tree 12 := .split 1 0xa471 1 10 (94359057447178) box27686_23_gram919 box27686_23_gram922
private theorem box27686_23_gram918_checked : box27686_23_gram918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram906_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram918_run box27686_23_gram918_left_eq box27686_23_gram918_right_eq box27686_23_gram919_checked box27686_23_gram922_checked

def box27686_23_gram906 : Tree 12 := .split 0 0x0 1 7 (-94359057447180) box27686_23_gram907 box27686_23_gram918
private theorem box27686_23_gram906_checked : box27686_23_gram906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram888_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram906_run box27686_23_gram906_left_eq box27686_23_gram906_right_eq box27686_23_gram907_checked box27686_23_gram918_checked

def box27686_23_gram888 : Tree 12 := .split 0 0x0 3 7 (42514645235178) box27686_23_gram889 box27686_23_gram906
theorem box27686_23_gram888_checked : box27686_23_gram888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram852_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram888_run box27686_23_gram888_left_eq box27686_23_gram888_right_eq box27686_23_gram889_checked box27686_23_gram906_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
