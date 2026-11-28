module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram366_left.bind (run row27686Orientation.signs 13 0x981080a38073914387a14371a0317031437575a371a3a173a371))).map Grid.toRows)
private def box27686_11_gram367_run0 : Option (Grid 12) := box27686_11_gram367_run0Rows.map Grid.ofRows
private theorem box27686_11_gram367_run0_eq : (box27686_11_gram366_left.bind (run row27686Orientation.signs 13 0x981080a38073914387a14371a0317031437575a371a3a173a371)) = box27686_11_gram367_run0 := by decide +kernel

private theorem box27686_11_gram367_run : box27686_11_gram366_left.bind (run row27686Orientation.signs 13 0x981080a38073914387a14371a0317031437575a371a3a173a371) = box27686_11_gram367_run0 :=
  box27686_11_gram367_run0_eq

private def box27686_11_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram367_run0 0 0 1 10 (175999034789700) false).map Grid.toRows)
private def box27686_11_gram367_left : Option (Grid 12) := box27686_11_gram367_leftRows.map Grid.ofRows
private theorem box27686_11_gram367_left_eq : splitChild? row27686Orientation.signs box27686_11_gram367_run0 0 0 1 10 (175999034789700) false = box27686_11_gram367_left := by decide +kernel

private def box27686_11_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram367_run0 0 0 1 10 (175999034789700) true).map Grid.toRows)
private def box27686_11_gram367_right : Option (Grid 12) := box27686_11_gram367_rightRows.map Grid.ofRows
private theorem box27686_11_gram367_right_eq : splitChild? row27686Orientation.signs box27686_11_gram367_run0 0 0 1 10 (175999034789700) true = box27686_11_gram367_right := by decide +kernel

private def box27686_11_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram367_left.bind (run row27686Orientation.signs 5 0xa03184a787a3a341a471))).map Grid.toRows)
private def box27686_11_gram368_run0 : Option (Grid 12) := box27686_11_gram368_run0Rows.map Grid.ofRows
private theorem box27686_11_gram368_run0_eq : (box27686_11_gram367_left.bind (run row27686Orientation.signs 5 0xa03184a787a3a341a471)) = box27686_11_gram368_run0 := by decide +kernel

private theorem box27686_11_gram368_run : box27686_11_gram367_left.bind (run row27686Orientation.signs 5 0xa03184a787a3a341a471) = box27686_11_gram368_run0 :=
  box27686_11_gram368_run0_eq

private def box27686_11_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram368_run0 0 0 1 7 (-96699511573132) false).map Grid.toRows)
private def box27686_11_gram368_left : Option (Grid 12) := box27686_11_gram368_leftRows.map Grid.ofRows
private theorem box27686_11_gram368_left_eq : splitChild? row27686Orientation.signs box27686_11_gram368_run0 0 0 1 7 (-96699511573132) false = box27686_11_gram368_left := by decide +kernel

private def box27686_11_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram368_run0 0 0 1 7 (-96699511573132) true).map Grid.toRows)
private def box27686_11_gram368_right : Option (Grid 12) := box27686_11_gram368_rightRows.map Grid.ofRows
private theorem box27686_11_gram368_right_eq : splitChild? row27686Orientation.signs box27686_11_gram368_run0 0 0 1 7 (-96699511573132) true = box27686_11_gram368_right := by decide +kernel

private def box27686_11_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram368_left.bind (run row27686Orientation.signs 21 0x8741804197319740914087a38493a341a031703140319840981080a38493a4718471a371437197417341))).map Grid.toRows)
private def box27686_11_gram369_run0 : Option (Grid 12) := box27686_11_gram369_run0Rows.map Grid.ofRows
private theorem box27686_11_gram369_run0_eq : (box27686_11_gram368_left.bind (run row27686Orientation.signs 21 0x8741804197319740914087a38493a341a031703140319840981080a38493a4718471a371437197417341)) = box27686_11_gram369_run0 := by decide +kernel

private theorem box27686_11_gram369_run : box27686_11_gram368_left.bind (run row27686Orientation.signs 21 0x8741804197319740914087a38493a341a031703140319840981080a38493a4718471a371437197417341) = box27686_11_gram369_run0 :=
  box27686_11_gram369_run0_eq

private def box27686_11_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram369_run0 0 0 3 7 (-21244526674052) false).map Grid.toRows)
private def box27686_11_gram369_left : Option (Grid 12) := box27686_11_gram369_leftRows.map Grid.ofRows
private theorem box27686_11_gram369_left_eq : splitChild? row27686Orientation.signs box27686_11_gram369_run0 0 0 3 7 (-21244526674052) false = box27686_11_gram369_left := by decide +kernel

private def box27686_11_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram369_run0 0 0 3 7 (-21244526674052) true).map Grid.toRows)
private def box27686_11_gram369_right : Option (Grid 12) := box27686_11_gram369_rightRows.map Grid.ofRows
private theorem box27686_11_gram369_right_eq : splitChild? row27686Orientation.signs box27686_11_gram369_run0 0 0 3 7 (-21244526674052) true = box27686_11_gram369_right := by decide +kernel

private def box27686_11_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram369_left.bind (run row27686Orientation.signs 18 0x52b6b2a3b573a2735273b398b79475a3b783978398733270974087a38793a37153717031))).map Grid.toRows)
private def box27686_11_gram370_run0 : Option (Grid 12) := box27686_11_gram370_run0Rows.map Grid.ofRows
private theorem box27686_11_gram370_run0_eq : (box27686_11_gram369_left.bind (run row27686Orientation.signs 18 0x52b6b2a3b573a2735273b398b79475a3b783978398733270974087a38793a37153717031)) = box27686_11_gram370_run0 := by decide +kernel

private theorem box27686_11_gram370_run : box27686_11_gram369_left.bind (run row27686Orientation.signs 18 0x52b6b2a3b573a2735273b398b79475a3b783978398733270974087a38793a37153717031) = box27686_11_gram370_run0 :=
  box27686_11_gram370_run0_eq

def box27686_11_gram370 : Tree 12 := .close 18 0x52b6b2a3b573a2735273b398b79475a3b783978398733270974087a38793a37153717031
private theorem box27686_11_gram370_checked : box27686_11_gram370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram369_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram370_run (by decide +kernel)

private def box27686_11_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram369_right.bind (run row27686Orientation.signs 31 0xa15252b6b2a3b57352732173ba81b78132a0b7a8b398b1988793b193ba839873a2739173817332709740b39887a375a3879390839873a073a37153717031))).map Grid.toRows)
private def box27686_11_gram371_run0 : Option (Grid 12) := box27686_11_gram371_run0Rows.map Grid.ofRows
private theorem box27686_11_gram371_run0_eq : (box27686_11_gram369_right.bind (run row27686Orientation.signs 31 0xa15252b6b2a3b57352732173ba81b78132a0b7a8b398b1988793b193ba839873a2739173817332709740b39887a375a3879390839873a073a37153717031)) = box27686_11_gram371_run0 := by decide +kernel

private theorem box27686_11_gram371_run : box27686_11_gram369_right.bind (run row27686Orientation.signs 31 0xa15252b6b2a3b57352732173ba81b78132a0b7a8b398b1988793b193ba839873a2739173817332709740b39887a375a3879390839873a073a37153717031) = box27686_11_gram371_run0 :=
  box27686_11_gram371_run0_eq

def box27686_11_gram371 : Tree 12 := .close 31 0xa15252b6b2a3b57352732173ba81b78132a0b7a8b398b1988793b193ba839873a2739173817332709740b39887a375a3879390839873a073a37153717031
private theorem box27686_11_gram371_checked : box27686_11_gram371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram369_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram371_run (by decide +kernel)

def box27686_11_gram369 : Tree 12 := .split 21 0x8741804197319740914087a38493a341a031703140319840981080a38493a4718471a371437197417341 3 7 (-21244526674052) box27686_11_gram370 box27686_11_gram371
private theorem box27686_11_gram369_checked : box27686_11_gram369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram368_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram369_run box27686_11_gram369_left_eq box27686_11_gram369_right_eq box27686_11_gram370_checked box27686_11_gram371_checked

private def box27686_11_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram368_right.bind (run row27686Orientation.signs 32 0xa675a273a65363526052763232a0a2735273635232a0a27332a0a273527332a0a94090a3a27332a0a9409840632090a3a273605232a0a94080a350a38493a2735273a073807387a184719741a0317031503140313270981087a375a381a380a38073914387a1a471a3715371437173417031))).map Grid.toRows)
private def box27686_11_gram372_run0 : Option (Grid 12) := box27686_11_gram372_run0Rows.map Grid.ofRows
private theorem box27686_11_gram372_run0_eq : (box27686_11_gram368_right.bind (run row27686Orientation.signs 32 0xa675a273a65363526052763232a0a2735273635232a0a27332a0a273527332a0a94090a3a27332a0a9409840632090a3a273605232a0a94080a350a38493a2735273a073807387a184719741a0317031503140313270981087a375a381a380a38073914387a1a471a3715371437173417031)) = box27686_11_gram372_run0 := by decide +kernel

private def box27686_11_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram372_run0.bind (run row27686Orientation.signs 25 0xa675a273a65363526052763232a0a2735273635232a0a27332a0a273527332a0a94090a3a27332a0a9409840632090a3a273))).map Grid.toRows)
private def box27686_11_gram372_run32 : Option (Grid 12) := box27686_11_gram372_run32Rows.map Grid.ofRows
private theorem box27686_11_gram372_run32_eq : (box27686_11_gram372_run0.bind (run row27686Orientation.signs 25 0xa675a273a65363526052763232a0a2735273635232a0a27332a0a273527332a0a94090a3a27332a0a9409840632090a3a273)) = box27686_11_gram372_run32 := by decide +kernel

private theorem box27686_11_gram372_run : box27686_11_gram368_right.bind (run row27686Orientation.signs 57 0xa675a273a65363526052763232a0a2735273635232a0a27332a0a273527332a0a94090a3a27332a0a9409840632090a3a273605232a0a94080a350a38493a2735273a073807387a184719741a0317031503140313270981087a375a381a380a38073914387a1a471a3715371437173417031) = box27686_11_gram372_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xa675a273a65363526052763232a0a2735273635232a0a27332a0a273527332a0a94090a3a27332a0a9409840632090a3a273605232a0a94080a350a38493a2735273a073807387a184719741a0317031503140313270981087a375a381a380a38073914387a1a471a3715371437173417031 box27686_11_gram372_run0_eq (box27686_11_gram372_run32_eq)

private def box27686_11_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram372_run32 0 0 3 7 (-21785967665794) false).map Grid.toRows)
private def box27686_11_gram372_left : Option (Grid 12) := box27686_11_gram372_leftRows.map Grid.ofRows
private theorem box27686_11_gram372_left_eq : splitChild? row27686Orientation.signs box27686_11_gram372_run32 0 0 3 7 (-21785967665794) false = box27686_11_gram372_left := by decide +kernel

private def box27686_11_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram372_run32 0 0 3 7 (-21785967665794) true).map Grid.toRows)
private def box27686_11_gram372_right : Option (Grid 12) := box27686_11_gram372_rightRows.map Grid.ofRows
private theorem box27686_11_gram372_right_eq : splitChild? row27686Orientation.signs box27686_11_gram372_run32 0 0 3 7 (-21785967665794) true = box27686_11_gram372_right := by decide +kernel

private def box27686_11_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram372_left.bind (run row27686Orientation.signs 4 0x71434371734171a3))).map Grid.toRows)
private def box27686_11_gram373_run0 : Option (Grid 12) := box27686_11_gram373_run0Rows.map Grid.ofRows
private theorem box27686_11_gram373_run0_eq : (box27686_11_gram372_left.bind (run row27686Orientation.signs 4 0x71434371734171a3)) = box27686_11_gram373_run0 := by decide +kernel

private theorem box27686_11_gram373_run : box27686_11_gram372_left.bind (run row27686Orientation.signs 4 0x71434371734171a3) = box27686_11_gram373_run0 :=
  box27686_11_gram373_run0_eq

def box27686_11_gram373 : Tree 12 := .close 4 0x71434371734171a3
private theorem box27686_11_gram373_checked : box27686_11_gram373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram372_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram373_run (by decide +kernel)

private def box27686_11_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram372_right.bind (run row27686Orientation.signs 32 0xa651a6906190a940961060a996b861a5a67590a39873a653635260527632a471a031862196a032a0a940974086b961a5a67587a375a352a381a321a390a3a27382735273a1732173a073a6536352a371703196a032a0))).map Grid.toRows)
private def box27686_11_gram374_run0 : Option (Grid 12) := box27686_11_gram374_run0Rows.map Grid.ofRows
private theorem box27686_11_gram374_run0_eq : (box27686_11_gram372_right.bind (run row27686Orientation.signs 32 0xa651a6906190a940961060a996b861a5a67590a39873a653635260527632a471a031862196a032a0a940974086b961a5a67587a375a352a381a321a390a3a27382735273a1732173a073a6536352a371703196a032a0)) = box27686_11_gram374_run0 := by decide +kernel

private def box27686_11_gram374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram374_run0.bind (run row27686Orientation.signs 11 0xa651a6906190a940961060a996b861a5a67590a39873))).map Grid.toRows)
private def box27686_11_gram374_run32 : Option (Grid 12) := box27686_11_gram374_run32Rows.map Grid.ofRows
private theorem box27686_11_gram374_run32_eq : (box27686_11_gram374_run0.bind (run row27686Orientation.signs 11 0xa651a6906190a940961060a996b861a5a67590a39873)) = box27686_11_gram374_run32 := by decide +kernel

private theorem box27686_11_gram374_run : box27686_11_gram372_right.bind (run row27686Orientation.signs 43 0xa651a6906190a940961060a996b861a5a67590a39873a653635260527632a471a031862196a032a0a940974086b961a5a67587a375a352a381a321a390a3a27382735273a1732173a073a6536352a371703196a032a0) = box27686_11_gram374_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xa651a6906190a940961060a996b861a5a67590a39873a653635260527632a471a031862196a032a0a940974086b961a5a67587a375a352a381a321a390a3a27382735273a1732173a073a6536352a371703196a032a0 box27686_11_gram374_run0_eq (box27686_11_gram374_run32_eq)

def box27686_11_gram374 : Tree 12 := .close 43 0xa651a6906190a940961060a996b861a5a67590a39873a653635260527632a471a031862196a032a0a940974086b961a5a67587a375a352a381a321a390a3a27382735273a1732173a073a6536352a371703196a032a0
private theorem box27686_11_gram374_checked : box27686_11_gram374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram372_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram374_run (by decide +kernel)

def box27686_11_gram372 : Tree 12 := .split 57 0xa675a273a65363526052763232a0a2735273635232a0a27332a0a273527332a0a94090a3a27332a0a9409840632090a3a273605232a0a94080a350a38493a2735273a073807387a184719741a0317031503140313270981087a375a381a380a38073914387a1a471a3715371437173417031 3 7 (-21785967665794) box27686_11_gram373 box27686_11_gram374
private theorem box27686_11_gram372_checked : box27686_11_gram372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram368_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram372_run box27686_11_gram372_left_eq box27686_11_gram372_right_eq box27686_11_gram373_checked box27686_11_gram374_checked

def box27686_11_gram368 : Tree 12 := .split 5 0xa03184a787a3a341a471 1 7 (-96699511573132) box27686_11_gram369 box27686_11_gram372
private theorem box27686_11_gram368_checked : box27686_11_gram368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram367_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram368_run box27686_11_gram368_left_eq box27686_11_gram368_right_eq box27686_11_gram369_checked box27686_11_gram372_checked

private def box27686_11_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram367_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_11_gram375_run0 : Option (Grid 12) := box27686_11_gram375_run0Rows.map Grid.ofRows
private theorem box27686_11_gram375_run0_eq : (box27686_11_gram367_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_11_gram375_run0 := by decide +kernel

private theorem box27686_11_gram375_run : box27686_11_gram367_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_11_gram375_run0 :=
  box27686_11_gram375_run0_eq

def box27686_11_gram375 : Tree 12 := .close 1 0xa531
private theorem box27686_11_gram375_checked : box27686_11_gram375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram367_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram375_run (by decide +kernel)

def box27686_11_gram367 : Tree 12 := .split 13 0x981080a38073914387a14371a0317031437575a371a3a173a371 1 10 (175999034789700) box27686_11_gram368 box27686_11_gram375
theorem box27686_11_gram367_checked : box27686_11_gram367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram366_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram367_run box27686_11_gram367_left_eq box27686_11_gram367_right_eq box27686_11_gram368_checked box27686_11_gram375_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
