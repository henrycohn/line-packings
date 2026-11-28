module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box07.Bounds

/-! # Gram checks for row 27141 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram0_right.bind (run row27141Orientation.signs 2 0x86b9b691))).map Grid.toRows)
private def box27141_7_gram18_run0 : Option (Grid 12) := box27141_7_gram18_run0Rows.map Grid.ofRows
private theorem box27141_7_gram18_run0_eq : (box27141_7_gram0_right.bind (run row27141Orientation.signs 2 0x86b9b691)) = box27141_7_gram18_run0 := by decide +kernel

private theorem box27141_7_gram18_run : box27141_7_gram0_right.bind (run row27141Orientation.signs 2 0x86b9b691) = box27141_7_gram18_run0 :=
  box27141_7_gram18_run0_eq

private def box27141_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram18_run0 0 0 4 6 (-79000368170364) false).map Grid.toRows)
private def box27141_7_gram18_left : Option (Grid 12) := box27141_7_gram18_leftRows.map Grid.ofRows
private theorem box27141_7_gram18_left_eq : splitChild? row27141Orientation.signs box27141_7_gram18_run0 0 0 4 6 (-79000368170364) false = box27141_7_gram18_left := by decide +kernel

private def box27141_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram18_run0 0 0 4 6 (-79000368170364) true).map Grid.toRows)
private def box27141_7_gram18_right : Option (Grid 12) := box27141_7_gram18_rightRows.map Grid.ofRows
private theorem box27141_7_gram18_right_eq : splitChild? row27141Orientation.signs box27141_7_gram18_run0 0 0 4 6 (-79000368170364) true = box27141_7_gram18_right := by decide +kernel

private def box27141_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram18_left.bind (run row27141Orientation.signs 11 0x93a6a964863164a061406310a04163a4a694a1646041))).map Grid.toRows)
private def box27141_7_gram19_run0 : Option (Grid 12) := box27141_7_gram19_run0Rows.map Grid.ofRows
private theorem box27141_7_gram19_run0_eq : (box27141_7_gram18_left.bind (run row27141Orientation.signs 11 0x93a6a964863164a061406310a04163a4a694a1646041)) = box27141_7_gram19_run0 := by decide +kernel

private theorem box27141_7_gram19_run : box27141_7_gram18_left.bind (run row27141Orientation.signs 11 0x93a6a964863164a061406310a04163a4a694a1646041) = box27141_7_gram19_run0 :=
  box27141_7_gram19_run0_eq

private def box27141_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram19_run0 0 0 4 6 (-102876011456219) false).map Grid.toRows)
private def box27141_7_gram19_left : Option (Grid 12) := box27141_7_gram19_leftRows.map Grid.ofRows
private theorem box27141_7_gram19_left_eq : splitChild? row27141Orientation.signs box27141_7_gram19_run0 0 0 4 6 (-102876011456219) false = box27141_7_gram19_left := by decide +kernel

private def box27141_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram19_run0 0 0 4 6 (-102876011456219) true).map Grid.toRows)
private def box27141_7_gram19_right : Option (Grid 12) := box27141_7_gram19_rightRows.map Grid.ofRows
private theorem box27141_7_gram19_right_eq : splitChild? row27141Orientation.signs box27141_7_gram19_run0 0 0 4 6 (-102876011456219) true = box27141_7_gram19_right := by decide +kernel

private def box27141_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram19_left.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_7_gram20_run0 : Option (Grid 12) := box27141_7_gram20_run0Rows.map Grid.ofRows
private theorem box27141_7_gram20_run0_eq : (box27141_7_gram19_left.bind (run row27141Orientation.signs 1 0x6041)) = box27141_7_gram20_run0 := by decide +kernel

private theorem box27141_7_gram20_run : box27141_7_gram19_left.bind (run row27141Orientation.signs 1 0x6041) = box27141_7_gram20_run0 :=
  box27141_7_gram20_run0_eq

def box27141_7_gram20 : Tree 12 := .close 1 0x6041
private theorem box27141_7_gram20_checked : box27141_7_gram20.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box27141_7_gram20_run (by decide +kernel)

private def box27141_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram19_right.bind (run row27141Orientation.signs 14 0x86948463a89186948463869484638694a364849398436394a9649364))).map Grid.toRows)
private def box27141_7_gram21_run0 : Option (Grid 12) := box27141_7_gram21_run0Rows.map Grid.ofRows
private theorem box27141_7_gram21_run0_eq : (box27141_7_gram19_right.bind (run row27141Orientation.signs 14 0x86948463a89186948463869484638694a364849398436394a9649364)) = box27141_7_gram21_run0 := by decide +kernel

private theorem box27141_7_gram21_run : box27141_7_gram19_right.bind (run row27141Orientation.signs 14 0x86948463a89186948463869484638694a364849398436394a9649364) = box27141_7_gram21_run0 :=
  box27141_7_gram21_run0_eq

private def box27141_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram21_run0 0 0 1 6 (138828971669792) false).map Grid.toRows)
private def box27141_7_gram21_left : Option (Grid 12) := box27141_7_gram21_leftRows.map Grid.ofRows
private theorem box27141_7_gram21_left_eq : splitChild? row27141Orientation.signs box27141_7_gram21_run0 0 0 1 6 (138828971669792) false = box27141_7_gram21_left := by decide +kernel

private def box27141_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram21_run0 0 0 1 6 (138828971669792) true).map Grid.toRows)
private def box27141_7_gram21_right : Option (Grid 12) := box27141_7_gram21_rightRows.map Grid.ofRows
private theorem box27141_7_gram21_right_eq : splitChild? row27141Orientation.signs box27141_7_gram21_run0 0 0 1 6 (138828971669792) true = box27141_7_gram21_right := by decide +kernel

private def box27141_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram21_left.bind (run row27141Orientation.signs 10 0x5210216552a350a35263a06232a0a28782618631))).map Grid.toRows)
private def box27141_7_gram22_run0 : Option (Grid 12) := box27141_7_gram22_run0Rows.map Grid.ofRows
private theorem box27141_7_gram22_run0_eq : (box27141_7_gram21_left.bind (run row27141Orientation.signs 10 0x5210216552a350a35263a06232a0a28782618631)) = box27141_7_gram22_run0 := by decide +kernel

private theorem box27141_7_gram22_run : box27141_7_gram21_left.bind (run row27141Orientation.signs 10 0x5210216552a350a35263a06232a0a28782618631) = box27141_7_gram22_run0 :=
  box27141_7_gram22_run0_eq

def box27141_7_gram22 : Tree 12 := .close 10 0x5210216552a350a35263a06232a0a28782618631
private theorem box27141_7_gram22_checked : box27141_7_gram22.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box27141_7_gram22_run (by decide +kernel)

private def box27141_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram21_right.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_7_gram23_run0 : Option (Grid 12) := box27141_7_gram23_run0Rows.map Grid.ofRows
private theorem box27141_7_gram23_run0_eq : (box27141_7_gram21_right.bind (run row27141Orientation.signs 1 0x6041)) = box27141_7_gram23_run0 := by decide +kernel

private theorem box27141_7_gram23_run : box27141_7_gram21_right.bind (run row27141Orientation.signs 1 0x6041) = box27141_7_gram23_run0 :=
  box27141_7_gram23_run0_eq

def box27141_7_gram23 : Tree 12 := .close 1 0x6041
private theorem box27141_7_gram23_checked : box27141_7_gram23.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box27141_7_gram23_run (by decide +kernel)

def box27141_7_gram21 : Tree 12 := .split 14 0x86948463a89186948463869484638694a364849398436394a9649364 1 6 (138828971669792) box27141_7_gram22 box27141_7_gram23
private theorem box27141_7_gram21_checked : box27141_7_gram21.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box27141_7_gram21_run box27141_7_gram21_left_eq box27141_7_gram21_right_eq box27141_7_gram22_checked box27141_7_gram23_checked

def box27141_7_gram19 : Tree 12 := .split 11 0x93a6a964863164a061406310a04163a4a694a1646041 4 6 (-102876011456219) box27141_7_gram20 box27141_7_gram21
private theorem box27141_7_gram19_checked : box27141_7_gram19.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box27141_7_gram19_run box27141_7_gram19_left_eq box27141_7_gram19_right_eq box27141_7_gram20_checked box27141_7_gram21_checked

private theorem box27141_7_gram24_run : box27141_7_gram18_right.bind (run row27141Orientation.signs 0 0x0) = box27141_7_gram18_right :=
  run_from_zero row27141Orientation.signs 0 box27141_7_gram18_right

private def box27141_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram18_right 0 0 1 6 (161441581636485) false).map Grid.toRows)
private def box27141_7_gram24_left : Option (Grid 12) := box27141_7_gram24_leftRows.map Grid.ofRows
private theorem box27141_7_gram24_left_eq : splitChild? row27141Orientation.signs box27141_7_gram18_right 0 0 1 6 (161441581636485) false = box27141_7_gram24_left := by decide +kernel

private def box27141_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram18_right 0 0 1 6 (161441581636485) true).map Grid.toRows)
private def box27141_7_gram24_right : Option (Grid 12) := box27141_7_gram24_rightRows.map Grid.ofRows
private theorem box27141_7_gram24_right_eq : splitChild? row27141Orientation.signs box27141_7_gram18_right 0 0 1 6 (161441581636485) true = box27141_7_gram24_right := by decide +kernel

private theorem box27141_7_gram25_run : box27141_7_gram24_left.bind (run row27141Orientation.signs 0 0x0) = box27141_7_gram24_left :=
  run_from_zero row27141Orientation.signs 0 box27141_7_gram24_left

private def box27141_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram24_left 0 0 4 6 (-50073484821572) false).map Grid.toRows)
private def box27141_7_gram25_left : Option (Grid 12) := box27141_7_gram25_leftRows.map Grid.ofRows
private theorem box27141_7_gram25_left_eq : splitChild? row27141Orientation.signs box27141_7_gram24_left 0 0 4 6 (-50073484821572) false = box27141_7_gram25_left := by decide +kernel

private def box27141_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram24_left 0 0 4 6 (-50073484821572) true).map Grid.toRows)
private def box27141_7_gram25_right : Option (Grid 12) := box27141_7_gram25_rightRows.map Grid.ofRows
private theorem box27141_7_gram25_right_eq : splitChild? row27141Orientation.signs box27141_7_gram24_left 0 0 4 6 (-50073484821572) true = box27141_7_gram25_right := by decide +kernel

private def box27141_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram25_left.bind (run row27141Orientation.signs 3 0x93a463a4a964))).map Grid.toRows)
private def box27141_7_gram26_run0 : Option (Grid 12) := box27141_7_gram26_run0Rows.map Grid.ofRows
private theorem box27141_7_gram26_run0_eq : (box27141_7_gram25_left.bind (run row27141Orientation.signs 3 0x93a463a4a964)) = box27141_7_gram26_run0 := by decide +kernel

private theorem box27141_7_gram26_run : box27141_7_gram25_left.bind (run row27141Orientation.signs 3 0x93a463a4a964) = box27141_7_gram26_run0 :=
  box27141_7_gram26_run0_eq

private def box27141_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram26_run0 0 0 1 6 (138790687257739) false).map Grid.toRows)
private def box27141_7_gram26_left : Option (Grid 12) := box27141_7_gram26_leftRows.map Grid.ofRows
private theorem box27141_7_gram26_left_eq : splitChild? row27141Orientation.signs box27141_7_gram26_run0 0 0 1 6 (138790687257739) false = box27141_7_gram26_left := by decide +kernel

private def box27141_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram26_run0 0 0 1 6 (138790687257739) true).map Grid.toRows)
private def box27141_7_gram26_right : Option (Grid 12) := box27141_7_gram26_rightRows.map Grid.ofRows
private theorem box27141_7_gram26_right_eq : splitChild? row27141Orientation.signs box27141_7_gram26_run0 0 0 1 6 (138790687257739) true = box27141_7_gram26_right := by decide +kernel

private def box27141_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram26_left.bind (run row27141Orientation.signs 3 0x504154615061))).map Grid.toRows)
private def box27141_7_gram27_run0 : Option (Grid 12) := box27141_7_gram27_run0Rows.map Grid.ofRows
private theorem box27141_7_gram27_run0_eq : (box27141_7_gram26_left.bind (run row27141Orientation.signs 3 0x504154615061)) = box27141_7_gram27_run0 := by decide +kernel

private theorem box27141_7_gram27_run : box27141_7_gram26_left.bind (run row27141Orientation.signs 3 0x504154615061) = box27141_7_gram27_run0 :=
  box27141_7_gram27_run0_eq

private def box27141_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram27_run0 0 0 4 6 (-64536926495968) false).map Grid.toRows)
private def box27141_7_gram27_left : Option (Grid 12) := box27141_7_gram27_leftRows.map Grid.ofRows
private theorem box27141_7_gram27_left_eq : splitChild? row27141Orientation.signs box27141_7_gram27_run0 0 0 4 6 (-64536926495968) false = box27141_7_gram27_left := by decide +kernel

private def box27141_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram27_run0 0 0 4 6 (-64536926495968) true).map Grid.toRows)
private def box27141_7_gram27_right : Option (Grid 12) := box27141_7_gram27_rightRows.map Grid.ofRows
private theorem box27141_7_gram27_right_eq : splitChild? row27141Orientation.signs box27141_7_gram27_run0 0 0 4 6 (-64536926495968) true = box27141_7_gram27_right := by decide +kernel

private def box27141_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram27_left.bind (run row27141Orientation.signs 32 0x869480949840843080949840843080948430809498408430809498408430809498408430809484308094984084308091906484939043a3649364a04163a46394a964a1646041))).map Grid.toRows)
private def box27141_7_gram28_run0 : Option (Grid 12) := box27141_7_gram28_run0Rows.map Grid.ofRows
private theorem box27141_7_gram28_run0_eq : (box27141_7_gram27_left.bind (run row27141Orientation.signs 32 0x869480949840843080949840843080948430809498408430809498408430809498408430809484308094984084308091906484939043a3649364a04163a46394a964a1646041)) = box27141_7_gram28_run0 := by decide +kernel

private def box27141_7_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram28_run0.bind (run row27141Orientation.signs 3 0x869480949840))).map Grid.toRows)
private def box27141_7_gram28_run32 : Option (Grid 12) := box27141_7_gram28_run32Rows.map Grid.ofRows
private theorem box27141_7_gram28_run32_eq : (box27141_7_gram28_run0.bind (run row27141Orientation.signs 3 0x869480949840)) = box27141_7_gram28_run32 := by decide +kernel

private theorem box27141_7_gram28_run : box27141_7_gram27_left.bind (run row27141Orientation.signs 35 0x869480949840843080949840843080948430809498408430809498408430809498408430809484308094984084308091906484939043a3649364a04163a46394a964a1646041) = box27141_7_gram28_run32 :=
  run_from_eq row27141Orientation.signs 32 3 0x869480949840843080949840843080948430809498408430809498408430809498408430809484308094984084308091906484939043a3649364a04163a46394a964a1646041 box27141_7_gram28_run0_eq (box27141_7_gram28_run32_eq)

private def box27141_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram28_run32 0 0 1 6 (127465240068366) false).map Grid.toRows)
private def box27141_7_gram28_left : Option (Grid 12) := box27141_7_gram28_leftRows.map Grid.ofRows
private theorem box27141_7_gram28_left_eq : splitChild? row27141Orientation.signs box27141_7_gram28_run32 0 0 1 6 (127465240068366) false = box27141_7_gram28_left := by decide +kernel

private def box27141_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram28_run32 0 0 1 6 (127465240068366) true).map Grid.toRows)
private def box27141_7_gram28_right : Option (Grid 12) := box27141_7_gram28_rightRows.map Grid.ofRows
private theorem box27141_7_gram28_right_eq : splitChild? row27141Orientation.signs box27141_7_gram28_run32 0 0 1 6 (127465240068366) true = box27141_7_gram28_right := by decide +kernel

private def box27141_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram28_left.bind (run row27141Orientation.signs 32 0xa165a164a63232a0a287a863a263a0628261862132a0213082a7a28786948463a263a8618261862132a0213082a7a2878694a263826132a098408430a28786948094a263826132a0325098408430a28786948094a064a891826152618631603198408430))).map Grid.toRows)
private def box27141_7_gram29_run0 : Option (Grid 12) := box27141_7_gram29_run0Rows.map Grid.ofRows
private theorem box27141_7_gram29_run0_eq : (box27141_7_gram28_left.bind (run row27141Orientation.signs 32 0xa165a164a63232a0a287a863a263a0628261862132a0213082a7a28786948463a263a8618261862132a0213082a7a2878694a263826132a098408430a28786948094a263826132a0325098408430a28786948094a064a891826152618631603198408430)) = box27141_7_gram29_run0 := by decide +kernel

private def box27141_7_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram29_run0.bind (run row27141Orientation.signs 18 0xa165a164a63232a0a287a863a263a0628261862132a0213082a7a28786948463a263a861))).map Grid.toRows)
private def box27141_7_gram29_run32 : Option (Grid 12) := box27141_7_gram29_run32Rows.map Grid.ofRows
private theorem box27141_7_gram29_run32_eq : (box27141_7_gram29_run0.bind (run row27141Orientation.signs 18 0xa165a164a63232a0a287a863a263a0628261862132a0213082a7a28786948463a263a861)) = box27141_7_gram29_run32 := by decide +kernel

private theorem box27141_7_gram29_run : box27141_7_gram28_left.bind (run row27141Orientation.signs 50 0xa165a164a63232a0a287a863a263a0628261862132a0213082a7a28786948463a263a8618261862132a0213082a7a2878694a263826132a098408430a28786948094a263826132a0325098408430a28786948094a064a891826152618631603198408430) = box27141_7_gram29_run32 :=
  run_from_eq row27141Orientation.signs 32 18 0xa165a164a63232a0a287a863a263a0628261862132a0213082a7a28786948463a263a8618261862132a0213082a7a2878694a263826132a098408430a28786948094a263826132a0325098408430a28786948094a064a891826152618631603198408430 box27141_7_gram29_run0_eq (box27141_7_gram29_run32_eq)

def box27141_7_gram29 : Tree 12 := .close 50 0xa165a164a63232a0a287a863a263a0628261862132a0213082a7a28786948463a263a8618261862132a0213082a7a2878694a263826132a098408430a28786948094a263826132a0325098408430a28786948094a064a891826152618631603198408430
private theorem box27141_7_gram29_checked : box27141_7_gram29.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box27141_7_gram29_run (by decide +kernel)

private def box27141_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram28_right.bind (run row27141Orientation.signs 12 0xa062a287a891826186408694809498b1b165b69160418631))).map Grid.toRows)
private def box27141_7_gram30_run0 : Option (Grid 12) := box27141_7_gram30_run0Rows.map Grid.ofRows
private theorem box27141_7_gram30_run0_eq : (box27141_7_gram28_right.bind (run row27141Orientation.signs 12 0xa062a287a891826186408694809498b1b165b69160418631)) = box27141_7_gram30_run0 := by decide +kernel

private theorem box27141_7_gram30_run : box27141_7_gram28_right.bind (run row27141Orientation.signs 12 0xa062a287a891826186408694809498b1b165b69160418631) = box27141_7_gram30_run0 :=
  box27141_7_gram30_run0_eq

def box27141_7_gram30 : Tree 12 := .close 12 0xa062a287a891826186408694809498b1b165b69160418631
private theorem box27141_7_gram30_checked : box27141_7_gram30.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box27141_7_gram30_run (by decide +kernel)

def box27141_7_gram28 : Tree 12 := .split 35 0x869480949840843080949840843080948430809498408430809498408430809498408430809484308094984084308091906484939043a3649364a04163a46394a964a1646041 1 6 (127465240068366) box27141_7_gram29 box27141_7_gram30
private theorem box27141_7_gram28_checked : box27141_7_gram28.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram27_left = true :=
  Tree.checkToFrom_split_eq box27141_7_gram28_run box27141_7_gram28_left_eq box27141_7_gram28_right_eq box27141_7_gram29_checked box27141_7_gram30_checked

private def box27141_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram27_right.bind (run row27141Orientation.signs 6 0x21303250526193a46394a964))).map Grid.toRows)
private def box27141_7_gram31_run0 : Option (Grid 12) := box27141_7_gram31_run0Rows.map Grid.ofRows
private theorem box27141_7_gram31_run0_eq : (box27141_7_gram27_right.bind (run row27141Orientation.signs 6 0x21303250526193a46394a964)) = box27141_7_gram31_run0 := by decide +kernel

private theorem box27141_7_gram31_run : box27141_7_gram27_right.bind (run row27141Orientation.signs 6 0x21303250526193a46394a964) = box27141_7_gram31_run0 :=
  box27141_7_gram31_run0_eq

private def box27141_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram31_run0 0 0 1 6 (127465240068366) false).map Grid.toRows)
private def box27141_7_gram31_left : Option (Grid 12) := box27141_7_gram31_leftRows.map Grid.ofRows
private theorem box27141_7_gram31_left_eq : splitChild? row27141Orientation.signs box27141_7_gram31_run0 0 0 1 6 (127465240068366) false = box27141_7_gram31_left := by decide +kernel

private def box27141_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram31_run0 0 0 1 6 (127465240068366) true).map Grid.toRows)
private def box27141_7_gram31_right : Option (Grid 12) := box27141_7_gram31_rightRows.map Grid.ofRows
private theorem box27141_7_gram31_right_eq : splitChild? row27141Orientation.signs box27141_7_gram31_run0 0 0 1 6 (127465240068366) true = box27141_7_gram31_right := by decide +kernel

private def box27141_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram31_left.bind (run row27141Orientation.signs 32 0xa086a876869460949084a064a8638463a653763298b153413250864073a690a6b16590a48694a964a3648064b654846354635263a6538653a0535461536152615061634160416031))).map Grid.toRows)
private def box27141_7_gram32_run0 : Option (Grid 12) := box27141_7_gram32_run0Rows.map Grid.ofRows
private theorem box27141_7_gram32_run0_eq : (box27141_7_gram31_left.bind (run row27141Orientation.signs 32 0xa086a876869460949084a064a8638463a653763298b153413250864073a690a6b16590a48694a964a3648064b654846354635263a6538653a0535461536152615061634160416031)) = box27141_7_gram32_run0 := by decide +kernel

private def box27141_7_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram32_run0.bind (run row27141Orientation.signs 4 0xa086a87686946094))).map Grid.toRows)
private def box27141_7_gram32_run32 : Option (Grid 12) := box27141_7_gram32_run32Rows.map Grid.ofRows
private theorem box27141_7_gram32_run32_eq : (box27141_7_gram32_run0.bind (run row27141Orientation.signs 4 0xa086a87686946094)) = box27141_7_gram32_run32 := by decide +kernel

private theorem box27141_7_gram32_run : box27141_7_gram31_left.bind (run row27141Orientation.signs 36 0xa086a876869460949084a064a8638463a653763298b153413250864073a690a6b16590a48694a964a3648064b654846354635263a6538653a0535461536152615061634160416031) = box27141_7_gram32_run32 :=
  run_from_eq row27141Orientation.signs 32 4 0xa086a876869460949084a064a8638463a653763298b153413250864073a690a6b16590a48694a964a3648064b654846354635263a6538653a0535461536152615061634160416031 box27141_7_gram32_run0_eq (box27141_7_gram32_run32_eq)

def box27141_7_gram32 : Tree 12 := .close 36 0xa086a876869460949084a064a8638463a653763298b153413250864073a690a6b16590a48694a964a3648064b654846354635263a6538653a0535461536152615061634160416031
private theorem box27141_7_gram32_checked : box27141_7_gram32.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box27141_7_gram32_run (by decide +kernel)

private def box27141_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram31_right.bind (run row27141Orientation.signs 21 0x869484638694846384a686b1a89132508694849398b1504186316340b165a164b6915461526150616041))).map Grid.toRows)
private def box27141_7_gram33_run0 : Option (Grid 12) := box27141_7_gram33_run0Rows.map Grid.ofRows
private theorem box27141_7_gram33_run0_eq : (box27141_7_gram31_right.bind (run row27141Orientation.signs 21 0x869484638694846384a686b1a89132508694849398b1504186316340b165a164b6915461526150616041)) = box27141_7_gram33_run0 := by decide +kernel

private theorem box27141_7_gram33_run : box27141_7_gram31_right.bind (run row27141Orientation.signs 21 0x869484638694846384a686b1a89132508694849398b1504186316340b165a164b6915461526150616041) = box27141_7_gram33_run0 :=
  box27141_7_gram33_run0_eq

private def box27141_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram33_run0 0 0 4 6 (-57305205658770) false).map Grid.toRows)
private def box27141_7_gram33_left : Option (Grid 12) := box27141_7_gram33_leftRows.map Grid.ofRows
private theorem box27141_7_gram33_left_eq : splitChild? row27141Orientation.signs box27141_7_gram33_run0 0 0 4 6 (-57305205658770) false = box27141_7_gram33_left := by decide +kernel

private def box27141_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram33_run0 0 0 4 6 (-57305205658770) true).map Grid.toRows)
private def box27141_7_gram33_right : Option (Grid 12) := box27141_7_gram33_rightRows.map Grid.ofRows
private theorem box27141_7_gram33_right_eq : splitChild? row27141Orientation.signs box27141_7_gram33_run0 0 0 4 6 (-57305205658770) true = box27141_7_gram33_right := by decide +kernel

private def box27141_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram33_left.bind (run row27141Orientation.signs 32 0x612021656094908452a3846363a232a086408430a28786948094a36490648463a2639043a89182618631634086946394a9649364a164a0648463604186316340))).map Grid.toRows)
private def box27141_7_gram34_run0 : Option (Grid 12) := box27141_7_gram34_run0Rows.map Grid.ofRows
private theorem box27141_7_gram34_run0_eq : (box27141_7_gram33_left.bind (run row27141Orientation.signs 32 0x612021656094908452a3846363a232a086408430a28786948094a36490648463a2639043a89182618631634086946394a9649364a164a0648463604186316340)) = box27141_7_gram34_run0 := by decide +kernel

private theorem box27141_7_gram34_run : box27141_7_gram33_left.bind (run row27141Orientation.signs 32 0x612021656094908452a3846363a232a086408430a28786948094a36490648463a2639043a89182618631634086946394a9649364a164a0648463604186316340) = box27141_7_gram34_run0 :=
  box27141_7_gram34_run0_eq

def box27141_7_gram34 : Tree 12 := .close 32 0x612021656094908452a3846363a232a086408430a28786948094a36490648463a2639043a89182618631634086946394a9649364a164a0648463604186316340
private theorem box27141_7_gram34_checked : box27141_7_gram34.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram33_left = true :=
  Tree.checkToFrom_close_eq box27141_7_gram34_run (by decide +kernel)

private def box27141_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram33_right.bind (run row27141Orientation.signs 13 0xa287a863a2638263325086408694639480648463506163416041))).map Grid.toRows)
private def box27141_7_gram35_run0 : Option (Grid 12) := box27141_7_gram35_run0Rows.map Grid.ofRows
private theorem box27141_7_gram35_run0_eq : (box27141_7_gram33_right.bind (run row27141Orientation.signs 13 0xa287a863a2638263325086408694639480648463506163416041)) = box27141_7_gram35_run0 := by decide +kernel

private theorem box27141_7_gram35_run : box27141_7_gram33_right.bind (run row27141Orientation.signs 13 0xa287a863a2638263325086408694639480648463506163416041) = box27141_7_gram35_run0 :=
  box27141_7_gram35_run0_eq

def box27141_7_gram35 : Tree 12 := .close 13 0xa287a863a2638263325086408694639480648463506163416041
private theorem box27141_7_gram35_checked : box27141_7_gram35.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box27141_7_gram35_run (by decide +kernel)

def box27141_7_gram33 : Tree 12 := .split 21 0x869484638694846384a686b1a89132508694849398b1504186316340b165a164b6915461526150616041 4 6 (-57305205658770) box27141_7_gram34 box27141_7_gram35
private theorem box27141_7_gram33_checked : box27141_7_gram33.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram31_right = true :=
  Tree.checkToFrom_split_eq box27141_7_gram33_run box27141_7_gram33_left_eq box27141_7_gram33_right_eq box27141_7_gram34_checked box27141_7_gram35_checked

def box27141_7_gram31 : Tree 12 := .split 6 0x21303250526193a46394a964 1 6 (127465240068366) box27141_7_gram32 box27141_7_gram33
private theorem box27141_7_gram31_checked : box27141_7_gram31.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram27_right = true :=
  Tree.checkToFrom_split_eq box27141_7_gram31_run box27141_7_gram31_left_eq box27141_7_gram31_right_eq box27141_7_gram32_checked box27141_7_gram33_checked

def box27141_7_gram27 : Tree 12 := .split 3 0x504154615061 4 6 (-64536926495968) box27141_7_gram28 box27141_7_gram31
private theorem box27141_7_gram27_checked : box27141_7_gram27.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram26_left = true :=
  Tree.checkToFrom_split_eq box27141_7_gram27_run box27141_7_gram27_left_eq box27141_7_gram27_right_eq box27141_7_gram28_checked box27141_7_gram31_checked

private def box27141_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram26_right.bind (run row27141Orientation.signs 24 0xa2878261869484638694846384a6a89132508694849398b152615041863121606340b165a164b6915461506163416041))).map Grid.toRows)
private def box27141_7_gram36_run0 : Option (Grid 12) := box27141_7_gram36_run0Rows.map Grid.ofRows
private theorem box27141_7_gram36_run0_eq : (box27141_7_gram26_right.bind (run row27141Orientation.signs 24 0xa2878261869484638694846384a6a89132508694849398b152615041863121606340b165a164b6915461506163416041)) = box27141_7_gram36_run0 := by decide +kernel

private theorem box27141_7_gram36_run : box27141_7_gram26_right.bind (run row27141Orientation.signs 24 0xa2878261869484638694846384a6a89132508694849398b152615041863121606340b165a164b6915461506163416041) = box27141_7_gram36_run0 :=
  box27141_7_gram36_run0_eq

private def box27141_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram36_run0 0 0 4 6 (-64536926495968) false).map Grid.toRows)
private def box27141_7_gram36_left : Option (Grid 12) := box27141_7_gram36_leftRows.map Grid.ofRows
private theorem box27141_7_gram36_left_eq : splitChild? row27141Orientation.signs box27141_7_gram36_run0 0 0 4 6 (-64536926495968) false = box27141_7_gram36_left := by decide +kernel

private def box27141_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram36_run0 0 0 4 6 (-64536926495968) true).map Grid.toRows)
private def box27141_7_gram36_right : Option (Grid 12) := box27141_7_gram36_rightRows.map Grid.ofRows
private theorem box27141_7_gram36_right_eq : splitChild? row27141Orientation.signs box27141_7_gram36_run0 0 0 4 6 (-64536926495968) true = box27141_7_gram36_right := by decide +kernel

private def box27141_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram36_left.bind (run row27141Orientation.signs 13 0xa29882a7a28792a6a964a864a863a2638263a653864163416340))).map Grid.toRows)
private def box27141_7_gram37_run0 : Option (Grid 12) := box27141_7_gram37_run0Rows.map Grid.ofRows
private theorem box27141_7_gram37_run0_eq : (box27141_7_gram36_left.bind (run row27141Orientation.signs 13 0xa29882a7a28792a6a964a864a863a2638263a653864163416340)) = box27141_7_gram37_run0 := by decide +kernel

private theorem box27141_7_gram37_run : box27141_7_gram36_left.bind (run row27141Orientation.signs 13 0xa29882a7a28792a6a964a864a863a2638263a653864163416340) = box27141_7_gram37_run0 :=
  box27141_7_gram37_run0_eq

def box27141_7_gram37 : Tree 12 := .close 13 0xa29882a7a28792a6a964a864a863a2638263a653864163416340
private theorem box27141_7_gram37_checked : box27141_7_gram37.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram36_left = true :=
  Tree.checkToFrom_close_eq box27141_7_gram37_run (by decide +kernel)

private def box27141_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram36_right.bind (run row27141Orientation.signs 23 0x21862165869452a332a0864082a7a287846398b1a8918261a041864086949184a96480648463a263634186316340))).map Grid.toRows)
private def box27141_7_gram38_run0 : Option (Grid 12) := box27141_7_gram38_run0Rows.map Grid.ofRows
private theorem box27141_7_gram38_run0_eq : (box27141_7_gram36_right.bind (run row27141Orientation.signs 23 0x21862165869452a332a0864082a7a287846398b1a8918261a041864086949184a96480648463a263634186316340)) = box27141_7_gram38_run0 := by decide +kernel

private theorem box27141_7_gram38_run : box27141_7_gram36_right.bind (run row27141Orientation.signs 23 0x21862165869452a332a0864082a7a287846398b1a8918261a041864086949184a96480648463a263634186316340) = box27141_7_gram38_run0 :=
  box27141_7_gram38_run0_eq

def box27141_7_gram38 : Tree 12 := .close 23 0x21862165869452a332a0864082a7a287846398b1a8918261a041864086949184a96480648463a263634186316340
private theorem box27141_7_gram38_checked : box27141_7_gram38.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram36_right = true :=
  Tree.checkToFrom_close_eq box27141_7_gram38_run (by decide +kernel)

def box27141_7_gram36 : Tree 12 := .split 24 0xa2878261869484638694846384a6a89132508694849398b152615041863121606340b165a164b6915461506163416041 4 6 (-64536926495968) box27141_7_gram37 box27141_7_gram38
private theorem box27141_7_gram36_checked : box27141_7_gram36.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram26_right = true :=
  Tree.checkToFrom_split_eq box27141_7_gram36_run box27141_7_gram36_left_eq box27141_7_gram36_right_eq box27141_7_gram37_checked box27141_7_gram38_checked

def box27141_7_gram26 : Tree 12 := .split 3 0x93a463a4a964 1 6 (138790687257739) box27141_7_gram27 box27141_7_gram36
private theorem box27141_7_gram26_checked : box27141_7_gram26.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram25_left = true :=
  Tree.checkToFrom_split_eq box27141_7_gram26_run box27141_7_gram26_left_eq box27141_7_gram26_right_eq box27141_7_gram27_checked box27141_7_gram36_checked

private theorem box27141_7_gram39_run : box27141_7_gram25_right.bind (run row27141Orientation.signs 0 0x0) = box27141_7_gram25_right :=
  run_from_zero row27141Orientation.signs 0 box27141_7_gram25_right

private def box27141_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram25_right 0 0 1 6 (138790687257739) false).map Grid.toRows)
private def box27141_7_gram39_left : Option (Grid 12) := box27141_7_gram39_leftRows.map Grid.ofRows
private theorem box27141_7_gram39_left_eq : splitChild? row27141Orientation.signs box27141_7_gram25_right 0 0 1 6 (138790687257739) false = box27141_7_gram39_left := by decide +kernel

private def box27141_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram25_right 0 0 1 6 (138790687257739) true).map Grid.toRows)
private def box27141_7_gram39_right : Option (Grid 12) := box27141_7_gram39_rightRows.map Grid.ofRows
private theorem box27141_7_gram39_right_eq : splitChild? row27141Orientation.signs box27141_7_gram25_right 0 0 1 6 (138790687257739) true = box27141_7_gram39_right := by decide +kernel

private def box27141_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram39_left.bind (run row27141Orientation.signs 2 0x52616310))).map Grid.toRows)
private def box27141_7_gram40_run0 : Option (Grid 12) := box27141_7_gram40_run0Rows.map Grid.ofRows
private theorem box27141_7_gram40_run0_eq : (box27141_7_gram39_left.bind (run row27141Orientation.signs 2 0x52616310)) = box27141_7_gram40_run0 := by decide +kernel

private theorem box27141_7_gram40_run : box27141_7_gram39_left.bind (run row27141Orientation.signs 2 0x52616310) = box27141_7_gram40_run0 :=
  box27141_7_gram40_run0_eq

private def box27141_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram40_run0 0 0 4 6 (-35610043147176) false).map Grid.toRows)
private def box27141_7_gram40_left : Option (Grid 12) := box27141_7_gram40_leftRows.map Grid.ofRows
private theorem box27141_7_gram40_left_eq : splitChild? row27141Orientation.signs box27141_7_gram40_run0 0 0 4 6 (-35610043147176) false = box27141_7_gram40_left := by decide +kernel

private def box27141_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram40_run0 0 0 4 6 (-35610043147176) true).map Grid.toRows)
private def box27141_7_gram40_right : Option (Grid 12) := box27141_7_gram40_rightRows.map Grid.ofRows
private theorem box27141_7_gram40_right_eq : splitChild? row27141Orientation.signs box27141_7_gram40_run0 0 0 4 6 (-35610043147176) true = box27141_7_gram40_right := by decide +kernel

private def box27141_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram40_left.bind (run row27141Orientation.signs 32 0x908490648064846360a2a062906298b1634192a0a287b1658694a0949184618490846084a86492648264a0648463426398b186b1b681864132508640b1658694639484636341504186314250b6406340b4106310b06593a4a964546150616041))).map Grid.toRows)
private def box27141_7_gram41_run0 : Option (Grid 12) := box27141_7_gram41_run0Rows.map Grid.ofRows
private theorem box27141_7_gram41_run0_eq : (box27141_7_gram40_left.bind (run row27141Orientation.signs 32 0x908490648064846360a2a062906298b1634192a0a287b1658694a0949184618490846084a86492648264a0648463426398b186b1b681864132508640b1658694639484636341504186314250b6406340b4106310b06593a4a964546150616041)) = box27141_7_gram41_run0 := by decide +kernel

private def box27141_7_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram41_run0.bind (run row27141Orientation.signs 16 0x908490648064846360a2a062906298b1634192a0a287b1658694a09491846184))).map Grid.toRows)
private def box27141_7_gram41_run32 : Option (Grid 12) := box27141_7_gram41_run32Rows.map Grid.ofRows
private theorem box27141_7_gram41_run32_eq : (box27141_7_gram41_run0.bind (run row27141Orientation.signs 16 0x908490648064846360a2a062906298b1634192a0a287b1658694a09491846184)) = box27141_7_gram41_run32 := by decide +kernel

private theorem box27141_7_gram41_run : box27141_7_gram40_left.bind (run row27141Orientation.signs 48 0x908490648064846360a2a062906298b1634192a0a287b1658694a0949184618490846084a86492648264a0648463426398b186b1b681864132508640b1658694639484636341504186314250b6406340b4106310b06593a4a964546150616041) = box27141_7_gram41_run32 :=
  run_from_eq row27141Orientation.signs 32 16 0x908490648064846360a2a062906298b1634192a0a287b1658694a0949184618490846084a86492648264a0648463426398b186b1b681864132508640b1658694639484636341504186314250b6406340b4106310b06593a4a964546150616041 box27141_7_gram41_run0_eq (box27141_7_gram41_run32_eq)

def box27141_7_gram41 : Tree 12 := .close 48 0x908490648064846360a2a062906298b1634192a0a287b1658694a0949184618490846084a86492648264a0648463426398b186b1b681864132508640b1658694639484636341504186314250b6406340b4106310b06593a4a964546150616041
private theorem box27141_7_gram41_checked : box27141_7_gram41.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram40_left = true :=
  Tree.checkToFrom_close_eq box27141_7_gram41_run (by decide +kernel)

private def box27141_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram40_right.bind (run row27141Orientation.signs 20 0xb481b461b451b640b496b465b165b084b06480648463546186315460b640b410b065506163416041))).map Grid.toRows)
private def box27141_7_gram42_run0 : Option (Grid 12) := box27141_7_gram42_run0Rows.map Grid.ofRows
private theorem box27141_7_gram42_run0_eq : (box27141_7_gram40_right.bind (run row27141Orientation.signs 20 0xb481b461b451b640b496b465b165b084b06480648463546186315460b640b410b065506163416041)) = box27141_7_gram42_run0 := by decide +kernel

private theorem box27141_7_gram42_run : box27141_7_gram40_right.bind (run row27141Orientation.signs 20 0xb481b461b451b640b496b465b165b084b06480648463546186315460b640b410b065506163416041) = box27141_7_gram42_run0 :=
  box27141_7_gram42_run0_eq

def box27141_7_gram42 : Tree 12 := .close 20 0xb481b461b451b640b496b465b165b084b06480648463546186315460b640b410b065506163416041
private theorem box27141_7_gram42_checked : box27141_7_gram42.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram40_right = true :=
  Tree.checkToFrom_close_eq box27141_7_gram42_run (by decide +kernel)

def box27141_7_gram40 : Tree 12 := .split 2 0x52616310 4 6 (-35610043147176) box27141_7_gram41 box27141_7_gram42
private theorem box27141_7_gram40_checked : box27141_7_gram40.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram39_left = true :=
  Tree.checkToFrom_split_eq box27141_7_gram40_run box27141_7_gram40_left_eq box27141_7_gram40_right_eq box27141_7_gram41_checked box27141_7_gram42_checked

private def box27141_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram39_right.bind (run row27141Orientation.signs 5 0x86b998b1b165b6915061))).map Grid.toRows)
private def box27141_7_gram43_run0 : Option (Grid 12) := box27141_7_gram43_run0Rows.map Grid.ofRows
private theorem box27141_7_gram43_run0_eq : (box27141_7_gram39_right.bind (run row27141Orientation.signs 5 0x86b998b1b165b6915061)) = box27141_7_gram43_run0 := by decide +kernel

private theorem box27141_7_gram43_run : box27141_7_gram39_right.bind (run row27141Orientation.signs 5 0x86b998b1b165b6915061) = box27141_7_gram43_run0 :=
  box27141_7_gram43_run0_eq

private def box27141_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram43_run0 0 0 4 6 (-35610043147176) false).map Grid.toRows)
private def box27141_7_gram43_left : Option (Grid 12) := box27141_7_gram43_leftRows.map Grid.ofRows
private theorem box27141_7_gram43_left_eq : splitChild? row27141Orientation.signs box27141_7_gram43_run0 0 0 4 6 (-35610043147176) false = box27141_7_gram43_left := by decide +kernel

private def box27141_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram43_run0 0 0 4 6 (-35610043147176) true).map Grid.toRows)
private def box27141_7_gram43_right : Option (Grid 12) := box27141_7_gram43_rightRows.map Grid.ofRows
private theorem box27141_7_gram43_right_eq : splitChild? row27141Orientation.signs box27141_7_gram43_run0 0 0 4 6 (-35610043147176) true = box27141_7_gram43_right := by decide +kernel

private def box27141_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram43_left.bind (run row27141Orientation.signs 13 0x869484a6869484a3a8915261504163406310a964a16454616041))).map Grid.toRows)
private def box27141_7_gram44_run0 : Option (Grid 12) := box27141_7_gram44_run0Rows.map Grid.ofRows
private theorem box27141_7_gram44_run0_eq : (box27141_7_gram43_left.bind (run row27141Orientation.signs 13 0x869484a6869484a3a8915261504163406310a964a16454616041)) = box27141_7_gram44_run0 := by decide +kernel

private theorem box27141_7_gram44_run : box27141_7_gram43_left.bind (run row27141Orientation.signs 13 0x869484a6869484a3a8915261504163406310a964a16454616041) = box27141_7_gram44_run0 :=
  box27141_7_gram44_run0_eq

private def box27141_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram44_run0 0 0 1 6 (150116134447112) false).map Grid.toRows)
private def box27141_7_gram44_left : Option (Grid 12) := box27141_7_gram44_leftRows.map Grid.ofRows
private theorem box27141_7_gram44_left_eq : splitChild? row27141Orientation.signs box27141_7_gram44_run0 0 0 1 6 (150116134447112) false = box27141_7_gram44_left := by decide +kernel

private def box27141_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram44_run0 0 0 1 6 (150116134447112) true).map Grid.toRows)
private def box27141_7_gram44_right : Option (Grid 12) := box27141_7_gram44_rightRows.map Grid.ofRows
private theorem box27141_7_gram44_right_eq : splitChild? row27141Orientation.signs box27141_7_gram44_run0 0 0 1 6 (150116134447112) true = box27141_7_gram44_right := by decide +kernel

private def box27141_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram44_left.bind (run row27141Orientation.signs 13 0x8694846352612130504132508694846354615261506163418631))).map Grid.toRows)
private def box27141_7_gram45_run0 : Option (Grid 12) := box27141_7_gram45_run0Rows.map Grid.ofRows
private theorem box27141_7_gram45_run0_eq : (box27141_7_gram44_left.bind (run row27141Orientation.signs 13 0x8694846352612130504132508694846354615261506163418631)) = box27141_7_gram45_run0 := by decide +kernel

private theorem box27141_7_gram45_run : box27141_7_gram44_left.bind (run row27141Orientation.signs 13 0x8694846352612130504132508694846354615261506163418631) = box27141_7_gram45_run0 :=
  box27141_7_gram45_run0_eq

private def box27141_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram45_run0 0 0 4 6 (-42841763984374) false).map Grid.toRows)
private def box27141_7_gram45_left : Option (Grid 12) := box27141_7_gram45_leftRows.map Grid.ofRows
private theorem box27141_7_gram45_left_eq : splitChild? row27141Orientation.signs box27141_7_gram45_run0 0 0 4 6 (-42841763984374) false = box27141_7_gram45_left := by decide +kernel

private def box27141_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram45_run0 0 0 4 6 (-42841763984374) true).map Grid.toRows)
private def box27141_7_gram45_right : Option (Grid 12) := box27141_7_gram45_rightRows.map Grid.ofRows
private theorem box27141_7_gram45_right_eq : splitChild? row27141Orientation.signs box27141_7_gram45_run0 0 0 4 6 (-42841763984374) true = box27141_7_gram45_right := by decide +kernel

private def box27141_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram45_left.bind (run row27141Orientation.signs 26 0xa872a8628632826182a7a2878694a8638463a263a65398b182616341325086406340869491848064846350616341604186316340))).map Grid.toRows)
private def box27141_7_gram46_run0 : Option (Grid 12) := box27141_7_gram46_run0Rows.map Grid.ofRows
private theorem box27141_7_gram46_run0_eq : (box27141_7_gram45_left.bind (run row27141Orientation.signs 26 0xa872a8628632826182a7a2878694a8638463a263a65398b182616341325086406340869491848064846350616341604186316340)) = box27141_7_gram46_run0 := by decide +kernel

private theorem box27141_7_gram46_run : box27141_7_gram45_left.bind (run row27141Orientation.signs 26 0xa872a8628632826182a7a2878694a8638463a263a65398b182616341325086406340869491848064846350616341604186316340) = box27141_7_gram46_run0 :=
  box27141_7_gram46_run0_eq

def box27141_7_gram46 : Tree 12 := .close 26 0xa872a8628632826182a7a2878694a8638463a263a65398b182616341325086406340869491848064846350616341604186316340
private theorem box27141_7_gram46_checked : box27141_7_gram46.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram45_left = true :=
  Tree.checkToFrom_close_eq box27141_7_gram46_run (by decide +kernel)

private def box27141_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram45_right.bind (run row27141Orientation.signs 16 0xa28782968694a86492648463a2634263a6534250325086408061506163416041))).map Grid.toRows)
private def box27141_7_gram47_run0 : Option (Grid 12) := box27141_7_gram47_run0Rows.map Grid.ofRows
private theorem box27141_7_gram47_run0_eq : (box27141_7_gram45_right.bind (run row27141Orientation.signs 16 0xa28782968694a86492648463a2634263a6534250325086408061506163416041)) = box27141_7_gram47_run0 := by decide +kernel

private theorem box27141_7_gram47_run : box27141_7_gram45_right.bind (run row27141Orientation.signs 16 0xa28782968694a86492648463a2634263a6534250325086408061506163416041) = box27141_7_gram47_run0 :=
  box27141_7_gram47_run0_eq

def box27141_7_gram47 : Tree 12 := .close 16 0xa28782968694a86492648463a2634263a6534250325086408061506163416041
private theorem box27141_7_gram47_checked : box27141_7_gram47.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram45_right = true :=
  Tree.checkToFrom_close_eq box27141_7_gram47_run (by decide +kernel)

def box27141_7_gram45 : Tree 12 := .split 13 0x8694846352612130504132508694846354615261506163418631 4 6 (-42841763984374) box27141_7_gram46 box27141_7_gram47
private theorem box27141_7_gram45_checked : box27141_7_gram45.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram44_left = true :=
  Tree.checkToFrom_split_eq box27141_7_gram45_run box27141_7_gram45_left_eq box27141_7_gram45_right_eq box27141_7_gram46_checked box27141_7_gram47_checked

private def box27141_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram44_right.bind (run row27141Orientation.signs 32 0xa2878296a863a263a6536382863292818261325082a78694a8638463a2635263a65398b15041325086406340b16586949164806484635263b691546150616341604186313250))).map Grid.toRows)
private def box27141_7_gram48_run0 : Option (Grid 12) := box27141_7_gram48_run0Rows.map Grid.ofRows
private theorem box27141_7_gram48_run0_eq : (box27141_7_gram44_right.bind (run row27141Orientation.signs 32 0xa2878296a863a263a6536382863292818261325082a78694a8638463a2635263a65398b15041325086406340b16586949164806484635263b691546150616341604186313250)) = box27141_7_gram48_run0 := by decide +kernel

private def box27141_7_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram48_run0.bind (run row27141Orientation.signs 3 0xa2878296a863))).map Grid.toRows)
private def box27141_7_gram48_run32 : Option (Grid 12) := box27141_7_gram48_run32Rows.map Grid.ofRows
private theorem box27141_7_gram48_run32_eq : (box27141_7_gram48_run0.bind (run row27141Orientation.signs 3 0xa2878296a863)) = box27141_7_gram48_run32 := by decide +kernel

private theorem box27141_7_gram48_run : box27141_7_gram44_right.bind (run row27141Orientation.signs 35 0xa2878296a863a263a6536382863292818261325082a78694a8638463a2635263a65398b15041325086406340b16586949164806484635263b691546150616341604186313250) = box27141_7_gram48_run32 :=
  run_from_eq row27141Orientation.signs 32 3 0xa2878296a863a263a6536382863292818261325082a78694a8638463a2635263a65398b15041325086406340b16586949164806484635263b691546150616341604186313250 box27141_7_gram48_run0_eq (box27141_7_gram48_run32_eq)

def box27141_7_gram48 : Tree 12 := .close 35 0xa2878296a863a263a6536382863292818261325082a78694a8638463a2635263a65398b15041325086406340b16586949164806484635263b691546150616341604186313250
private theorem box27141_7_gram48_checked : box27141_7_gram48.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram44_right = true :=
  Tree.checkToFrom_close_eq box27141_7_gram48_run (by decide +kernel)

def box27141_7_gram44 : Tree 12 := .split 13 0x869484a6869484a3a8915261504163406310a964a16454616041 1 6 (150116134447112) box27141_7_gram45 box27141_7_gram48
private theorem box27141_7_gram44_checked : box27141_7_gram44.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram43_left = true :=
  Tree.checkToFrom_split_eq box27141_7_gram44_run box27141_7_gram44_left_eq box27141_7_gram44_right_eq box27141_7_gram45_checked box27141_7_gram48_checked

private def box27141_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram43_right.bind (run row27141Orientation.signs 8 0x926442312130325084a3a8915261a964))).map Grid.toRows)
private def box27141_7_gram49_run0 : Option (Grid 12) := box27141_7_gram49_run0Rows.map Grid.ofRows
private theorem box27141_7_gram49_run0_eq : (box27141_7_gram43_right.bind (run row27141Orientation.signs 8 0x926442312130325084a3a8915261a964)) = box27141_7_gram49_run0 := by decide +kernel

private theorem box27141_7_gram49_run : box27141_7_gram43_right.bind (run row27141Orientation.signs 8 0x926442312130325084a3a8915261a964) = box27141_7_gram49_run0 :=
  box27141_7_gram49_run0_eq

private def box27141_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram49_run0 0 0 1 6 (150116134447112) false).map Grid.toRows)
private def box27141_7_gram49_left : Option (Grid 12) := box27141_7_gram49_leftRows.map Grid.ofRows
private theorem box27141_7_gram49_left_eq : splitChild? row27141Orientation.signs box27141_7_gram49_run0 0 0 1 6 (150116134447112) false = box27141_7_gram49_left := by decide +kernel

private def box27141_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram49_run0 0 0 1 6 (150116134447112) true).map Grid.toRows)
private def box27141_7_gram49_right : Option (Grid 12) := box27141_7_gram49_rightRows.map Grid.ofRows
private theorem box27141_7_gram49_right_eq : splitChild? row27141Orientation.signs box27141_7_gram49_run0 0 0 1 6 (150116134447112) true = box27141_7_gram49_right := by decide +kernel

private def box27141_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram49_left.bind (run row27141Orientation.signs 32 0xa2878296a86482648463a25398b186b1b68152618641534192503250864021303210918490849564a364806484635463216386539062546152615061634160416310))).map Grid.toRows)
private def box27141_7_gram50_run0 : Option (Grid 12) := box27141_7_gram50_run0Rows.map Grid.ofRows
private theorem box27141_7_gram50_run0_eq : (box27141_7_gram49_left.bind (run row27141Orientation.signs 32 0xa2878296a86482648463a25398b186b1b68152618641534192503250864021303210918490849564a364806484635463216386539062546152615061634160416310)) = box27141_7_gram50_run0 := by decide +kernel

private def box27141_7_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram50_run0.bind (run row27141Orientation.signs 1 0xa287))).map Grid.toRows)
private def box27141_7_gram50_run32 : Option (Grid 12) := box27141_7_gram50_run32Rows.map Grid.ofRows
private theorem box27141_7_gram50_run32_eq : (box27141_7_gram50_run0.bind (run row27141Orientation.signs 1 0xa287)) = box27141_7_gram50_run32 := by decide +kernel

private theorem box27141_7_gram50_run : box27141_7_gram49_left.bind (run row27141Orientation.signs 33 0xa2878296a86482648463a25398b186b1b68152618641534192503250864021303210918490849564a364806484635463216386539062546152615061634160416310) = box27141_7_gram50_run32 :=
  run_from_eq row27141Orientation.signs 32 1 0xa2878296a86482648463a25398b186b1b68152618641534192503250864021303210918490849564a364806484635463216386539062546152615061634160416310 box27141_7_gram50_run0_eq (box27141_7_gram50_run32_eq)

def box27141_7_gram50 : Tree 12 := .close 33 0xa2878296a86482648463a25398b186b1b68152618641534192503250864021303210918490849564a364806484635463216386539062546152615061634160416310
private theorem box27141_7_gram50_checked : box27141_7_gram50.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram49_left = true :=
  Tree.checkToFrom_close_eq box27141_7_gram50_run (by decide +kernel)

private def box27141_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram49_right.bind (run row27141Orientation.signs 30 0x86b984635463526398b154b1b48153418041325086b9b29691849264846354635263426398b163415041863132506310b16591645461526150616041))).map Grid.toRows)
private def box27141_7_gram51_run0 : Option (Grid 12) := box27141_7_gram51_run0Rows.map Grid.ofRows
private theorem box27141_7_gram51_run0_eq : (box27141_7_gram49_right.bind (run row27141Orientation.signs 30 0x86b984635463526398b154b1b48153418041325086b9b29691849264846354635263426398b163415041863132506310b16591645461526150616041)) = box27141_7_gram51_run0 := by decide +kernel

private theorem box27141_7_gram51_run : box27141_7_gram49_right.bind (run row27141Orientation.signs 30 0x86b984635463526398b154b1b48153418041325086b9b29691849264846354635263426398b163415041863132506310b16591645461526150616041) = box27141_7_gram51_run0 :=
  box27141_7_gram51_run0_eq

private def box27141_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram51_run0 0 0 4 6 (-28378322309978) false).map Grid.toRows)
private def box27141_7_gram51_left : Option (Grid 12) := box27141_7_gram51_leftRows.map Grid.ofRows
private theorem box27141_7_gram51_left_eq : splitChild? row27141Orientation.signs box27141_7_gram51_run0 0 0 4 6 (-28378322309978) false = box27141_7_gram51_left := by decide +kernel

private def box27141_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram51_run0 0 0 4 6 (-28378322309978) true).map Grid.toRows)
private def box27141_7_gram51_right : Option (Grid 12) := box27141_7_gram51_rightRows.map Grid.ofRows
private theorem box27141_7_gram51_right_eq : splitChild? row27141Orientation.signs box27141_7_gram51_run0 0 0 4 6 (-28378322309978) true = box27141_7_gram51_right := by decide +kernel

private def box27141_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram51_left.bind (run row27141Orientation.signs 29 0xa28782968694a8648463a263a653863298b182b1928153413250213082a78694a3649164a86384635463a263a653546163415341504132508640))).map Grid.toRows)
private def box27141_7_gram52_run0 : Option (Grid 12) := box27141_7_gram52_run0Rows.map Grid.ofRows
private theorem box27141_7_gram52_run0_eq : (box27141_7_gram51_left.bind (run row27141Orientation.signs 29 0xa28782968694a8648463a263a653863298b182b1928153413250213082a78694a3649164a86384635463a263a653546163415341504132508640)) = box27141_7_gram52_run0 := by decide +kernel

private theorem box27141_7_gram52_run : box27141_7_gram51_left.bind (run row27141Orientation.signs 29 0xa28782968694a8648463a263a653863298b182b1928153413250213082a78694a3649164a86384635463a263a653546163415341504132508640) = box27141_7_gram52_run0 :=
  box27141_7_gram52_run0_eq

def box27141_7_gram52 : Tree 12 := .close 29 0xa28782968694a8648463a263a653863298b182b1928153413250213082a78694a3649164a86384635463a263a653546163415341504132508640
private theorem box27141_7_gram52_checked : box27141_7_gram52.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram51_left = true :=
  Tree.checkToFrom_close_eq box27141_7_gram52_run (by decide +kernel)

private def box27141_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram51_right.bind (run row27141Orientation.signs 19 0x21b882a7b296b695a864956492648463a2634263a65395b182b1546163415341325086402130))).map Grid.toRows)
private def box27141_7_gram53_run0 : Option (Grid 12) := box27141_7_gram53_run0Rows.map Grid.ofRows
private theorem box27141_7_gram53_run0_eq : (box27141_7_gram51_right.bind (run row27141Orientation.signs 19 0x21b882a7b296b695a864956492648463a2634263a65395b182b1546163415341325086402130)) = box27141_7_gram53_run0 := by decide +kernel

private theorem box27141_7_gram53_run : box27141_7_gram51_right.bind (run row27141Orientation.signs 19 0x21b882a7b296b695a864956492648463a2634263a65395b182b1546163415341325086402130) = box27141_7_gram53_run0 :=
  box27141_7_gram53_run0_eq

def box27141_7_gram53 : Tree 12 := .close 19 0x21b882a7b296b695a864956492648463a2634263a65395b182b1546163415341325086402130
private theorem box27141_7_gram53_checked : box27141_7_gram53.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram51_right = true :=
  Tree.checkToFrom_close_eq box27141_7_gram53_run (by decide +kernel)

def box27141_7_gram51 : Tree 12 := .split 30 0x86b984635463526398b154b1b48153418041325086b9b29691849264846354635263426398b163415041863132506310b16591645461526150616041 4 6 (-28378322309978) box27141_7_gram52 box27141_7_gram53
private theorem box27141_7_gram51_checked : box27141_7_gram51.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram49_right = true :=
  Tree.checkToFrom_split_eq box27141_7_gram51_run box27141_7_gram51_left_eq box27141_7_gram51_right_eq box27141_7_gram52_checked box27141_7_gram53_checked

def box27141_7_gram49 : Tree 12 := .split 8 0x926442312130325084a3a8915261a964 1 6 (150116134447112) box27141_7_gram50 box27141_7_gram51
private theorem box27141_7_gram49_checked : box27141_7_gram49.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram43_right = true :=
  Tree.checkToFrom_split_eq box27141_7_gram49_run box27141_7_gram49_left_eq box27141_7_gram49_right_eq box27141_7_gram50_checked box27141_7_gram51_checked

def box27141_7_gram43 : Tree 12 := .split 5 0x86b998b1b165b6915061 4 6 (-35610043147176) box27141_7_gram44 box27141_7_gram49
private theorem box27141_7_gram43_checked : box27141_7_gram43.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram39_right = true :=
  Tree.checkToFrom_split_eq box27141_7_gram43_run box27141_7_gram43_left_eq box27141_7_gram43_right_eq box27141_7_gram44_checked box27141_7_gram49_checked

def box27141_7_gram39 : Tree 12 := .split 0 0x0 1 6 (138790687257739) box27141_7_gram40 box27141_7_gram43
private theorem box27141_7_gram39_checked : box27141_7_gram39.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram25_right = true :=
  Tree.checkToFrom_split_eq box27141_7_gram39_run box27141_7_gram39_left_eq box27141_7_gram39_right_eq box27141_7_gram40_checked box27141_7_gram43_checked

def box27141_7_gram25 : Tree 12 := .split 0 0x0 4 6 (-50073484821572) box27141_7_gram26 box27141_7_gram39
private theorem box27141_7_gram25_checked : box27141_7_gram25.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box27141_7_gram25_run box27141_7_gram25_left_eq box27141_7_gram25_right_eq box27141_7_gram26_checked box27141_7_gram39_checked

private def box27141_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram24_right.bind (run row27141Orientation.signs 5 0x50416310706254616041))).map Grid.toRows)
private def box27141_7_gram54_run0 : Option (Grid 12) := box27141_7_gram54_run0Rows.map Grid.ofRows
private theorem box27141_7_gram54_run0_eq : (box27141_7_gram24_right.bind (run row27141Orientation.signs 5 0x50416310706254616041)) = box27141_7_gram54_run0 := by decide +kernel

private theorem box27141_7_gram54_run : box27141_7_gram24_right.bind (run row27141Orientation.signs 5 0x50416310706254616041) = box27141_7_gram54_run0 :=
  box27141_7_gram54_run0_eq

private def box27141_7_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram54_run0 0 0 4 6 (-47410151876721) false).map Grid.toRows)
private def box27141_7_gram54_left : Option (Grid 12) := box27141_7_gram54_leftRows.map Grid.ofRows
private theorem box27141_7_gram54_left_eq : splitChild? row27141Orientation.signs box27141_7_gram54_run0 0 0 4 6 (-47410151876721) false = box27141_7_gram54_left := by decide +kernel

private def box27141_7_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram54_run0 0 0 4 6 (-47410151876721) true).map Grid.toRows)
private def box27141_7_gram54_right : Option (Grid 12) := box27141_7_gram54_rightRows.map Grid.ofRows
private theorem box27141_7_gram54_right_eq : splitChild? row27141Orientation.signs box27141_7_gram54_run0 0 0 4 6 (-47410151876721) true = box27141_7_gram54_right := by decide +kernel

private def box27141_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram54_left.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_7_gram55_run0 : Option (Grid 12) := box27141_7_gram55_run0Rows.map Grid.ofRows
private theorem box27141_7_gram55_run0_eq : (box27141_7_gram54_left.bind (run row27141Orientation.signs 1 0x6041)) = box27141_7_gram55_run0 := by decide +kernel

private theorem box27141_7_gram55_run : box27141_7_gram54_left.bind (run row27141Orientation.signs 1 0x6041) = box27141_7_gram55_run0 :=
  box27141_7_gram55_run0_eq

def box27141_7_gram55 : Tree 12 := .close 1 0x6041
private theorem box27141_7_gram55_checked : box27141_7_gram55.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram54_left = true :=
  Tree.checkToFrom_close_eq box27141_7_gram55_run (by decide +kernel)

private def box27141_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram54_right.bind (run row27141Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27141_7_gram56_run0 : Option (Grid 12) := box27141_7_gram56_run0Rows.map Grid.ofRows
private theorem box27141_7_gram56_run0_eq : (box27141_7_gram54_right.bind (run row27141Orientation.signs 1 0x6340)) = box27141_7_gram56_run0 := by decide +kernel

private theorem box27141_7_gram56_run : box27141_7_gram54_right.bind (run row27141Orientation.signs 1 0x6340) = box27141_7_gram56_run0 :=
  box27141_7_gram56_run0_eq

private def box27141_7_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram56_run0 0 0 1 6 (182222114261243) false).map Grid.toRows)
private def box27141_7_gram56_left : Option (Grid 12) := box27141_7_gram56_leftRows.map Grid.ofRows
private theorem box27141_7_gram56_left_eq : splitChild? row27141Orientation.signs box27141_7_gram56_run0 0 0 1 6 (182222114261243) false = box27141_7_gram56_left := by decide +kernel

private def box27141_7_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram56_run0 0 0 1 6 (182222114261243) true).map Grid.toRows)
private def box27141_7_gram56_right : Option (Grid 12) := box27141_7_gram56_rightRows.map Grid.ofRows
private theorem box27141_7_gram56_right_eq : splitChild? row27141Orientation.signs box27141_7_gram56_run0 0 0 1 6 (182222114261243) true = box27141_7_gram56_right := by decide +kernel

private def box27141_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram56_left.bind (run row27141Orientation.signs 32 0x7640607270626051504174a054a07064a07274a0764074a6a2767064a072764074a6a2767064764074a67640706474a676327320a2633250526350413250a65354615261506163412160))).map Grid.toRows)
private def box27141_7_gram57_run0 : Option (Grid 12) := box27141_7_gram57_run0Rows.map Grid.ofRows
private theorem box27141_7_gram57_run0_eq : (box27141_7_gram56_left.bind (run row27141Orientation.signs 32 0x7640607270626051504174a054a07064a07274a0764074a6a2767064a072764074a6a2767064764074a67640706474a676327320a2633250526350413250a65354615261506163412160)) = box27141_7_gram57_run0 := by decide +kernel

private def box27141_7_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram57_run0.bind (run row27141Orientation.signs 5 0x76406072706260515041))).map Grid.toRows)
private def box27141_7_gram57_run32 : Option (Grid 12) := box27141_7_gram57_run32Rows.map Grid.ofRows
private theorem box27141_7_gram57_run32_eq : (box27141_7_gram57_run0.bind (run row27141Orientation.signs 5 0x76406072706260515041)) = box27141_7_gram57_run32 := by decide +kernel

private theorem box27141_7_gram57_run : box27141_7_gram56_left.bind (run row27141Orientation.signs 37 0x7640607270626051504174a054a07064a07274a0764074a6a2767064a072764074a6a2767064764074a67640706474a676327320a2633250526350413250a65354615261506163412160) = box27141_7_gram57_run32 :=
  run_from_eq row27141Orientation.signs 32 5 0x7640607270626051504174a054a07064a07274a0764074a6a2767064a072764074a6a2767064764074a67640706474a676327320a2633250526350413250a65354615261506163412160 box27141_7_gram57_run0_eq (box27141_7_gram57_run32_eq)

def box27141_7_gram57 : Tree 12 := .close 37 0x7640607270626051504174a054a07064a07274a0764074a6a2767064a072764074a6a2767064764074a67640706474a676327320a2633250526350413250a65354615261506163412160
private theorem box27141_7_gram57_checked : box27141_7_gram57.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram56_left = true :=
  Tree.checkToFrom_close_eq box27141_7_gram57_run (by decide +kernel)

private def box27141_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram56_right.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_7_gram58_run0 : Option (Grid 12) := box27141_7_gram58_run0Rows.map Grid.ofRows
private theorem box27141_7_gram58_run0_eq : (box27141_7_gram56_right.bind (run row27141Orientation.signs 1 0x6041)) = box27141_7_gram58_run0 := by decide +kernel

private theorem box27141_7_gram58_run : box27141_7_gram56_right.bind (run row27141Orientation.signs 1 0x6041) = box27141_7_gram58_run0 :=
  box27141_7_gram58_run0_eq

def box27141_7_gram58 : Tree 12 := .close 1 0x6041
private theorem box27141_7_gram58_checked : box27141_7_gram58.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram56_right = true :=
  Tree.checkToFrom_close_eq box27141_7_gram58_run (by decide +kernel)

def box27141_7_gram56 : Tree 12 := .split 1 0x6340 1 6 (182222114261243) box27141_7_gram57 box27141_7_gram58
private theorem box27141_7_gram56_checked : box27141_7_gram56.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram54_right = true :=
  Tree.checkToFrom_split_eq box27141_7_gram56_run box27141_7_gram56_left_eq box27141_7_gram56_right_eq box27141_7_gram57_checked box27141_7_gram58_checked

def box27141_7_gram54 : Tree 12 := .split 5 0x50416310706254616041 4 6 (-47410151876721) box27141_7_gram55 box27141_7_gram56
private theorem box27141_7_gram54_checked : box27141_7_gram54.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box27141_7_gram54_run box27141_7_gram54_left_eq box27141_7_gram54_right_eq box27141_7_gram55_checked box27141_7_gram56_checked

def box27141_7_gram24 : Tree 12 := .split 0 0x0 1 6 (161441581636485) box27141_7_gram25 box27141_7_gram54
private theorem box27141_7_gram24_checked : box27141_7_gram24.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box27141_7_gram24_run box27141_7_gram24_left_eq box27141_7_gram24_right_eq box27141_7_gram25_checked box27141_7_gram54_checked

def box27141_7_gram18 : Tree 12 := .split 2 0x86b9b691 4 6 (-79000368170364) box27141_7_gram19 box27141_7_gram24
theorem box27141_7_gram18_checked : box27141_7_gram18.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27141_7_gram18_run box27141_7_gram18_left_eq box27141_7_gram18_right_eq box27141_7_gram19_checked box27141_7_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
