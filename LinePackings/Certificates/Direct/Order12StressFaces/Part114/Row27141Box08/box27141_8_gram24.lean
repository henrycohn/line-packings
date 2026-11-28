module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box08.Bounds

/-! # Gram checks for row 27141 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27141_8_gram24_run : box27141_8_gram18_right.bind (run row27141Orientation.signs 0 0x0) = box27141_8_gram18_right :=
  run_from_zero row27141Orientation.signs 0 box27141_8_gram18_right

private def box27141_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram18_right 0 0 1 6 (161973164625161) false).map Grid.toRows)
private def box27141_8_gram24_left : Option (Grid 12) := box27141_8_gram24_leftRows.map Grid.ofRows
private theorem box27141_8_gram24_left_eq : splitChild? row27141Orientation.signs box27141_8_gram18_right 0 0 1 6 (161973164625161) false = box27141_8_gram24_left := by decide +kernel

private def box27141_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram18_right 0 0 1 6 (161973164625161) true).map Grid.toRows)
private def box27141_8_gram24_right : Option (Grid 12) := box27141_8_gram24_rightRows.map Grid.ofRows
private theorem box27141_8_gram24_right_eq : splitChild? row27141Orientation.signs box27141_8_gram18_right 0 0 1 6 (161973164625161) true = box27141_8_gram24_right := by decide +kernel

private theorem box27141_8_gram25_run : box27141_8_gram24_left.bind (run row27141Orientation.signs 0 0x0) = box27141_8_gram24_left :=
  run_from_zero row27141Orientation.signs 0 box27141_8_gram24_left

private def box27141_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram24_left 0 0 4 6 (-50830942609365) false).map Grid.toRows)
private def box27141_8_gram25_left : Option (Grid 12) := box27141_8_gram25_leftRows.map Grid.ofRows
private theorem box27141_8_gram25_left_eq : splitChild? row27141Orientation.signs box27141_8_gram24_left 0 0 4 6 (-50830942609365) false = box27141_8_gram25_left := by decide +kernel

private def box27141_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram24_left 0 0 4 6 (-50830942609365) true).map Grid.toRows)
private def box27141_8_gram25_right : Option (Grid 12) := box27141_8_gram25_rightRows.map Grid.ofRows
private theorem box27141_8_gram25_right_eq : splitChild? row27141Orientation.signs box27141_8_gram24_left 0 0 4 6 (-50830942609365) true = box27141_8_gram25_right := by decide +kernel

private def box27141_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram25_left.bind (run row27141Orientation.signs 5 0xa04193a463a4a964a164))).map Grid.toRows)
private def box27141_8_gram26_run0 : Option (Grid 12) := box27141_8_gram26_run0Rows.map Grid.ofRows
private theorem box27141_8_gram26_run0_eq : (box27141_8_gram25_left.bind (run row27141Orientation.signs 5 0xa04193a463a4a964a164)) = box27141_8_gram26_run0 := by decide +kernel

private theorem box27141_8_gram26_run : box27141_8_gram25_left.bind (run row27141Orientation.signs 5 0xa04193a463a4a964a164) = box27141_8_gram26_run0 :=
  box27141_8_gram26_run0_eq

private def box27141_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram26_run0 0 0 1 6 (139403343787288) false).map Grid.toRows)
private def box27141_8_gram26_left : Option (Grid 12) := box27141_8_gram26_leftRows.map Grid.ofRows
private theorem box27141_8_gram26_left_eq : splitChild? row27141Orientation.signs box27141_8_gram26_run0 0 0 1 6 (139403343787288) false = box27141_8_gram26_left := by decide +kernel

private def box27141_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram26_run0 0 0 1 6 (139403343787288) true).map Grid.toRows)
private def box27141_8_gram26_right : Option (Grid 12) := box27141_8_gram26_rightRows.map Grid.ofRows
private theorem box27141_8_gram26_right_eq : splitChild? row27141Orientation.signs box27141_8_gram26_run0 0 0 1 6 (139403343787288) true = box27141_8_gram26_right := by decide +kernel

private def box27141_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram26_left.bind (run row27141Orientation.signs 3 0x504154615061))).map Grid.toRows)
private def box27141_8_gram27_run0 : Option (Grid 12) := box27141_8_gram27_run0Rows.map Grid.ofRows
private theorem box27141_8_gram27_run0_eq : (box27141_8_gram26_left.bind (run row27141Orientation.signs 3 0x504154615061)) = box27141_8_gram27_run0 := by decide +kernel

private theorem box27141_8_gram27_run : box27141_8_gram26_left.bind (run row27141Orientation.signs 3 0x504154615061) = box27141_8_gram27_run0 :=
  box27141_8_gram27_run0_eq

private def box27141_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram27_run0 0 0 4 6 (-65130896715002) false).map Grid.toRows)
private def box27141_8_gram27_left : Option (Grid 12) := box27141_8_gram27_leftRows.map Grid.ofRows
private theorem box27141_8_gram27_left_eq : splitChild? row27141Orientation.signs box27141_8_gram27_run0 0 0 4 6 (-65130896715002) false = box27141_8_gram27_left := by decide +kernel

private def box27141_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram27_run0 0 0 4 6 (-65130896715002) true).map Grid.toRows)
private def box27141_8_gram27_right : Option (Grid 12) := box27141_8_gram27_rightRows.map Grid.ofRows
private theorem box27141_8_gram27_right_eq : splitChild? row27141Orientation.signs box27141_8_gram27_run0 0 0 4 6 (-65130896715002) true = box27141_8_gram27_right := by decide +kernel

private def box27141_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram27_left.bind (run row27141Orientation.signs 13 0x86949840843021308091906484939043936463a46394a9646041))).map Grid.toRows)
private def box27141_8_gram28_run0 : Option (Grid 12) := box27141_8_gram28_run0Rows.map Grid.ofRows
private theorem box27141_8_gram28_run0_eq : (box27141_8_gram27_left.bind (run row27141Orientation.signs 13 0x86949840843021308091906484939043936463a46394a9646041)) = box27141_8_gram28_run0 := by decide +kernel

private theorem box27141_8_gram28_run : box27141_8_gram27_left.bind (run row27141Orientation.signs 13 0x86949840843021308091906484939043936463a46394a9646041) = box27141_8_gram28_run0 :=
  box27141_8_gram28_run0_eq

private def box27141_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram28_run0 0 0 1 6 (128118433368351) false).map Grid.toRows)
private def box27141_8_gram28_left : Option (Grid 12) := box27141_8_gram28_leftRows.map Grid.ofRows
private theorem box27141_8_gram28_left_eq : splitChild? row27141Orientation.signs box27141_8_gram28_run0 0 0 1 6 (128118433368351) false = box27141_8_gram28_left := by decide +kernel

private def box27141_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram28_run0 0 0 1 6 (128118433368351) true).map Grid.toRows)
private def box27141_8_gram28_right : Option (Grid 12) := box27141_8_gram28_rightRows.map Grid.ofRows
private theorem box27141_8_gram28_right_eq : splitChild? row27141Orientation.signs box27141_8_gram28_run0 0 0 1 6 (128118433368351) true = box27141_8_gram28_right := by decide +kernel

private theorem box27141_8_gram29_run : box27141_8_gram28_left.bind (run row27141Orientation.signs 0 0x0) = box27141_8_gram28_left :=
  run_from_zero row27141Orientation.signs 0 box27141_8_gram28_left

private def box27141_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram28_left 0 0 4 6 (-72280873767820) false).map Grid.toRows)
private def box27141_8_gram29_left : Option (Grid 12) := box27141_8_gram29_leftRows.map Grid.ofRows
private theorem box27141_8_gram29_left_eq : splitChild? row27141Orientation.signs box27141_8_gram28_left 0 0 4 6 (-72280873767820) false = box27141_8_gram29_left := by decide +kernel

private def box27141_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram28_left 0 0 4 6 (-72280873767820) true).map Grid.toRows)
private def box27141_8_gram29_right : Option (Grid 12) := box27141_8_gram29_rightRows.map Grid.ofRows
private theorem box27141_8_gram29_right_eq : splitChild? row27141Orientation.signs box27141_8_gram28_left 0 0 4 6 (-72280873767820) true = box27141_8_gram29_right := by decide +kernel

private def box27141_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram29_left.bind (run row27141Orientation.signs 27 0xa063a65363a260a2a06232a0a287a263a653a861826132a08640a2878694a364a0648463a891536182618631603163a486946394a964))).map Grid.toRows)
private def box27141_8_gram30_run0 : Option (Grid 12) := box27141_8_gram30_run0Rows.map Grid.ofRows
private theorem box27141_8_gram30_run0_eq : (box27141_8_gram29_left.bind (run row27141Orientation.signs 27 0xa063a65363a260a2a06232a0a287a263a653a861826132a08640a2878694a364a0648463a891536182618631603163a486946394a964)) = box27141_8_gram30_run0 := by decide +kernel

private theorem box27141_8_gram30_run : box27141_8_gram29_left.bind (run row27141Orientation.signs 27 0xa063a65363a260a2a06232a0a287a263a653a861826132a08640a2878694a364a0648463a891536182618631603163a486946394a964) = box27141_8_gram30_run0 :=
  box27141_8_gram30_run0_eq

def box27141_8_gram30 : Tree 12 := .close 27 0xa063a65363a260a2a06232a0a287a263a653a861826132a08640a2878694a364a0648463a891536182618631603163a486946394a964
private theorem box27141_8_gram30_checked : box27141_8_gram30.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box27141_8_gram30_run (by decide +kernel)

private def box27141_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram29_right.bind (run row27141Orientation.signs 13 0xa062a287a86382618640869463948463a6538653604353616341))).map Grid.toRows)
private def box27141_8_gram31_run0 : Option (Grid 12) := box27141_8_gram31_run0Rows.map Grid.ofRows
private theorem box27141_8_gram31_run0_eq : (box27141_8_gram29_right.bind (run row27141Orientation.signs 13 0xa062a287a86382618640869463948463a6538653604353616341)) = box27141_8_gram31_run0 := by decide +kernel

private theorem box27141_8_gram31_run : box27141_8_gram29_right.bind (run row27141Orientation.signs 13 0xa062a287a86382618640869463948463a6538653604353616341) = box27141_8_gram31_run0 :=
  box27141_8_gram31_run0_eq

def box27141_8_gram31 : Tree 12 := .close 13 0xa062a287a86382618640869463948463a6538653604353616341
private theorem box27141_8_gram31_checked : box27141_8_gram31.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box27141_8_gram31_run (by decide +kernel)

def box27141_8_gram29 : Tree 12 := .split 0 0x0 4 6 (-72280873767820) box27141_8_gram30 box27141_8_gram31
private theorem box27141_8_gram29_checked : box27141_8_gram29.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box27141_8_gram29_run box27141_8_gram29_left_eq box27141_8_gram29_right_eq box27141_8_gram30_checked box27141_8_gram31_checked

private def box27141_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram28_right.bind (run row27141Orientation.signs 31 0xa062a287a8918261862182a78694a9648463a25398b1a89182615261a651216032509840b1658694a364a16484635043b691546152615061634160418631))).map Grid.toRows)
private def box27141_8_gram32_run0 : Option (Grid 12) := box27141_8_gram32_run0Rows.map Grid.ofRows
private theorem box27141_8_gram32_run0_eq : (box27141_8_gram28_right.bind (run row27141Orientation.signs 31 0xa062a287a8918261862182a78694a9648463a25398b1a89182615261a651216032509840b1658694a364a16484635043b691546152615061634160418631)) = box27141_8_gram32_run0 := by decide +kernel

private theorem box27141_8_gram32_run : box27141_8_gram28_right.bind (run row27141Orientation.signs 31 0xa062a287a8918261862182a78694a9648463a25398b1a89182615261a651216032509840b1658694a364a16484635043b691546152615061634160418631) = box27141_8_gram32_run0 :=
  box27141_8_gram32_run0_eq

def box27141_8_gram32 : Tree 12 := .close 31 0xa062a287a8918261862182a78694a9648463a25398b1a89182615261a651216032509840b1658694a364a16484635043b691546152615061634160418631
private theorem box27141_8_gram32_checked : box27141_8_gram32.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box27141_8_gram32_run (by decide +kernel)

def box27141_8_gram28 : Tree 12 := .split 13 0x86949840843021308091906484939043936463a46394a9646041 1 6 (128118433368351) box27141_8_gram29 box27141_8_gram32
private theorem box27141_8_gram28_checked : box27141_8_gram28.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram27_left = true :=
  Tree.checkToFrom_split_eq box27141_8_gram28_run box27141_8_gram28_left_eq box27141_8_gram28_right_eq box27141_8_gram29_checked box27141_8_gram32_checked

private def box27141_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram27_right.bind (run row27141Orientation.signs 7 0x213032505261213093a46394a964))).map Grid.toRows)
private def box27141_8_gram33_run0 : Option (Grid 12) := box27141_8_gram33_run0Rows.map Grid.ofRows
private theorem box27141_8_gram33_run0_eq : (box27141_8_gram27_right.bind (run row27141Orientation.signs 7 0x213032505261213093a46394a964)) = box27141_8_gram33_run0 := by decide +kernel

private theorem box27141_8_gram33_run : box27141_8_gram27_right.bind (run row27141Orientation.signs 7 0x213032505261213093a46394a964) = box27141_8_gram33_run0 :=
  box27141_8_gram33_run0_eq

private def box27141_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram33_run0 0 0 1 6 (128118433368351) false).map Grid.toRows)
private def box27141_8_gram33_left : Option (Grid 12) := box27141_8_gram33_leftRows.map Grid.ofRows
private theorem box27141_8_gram33_left_eq : splitChild? row27141Orientation.signs box27141_8_gram33_run0 0 0 1 6 (128118433368351) false = box27141_8_gram33_left := by decide +kernel

private def box27141_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram33_run0 0 0 1 6 (128118433368351) true).map Grid.toRows)
private def box27141_8_gram33_right : Option (Grid 12) := box27141_8_gram33_rightRows.map Grid.ofRows
private theorem box27141_8_gram33_right_eq : splitChild? row27141Orientation.signs box27141_8_gram33_run0 0 0 1 6 (128118433368351) true = box27141_8_gram33_right := by decide +kernel

private def box27141_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram33_left.bind (run row27141Orientation.signs 29 0x32a773868694a3648463a263a653763298b186b13250864073a6b1658694a364b654846354635263a65386535361526180615061634160416031))).map Grid.toRows)
private def box27141_8_gram34_run0 : Option (Grid 12) := box27141_8_gram34_run0Rows.map Grid.ofRows
private theorem box27141_8_gram34_run0_eq : (box27141_8_gram33_left.bind (run row27141Orientation.signs 29 0x32a773868694a3648463a263a653763298b186b13250864073a6b1658694a364b654846354635263a65386535361526180615061634160416031)) = box27141_8_gram34_run0 := by decide +kernel

private theorem box27141_8_gram34_run : box27141_8_gram33_left.bind (run row27141Orientation.signs 29 0x32a773868694a3648463a263a653763298b186b13250864073a6b1658694a364b654846354635263a65386535361526180615061634160416031) = box27141_8_gram34_run0 :=
  box27141_8_gram34_run0_eq

def box27141_8_gram34 : Tree 12 := .close 29 0x32a773868694a3648463a263a653763298b186b13250864073a6b1658694a364b654846354635263a65386535361526180615061634160416031
private theorem box27141_8_gram34_checked : box27141_8_gram34.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram33_left = true :=
  Tree.checkToFrom_close_eq box27141_8_gram34_run (by decide +kernel)

private def box27141_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram33_right.bind (run row27141Orientation.signs 20 0x86948463526184a686b1a89121308694849398b15041863132506340b165a164b691546150616041))).map Grid.toRows)
private def box27141_8_gram35_run0 : Option (Grid 12) := box27141_8_gram35_run0Rows.map Grid.ofRows
private theorem box27141_8_gram35_run0_eq : (box27141_8_gram33_right.bind (run row27141Orientation.signs 20 0x86948463526184a686b1a89121308694849398b15041863132506340b165a164b691546150616041)) = box27141_8_gram35_run0 := by decide +kernel

private theorem box27141_8_gram35_run : box27141_8_gram33_right.bind (run row27141Orientation.signs 20 0x86948463526184a686b1a89121308694849398b15041863132506340b165a164b691546150616041) = box27141_8_gram35_run0 :=
  box27141_8_gram35_run0_eq

private def box27141_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram35_run0 0 0 4 6 (-57980919662184) false).map Grid.toRows)
private def box27141_8_gram35_left : Option (Grid 12) := box27141_8_gram35_leftRows.map Grid.ofRows
private theorem box27141_8_gram35_left_eq : splitChild? row27141Orientation.signs box27141_8_gram35_run0 0 0 4 6 (-57980919662184) false = box27141_8_gram35_left := by decide +kernel

private def box27141_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram35_run0 0 0 4 6 (-57980919662184) true).map Grid.toRows)
private def box27141_8_gram35_right : Option (Grid 12) := box27141_8_gram35_rightRows.map Grid.ofRows
private theorem box27141_8_gram35_right_eq : splitChild? row27141Orientation.signs box27141_8_gram35_run0 0 0 4 6 (-57980919662184) true = box27141_8_gram35_right := by decide +kernel

private def box27141_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram35_left.bind (run row27141Orientation.signs 32 0x908490648064846363a260a2a06286212130321082a7a2872165869452a38463a263a891826132a09840864084302130a28786948094a36490648463a263a891826186313250634090a486946394a964a164a06484636341604186316340))).map Grid.toRows)
private def box27141_8_gram36_run0 : Option (Grid 12) := box27141_8_gram36_run0Rows.map Grid.ofRows
private theorem box27141_8_gram36_run0_eq : (box27141_8_gram35_left.bind (run row27141Orientation.signs 32 0x908490648064846363a260a2a06286212130321082a7a2872165869452a38463a263a891826132a09840864084302130a28786948094a36490648463a263a891826186313250634090a486946394a964a164a06484636341604186316340)) = box27141_8_gram36_run0 := by decide +kernel

private def box27141_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram36_run0.bind (run row27141Orientation.signs 15 0x908490648064846363a260a2a06286212130321082a7a2872165869452a3))).map Grid.toRows)
private def box27141_8_gram36_run32 : Option (Grid 12) := box27141_8_gram36_run32Rows.map Grid.ofRows
private theorem box27141_8_gram36_run32_eq : (box27141_8_gram36_run0.bind (run row27141Orientation.signs 15 0x908490648064846363a260a2a06286212130321082a7a2872165869452a3)) = box27141_8_gram36_run32 := by decide +kernel

private theorem box27141_8_gram36_run : box27141_8_gram35_left.bind (run row27141Orientation.signs 47 0x908490648064846363a260a2a06286212130321082a7a2872165869452a38463a263a891826132a09840864084302130a28786948094a36490648463a263a891826186313250634090a486946394a964a164a06484636341604186316340) = box27141_8_gram36_run32 :=
  run_from_eq row27141Orientation.signs 32 15 0x908490648064846363a260a2a06286212130321082a7a2872165869452a38463a263a891826132a09840864084302130a28786948094a36490648463a263a891826186313250634090a486946394a964a164a06484636341604186316340 box27141_8_gram36_run0_eq (box27141_8_gram36_run32_eq)

def box27141_8_gram36 : Tree 12 := .close 47 0x908490648064846363a260a2a06286212130321082a7a2872165869452a38463a263a891826132a09840864084302130a28786948094a36490648463a263a891826186313250634090a486946394a964a164a06484636341604186316340
private theorem box27141_8_gram36_checked : box27141_8_gram36.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box27141_8_gram36_run (by decide +kernel)

private def box27141_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram35_right.bind (run row27141Orientation.signs 18 0xa287a8648463a2638263a653534132508640869463948463546386538061506163416041))).map Grid.toRows)
private def box27141_8_gram37_run0 : Option (Grid 12) := box27141_8_gram37_run0Rows.map Grid.ofRows
private theorem box27141_8_gram37_run0_eq : (box27141_8_gram35_right.bind (run row27141Orientation.signs 18 0xa287a8648463a2638263a653534132508640869463948463546386538061506163416041)) = box27141_8_gram37_run0 := by decide +kernel

private theorem box27141_8_gram37_run : box27141_8_gram35_right.bind (run row27141Orientation.signs 18 0xa287a8648463a2638263a653534132508640869463948463546386538061506163416041) = box27141_8_gram37_run0 :=
  box27141_8_gram37_run0_eq

def box27141_8_gram37 : Tree 12 := .close 18 0xa287a8648463a2638263a653534132508640869463948463546386538061506163416041
private theorem box27141_8_gram37_checked : box27141_8_gram37.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box27141_8_gram37_run (by decide +kernel)

def box27141_8_gram35 : Tree 12 := .split 20 0x86948463526184a686b1a89121308694849398b15041863132506340b165a164b691546150616041 4 6 (-57980919662184) box27141_8_gram36 box27141_8_gram37
private theorem box27141_8_gram35_checked : box27141_8_gram35.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram33_right = true :=
  Tree.checkToFrom_split_eq box27141_8_gram35_run box27141_8_gram35_left_eq box27141_8_gram35_right_eq box27141_8_gram36_checked box27141_8_gram37_checked

def box27141_8_gram33 : Tree 12 := .split 7 0x213032505261213093a46394a964 1 6 (128118433368351) box27141_8_gram34 box27141_8_gram35
private theorem box27141_8_gram33_checked : box27141_8_gram33.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram27_right = true :=
  Tree.checkToFrom_split_eq box27141_8_gram33_run box27141_8_gram33_left_eq box27141_8_gram33_right_eq box27141_8_gram34_checked box27141_8_gram35_checked

def box27141_8_gram27 : Tree 12 := .split 3 0x504154615061 4 6 (-65130896715002) box27141_8_gram28 box27141_8_gram33
private theorem box27141_8_gram27_checked : box27141_8_gram27.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram26_left = true :=
  Tree.checkToFrom_split_eq box27141_8_gram27_run box27141_8_gram27_left_eq box27141_8_gram27_right_eq box27141_8_gram28_checked box27141_8_gram33_checked

private def box27141_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram26_right.bind (run row27141Orientation.signs 24 0x86948463869484638694846384a68694a8913250849398b152615041863121606340b165a164b6915461506163416041))).map Grid.toRows)
private def box27141_8_gram38_run0 : Option (Grid 12) := box27141_8_gram38_run0Rows.map Grid.ofRows
private theorem box27141_8_gram38_run0_eq : (box27141_8_gram26_right.bind (run row27141Orientation.signs 24 0x86948463869484638694846384a68694a8913250849398b152615041863121606340b165a164b6915461506163416041)) = box27141_8_gram38_run0 := by decide +kernel

private theorem box27141_8_gram38_run : box27141_8_gram26_right.bind (run row27141Orientation.signs 24 0x86948463869484638694846384a68694a8913250849398b152615041863121606340b165a164b6915461506163416041) = box27141_8_gram38_run0 :=
  box27141_8_gram38_run0_eq

private def box27141_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram38_run0 0 0 4 6 (-65130896715002) false).map Grid.toRows)
private def box27141_8_gram38_left : Option (Grid 12) := box27141_8_gram38_leftRows.map Grid.ofRows
private theorem box27141_8_gram38_left_eq : splitChild? row27141Orientation.signs box27141_8_gram38_run0 0 0 4 6 (-65130896715002) false = box27141_8_gram38_left := by decide +kernel

private def box27141_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram38_run0 0 0 4 6 (-65130896715002) true).map Grid.toRows)
private def box27141_8_gram38_right : Option (Grid 12) := box27141_8_gram38_rightRows.map Grid.ofRows
private theorem box27141_8_gram38_right_eq : splitChild? row27141Orientation.signs box27141_8_gram38_run0 0 0 4 6 (-65130896715002) true = box27141_8_gram38_right := by decide +kernel

private def box27141_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram38_left.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_8_gram39_run0 : Option (Grid 12) := box27141_8_gram39_run0Rows.map Grid.ofRows
private theorem box27141_8_gram39_run0_eq : (box27141_8_gram38_left.bind (run row27141Orientation.signs 1 0x6041)) = box27141_8_gram39_run0 := by decide +kernel

private theorem box27141_8_gram39_run : box27141_8_gram38_left.bind (run row27141Orientation.signs 1 0x6041) = box27141_8_gram39_run0 :=
  box27141_8_gram39_run0_eq

def box27141_8_gram39 : Tree 12 := .close 1 0x6041
private theorem box27141_8_gram39_checked : box27141_8_gram39.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram38_left = true :=
  Tree.checkToFrom_close_eq box27141_8_gram39_run (by decide +kernel)

private def box27141_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram38_right.bind (run row27141Orientation.signs 32 0xa063a65363a260a26382a062a6326381826186215321321082a7a28721862165869452a38463a263526398b1a891826132a0864082a7a28786949184846398b1a8918261a041864086949184a964a3648463a2638061634186316340))).map Grid.toRows)
private def box27141_8_gram40_run0 : Option (Grid 12) := box27141_8_gram40_run0Rows.map Grid.ofRows
private theorem box27141_8_gram40_run0_eq : (box27141_8_gram38_right.bind (run row27141Orientation.signs 32 0xa063a65363a260a26382a062a6326381826186215321321082a7a28721862165869452a38463a263526398b1a891826132a0864082a7a28786949184846398b1a8918261a041864086949184a964a3648463a2638061634186316340)) = box27141_8_gram40_run0 := by decide +kernel

private def box27141_8_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram40_run0.bind (run row27141Orientation.signs 14 0xa063a65363a260a26382a062a6326381826186215321321082a7a287))).map Grid.toRows)
private def box27141_8_gram40_run32 : Option (Grid 12) := box27141_8_gram40_run32Rows.map Grid.ofRows
private theorem box27141_8_gram40_run32_eq : (box27141_8_gram40_run0.bind (run row27141Orientation.signs 14 0xa063a65363a260a26382a062a6326381826186215321321082a7a287)) = box27141_8_gram40_run32 := by decide +kernel

private theorem box27141_8_gram40_run : box27141_8_gram38_right.bind (run row27141Orientation.signs 46 0xa063a65363a260a26382a062a6326381826186215321321082a7a28721862165869452a38463a263526398b1a891826132a0864082a7a28786949184846398b1a8918261a041864086949184a964a3648463a2638061634186316340) = box27141_8_gram40_run32 :=
  run_from_eq row27141Orientation.signs 32 14 0xa063a65363a260a26382a062a6326381826186215321321082a7a28721862165869452a38463a263526398b1a891826132a0864082a7a28786949184846398b1a8918261a041864086949184a964a3648463a2638061634186316340 box27141_8_gram40_run0_eq (box27141_8_gram40_run32_eq)

def box27141_8_gram40 : Tree 12 := .close 46 0xa063a65363a260a26382a062a6326381826186215321321082a7a28721862165869452a38463a263526398b1a891826132a0864082a7a28786949184846398b1a8918261a041864086949184a964a3648463a2638061634186316340
private theorem box27141_8_gram40_checked : box27141_8_gram40.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box27141_8_gram40_run (by decide +kernel)

def box27141_8_gram38 : Tree 12 := .split 24 0x86948463869484638694846384a68694a8913250849398b152615041863121606340b165a164b6915461506163416041 4 6 (-65130896715002) box27141_8_gram39 box27141_8_gram40
private theorem box27141_8_gram38_checked : box27141_8_gram38.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram26_right = true :=
  Tree.checkToFrom_split_eq box27141_8_gram38_run box27141_8_gram38_left_eq box27141_8_gram38_right_eq box27141_8_gram39_checked box27141_8_gram40_checked

def box27141_8_gram26 : Tree 12 := .split 5 0xa04193a463a4a964a164 1 6 (139403343787288) box27141_8_gram27 box27141_8_gram38
private theorem box27141_8_gram26_checked : box27141_8_gram26.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram25_left = true :=
  Tree.checkToFrom_split_eq box27141_8_gram26_run box27141_8_gram26_left_eq box27141_8_gram26_right_eq box27141_8_gram27_checked box27141_8_gram38_checked

private def box27141_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram25_right.bind (run row27141Orientation.signs 2 0x93a4a964))).map Grid.toRows)
private def box27141_8_gram41_run0 : Option (Grid 12) := box27141_8_gram41_run0Rows.map Grid.ofRows
private theorem box27141_8_gram41_run0_eq : (box27141_8_gram25_right.bind (run row27141Orientation.signs 2 0x93a4a964)) = box27141_8_gram41_run0 := by decide +kernel

private theorem box27141_8_gram41_run : box27141_8_gram25_right.bind (run row27141Orientation.signs 2 0x93a4a964) = box27141_8_gram41_run0 :=
  box27141_8_gram41_run0_eq

private def box27141_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram41_run0 0 0 1 6 (139403343787288) false).map Grid.toRows)
private def box27141_8_gram41_left : Option (Grid 12) := box27141_8_gram41_leftRows.map Grid.ofRows
private theorem box27141_8_gram41_left_eq : splitChild? row27141Orientation.signs box27141_8_gram41_run0 0 0 1 6 (139403343787288) false = box27141_8_gram41_left := by decide +kernel

private def box27141_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram41_run0 0 0 1 6 (139403343787288) true).map Grid.toRows)
private def box27141_8_gram41_right : Option (Grid 12) := box27141_8_gram41_rightRows.map Grid.ofRows
private theorem box27141_8_gram41_right_eq : splitChild? row27141Orientation.signs box27141_8_gram41_run0 0 0 1 6 (139403343787288) true = box27141_8_gram41_right := by decide +kernel

private def box27141_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram41_left.bind (run row27141Orientation.signs 1 0x5261))).map Grid.toRows)
private def box27141_8_gram42_run0 : Option (Grid 12) := box27141_8_gram42_run0Rows.map Grid.ofRows
private theorem box27141_8_gram42_run0_eq : (box27141_8_gram41_left.bind (run row27141Orientation.signs 1 0x5261)) = box27141_8_gram42_run0 := by decide +kernel

private theorem box27141_8_gram42_run : box27141_8_gram41_left.bind (run row27141Orientation.signs 1 0x5261) = box27141_8_gram42_run0 :=
  box27141_8_gram42_run0_eq

private def box27141_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram42_run0 0 0 4 6 (-36530988503729) false).map Grid.toRows)
private def box27141_8_gram42_left : Option (Grid 12) := box27141_8_gram42_leftRows.map Grid.ofRows
private theorem box27141_8_gram42_left_eq : splitChild? row27141Orientation.signs box27141_8_gram42_run0 0 0 4 6 (-36530988503729) false = box27141_8_gram42_left := by decide +kernel

private def box27141_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram42_run0 0 0 4 6 (-36530988503729) true).map Grid.toRows)
private def box27141_8_gram42_right : Option (Grid 12) := box27141_8_gram42_rightRows.map Grid.ofRows
private theorem box27141_8_gram42_right_eq : splitChild? row27141Orientation.signs box27141_8_gram42_run0 0 0 4 6 (-36530988503729) true = box27141_8_gram42_right := by decide +kernel

private def box27141_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram42_left.bind (run row27141Orientation.signs 32 0x908490648064846360a2a062906298b192a0a2878296b16586949184618490846084a86492648463426398b186b1b6814260b1656043b6818641423132508640b16586946394846363418631b640b410631042a6b06593a46394a964a06450616041))).map Grid.toRows)
private def box27141_8_gram43_run0 : Option (Grid 12) := box27141_8_gram43_run0Rows.map Grid.ofRows
private theorem box27141_8_gram43_run0_eq : (box27141_8_gram42_left.bind (run row27141Orientation.signs 32 0x908490648064846360a2a062906298b192a0a2878296b16586949184618490846084a86492648463426398b186b1b6814260b1656043b6818641423132508640b16586946394846363418631b640b410631042a6b06593a46394a964a06450616041)) = box27141_8_gram43_run0 := by decide +kernel

private def box27141_8_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram43_run0.bind (run row27141Orientation.signs 17 0x908490648064846360a2a062906298b192a0a2878296b16586949184618490846084))).map Grid.toRows)
private def box27141_8_gram43_run32 : Option (Grid 12) := box27141_8_gram43_run32Rows.map Grid.ofRows
private theorem box27141_8_gram43_run32_eq : (box27141_8_gram43_run0.bind (run row27141Orientation.signs 17 0x908490648064846360a2a062906298b192a0a2878296b16586949184618490846084)) = box27141_8_gram43_run32 := by decide +kernel

private theorem box27141_8_gram43_run : box27141_8_gram42_left.bind (run row27141Orientation.signs 49 0x908490648064846360a2a062906298b192a0a2878296b16586949184618490846084a86492648463426398b186b1b6814260b1656043b6818641423132508640b16586946394846363418631b640b410631042a6b06593a46394a964a06450616041) = box27141_8_gram43_run32 :=
  run_from_eq row27141Orientation.signs 32 17 0x908490648064846360a2a062906298b192a0a2878296b16586949184618490846084a86492648463426398b186b1b6814260b1656043b6818641423132508640b16586946394846363418631b640b410631042a6b06593a46394a964a06450616041 box27141_8_gram43_run0_eq (box27141_8_gram43_run32_eq)

def box27141_8_gram43 : Tree 12 := .close 49 0x908490648064846360a2a062906298b192a0a2878296b16586949184618490846084a86492648463426398b186b1b6814260b1656043b6818641423132508640b16586946394846363418631b640b410631042a6b06593a46394a964a06450616041
private theorem box27141_8_gram43_checked : box27141_8_gram43.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram42_left = true :=
  Tree.checkToFrom_close_eq box27141_8_gram43_run (by decide +kernel)

private def box27141_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram42_right.bind (run row27141Orientation.signs 16 0x86b48461b4518641b16586b48463546186315460b640b410b065506163416041))).map Grid.toRows)
private def box27141_8_gram44_run0 : Option (Grid 12) := box27141_8_gram44_run0Rows.map Grid.ofRows
private theorem box27141_8_gram44_run0_eq : (box27141_8_gram42_right.bind (run row27141Orientation.signs 16 0x86b48461b4518641b16586b48463546186315460b640b410b065506163416041)) = box27141_8_gram44_run0 := by decide +kernel

private theorem box27141_8_gram44_run : box27141_8_gram42_right.bind (run row27141Orientation.signs 16 0x86b48461b4518641b16586b48463546186315460b640b410b065506163416041) = box27141_8_gram44_run0 :=
  box27141_8_gram44_run0_eq

def box27141_8_gram44 : Tree 12 := .close 16 0x86b48461b4518641b16586b48463546186315460b640b410b065506163416041
private theorem box27141_8_gram44_checked : box27141_8_gram44.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box27141_8_gram44_run (by decide +kernel)

def box27141_8_gram42 : Tree 12 := .split 1 0x5261 4 6 (-36530988503729) box27141_8_gram43 box27141_8_gram44
private theorem box27141_8_gram42_checked : box27141_8_gram42.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram41_left = true :=
  Tree.checkToFrom_split_eq box27141_8_gram42_run box27141_8_gram42_left_eq box27141_8_gram42_right_eq box27141_8_gram43_checked box27141_8_gram44_checked

private def box27141_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram41_right.bind (run row27141Orientation.signs 6 0x86b998b1b165b69150616041))).map Grid.toRows)
private def box27141_8_gram45_run0 : Option (Grid 12) := box27141_8_gram45_run0Rows.map Grid.ofRows
private theorem box27141_8_gram45_run0_eq : (box27141_8_gram41_right.bind (run row27141Orientation.signs 6 0x86b998b1b165b69150616041)) = box27141_8_gram45_run0 := by decide +kernel

private theorem box27141_8_gram45_run : box27141_8_gram41_right.bind (run row27141Orientation.signs 6 0x86b998b1b165b69150616041) = box27141_8_gram45_run0 :=
  box27141_8_gram45_run0_eq

private def box27141_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram45_run0 0 0 4 6 (-36530988503729) false).map Grid.toRows)
private def box27141_8_gram45_left : Option (Grid 12) := box27141_8_gram45_leftRows.map Grid.ofRows
private theorem box27141_8_gram45_left_eq : splitChild? row27141Orientation.signs box27141_8_gram45_run0 0 0 4 6 (-36530988503729) false = box27141_8_gram45_left := by decide +kernel

private def box27141_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram45_run0 0 0 4 6 (-36530988503729) true).map Grid.toRows)
private def box27141_8_gram45_right : Option (Grid 12) := box27141_8_gram45_rightRows.map Grid.ofRows
private theorem box27141_8_gram45_right_eq : splitChild? row27141Orientation.signs box27141_8_gram45_run0 0 0 4 6 (-36530988503729) true = box27141_8_gram45_right := by decide +kernel

private def box27141_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram45_left.bind (run row27141Orientation.signs 15 0x84a686945261213084a6a8915041325063406310a964a164546152616041))).map Grid.toRows)
private def box27141_8_gram46_run0 : Option (Grid 12) := box27141_8_gram46_run0Rows.map Grid.ofRows
private theorem box27141_8_gram46_run0_eq : (box27141_8_gram45_left.bind (run row27141Orientation.signs 15 0x84a686945261213084a6a8915041325063406310a964a164546152616041)) = box27141_8_gram46_run0 := by decide +kernel

private theorem box27141_8_gram46_run : box27141_8_gram45_left.bind (run row27141Orientation.signs 15 0x84a686945261213084a6a8915041325063406310a964a164546152616041) = box27141_8_gram46_run0 :=
  box27141_8_gram46_run0_eq

private def box27141_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram46_run0 0 0 1 6 (150688254206224) false).map Grid.toRows)
private def box27141_8_gram46_left : Option (Grid 12) := box27141_8_gram46_leftRows.map Grid.ofRows
private theorem box27141_8_gram46_left_eq : splitChild? row27141Orientation.signs box27141_8_gram46_run0 0 0 1 6 (150688254206224) false = box27141_8_gram46_left := by decide +kernel

private def box27141_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram46_run0 0 0 1 6 (150688254206224) true).map Grid.toRows)
private def box27141_8_gram46_right : Option (Grid 12) := box27141_8_gram46_rightRows.map Grid.ofRows
private theorem box27141_8_gram46_right_eq : splitChild? row27141Orientation.signs box27141_8_gram46_run0 0 0 1 6 (150688254206224) true = box27141_8_gram46_right := by decide +kernel

private def box27141_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram46_left.bind (run row27141Orientation.signs 13 0x325086945261213050413250846386b154615261506163418631))).map Grid.toRows)
private def box27141_8_gram47_run0 : Option (Grid 12) := box27141_8_gram47_run0Rows.map Grid.ofRows
private theorem box27141_8_gram47_run0_eq : (box27141_8_gram46_left.bind (run row27141Orientation.signs 13 0x325086945261213050413250846386b154615261506163418631)) = box27141_8_gram47_run0 := by decide +kernel

private theorem box27141_8_gram47_run : box27141_8_gram46_left.bind (run row27141Orientation.signs 13 0x325086945261213050413250846386b154615261506163418631) = box27141_8_gram47_run0 :=
  box27141_8_gram47_run0_eq

private def box27141_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram47_run0 0 0 4 6 (-43680965556547) false).map Grid.toRows)
private def box27141_8_gram47_left : Option (Grid 12) := box27141_8_gram47_leftRows.map Grid.ofRows
private theorem box27141_8_gram47_left_eq : splitChild? row27141Orientation.signs box27141_8_gram47_run0 0 0 4 6 (-43680965556547) false = box27141_8_gram47_left := by decide +kernel

private def box27141_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram47_run0 0 0 4 6 (-43680965556547) true).map Grid.toRows)
private def box27141_8_gram47_right : Option (Grid 12) := box27141_8_gram47_rightRows.map Grid.ofRows
private theorem box27141_8_gram47_right_eq : splitChild? row27141Orientation.signs box27141_8_gram47_run0 0 0 4 6 (-43680965556547) true = box27141_8_gram47_right := by decide +kernel

private def box27141_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram47_left.bind (run row27141Orientation.signs 32 0x53a252613210a287218621658694986452a3846398b1a89182613250864082a7a2878694918480648463a263a89182615041864063408694a964a364a1648064846354616341604186316340))).map Grid.toRows)
private def box27141_8_gram48_run0 : Option (Grid 12) := box27141_8_gram48_run0Rows.map Grid.ofRows
private theorem box27141_8_gram48_run0_eq : (box27141_8_gram47_left.bind (run row27141Orientation.signs 32 0x53a252613210a287218621658694986452a3846398b1a89182613250864082a7a2878694918480648463a263a89182615041864063408694a964a364a1648064846354616341604186316340)) = box27141_8_gram48_run0 := by decide +kernel

private def box27141_8_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram48_run0.bind (run row27141Orientation.signs 6 0x53a252613210a28721862165))).map Grid.toRows)
private def box27141_8_gram48_run32 : Option (Grid 12) := box27141_8_gram48_run32Rows.map Grid.ofRows
private theorem box27141_8_gram48_run32_eq : (box27141_8_gram48_run0.bind (run row27141Orientation.signs 6 0x53a252613210a28721862165)) = box27141_8_gram48_run32 := by decide +kernel

private theorem box27141_8_gram48_run : box27141_8_gram47_left.bind (run row27141Orientation.signs 38 0x53a252613210a287218621658694986452a3846398b1a89182613250864082a7a2878694918480648463a263a89182615041864063408694a964a364a1648064846354616341604186316340) = box27141_8_gram48_run32 :=
  run_from_eq row27141Orientation.signs 32 6 0x53a252613210a287218621658694986452a3846398b1a89182613250864082a7a2878694918480648463a263a89182615041864063408694a964a364a1648064846354616341604186316340 box27141_8_gram48_run0_eq (box27141_8_gram48_run32_eq)

def box27141_8_gram48 : Tree 12 := .close 38 0x53a252613210a287218621658694986452a3846398b1a89182613250864082a7a2878694918480648463a263a89182615041864063408694a964a364a1648064846354616341604186316340
private theorem box27141_8_gram48_checked : box27141_8_gram48.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram47_left = true :=
  Tree.checkToFrom_close_eq box27141_8_gram48_run (by decide +kernel)

private def box27141_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram47_right.bind (run row27141Orientation.signs 21 0xa28782968694a86492648463a2634263a65398b142503250864086949184a36480648463506163416041))).map Grid.toRows)
private def box27141_8_gram49_run0 : Option (Grid 12) := box27141_8_gram49_run0Rows.map Grid.ofRows
private theorem box27141_8_gram49_run0_eq : (box27141_8_gram47_right.bind (run row27141Orientation.signs 21 0xa28782968694a86492648463a2634263a65398b142503250864086949184a36480648463506163416041)) = box27141_8_gram49_run0 := by decide +kernel

private theorem box27141_8_gram49_run : box27141_8_gram47_right.bind (run row27141Orientation.signs 21 0xa28782968694a86492648463a2634263a65398b142503250864086949184a36480648463506163416041) = box27141_8_gram49_run0 :=
  box27141_8_gram49_run0_eq

def box27141_8_gram49 : Tree 12 := .close 21 0xa28782968694a86492648463a2634263a65398b142503250864086949184a36480648463506163416041
private theorem box27141_8_gram49_checked : box27141_8_gram49.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram47_right = true :=
  Tree.checkToFrom_close_eq box27141_8_gram49_run (by decide +kernel)

def box27141_8_gram47 : Tree 12 := .split 13 0x325086945261213050413250846386b154615261506163418631 4 6 (-43680965556547) box27141_8_gram48 box27141_8_gram49
private theorem box27141_8_gram47_checked : box27141_8_gram47.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram46_left = true :=
  Tree.checkToFrom_split_eq box27141_8_gram47_run box27141_8_gram47_left_eq box27141_8_gram47_right_eq box27141_8_gram48_checked box27141_8_gram49_checked

private def box27141_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram46_right.bind (run row27141Orientation.signs 32 0x21b8219882a7b2969184a863a2636382863282b1b28192818261325082a7b29686949264a8638463a2634263a65398b1504142312160325086406340b1658694a3649164806484635263504386b1b691546150616341604186313250))).map Grid.toRows)
private def box27141_8_gram50_run0 : Option (Grid 12) := box27141_8_gram50_run0Rows.map Grid.ofRows
private theorem box27141_8_gram50_run0_eq : (box27141_8_gram46_right.bind (run row27141Orientation.signs 32 0x21b8219882a7b2969184a863a2636382863282b1b28192818261325082a7b29686949264a8638463a2634263a65398b1504142312160325086406340b1658694a3649164806484635263504386b1b691546150616341604186313250)) = box27141_8_gram50_run0 := by decide +kernel

private def box27141_8_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram50_run0.bind (run row27141Orientation.signs 14 0x21b8219882a7b2969184a863a2636382863282b1b281928182613250))).map Grid.toRows)
private def box27141_8_gram50_run32 : Option (Grid 12) := box27141_8_gram50_run32Rows.map Grid.ofRows
private theorem box27141_8_gram50_run32_eq : (box27141_8_gram50_run0.bind (run row27141Orientation.signs 14 0x21b8219882a7b2969184a863a2636382863282b1b281928182613250)) = box27141_8_gram50_run32 := by decide +kernel

private theorem box27141_8_gram50_run : box27141_8_gram46_right.bind (run row27141Orientation.signs 46 0x21b8219882a7b2969184a863a2636382863282b1b28192818261325082a7b29686949264a8638463a2634263a65398b1504142312160325086406340b1658694a3649164806484635263504386b1b691546150616341604186313250) = box27141_8_gram50_run32 :=
  run_from_eq row27141Orientation.signs 32 14 0x21b8219882a7b2969184a863a2636382863282b1b28192818261325082a7b29686949264a8638463a2634263a65398b1504142312160325086406340b1658694a3649164806484635263504386b1b691546150616341604186313250 box27141_8_gram50_run0_eq (box27141_8_gram50_run32_eq)

def box27141_8_gram50 : Tree 12 := .close 46 0x21b8219882a7b2969184a863a2636382863282b1b28192818261325082a7b29686949264a8638463a2634263a65398b1504142312160325086406340b1658694a3649164806484635263504386b1b691546150616341604186313250
private theorem box27141_8_gram50_checked : box27141_8_gram50.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram46_right = true :=
  Tree.checkToFrom_close_eq box27141_8_gram50_run (by decide +kernel)

def box27141_8_gram46 : Tree 12 := .split 15 0x84a686945261213084a6a8915041325063406310a964a164546152616041 1 6 (150688254206224) box27141_8_gram47 box27141_8_gram50
private theorem box27141_8_gram46_checked : box27141_8_gram46.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram45_left = true :=
  Tree.checkToFrom_split_eq box27141_8_gram46_run box27141_8_gram46_left_eq box27141_8_gram46_right_eq box27141_8_gram47_checked box27141_8_gram50_checked

private def box27141_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram45_right.bind (run row27141Orientation.signs 5 0x325084a3a8915261a964))).map Grid.toRows)
private def box27141_8_gram51_run0 : Option (Grid 12) := box27141_8_gram51_run0Rows.map Grid.ofRows
private theorem box27141_8_gram51_run0_eq : (box27141_8_gram45_right.bind (run row27141Orientation.signs 5 0x325084a3a8915261a964)) = box27141_8_gram51_run0 := by decide +kernel

private theorem box27141_8_gram51_run : box27141_8_gram45_right.bind (run row27141Orientation.signs 5 0x325084a3a8915261a964) = box27141_8_gram51_run0 :=
  box27141_8_gram51_run0_eq

private def box27141_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram51_run0 0 0 1 6 (150688254206224) false).map Grid.toRows)
private def box27141_8_gram51_left : Option (Grid 12) := box27141_8_gram51_leftRows.map Grid.ofRows
private theorem box27141_8_gram51_left_eq : splitChild? row27141Orientation.signs box27141_8_gram51_run0 0 0 1 6 (150688254206224) false = box27141_8_gram51_left := by decide +kernel

private def box27141_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram51_run0 0 0 1 6 (150688254206224) true).map Grid.toRows)
private def box27141_8_gram51_right : Option (Grid 12) := box27141_8_gram51_rightRows.map Grid.ofRows
private theorem box27141_8_gram51_right_eq : splitChild? row27141Orientation.signs box27141_8_gram51_run0 0 0 1 6 (150688254206224) true = box27141_8_gram51_right := by decide +kernel

private def box27141_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram51_left.bind (run row27141Orientation.signs 32 0x21b8b2a882a7a287b2968296a864926481648463a653a25386b1b6815261ba51ba41864153414260425032508640213054103210a364a1648463216386535461526150616341604121306310))).map Grid.toRows)
private def box27141_8_gram52_run0 : Option (Grid 12) := box27141_8_gram52_run0Rows.map Grid.ofRows
private theorem box27141_8_gram52_run0_eq : (box27141_8_gram51_left.bind (run row27141Orientation.signs 32 0x21b8b2a882a7a287b2968296a864926481648463a653a25386b1b6815261ba51ba41864153414260425032508640213054103210a364a1648463216386535461526150616341604121306310)) = box27141_8_gram52_run0 := by decide +kernel

private def box27141_8_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram52_run0.bind (run row27141Orientation.signs 6 0x21b8b2a882a7a287b2968296))).map Grid.toRows)
private def box27141_8_gram52_run32 : Option (Grid 12) := box27141_8_gram52_run32Rows.map Grid.ofRows
private theorem box27141_8_gram52_run32_eq : (box27141_8_gram52_run0.bind (run row27141Orientation.signs 6 0x21b8b2a882a7a287b2968296)) = box27141_8_gram52_run32 := by decide +kernel

private theorem box27141_8_gram52_run : box27141_8_gram51_left.bind (run row27141Orientation.signs 38 0x21b8b2a882a7a287b2968296a864926481648463a653a25386b1b6815261ba51ba41864153414260425032508640213054103210a364a1648463216386535461526150616341604121306310) = box27141_8_gram52_run32 :=
  run_from_eq row27141Orientation.signs 32 6 0x21b8b2a882a7a287b2968296a864926481648463a653a25386b1b6815261ba51ba41864153414260425032508640213054103210a364a1648463216386535461526150616341604121306310 box27141_8_gram52_run0_eq (box27141_8_gram52_run32_eq)

def box27141_8_gram52 : Tree 12 := .close 38 0x21b8b2a882a7a287b2968296a864926481648463a653a25386b1b6815261ba51ba41864153414260425032508640213054103210a364a1648463216386535461526150616341604121306310
private theorem box27141_8_gram52_checked : box27141_8_gram52.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram51_left = true :=
  Tree.checkToFrom_close_eq box27141_8_gram52_run (by decide +kernel)

private def box27141_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram51_right.bind (run row27141Orientation.signs 14 0x86b998b1504142503250b1659164b691546152615061604121306310))).map Grid.toRows)
private def box27141_8_gram53_run0 : Option (Grid 12) := box27141_8_gram53_run0Rows.map Grid.ofRows
private theorem box27141_8_gram53_run0_eq : (box27141_8_gram51_right.bind (run row27141Orientation.signs 14 0x86b998b1504142503250b1659164b691546152615061604121306310)) = box27141_8_gram53_run0 := by decide +kernel

private theorem box27141_8_gram53_run : box27141_8_gram51_right.bind (run row27141Orientation.signs 14 0x86b998b1504142503250b1659164b691546152615061604121306310) = box27141_8_gram53_run0 :=
  box27141_8_gram53_run0_eq

private def box27141_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram53_run0 0 0 4 6 (-29381011450911) false).map Grid.toRows)
private def box27141_8_gram53_left : Option (Grid 12) := box27141_8_gram53_leftRows.map Grid.ofRows
private theorem box27141_8_gram53_left_eq : splitChild? row27141Orientation.signs box27141_8_gram53_run0 0 0 4 6 (-29381011450911) false = box27141_8_gram53_left := by decide +kernel

private def box27141_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram53_run0 0 0 4 6 (-29381011450911) true).map Grid.toRows)
private def box27141_8_gram53_right : Option (Grid 12) := box27141_8_gram53_rightRows.map Grid.ofRows
private theorem box27141_8_gram53_right_eq : splitChild? row27141Orientation.signs box27141_8_gram53_run0 0 0 4 6 (-29381011450911) true = box27141_8_gram53_right := by decide +kernel

private def box27141_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram53_left.bind (run row27141Orientation.signs 32 0x428774a642a68296429692868694867484637463a65363727632534154a0a3406340321082a774a673862186216560a4736452a3a863a2538672a0727632325082a7a28774a674867386706452a3a8635263a25374628632763282b1b281325082a7a28774a6738642862186216552a3a8638632763282b1b28182a7a287738621868694a86384638632763282b1b28182a721868694a8637382863282b1b28182a7a8638463863282a78694a8638463863282a78694a8638463a253863282b1b2818640213082a78694806484635263a653a25386b1a8913250b2968694a964a36492648493546352634263a65398b1504186313250634093a4a964a1649164526370625461634160416340))).map Grid.toRows)
private def box27141_8_gram54_run0 : Option (Grid 12) := box27141_8_gram54_run0Rows.map Grid.ofRows
private theorem box27141_8_gram54_run0_eq : (box27141_8_gram53_left.bind (run row27141Orientation.signs 32 0x428774a642a68296429692868694867484637463a65363727632534154a0a3406340321082a774a673862186216560a4736452a3a863a2538672a0727632325082a7a28774a674867386706452a3a8635263a25374628632763282b1b281325082a7a28774a6738642862186216552a3a8638632763282b1b28182a7a287738621868694a86384638632763282b1b28182a721868694a8637382863282b1b28182a7a8638463863282a78694a8638463863282a78694a8638463a253863282b1b2818640213082a78694806484635263a653a25386b1a8913250b2968694a964a36492648493546352634263a65398b1504186313250634093a4a964a1649164526370625461634160416340)) = box27141_8_gram54_run0 := by decide +kernel

private def box27141_8_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram54_run0.bind (run row27141Orientation.signs 32 0x428774a642a68296429692868694867484637463a65363727632534154a0a3406340321082a774a673862186216560a4736452a3a863a2538672a0727632325082a7a28774a674867386706452a3a8635263a25374628632763282b1b281325082a7a28774a6738642862186216552a3a8638632763282b1b28182a7a287738621868694a86384638632763282b1b28182a721868694a8637382863282b1b28182a7a8638463863282a78694a8638463863282a78694a8638463a253863282b1b2818640213082a786948064))).map Grid.toRows)
private def box27141_8_gram54_run32 : Option (Grid 12) := box27141_8_gram54_run32Rows.map Grid.ofRows
private theorem box27141_8_gram54_run32_eq : (box27141_8_gram54_run0.bind (run row27141Orientation.signs 32 0x428774a642a68296429692868694867484637463a65363727632534154a0a3406340321082a774a673862186216560a4736452a3a863a2538672a0727632325082a7a28774a674867386706452a3a8635263a25374628632763282b1b281325082a7a28774a6738642862186216552a3a8638632763282b1b28182a7a287738621868694a86384638632763282b1b28182a721868694a8637382863282b1b28182a7a8638463863282a78694a8638463863282a78694a8638463a253863282b1b2818640213082a786948064)) = box27141_8_gram54_run32 := by decide +kernel

private def box27141_8_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram54_run32.bind (run row27141Orientation.signs 32 0x428774a642a68296429692868694867484637463a65363727632534154a0a3406340321082a774a673862186216560a4736452a3a863a2538672a0727632325082a7a28774a674867386706452a3a8635263a25374628632763282b1b281325082a7a28774a6738642862186216552a3a8638632763282b1b28182a7a287738621868694a863846386327632))).map Grid.toRows)
private def box27141_8_gram54_run64 : Option (Grid 12) := box27141_8_gram54_run64Rows.map Grid.ofRows
private theorem box27141_8_gram54_run64_eq : (box27141_8_gram54_run32.bind (run row27141Orientation.signs 32 0x428774a642a68296429692868694867484637463a65363727632534154a0a3406340321082a774a673862186216560a4736452a3a863a2538672a0727632325082a7a28774a674867386706452a3a8635263a25374628632763282b1b281325082a7a28774a6738642862186216552a3a8638632763282b1b28182a7a287738621868694a863846386327632)) = box27141_8_gram54_run64 := by decide +kernel

private def box27141_8_gram54_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram54_run64.bind (run row27141Orientation.signs 32 0x428774a642a68296429692868694867484637463a65363727632534154a0a3406340321082a774a673862186216560a4736452a3a863a2538672a0727632325082a7a28774a6748673867064))).map Grid.toRows)
private def box27141_8_gram54_run96 : Option (Grid 12) := box27141_8_gram54_run96Rows.map Grid.ofRows
private theorem box27141_8_gram54_run96_eq : (box27141_8_gram54_run64.bind (run row27141Orientation.signs 32 0x428774a642a68296429692868694867484637463a65363727632534154a0a3406340321082a774a673862186216560a4736452a3a863a2538672a0727632325082a7a28774a6748673867064)) = box27141_8_gram54_run96 := by decide +kernel

private def box27141_8_gram54_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram54_run96.bind (run row27141Orientation.signs 6 0x428774a642a6829642969286))).map Grid.toRows)
private def box27141_8_gram54_run128 : Option (Grid 12) := box27141_8_gram54_run128Rows.map Grid.ofRows
private theorem box27141_8_gram54_run128_eq : (box27141_8_gram54_run96.bind (run row27141Orientation.signs 6 0x428774a642a6829642969286)) = box27141_8_gram54_run128 := by decide +kernel

private theorem box27141_8_gram54_run : box27141_8_gram53_left.bind (run row27141Orientation.signs 134 0x428774a642a68296429692868694867484637463a65363727632534154a0a3406340321082a774a673862186216560a4736452a3a863a2538672a0727632325082a7a28774a674867386706452a3a8635263a25374628632763282b1b281325082a7a28774a6738642862186216552a3a8638632763282b1b28182a7a287738621868694a86384638632763282b1b28182a721868694a8637382863282b1b28182a7a8638463863282a78694a8638463863282a78694a8638463a253863282b1b2818640213082a78694806484635263a653a25386b1a8913250b2968694a964a36492648493546352634263a65398b1504186313250634093a4a964a1649164526370625461634160416340) = box27141_8_gram54_run128 :=
  run_from_eq row27141Orientation.signs 32 102 0x428774a642a68296429692868694867484637463a65363727632534154a0a3406340321082a774a673862186216560a4736452a3a863a2538672a0727632325082a7a28774a674867386706452a3a8635263a25374628632763282b1b281325082a7a28774a6738642862186216552a3a8638632763282b1b28182a7a287738621868694a86384638632763282b1b28182a721868694a8637382863282b1b28182a7a8638463863282a78694a8638463863282a78694a8638463a253863282b1b2818640213082a78694806484635263a653a25386b1a8913250b2968694a964a36492648493546352634263a65398b1504186313250634093a4a964a1649164526370625461634160416340 box27141_8_gram54_run0_eq (run_from_eq row27141Orientation.signs 32 70 0x428774a642a68296429692868694867484637463a65363727632534154a0a3406340321082a774a673862186216560a4736452a3a863a2538672a0727632325082a7a28774a674867386706452a3a8635263a25374628632763282b1b281325082a7a28774a6738642862186216552a3a8638632763282b1b28182a7a287738621868694a86384638632763282b1b28182a721868694a8637382863282b1b28182a7a8638463863282a78694a8638463863282a78694a8638463a253863282b1b2818640213082a786948064 box27141_8_gram54_run32_eq (run_from_eq row27141Orientation.signs 32 38 0x428774a642a68296429692868694867484637463a65363727632534154a0a3406340321082a774a673862186216560a4736452a3a863a2538672a0727632325082a7a28774a674867386706452a3a8635263a25374628632763282b1b281325082a7a28774a6738642862186216552a3a8638632763282b1b28182a7a287738621868694a863846386327632 box27141_8_gram54_run64_eq (run_from_eq row27141Orientation.signs 32 6 0x428774a642a68296429692868694867484637463a65363727632534154a0a3406340321082a774a673862186216560a4736452a3a863a2538672a0727632325082a7a28774a6748673867064 box27141_8_gram54_run96_eq (box27141_8_gram54_run128_eq))))

def box27141_8_gram54 : Tree 12 := .close 134 0x428774a642a68296429692868694867484637463a65363727632534154a0a3406340321082a774a673862186216560a4736452a3a863a2538672a0727632325082a7a28774a674867386706452a3a8635263a25374628632763282b1b281325082a7a28774a6738642862186216552a3a8638632763282b1b28182a7a287738621868694a86384638632763282b1b28182a721868694a8637382863282b1b28182a7a8638463863282a78694a8638463863282a78694a8638463a253863282b1b2818640213082a78694806484635263a653a25386b1a8913250b2968694a964a36492648493546352634263a65398b1504186313250634093a4a964a1649164526370625461634160416340
private theorem box27141_8_gram54_checked : box27141_8_gram54.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram53_left = true :=
  Tree.checkToFrom_close_eq box27141_8_gram54_run (by decide +kernel)

private def box27141_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram53_right.bind (run row27141Orientation.signs 24 0xa287a8648463a263a65386b182b1534132508640b296b6959564a3649264806484635463426350616341604186316340))).map Grid.toRows)
private def box27141_8_gram55_run0 : Option (Grid 12) := box27141_8_gram55_run0Rows.map Grid.ofRows
private theorem box27141_8_gram55_run0_eq : (box27141_8_gram53_right.bind (run row27141Orientation.signs 24 0xa287a8648463a263a65386b182b1534132508640b296b6959564a3649264806484635463426350616341604186316340)) = box27141_8_gram55_run0 := by decide +kernel

private theorem box27141_8_gram55_run : box27141_8_gram53_right.bind (run row27141Orientation.signs 24 0xa287a8648463a263a65386b182b1534132508640b296b6959564a3649264806484635463426350616341604186316340) = box27141_8_gram55_run0 :=
  box27141_8_gram55_run0_eq

def box27141_8_gram55 : Tree 12 := .close 24 0xa287a8648463a263a65386b182b1534132508640b296b6959564a3649264806484635463426350616341604186316340
private theorem box27141_8_gram55_checked : box27141_8_gram55.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram53_right = true :=
  Tree.checkToFrom_close_eq box27141_8_gram55_run (by decide +kernel)

def box27141_8_gram53 : Tree 12 := .split 14 0x86b998b1504142503250b1659164b691546152615061604121306310 4 6 (-29381011450911) box27141_8_gram54 box27141_8_gram55
private theorem box27141_8_gram53_checked : box27141_8_gram53.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram51_right = true :=
  Tree.checkToFrom_split_eq box27141_8_gram53_run box27141_8_gram53_left_eq box27141_8_gram53_right_eq box27141_8_gram54_checked box27141_8_gram55_checked

def box27141_8_gram51 : Tree 12 := .split 5 0x325084a3a8915261a964 1 6 (150688254206224) box27141_8_gram52 box27141_8_gram53
private theorem box27141_8_gram51_checked : box27141_8_gram51.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram45_right = true :=
  Tree.checkToFrom_split_eq box27141_8_gram51_run box27141_8_gram51_left_eq box27141_8_gram51_right_eq box27141_8_gram52_checked box27141_8_gram53_checked

def box27141_8_gram45 : Tree 12 := .split 6 0x86b998b1b165b69150616041 4 6 (-36530988503729) box27141_8_gram46 box27141_8_gram51
private theorem box27141_8_gram45_checked : box27141_8_gram45.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram41_right = true :=
  Tree.checkToFrom_split_eq box27141_8_gram45_run box27141_8_gram45_left_eq box27141_8_gram45_right_eq box27141_8_gram46_checked box27141_8_gram51_checked

def box27141_8_gram41 : Tree 12 := .split 2 0x93a4a964 1 6 (139403343787288) box27141_8_gram42 box27141_8_gram45
private theorem box27141_8_gram41_checked : box27141_8_gram41.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box27141_8_gram41_run box27141_8_gram41_left_eq box27141_8_gram41_right_eq box27141_8_gram42_checked box27141_8_gram45_checked

def box27141_8_gram25 : Tree 12 := .split 0 0x0 4 6 (-50830942609365) box27141_8_gram26 box27141_8_gram41
private theorem box27141_8_gram25_checked : box27141_8_gram25.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box27141_8_gram25_run box27141_8_gram25_left_eq box27141_8_gram25_right_eq box27141_8_gram26_checked box27141_8_gram41_checked

private def box27141_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram24_right.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_8_gram56_run0 : Option (Grid 12) := box27141_8_gram56_run0Rows.map Grid.ofRows
private theorem box27141_8_gram56_run0_eq : (box27141_8_gram24_right.bind (run row27141Orientation.signs 1 0x6041)) = box27141_8_gram56_run0 := by decide +kernel

private theorem box27141_8_gram56_run : box27141_8_gram24_right.bind (run row27141Orientation.signs 1 0x6041) = box27141_8_gram56_run0 :=
  box27141_8_gram56_run0_eq

private def box27141_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram56_run0 0 0 4 6 (-46774896394299) false).map Grid.toRows)
private def box27141_8_gram56_left : Option (Grid 12) := box27141_8_gram56_leftRows.map Grid.ofRows
private theorem box27141_8_gram56_left_eq : splitChild? row27141Orientation.signs box27141_8_gram56_run0 0 0 4 6 (-46774896394299) false = box27141_8_gram56_left := by decide +kernel

private def box27141_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram56_run0 0 0 4 6 (-46774896394299) true).map Grid.toRows)
private def box27141_8_gram56_right : Option (Grid 12) := box27141_8_gram56_rightRows.map Grid.ofRows
private theorem box27141_8_gram56_right_eq : splitChild? row27141Orientation.signs box27141_8_gram56_run0 0 0 4 6 (-46774896394299) true = box27141_8_gram56_right := by decide +kernel

private def box27141_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram56_left.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_8_gram57_run0 : Option (Grid 12) := box27141_8_gram57_run0Rows.map Grid.ofRows
private theorem box27141_8_gram57_run0_eq : (box27141_8_gram56_left.bind (run row27141Orientation.signs 1 0x6041)) = box27141_8_gram57_run0 := by decide +kernel

private theorem box27141_8_gram57_run : box27141_8_gram56_left.bind (run row27141Orientation.signs 1 0x6041) = box27141_8_gram57_run0 :=
  box27141_8_gram57_run0_eq

def box27141_8_gram57 : Tree 12 := .close 1 0x6041
private theorem box27141_8_gram57_checked : box27141_8_gram57.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram56_left = true :=
  Tree.checkToFrom_close_eq box27141_8_gram57_run (by decide +kernel)

private def box27141_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram56_right.bind (run row27141Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27141_8_gram58_run0 : Option (Grid 12) := box27141_8_gram58_run0Rows.map Grid.ofRows
private theorem box27141_8_gram58_run0_eq : (box27141_8_gram56_right.bind (run row27141Orientation.signs 1 0x6340)) = box27141_8_gram58_run0 := by decide +kernel

private theorem box27141_8_gram58_run : box27141_8_gram56_right.bind (run row27141Orientation.signs 1 0x6340) = box27141_8_gram58_run0 :=
  box27141_8_gram58_run0_eq

private def box27141_8_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram58_run0 0 0 1 6 (181032096953105) false).map Grid.toRows)
private def box27141_8_gram58_left : Option (Grid 12) := box27141_8_gram58_leftRows.map Grid.ofRows
private theorem box27141_8_gram58_left_eq : splitChild? row27141Orientation.signs box27141_8_gram58_run0 0 0 1 6 (181032096953105) false = box27141_8_gram58_left := by decide +kernel

private def box27141_8_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram58_run0 0 0 1 6 (181032096953105) true).map Grid.toRows)
private def box27141_8_gram58_right : Option (Grid 12) := box27141_8_gram58_rightRows.map Grid.ofRows
private theorem box27141_8_gram58_right_eq : splitChild? row27141Orientation.signs box27141_8_gram58_run0 0 0 1 6 (181032096953105) true = box27141_8_gram58_right := by decide +kernel

private def box27141_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram58_left.bind (run row27141Orientation.signs 32 0x7064607270626051504174a054a07064a072706274a0764074a6a2767064a072764074a6a2767064764074a6706276327320a263706270323250526350413250a65354615261506163412160))).map Grid.toRows)
private def box27141_8_gram59_run0 : Option (Grid 12) := box27141_8_gram59_run0Rows.map Grid.ofRows
private theorem box27141_8_gram59_run0_eq : (box27141_8_gram58_left.bind (run row27141Orientation.signs 32 0x7064607270626051504174a054a07064a072706274a0764074a6a2767064a072764074a6a2767064764074a6706276327320a263706270323250526350413250a65354615261506163412160)) = box27141_8_gram59_run0 := by decide +kernel

private def box27141_8_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram59_run0.bind (run row27141Orientation.signs 6 0x7064607270626051504174a0))).map Grid.toRows)
private def box27141_8_gram59_run32 : Option (Grid 12) := box27141_8_gram59_run32Rows.map Grid.ofRows
private theorem box27141_8_gram59_run32_eq : (box27141_8_gram59_run0.bind (run row27141Orientation.signs 6 0x7064607270626051504174a0)) = box27141_8_gram59_run32 := by decide +kernel

private theorem box27141_8_gram59_run : box27141_8_gram58_left.bind (run row27141Orientation.signs 38 0x7064607270626051504174a054a07064a072706274a0764074a6a2767064a072764074a6a2767064764074a6706276327320a263706270323250526350413250a65354615261506163412160) = box27141_8_gram59_run32 :=
  run_from_eq row27141Orientation.signs 32 6 0x7064607270626051504174a054a07064a072706274a0764074a6a2767064a072764074a6a2767064764074a6706276327320a263706270323250526350413250a65354615261506163412160 box27141_8_gram59_run0_eq (box27141_8_gram59_run32_eq)

def box27141_8_gram59 : Tree 12 := .close 38 0x7064607270626051504174a054a07064a072706274a0764074a6a2767064a072764074a6a2767064764074a6706276327320a263706270323250526350413250a65354615261506163412160
private theorem box27141_8_gram59_checked : box27141_8_gram59.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram58_left = true :=
  Tree.checkToFrom_close_eq box27141_8_gram59_run (by decide +kernel)

private def box27141_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram58_right.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_8_gram60_run0 : Option (Grid 12) := box27141_8_gram60_run0Rows.map Grid.ofRows
private theorem box27141_8_gram60_run0_eq : (box27141_8_gram58_right.bind (run row27141Orientation.signs 1 0x6041)) = box27141_8_gram60_run0 := by decide +kernel

private theorem box27141_8_gram60_run : box27141_8_gram58_right.bind (run row27141Orientation.signs 1 0x6041) = box27141_8_gram60_run0 :=
  box27141_8_gram60_run0_eq

def box27141_8_gram60 : Tree 12 := .close 1 0x6041
private theorem box27141_8_gram60_checked : box27141_8_gram60.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram58_right = true :=
  Tree.checkToFrom_close_eq box27141_8_gram60_run (by decide +kernel)

def box27141_8_gram58 : Tree 12 := .split 1 0x6340 1 6 (181032096953105) box27141_8_gram59 box27141_8_gram60
private theorem box27141_8_gram58_checked : box27141_8_gram58.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram56_right = true :=
  Tree.checkToFrom_split_eq box27141_8_gram58_run box27141_8_gram58_left_eq box27141_8_gram58_right_eq box27141_8_gram59_checked box27141_8_gram60_checked

def box27141_8_gram56 : Tree 12 := .split 1 0x6041 4 6 (-46774896394299) box27141_8_gram57 box27141_8_gram58
private theorem box27141_8_gram56_checked : box27141_8_gram56.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box27141_8_gram56_run box27141_8_gram56_left_eq box27141_8_gram56_right_eq box27141_8_gram57_checked box27141_8_gram58_checked

def box27141_8_gram24 : Tree 12 := .split 0 0x0 1 6 (161973164625161) box27141_8_gram25 box27141_8_gram56
theorem box27141_8_gram24_checked : box27141_8_gram24.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box27141_8_gram24_run box27141_8_gram24_left_eq box27141_8_gram24_right_eq box27141_8_gram25_checked box27141_8_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
