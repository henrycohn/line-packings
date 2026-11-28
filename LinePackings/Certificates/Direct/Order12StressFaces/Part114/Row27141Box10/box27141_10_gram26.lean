module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box10.Bounds

/-! # Gram checks for row 27141 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram25_left.bind (run row27141Orientation.signs 4 0x74a693a463a4a964))).map Grid.toRows)
private def box27141_10_gram26_run0 : Option (Grid 12) := box27141_10_gram26_run0Rows.map Grid.ofRows
private theorem box27141_10_gram26_run0_eq : (box27141_10_gram25_left.bind (run row27141Orientation.signs 4 0x74a693a463a4a964)) = box27141_10_gram26_run0 := by decide +kernel

private theorem box27141_10_gram26_run : box27141_10_gram25_left.bind (run row27141Orientation.signs 4 0x74a693a463a4a964) = box27141_10_gram26_run0 :=
  box27141_10_gram26_run0_eq

private def box27141_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram26_run0 0 0 1 6 (140631616471862) false).map Grid.toRows)
private def box27141_10_gram26_left : Option (Grid 12) := box27141_10_gram26_leftRows.map Grid.ofRows
private theorem box27141_10_gram26_left_eq : splitChild? row27141Orientation.signs box27141_10_gram26_run0 0 0 1 6 (140631616471862) false = box27141_10_gram26_left := by decide +kernel

private def box27141_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram26_run0 0 0 1 6 (140631616471862) true).map Grid.toRows)
private def box27141_10_gram26_right : Option (Grid 12) := box27141_10_gram26_rightRows.map Grid.ofRows
private theorem box27141_10_gram26_right_eq : splitChild? row27141Orientation.signs box27141_10_gram26_run0 0 0 1 6 (140631616471862) true = box27141_10_gram26_right := by decide +kernel

private theorem box27141_10_gram27_run : box27141_10_gram26_left.bind (run row27141Orientation.signs 0 0x0) = box27141_10_gram26_left :=
  run_from_zero row27141Orientation.signs 0 box27141_10_gram26_left

private def box27141_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram26_left 0 0 4 6 (-66312274746021) false).map Grid.toRows)
private def box27141_10_gram27_left : Option (Grid 12) := box27141_10_gram27_leftRows.map Grid.ofRows
private theorem box27141_10_gram27_left_eq : splitChild? row27141Orientation.signs box27141_10_gram26_left 0 0 4 6 (-66312274746021) false = box27141_10_gram27_left := by decide +kernel

private def box27141_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram26_left 0 0 4 6 (-66312274746021) true).map Grid.toRows)
private def box27141_10_gram27_right : Option (Grid 12) := box27141_10_gram27_rightRows.map Grid.ofRows
private theorem box27141_10_gram27_right_eq : splitChild? row27141Orientation.signs box27141_10_gram26_left 0 0 4 6 (-66312274746021) true = box27141_10_gram27_right := by decide +kernel

private def box27141_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram27_left.bind (run row27141Orientation.signs 15 0x869484638694846386949043936484938631b49693a463a46394a9646041))).map Grid.toRows)
private def box27141_10_gram28_run0 : Option (Grid 12) := box27141_10_gram28_run0Rows.map Grid.ofRows
private theorem box27141_10_gram28_run0_eq : (box27141_10_gram27_left.bind (run row27141Orientation.signs 15 0x869484638694846386949043936484938631b49693a463a46394a9646041)) = box27141_10_gram28_run0 := by decide +kernel

private theorem box27141_10_gram28_run : box27141_10_gram27_left.bind (run row27141Orientation.signs 15 0x869484638694846386949043936484938631b49693a463a46394a9646041) = box27141_10_gram28_run0 :=
  box27141_10_gram28_run0_eq

private def box27141_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram28_run0 0 0 1 6 (129428272864710) false).map Grid.toRows)
private def box27141_10_gram28_left : Option (Grid 12) := box27141_10_gram28_leftRows.map Grid.ofRows
private theorem box27141_10_gram28_left_eq : splitChild? row27141Orientation.signs box27141_10_gram28_run0 0 0 1 6 (129428272864710) false = box27141_10_gram28_left := by decide +kernel

private def box27141_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram28_run0 0 0 1 6 (129428272864710) true).map Grid.toRows)
private def box27141_10_gram28_right : Option (Grid 12) := box27141_10_gram28_rightRows.map Grid.ofRows
private theorem box27141_10_gram28_right_eq : splitChild? row27141Orientation.signs box27141_10_gram28_run0 0 0 1 6 (129428272864710) true = box27141_10_gram28_right := by decide +kernel

private def box27141_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram28_left.bind (run row27141Orientation.signs 2 0xb0655061))).map Grid.toRows)
private def box27141_10_gram29_run0 : Option (Grid 12) := box27141_10_gram29_run0Rows.map Grid.ofRows
private theorem box27141_10_gram29_run0_eq : (box27141_10_gram28_left.bind (run row27141Orientation.signs 2 0xb0655061)) = box27141_10_gram29_run0 := by decide +kernel

private theorem box27141_10_gram29_run : box27141_10_gram28_left.bind (run row27141Orientation.signs 2 0xb0655061) = box27141_10_gram29_run0 :=
  box27141_10_gram29_run0_eq

private def box27141_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram29_run0 0 0 4 6 (-73296700726316) false).map Grid.toRows)
private def box27141_10_gram29_left : Option (Grid 12) := box27141_10_gram29_leftRows.map Grid.ofRows
private theorem box27141_10_gram29_left_eq : splitChild? row27141Orientation.signs box27141_10_gram29_run0 0 0 4 6 (-73296700726316) false = box27141_10_gram29_left := by decide +kernel

private def box27141_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram29_run0 0 0 4 6 (-73296700726316) true).map Grid.toRows)
private def box27141_10_gram29_right : Option (Grid 12) := box27141_10_gram29_rightRows.map Grid.ofRows
private theorem box27141_10_gram29_right_eq : splitChild? row27141Orientation.signs box27141_10_gram29_run0 0 0 4 6 (-73296700726316) true = box27141_10_gram29_right := by decide +kernel

private def box27141_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram29_left.bind (run row27141Orientation.signs 32 0x21b8b2a882a7b2962186b1652165b68452a3a8638463a263a6535341862192a032a0ba90b49082a7a28792a62165b084a96454a352a3a263a653a8618261534132a0a287869454a38463a8618261864086948094a3648463a0418631b490216063a460a486946394a1649064846354616041))).map Grid.toRows)
private def box27141_10_gram30_run0 : Option (Grid 12) := box27141_10_gram30_run0Rows.map Grid.ofRows
private theorem box27141_10_gram30_run0_eq : (box27141_10_gram29_left.bind (run row27141Orientation.signs 32 0x21b8b2a882a7b2962186b1652165b68452a3a8638463a263a6535341862192a032a0ba90b49082a7a28792a62165b084a96454a352a3a263a653a8618261534132a0a287869454a38463a8618261864086948094a3648463a0418631b490216063a460a486946394a1649064846354616041)) = box27141_10_gram30_run0 := by decide +kernel

private def box27141_10_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram30_run0.bind (run row27141Orientation.signs 25 0x21b8b2a882a7b2962186b1652165b68452a3a8638463a263a6535341862192a032a0ba90b49082a7a28792a62165b084a964))).map Grid.toRows)
private def box27141_10_gram30_run32 : Option (Grid 12) := box27141_10_gram30_run32Rows.map Grid.ofRows
private theorem box27141_10_gram30_run32_eq : (box27141_10_gram30_run0.bind (run row27141Orientation.signs 25 0x21b8b2a882a7b2962186b1652165b68452a3a8638463a263a6535341862192a032a0ba90b49082a7a28792a62165b084a964)) = box27141_10_gram30_run32 := by decide +kernel

private theorem box27141_10_gram30_run : box27141_10_gram29_left.bind (run row27141Orientation.signs 57 0x21b8b2a882a7b2962186b1652165b68452a3a8638463a263a6535341862192a032a0ba90b49082a7a28792a62165b084a96454a352a3a263a653a8618261534132a0a287869454a38463a8618261864086948094a3648463a0418631b490216063a460a486946394a1649064846354616041) = box27141_10_gram30_run32 :=
  run_from_eq row27141Orientation.signs 32 25 0x21b8b2a882a7b2962186b1652165b68452a3a8638463a263a6535341862192a032a0ba90b49082a7a28792a62165b084a96454a352a3a263a653a8618261534132a0a287869454a38463a8618261864086948094a3648463a0418631b490216063a460a486946394a1649064846354616041 box27141_10_gram30_run0_eq (box27141_10_gram30_run32_eq)

def box27141_10_gram30 : Tree 12 := .close 57 0x21b8b2a882a7b2962186b1652165b68452a3a8638463a263a6535341862192a032a0ba90b49082a7a28792a62165b084a96454a352a3a263a653a8618261534132a0a287869454a38463a8618261864086948094a3648463a0418631b490216063a460a486946394a1649064846354616041
private theorem box27141_10_gram30_checked : box27141_10_gram30.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box27141_10_gram30_run (by decide +kernel)

private def box27141_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram29_right.bind (run row27141Orientation.signs 10 0x8094a3648463b490984086946394809490648463))).map Grid.toRows)
private def box27141_10_gram31_run0 : Option (Grid 12) := box27141_10_gram31_run0Rows.map Grid.ofRows
private theorem box27141_10_gram31_run0_eq : (box27141_10_gram29_right.bind (run row27141Orientation.signs 10 0x8094a3648463b490984086946394809490648463)) = box27141_10_gram31_run0 := by decide +kernel

private theorem box27141_10_gram31_run : box27141_10_gram29_right.bind (run row27141Orientation.signs 10 0x8094a3648463b490984086946394809490648463) = box27141_10_gram31_run0 :=
  box27141_10_gram31_run0_eq

private def box27141_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram31_run0 0 0 1 6 (123826601061134) false).map Grid.toRows)
private def box27141_10_gram31_left : Option (Grid 12) := box27141_10_gram31_leftRows.map Grid.ofRows
private theorem box27141_10_gram31_left_eq : splitChild? row27141Orientation.signs box27141_10_gram31_run0 0 0 1 6 (123826601061134) false = box27141_10_gram31_left := by decide +kernel

private def box27141_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram31_run0 0 0 1 6 (123826601061134) true).map Grid.toRows)
private def box27141_10_gram31_right : Option (Grid 12) := box27141_10_gram31_rightRows.map Grid.ofRows
private theorem box27141_10_gram31_right_eq : splitChild? row27141Orientation.signs box27141_10_gram31_run0 0 0 1 6 (123826601061134) true = box27141_10_gram31_right := by decide +kernel

private def box27141_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram31_left.bind (run row27141Orientation.signs 20 0x61b5b165b684b1848463b4908640b06586948094b08490648064b654846354638653506163416041))).map Grid.toRows)
private def box27141_10_gram32_run0 : Option (Grid 12) := box27141_10_gram32_run0Rows.map Grid.ofRows
private theorem box27141_10_gram32_run0_eq : (box27141_10_gram31_left.bind (run row27141Orientation.signs 20 0x61b5b165b684b1848463b4908640b06586948094b08490648064b654846354638653506163416041)) = box27141_10_gram32_run0 := by decide +kernel

private theorem box27141_10_gram32_run : box27141_10_gram31_left.bind (run row27141Orientation.signs 20 0x61b5b165b684b1848463b4908640b06586948094b08490648064b654846354638653506163416041) = box27141_10_gram32_run0 :=
  box27141_10_gram32_run0_eq

def box27141_10_gram32 : Tree 12 := .close 20 0x61b5b165b684b1848463b4908640b06586948094b08490648064b654846354638653506163416041
private theorem box27141_10_gram32_checked : box27141_10_gram32.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box27141_10_gram32_run (by decide +kernel)

private def box27141_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram31_right.bind (run row27141Orientation.signs 32 0xa063a65363a260a2a06232a0a287a253a8618261534132a0a287869454a38463a25398b1a86182615261a6515341a0412160325098408640b1658694a16454a38463b691546153615261506160418631))).map Grid.toRows)
private def box27141_10_gram33_run0 : Option (Grid 12) := box27141_10_gram33_run0Rows.map Grid.ofRows
private theorem box27141_10_gram33_run0_eq : (box27141_10_gram31_right.bind (run row27141Orientation.signs 32 0xa063a65363a260a2a06232a0a287a253a8618261534132a0a287869454a38463a25398b1a86182615261a6515341a0412160325098408640b1658694a16454a38463b691546153615261506160418631)) = box27141_10_gram33_run0 := by decide +kernel

private def box27141_10_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram33_run0.bind (run row27141Orientation.signs 8 0xa063a65363a260a2a06232a0a287a253))).map Grid.toRows)
private def box27141_10_gram33_run32 : Option (Grid 12) := box27141_10_gram33_run32Rows.map Grid.ofRows
private theorem box27141_10_gram33_run32_eq : (box27141_10_gram33_run0.bind (run row27141Orientation.signs 8 0xa063a65363a260a2a06232a0a287a253)) = box27141_10_gram33_run32 := by decide +kernel

private theorem box27141_10_gram33_run : box27141_10_gram31_right.bind (run row27141Orientation.signs 40 0xa063a65363a260a2a06232a0a287a253a8618261534132a0a287869454a38463a25398b1a86182615261a6515341a0412160325098408640b1658694a16454a38463b691546153615261506160418631) = box27141_10_gram33_run32 :=
  run_from_eq row27141Orientation.signs 32 8 0xa063a65363a260a2a06232a0a287a253a8618261534132a0a287869454a38463a25398b1a86182615261a6515341a0412160325098408640b1658694a16454a38463b691546153615261506160418631 box27141_10_gram33_run0_eq (box27141_10_gram33_run32_eq)

def box27141_10_gram33 : Tree 12 := .close 40 0xa063a65363a260a2a06232a0a287a253a8618261534132a0a287869454a38463a25398b1a86182615261a6515341a0412160325098408640b1658694a16454a38463b691546153615261506160418631
private theorem box27141_10_gram33_checked : box27141_10_gram33.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box27141_10_gram33_run (by decide +kernel)

def box27141_10_gram31 : Tree 12 := .split 10 0x8094a3648463b490984086946394809490648463 1 6 (123826601061134) box27141_10_gram32 box27141_10_gram33
private theorem box27141_10_gram31_checked : box27141_10_gram31.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box27141_10_gram31_run box27141_10_gram31_left_eq box27141_10_gram31_right_eq box27141_10_gram32_checked box27141_10_gram33_checked

def box27141_10_gram29 : Tree 12 := .split 2 0xb0655061 4 6 (-73296700726316) box27141_10_gram30 box27141_10_gram31
private theorem box27141_10_gram29_checked : box27141_10_gram29.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box27141_10_gram29_run box27141_10_gram29_left_eq box27141_10_gram29_right_eq box27141_10_gram30_checked box27141_10_gram31_checked

private def box27141_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram28_right.bind (run row27141Orientation.signs 31 0x60a2a062a287a8638261862182a786948463a26398b1a8918261a651a04121603250b1658694a964a1648463a6535043b691546152615061634160418631))).map Grid.toRows)
private def box27141_10_gram34_run0 : Option (Grid 12) := box27141_10_gram34_run0Rows.map Grid.ofRows
private theorem box27141_10_gram34_run0_eq : (box27141_10_gram28_right.bind (run row27141Orientation.signs 31 0x60a2a062a287a8638261862182a786948463a26398b1a8918261a651a04121603250b1658694a964a1648463a6535043b691546152615061634160418631)) = box27141_10_gram34_run0 := by decide +kernel

private theorem box27141_10_gram34_run : box27141_10_gram28_right.bind (run row27141Orientation.signs 31 0x60a2a062a287a8638261862182a786948463a26398b1a8918261a651a04121603250b1658694a964a1648463a6535043b691546152615061634160418631) = box27141_10_gram34_run0 :=
  box27141_10_gram34_run0_eq

def box27141_10_gram34 : Tree 12 := .close 31 0x60a2a062a287a8638261862182a786948463a26398b1a8918261a651a04121603250b1658694a964a1648463a6535043b691546152615061634160418631
private theorem box27141_10_gram34_checked : box27141_10_gram34.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box27141_10_gram34_run (by decide +kernel)

def box27141_10_gram28 : Tree 12 := .split 15 0x869484638694846386949043936484938631b49693a463a46394a9646041 1 6 (129428272864710) box27141_10_gram29 box27141_10_gram34
private theorem box27141_10_gram28_checked : box27141_10_gram28.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram27_left = true :=
  Tree.checkToFrom_split_eq box27141_10_gram28_run box27141_10_gram28_left_eq box27141_10_gram28_right_eq box27141_10_gram29_checked box27141_10_gram34_checked

private def box27141_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram27_right.bind (run row27141Orientation.signs 4 0x849393a46394a964))).map Grid.toRows)
private def box27141_10_gram35_run0 : Option (Grid 12) := box27141_10_gram35_run0Rows.map Grid.ofRows
private theorem box27141_10_gram35_run0_eq : (box27141_10_gram27_right.bind (run row27141Orientation.signs 4 0x849393a46394a964)) = box27141_10_gram35_run0 := by decide +kernel

private theorem box27141_10_gram35_run : box27141_10_gram27_right.bind (run row27141Orientation.signs 4 0x849393a46394a964) = box27141_10_gram35_run0 :=
  box27141_10_gram35_run0_eq

private def box27141_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram35_run0 0 0 1 6 (129428272864710) false).map Grid.toRows)
private def box27141_10_gram35_left : Option (Grid 12) := box27141_10_gram35_leftRows.map Grid.ofRows
private theorem box27141_10_gram35_left_eq : splitChild? row27141Orientation.signs box27141_10_gram35_run0 0 0 1 6 (129428272864710) false = box27141_10_gram35_left := by decide +kernel

private def box27141_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram35_run0 0 0 1 6 (129428272864710) true).map Grid.toRows)
private def box27141_10_gram35_right : Option (Grid 12) := box27141_10_gram35_rightRows.map Grid.ofRows
private theorem box27141_10_gram35_right_eq : splitChild? row27141Orientation.signs box27141_10_gram35_run0 0 0 1 6 (129428272864710) true = box27141_10_gram35_right := by decide +kernel

private def box27141_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram35_left.bind (run row27141Orientation.signs 32 0xa86286328261325082a7a287a8768694a8638463a26382635263a653763298b186b1864153415041325073a6b16584635263a65376a2b681546153415041325086408694806484635463a26352638653546153615261506163416041))).map Grid.toRows)
private def box27141_10_gram36_run0 : Option (Grid 12) := box27141_10_gram36_run0Rows.map Grid.ofRows
private theorem box27141_10_gram36_run0_eq : (box27141_10_gram35_left.bind (run row27141Orientation.signs 32 0xa86286328261325082a7a287a8768694a8638463a26382635263a653763298b186b1864153415041325073a6b16584635263a65376a2b681546153415041325086408694806484635463a26352638653546153615261506163416041)) = box27141_10_gram36_run0 := by decide +kernel

private def box27141_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram36_run0.bind (run row27141Orientation.signs 14 0xa86286328261325082a7a287a8768694a8638463a26382635263a653))).map Grid.toRows)
private def box27141_10_gram36_run32 : Option (Grid 12) := box27141_10_gram36_run32Rows.map Grid.ofRows
private theorem box27141_10_gram36_run32_eq : (box27141_10_gram36_run0.bind (run row27141Orientation.signs 14 0xa86286328261325082a7a287a8768694a8638463a26382635263a653)) = box27141_10_gram36_run32 := by decide +kernel

private theorem box27141_10_gram36_run : box27141_10_gram35_left.bind (run row27141Orientation.signs 46 0xa86286328261325082a7a287a8768694a8638463a26382635263a653763298b186b1864153415041325073a6b16584635263a65376a2b681546153415041325086408694806484635463a26352638653546153615261506163416041) = box27141_10_gram36_run32 :=
  run_from_eq row27141Orientation.signs 32 14 0xa86286328261325082a7a287a8768694a8638463a26382635263a653763298b186b1864153415041325073a6b16584635263a65376a2b681546153415041325086408694806484635463a26352638653546153615261506163416041 box27141_10_gram36_run0_eq (box27141_10_gram36_run32_eq)

def box27141_10_gram36 : Tree 12 := .close 46 0xa86286328261325082a7a287a8768694a8638463a26382635263a653763298b186b1864153415041325073a6b16584635263a65376a2b681546153415041325086408694806484635463a26352638653546153615261506163416041
private theorem box27141_10_gram36_checked : box27141_10_gram36.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box27141_10_gram36_run (by decide +kernel)

private def box27141_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram35_right.bind (run row27141Orientation.signs 10 0x213032508694849398b1b165b691526150616041))).map Grid.toRows)
private def box27141_10_gram37_run0 : Option (Grid 12) := box27141_10_gram37_run0Rows.map Grid.ofRows
private theorem box27141_10_gram37_run0_eq : (box27141_10_gram35_right.bind (run row27141Orientation.signs 10 0x213032508694849398b1b165b691526150616041)) = box27141_10_gram37_run0 := by decide +kernel

private theorem box27141_10_gram37_run : box27141_10_gram35_right.bind (run row27141Orientation.signs 10 0x213032508694849398b1b165b691526150616041) = box27141_10_gram37_run0 :=
  box27141_10_gram37_run0_eq

private def box27141_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram37_run0 0 0 4 6 (-59327848765726) false).map Grid.toRows)
private def box27141_10_gram37_left : Option (Grid 12) := box27141_10_gram37_leftRows.map Grid.ofRows
private theorem box27141_10_gram37_left_eq : splitChild? row27141Orientation.signs box27141_10_gram37_run0 0 0 4 6 (-59327848765726) false = box27141_10_gram37_left := by decide +kernel

private def box27141_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram37_run0 0 0 4 6 (-59327848765726) true).map Grid.toRows)
private def box27141_10_gram37_right : Option (Grid 12) := box27141_10_gram37_rightRows.map Grid.ofRows
private theorem box27141_10_gram37_right_eq : splitChild? row27141Orientation.signs box27141_10_gram37_run0 0 0 4 6 (-59327848765726) true = box27141_10_gram37_right := by decide +kernel

private def box27141_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram37_left.bind (run row27141Orientation.signs 32 0x6120216552a332a0a287a263826132a0a28786948463a8918261984086408694809490648463904363408694a964a3649364a164a06484636341604186316340))).map Grid.toRows)
private def box27141_10_gram38_run0 : Option (Grid 12) := box27141_10_gram38_run0Rows.map Grid.ofRows
private theorem box27141_10_gram38_run0_eq : (box27141_10_gram37_left.bind (run row27141Orientation.signs 32 0x6120216552a332a0a287a263826132a0a28786948463a8918261984086408694809490648463904363408694a964a3649364a164a06484636341604186316340)) = box27141_10_gram38_run0 := by decide +kernel

private theorem box27141_10_gram38_run : box27141_10_gram37_left.bind (run row27141Orientation.signs 32 0x6120216552a332a0a287a263826132a0a28786948463a8918261984086408694809490648463904363408694a964a3649364a164a06484636341604186316340) = box27141_10_gram38_run0 :=
  box27141_10_gram38_run0_eq

def box27141_10_gram38 : Tree 12 := .close 32 0x6120216552a332a0a287a263826132a0a28786948463a8918261984086408694809490648463904363408694a964a3649364a164a06484636341604186316340
private theorem box27141_10_gram38_checked : box27141_10_gram38.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram37_left = true :=
  Tree.checkToFrom_close_eq box27141_10_gram38_run (by decide +kernel)

private def box27141_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram37_right.bind (run row27141Orientation.signs 14 0x8694809484638694a364906484639043869463949364846386316340))).map Grid.toRows)
private def box27141_10_gram39_run0 : Option (Grid 12) := box27141_10_gram39_run0Rows.map Grid.ofRows
private theorem box27141_10_gram39_run0_eq : (box27141_10_gram37_right.bind (run row27141Orientation.signs 14 0x8694809484638694a364906484639043869463949364846386316340)) = box27141_10_gram39_run0 := by decide +kernel

private theorem box27141_10_gram39_run : box27141_10_gram37_right.bind (run row27141Orientation.signs 14 0x8694809484638694a364906484639043869463949364846386316340) = box27141_10_gram39_run0 :=
  box27141_10_gram39_run0_eq

private def box27141_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram39_run0 0 0 1 6 (135029944668286) false).map Grid.toRows)
private def box27141_10_gram39_left : Option (Grid 12) := box27141_10_gram39_leftRows.map Grid.ofRows
private theorem box27141_10_gram39_left_eq : splitChild? row27141Orientation.signs box27141_10_gram39_run0 0 0 1 6 (135029944668286) false = box27141_10_gram39_left := by decide +kernel

private def box27141_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram39_run0 0 0 1 6 (135029944668286) true).map Grid.toRows)
private def box27141_10_gram39_right : Option (Grid 12) := box27141_10_gram39_rightRows.map Grid.ofRows
private theorem box27141_10_gram39_right_eq : splitChild? row27141Orientation.signs box27141_10_gram39_run0 0 0 1 6 (135029944668286) true = box27141_10_gram39_right := by decide +kernel

private def box27141_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram39_left.bind (run row27141Orientation.signs 32 0xa8768694a8648463a653763298b1864153413250864084308130541073a6b165869480949184a3649064b654846354635263a653865376a2b4815461536152615061634160418430))).map Grid.toRows)
private def box27141_10_gram40_run0 : Option (Grid 12) := box27141_10_gram40_run0Rows.map Grid.ofRows
private theorem box27141_10_gram40_run0_eq : (box27141_10_gram39_left.bind (run row27141Orientation.signs 32 0xa8768694a8648463a653763298b1864153413250864084308130541073a6b165869480949184a3649064b654846354635263a653865376a2b4815461536152615061634160418430)) = box27141_10_gram40_run0 := by decide +kernel

private def box27141_10_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram40_run0.bind (run row27141Orientation.signs 4 0xa8768694a8648463))).map Grid.toRows)
private def box27141_10_gram40_run32 : Option (Grid 12) := box27141_10_gram40_run32Rows.map Grid.ofRows
private theorem box27141_10_gram40_run32_eq : (box27141_10_gram40_run0.bind (run row27141Orientation.signs 4 0xa8768694a8648463)) = box27141_10_gram40_run32 := by decide +kernel

private theorem box27141_10_gram40_run : box27141_10_gram39_left.bind (run row27141Orientation.signs 36 0xa8768694a8648463a653763298b1864153413250864084308130541073a6b165869480949184a3649064b654846354635263a653865376a2b4815461536152615061634160418430) = box27141_10_gram40_run32 :=
  run_from_eq row27141Orientation.signs 32 4 0xa8768694a8648463a653763298b1864153413250864084308130541073a6b165869480949184a3649064b654846354635263a653865376a2b4815461536152615061634160418430 box27141_10_gram40_run0_eq (box27141_10_gram40_run32_eq)

def box27141_10_gram40 : Tree 12 := .close 36 0xa8768694a8648463a653763298b1864153413250864084308130541073a6b165869480949184a3649064b654846354635263a653865376a2b4815461536152615061634160418430
private theorem box27141_10_gram40_checked : box27141_10_gram40.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram39_left = true :=
  Tree.checkToFrom_close_eq box27141_10_gram40_run (by decide +kernel)

private def box27141_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram39_right.bind (run row27141Orientation.signs 27 0x8162826182a78694a8638463a263a65398b16341534132508640634084305410b1658694809490648463b69154615261506163416041))).map Grid.toRows)
private def box27141_10_gram41_run0 : Option (Grid 12) := box27141_10_gram41_run0Rows.map Grid.ofRows
private theorem box27141_10_gram41_run0_eq : (box27141_10_gram39_right.bind (run row27141Orientation.signs 27 0x8162826182a78694a8638463a263a65398b16341534132508640634084305410b1658694809490648463b69154615261506163416041)) = box27141_10_gram41_run0 := by decide +kernel

private theorem box27141_10_gram41_run : box27141_10_gram39_right.bind (run row27141Orientation.signs 27 0x8162826182a78694a8638463a263a65398b16341534132508640634084305410b1658694809490648463b69154615261506163416041) = box27141_10_gram41_run0 :=
  box27141_10_gram41_run0_eq

def box27141_10_gram41 : Tree 12 := .close 27 0x8162826182a78694a8638463a263a65398b16341534132508640634084305410b1658694809490648463b69154615261506163416041
private theorem box27141_10_gram41_checked : box27141_10_gram41.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box27141_10_gram41_run (by decide +kernel)

def box27141_10_gram39 : Tree 12 := .split 14 0x8694809484638694a364906484639043869463949364846386316340 1 6 (135029944668286) box27141_10_gram40 box27141_10_gram41
private theorem box27141_10_gram39_checked : box27141_10_gram39.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram37_right = true :=
  Tree.checkToFrom_split_eq box27141_10_gram39_run box27141_10_gram39_left_eq box27141_10_gram39_right_eq box27141_10_gram40_checked box27141_10_gram41_checked

def box27141_10_gram37 : Tree 12 := .split 10 0x213032508694849398b1b165b691526150616041 4 6 (-59327848765726) box27141_10_gram38 box27141_10_gram39
private theorem box27141_10_gram37_checked : box27141_10_gram37.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram35_right = true :=
  Tree.checkToFrom_split_eq box27141_10_gram37_run box27141_10_gram37_left_eq box27141_10_gram37_right_eq box27141_10_gram38_checked box27141_10_gram39_checked

def box27141_10_gram35 : Tree 12 := .split 4 0x849393a46394a964 1 6 (129428272864710) box27141_10_gram36 box27141_10_gram37
private theorem box27141_10_gram35_checked : box27141_10_gram35.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram27_right = true :=
  Tree.checkToFrom_split_eq box27141_10_gram35_run box27141_10_gram35_left_eq box27141_10_gram35_right_eq box27141_10_gram36_checked box27141_10_gram37_checked

def box27141_10_gram27 : Tree 12 := .split 0 0x0 4 6 (-66312274746021) box27141_10_gram28 box27141_10_gram35
private theorem box27141_10_gram27_checked : box27141_10_gram27.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram26_left = true :=
  Tree.checkToFrom_split_eq box27141_10_gram27_run box27141_10_gram27_left_eq box27141_10_gram27_right_eq box27141_10_gram28_checked box27141_10_gram35_checked

private def box27141_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram26_right.bind (run row27141Orientation.signs 18 0x8694846384a9869484a3a89198b1a0418631325063406310b165a164b691526150616041))).map Grid.toRows)
private def box27141_10_gram42_run0 : Option (Grid 12) := box27141_10_gram42_run0Rows.map Grid.ofRows
private theorem box27141_10_gram42_run0_eq : (box27141_10_gram26_right.bind (run row27141Orientation.signs 18 0x8694846384a9869484a3a89198b1a0418631325063406310b165a164b691526150616041)) = box27141_10_gram42_run0 := by decide +kernel

private theorem box27141_10_gram42_run : box27141_10_gram26_right.bind (run row27141Orientation.signs 18 0x8694846384a9869484a3a89198b1a0418631325063406310b165a164b691526150616041) = box27141_10_gram42_run0 :=
  box27141_10_gram42_run0_eq

private def box27141_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram42_run0 0 0 4 6 (-66312274746021) false).map Grid.toRows)
private def box27141_10_gram42_left : Option (Grid 12) := box27141_10_gram42_leftRows.map Grid.ofRows
private theorem box27141_10_gram42_left_eq : splitChild? row27141Orientation.signs box27141_10_gram42_run0 0 0 4 6 (-66312274746021) false = box27141_10_gram42_left := by decide +kernel

private def box27141_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram42_run0 0 0 4 6 (-66312274746021) true).map Grid.toRows)
private def box27141_10_gram42_right : Option (Grid 12) := box27141_10_gram42_rightRows.map Grid.ofRows
private theorem box27141_10_gram42_right_eq : splitChild? row27141Orientation.signs box27141_10_gram42_run0 0 0 4 6 (-66312274746021) true = box27141_10_gram42_right := by decide +kernel

private def box27141_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram42_left.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_10_gram43_run0 : Option (Grid 12) := box27141_10_gram43_run0Rows.map Grid.ofRows
private theorem box27141_10_gram43_run0_eq : (box27141_10_gram42_left.bind (run row27141Orientation.signs 1 0x6041)) = box27141_10_gram43_run0 := by decide +kernel

private theorem box27141_10_gram43_run : box27141_10_gram42_left.bind (run row27141Orientation.signs 1 0x6041) = box27141_10_gram43_run0 :=
  box27141_10_gram43_run0_eq

def box27141_10_gram43 : Tree 12 := .close 1 0x6041
private theorem box27141_10_gram43_checked : box27141_10_gram43.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram42_left = true :=
  Tree.checkToFrom_close_eq box27141_10_gram43_run (by decide +kernel)

private def box27141_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram42_right.bind (run row27141Orientation.signs 32 0x32a882a732a7a2877386a876a863a26382638672763232a082a7a287738686948463a26376a298b1a891826132a086407340a2878694809491848463a263706298b1a891826132a098408640a287869491848463a26376a298b1a891826132a098408640a2878694809491848463a8918261984086408694809490648463a263a65398b190a48694a964a36491648463a653634186316340))).map Grid.toRows)
private def box27141_10_gram44_run0 : Option (Grid 12) := box27141_10_gram44_run0Rows.map Grid.ofRows
private theorem box27141_10_gram44_run0_eq : (box27141_10_gram42_right.bind (run row27141Orientation.signs 32 0x32a882a732a7a2877386a876a863a26382638672763232a082a7a287738686948463a26376a298b1a891826132a086407340a2878694809491848463a263706298b1a891826132a098408640a287869491848463a26376a298b1a891826132a098408640a2878694809491848463a8918261984086408694809490648463a263a65398b190a48694a964a36491648463a653634186316340)) = box27141_10_gram44_run0 := by decide +kernel

private def box27141_10_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram44_run0.bind (run row27141Orientation.signs 32 0x32a882a732a7a2877386a876a863a26382638672763232a082a7a287738686948463a26376a298b1a891826132a086407340a2878694809491848463a263706298b1a891826132a098408640a287869491848463a26376a2))).map Grid.toRows)
private def box27141_10_gram44_run32 : Option (Grid 12) := box27141_10_gram44_run32Rows.map Grid.ofRows
private theorem box27141_10_gram44_run32_eq : (box27141_10_gram44_run0.bind (run row27141Orientation.signs 32 0x32a882a732a7a2877386a876a863a26382638672763232a082a7a287738686948463a26376a298b1a891826132a086407340a2878694809491848463a263706298b1a891826132a098408640a287869491848463a26376a2)) = box27141_10_gram44_run32 := by decide +kernel

private def box27141_10_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram44_run32.bind (run row27141Orientation.signs 12 0x32a882a732a7a2877386a876a863a26382638672763232a0))).map Grid.toRows)
private def box27141_10_gram44_run64 : Option (Grid 12) := box27141_10_gram44_run64Rows.map Grid.ofRows
private theorem box27141_10_gram44_run64_eq : (box27141_10_gram44_run32.bind (run row27141Orientation.signs 12 0x32a882a732a7a2877386a876a863a26382638672763232a0)) = box27141_10_gram44_run64 := by decide +kernel

private theorem box27141_10_gram44_run : box27141_10_gram42_right.bind (run row27141Orientation.signs 76 0x32a882a732a7a2877386a876a863a26382638672763232a082a7a287738686948463a26376a298b1a891826132a086407340a2878694809491848463a263706298b1a891826132a098408640a287869491848463a26376a298b1a891826132a098408640a2878694809491848463a8918261984086408694809490648463a263a65398b190a48694a964a36491648463a653634186316340) = box27141_10_gram44_run64 :=
  run_from_eq row27141Orientation.signs 32 44 0x32a882a732a7a2877386a876a863a26382638672763232a082a7a287738686948463a26376a298b1a891826132a086407340a2878694809491848463a263706298b1a891826132a098408640a287869491848463a26376a298b1a891826132a098408640a2878694809491848463a8918261984086408694809490648463a263a65398b190a48694a964a36491648463a653634186316340 box27141_10_gram44_run0_eq (run_from_eq row27141Orientation.signs 32 12 0x32a882a732a7a2877386a876a863a26382638672763232a082a7a287738686948463a26376a298b1a891826132a086407340a2878694809491848463a263706298b1a891826132a098408640a287869491848463a26376a2 box27141_10_gram44_run32_eq (box27141_10_gram44_run64_eq))

def box27141_10_gram44 : Tree 12 := .close 76 0x32a882a732a7a2877386a876a863a26382638672763232a082a7a287738686948463a26376a298b1a891826132a086407340a2878694809491848463a263706298b1a891826132a098408640a287869491848463a26376a298b1a891826132a098408640a2878694809491848463a8918261984086408694809490648463a263a65398b190a48694a964a36491648463a653634186316340
private theorem box27141_10_gram44_checked : box27141_10_gram44.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram42_right = true :=
  Tree.checkToFrom_close_eq box27141_10_gram44_run (by decide +kernel)

def box27141_10_gram42 : Tree 12 := .split 18 0x8694846384a9869484a3a89198b1a0418631325063406310b165a164b691526150616041 4 6 (-66312274746021) box27141_10_gram43 box27141_10_gram44
private theorem box27141_10_gram42_checked : box27141_10_gram42.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram26_right = true :=
  Tree.checkToFrom_split_eq box27141_10_gram42_run box27141_10_gram42_left_eq box27141_10_gram42_right_eq box27141_10_gram43_checked box27141_10_gram44_checked

def box27141_10_gram26 : Tree 12 := .split 4 0x74a693a463a4a964 1 6 (140631616471862) box27141_10_gram27 box27141_10_gram42
theorem box27141_10_gram26_checked : box27141_10_gram26.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram25_left = true :=
  Tree.checkToFrom_split_eq box27141_10_gram26_run box27141_10_gram26_left_eq box27141_10_gram26_right_eq box27141_10_gram27_checked box27141_10_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
