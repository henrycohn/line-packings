module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box11.Bounds

/-! # Gram checks for row 27141 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram25_left.bind (run row27141Orientation.signs 4 0x74a693a463a4a964))).map Grid.toRows)
private def box27141_11_gram26_run0 : Option (Grid 12) := box27141_11_gram26_run0Rows.map Grid.ofRows
private theorem box27141_11_gram26_run0_eq : (box27141_11_gram25_left.bind (run row27141Orientation.signs 4 0x74a693a463a4a964)) = box27141_11_gram26_run0 := by decide +kernel

private theorem box27141_11_gram26_run : box27141_11_gram25_left.bind (run row27141Orientation.signs 4 0x74a693a463a4a964) = box27141_11_gram26_run0 :=
  box27141_11_gram26_run0_eq

private def box27141_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram26_run0 0 0 1 6 (141247229609602) false).map Grid.toRows)
private def box27141_11_gram26_left : Option (Grid 12) := box27141_11_gram26_leftRows.map Grid.ofRows
private theorem box27141_11_gram26_left_eq : splitChild? row27141Orientation.signs box27141_11_gram26_run0 0 0 1 6 (141247229609602) false = box27141_11_gram26_left := by decide +kernel

private def box27141_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram26_run0 0 0 1 6 (141247229609602) true).map Grid.toRows)
private def box27141_11_gram26_right : Option (Grid 12) := box27141_11_gram26_rightRows.map Grid.ofRows
private theorem box27141_11_gram26_right_eq : splitChild? row27141Orientation.signs box27141_11_gram26_run0 0 0 1 6 (141247229609602) true = box27141_11_gram26_right := by decide +kernel

private theorem box27141_11_gram27_run : box27141_11_gram26_left.bind (run row27141Orientation.signs 0 0x0) = box27141_11_gram26_left :=
  run_from_zero row27141Orientation.signs 0 box27141_11_gram26_left

private def box27141_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram26_left 0 0 4 6 (-66899450322289) false).map Grid.toRows)
private def box27141_11_gram27_left : Option (Grid 12) := box27141_11_gram27_leftRows.map Grid.ofRows
private theorem box27141_11_gram27_left_eq : splitChild? row27141Orientation.signs box27141_11_gram26_left 0 0 4 6 (-66899450322289) false = box27141_11_gram27_left := by decide +kernel

private def box27141_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram26_left 0 0 4 6 (-66899450322289) true).map Grid.toRows)
private def box27141_11_gram27_right : Option (Grid 12) := box27141_11_gram27_rightRows.map Grid.ofRows
private theorem box27141_11_gram27_right_eq : splitChild? row27141Orientation.signs box27141_11_gram26_left 0 0 4 6 (-66899450322289) true = box27141_11_gram27_right := by decide +kernel

private def box27141_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram27_left.bind (run row27141Orientation.signs 14 0x86948463869484638694904393648493863193a463a46394a9646041))).map Grid.toRows)
private def box27141_11_gram28_run0 : Option (Grid 12) := box27141_11_gram28_run0Rows.map Grid.ofRows
private theorem box27141_11_gram28_run0_eq : (box27141_11_gram27_left.bind (run row27141Orientation.signs 14 0x86948463869484638694904393648493863193a463a46394a9646041)) = box27141_11_gram28_run0 := by decide +kernel

private theorem box27141_11_gram28_run : box27141_11_gram27_left.bind (run row27141Orientation.signs 14 0x86948463869484638694904393648493863193a463a46394a9646041) = box27141_11_gram28_run0 :=
  box27141_11_gram28_run0_eq

private def box27141_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram28_run0 0 0 1 6 (130084915540918) false).map Grid.toRows)
private def box27141_11_gram28_left : Option (Grid 12) := box27141_11_gram28_leftRows.map Grid.ofRows
private theorem box27141_11_gram28_left_eq : splitChild? row27141Orientation.signs box27141_11_gram28_run0 0 0 1 6 (130084915540918) false = box27141_11_gram28_left := by decide +kernel

private def box27141_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram28_run0 0 0 1 6 (130084915540918) true).map Grid.toRows)
private def box27141_11_gram28_right : Option (Grid 12) := box27141_11_gram28_rightRows.map Grid.ofRows
private theorem box27141_11_gram28_right_eq : splitChild? row27141Orientation.signs box27141_11_gram28_run0 0 0 1 6 (130084915540918) true = box27141_11_gram28_right := by decide +kernel

private theorem box27141_11_gram29_run : box27141_11_gram28_left.bind (run row27141Orientation.signs 0 0x0) = box27141_11_gram28_left :=
  run_from_zero row27141Orientation.signs 0 box27141_11_gram28_left

private def box27141_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram28_left 0 0 4 6 (-73800030308488) false).map Grid.toRows)
private def box27141_11_gram29_left : Option (Grid 12) := box27141_11_gram29_leftRows.map Grid.ofRows
private theorem box27141_11_gram29_left_eq : splitChild? row27141Orientation.signs box27141_11_gram28_left 0 0 4 6 (-73800030308488) false = box27141_11_gram29_left := by decide +kernel

private def box27141_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram28_left 0 0 4 6 (-73800030308488) true).map Grid.toRows)
private def box27141_11_gram29_right : Option (Grid 12) := box27141_11_gram29_rightRows.map Grid.ofRows
private theorem box27141_11_gram29_right_eq : splitChild? row27141Orientation.signs box27141_11_gram28_left 0 0 4 6 (-73800030308488) true = box27141_11_gram29_right := by decide +kernel

private def box27141_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram29_left.bind (run row27141Orientation.signs 32 0x21862165869452a38463863232a082a7a2878694a8638463a26398b182615341862132a082a7a287b16586948463a263a891b691826132a0a287869454a384639143a8918261984086948094a964a364936490648463a651a0418631216063a460a486946394a1648463546163416041))).map Grid.toRows)
private def box27141_11_gram30_run0 : Option (Grid 12) := box27141_11_gram30_run0Rows.map Grid.ofRows
private theorem box27141_11_gram30_run0_eq : (box27141_11_gram29_left.bind (run row27141Orientation.signs 32 0x21862165869452a38463863232a082a7a2878694a8638463a26398b182615341862132a082a7a287b16586948463a263a891b691826132a0a287869454a384639143a8918261984086948094a964a364936490648463a651a0418631216063a460a486946394a1648463546163416041)) = box27141_11_gram30_run0 := by decide +kernel

private def box27141_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram30_run0.bind (run row27141Orientation.signs 24 0x21862165869452a38463863232a082a7a2878694a8638463a26398b182615341862132a082a7a287b16586948463a263))).map Grid.toRows)
private def box27141_11_gram30_run32 : Option (Grid 12) := box27141_11_gram30_run32Rows.map Grid.ofRows
private theorem box27141_11_gram30_run32_eq : (box27141_11_gram30_run0.bind (run row27141Orientation.signs 24 0x21862165869452a38463863232a082a7a2878694a8638463a26398b182615341862132a082a7a287b16586948463a263)) = box27141_11_gram30_run32 := by decide +kernel

private theorem box27141_11_gram30_run : box27141_11_gram29_left.bind (run row27141Orientation.signs 56 0x21862165869452a38463863232a082a7a2878694a8638463a26398b182615341862132a082a7a287b16586948463a263a891b691826132a0a287869454a384639143a8918261984086948094a964a364936490648463a651a0418631216063a460a486946394a1648463546163416041) = box27141_11_gram30_run32 :=
  run_from_eq row27141Orientation.signs 32 24 0x21862165869452a38463863232a082a7a2878694a8638463a26398b182615341862132a082a7a287b16586948463a263a891b691826132a0a287869454a384639143a8918261984086948094a964a364936490648463a651a0418631216063a460a486946394a1648463546163416041 box27141_11_gram30_run0_eq (box27141_11_gram30_run32_eq)

def box27141_11_gram30 : Tree 12 := .close 56 0x21862165869452a38463863232a082a7a2878694a8638463a26398b182615341862132a082a7a287b16586948463a263a891b691826132a0a287869454a384639143a8918261984086948094a964a364936490648463a651a0418631216063a460a486946394a1648463546163416041
private theorem box27141_11_gram30_checked : box27141_11_gram30.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box27141_11_gram30_run (by decide +kernel)

private def box27141_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram29_right.bind (run row27141Orientation.signs 5 0x86946394809490648463))).map Grid.toRows)
private def box27141_11_gram31_run0 : Option (Grid 12) := box27141_11_gram31_run0Rows.map Grid.ofRows
private theorem box27141_11_gram31_run0_eq : (box27141_11_gram29_right.bind (run row27141Orientation.signs 5 0x86946394809490648463)) = box27141_11_gram31_run0 := by decide +kernel

private theorem box27141_11_gram31_run : box27141_11_gram29_right.bind (run row27141Orientation.signs 5 0x86946394809490648463) = box27141_11_gram31_run0 :=
  box27141_11_gram31_run0_eq

private def box27141_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram31_run0 0 0 1 6 (124503758506576) false).map Grid.toRows)
private def box27141_11_gram31_left : Option (Grid 12) := box27141_11_gram31_leftRows.map Grid.ofRows
private theorem box27141_11_gram31_left_eq : splitChild? row27141Orientation.signs box27141_11_gram31_run0 0 0 1 6 (124503758506576) false = box27141_11_gram31_left := by decide +kernel

private def box27141_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram31_run0 0 0 1 6 (124503758506576) true).map Grid.toRows)
private def box27141_11_gram31_right : Option (Grid 12) := box27141_11_gram31_rightRows.map Grid.ofRows
private theorem box27141_11_gram31_right_eq : splitChild? row27141Orientation.signs box27141_11_gram31_run0 0 0 1 6 (124503758506576) true = box27141_11_gram31_right := by decide +kernel

private def box27141_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram31_left.bind (run row27141Orientation.signs 23 0x32a7738686948463a263763298b13250864073a6b1658694b654846354635263a653536152615061634160412160))).map Grid.toRows)
private def box27141_11_gram32_run0 : Option (Grid 12) := box27141_11_gram32_run0Rows.map Grid.ofRows
private theorem box27141_11_gram32_run0_eq : (box27141_11_gram31_left.bind (run row27141Orientation.signs 23 0x32a7738686948463a263763298b13250864073a6b1658694b654846354635263a653536152615061634160412160)) = box27141_11_gram32_run0 := by decide +kernel

private theorem box27141_11_gram32_run : box27141_11_gram31_left.bind (run row27141Orientation.signs 23 0x32a7738686948463a263763298b13250864073a6b1658694b654846354635263a653536152615061634160412160) = box27141_11_gram32_run0 :=
  box27141_11_gram32_run0_eq

def box27141_11_gram32 : Tree 12 := .close 23 0x32a7738686948463a263763298b13250864073a6b1658694b654846354635263a653536152615061634160412160
private theorem box27141_11_gram32_checked : box27141_11_gram32.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box27141_11_gram32_run (by decide +kernel)

private def box27141_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram31_right.bind (run row27141Orientation.signs 27 0x5210216552a350a35263a06232a0a287a86182618694846398b1a651a041216098408640b1658694a364a1648463b691634160418631))).map Grid.toRows)
private def box27141_11_gram33_run0 : Option (Grid 12) := box27141_11_gram33_run0Rows.map Grid.ofRows
private theorem box27141_11_gram33_run0_eq : (box27141_11_gram31_right.bind (run row27141Orientation.signs 27 0x5210216552a350a35263a06232a0a287a86182618694846398b1a651a041216098408640b1658694a364a1648463b691634160418631)) = box27141_11_gram33_run0 := by decide +kernel

private theorem box27141_11_gram33_run : box27141_11_gram31_right.bind (run row27141Orientation.signs 27 0x5210216552a350a35263a06232a0a287a86182618694846398b1a651a041216098408640b1658694a364a1648463b691634160418631) = box27141_11_gram33_run0 :=
  box27141_11_gram33_run0_eq

def box27141_11_gram33 : Tree 12 := .close 27 0x5210216552a350a35263a06232a0a287a86182618694846398b1a651a041216098408640b1658694a364a1648463b691634160418631
private theorem box27141_11_gram33_checked : box27141_11_gram33.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box27141_11_gram33_run (by decide +kernel)

def box27141_11_gram31 : Tree 12 := .split 5 0x86946394809490648463 1 6 (124503758506576) box27141_11_gram32 box27141_11_gram33
private theorem box27141_11_gram31_checked : box27141_11_gram31.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box27141_11_gram31_run box27141_11_gram31_left_eq box27141_11_gram31_right_eq box27141_11_gram32_checked box27141_11_gram33_checked

def box27141_11_gram29 : Tree 12 := .split 0 0x0 4 6 (-73800030308488) box27141_11_gram30 box27141_11_gram31
private theorem box27141_11_gram29_checked : box27141_11_gram29.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box27141_11_gram29_run box27141_11_gram29_left_eq box27141_11_gram29_right_eq box27141_11_gram30_checked box27141_11_gram31_checked

private def box27141_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram28_right.bind (run row27141Orientation.signs 30 0xa63232a0a287a8638261862182a78694a8638463a26398b1a65121603250b1658694a364a1649164a06484635043b691546152615061634160418631))).map Grid.toRows)
private def box27141_11_gram34_run0 : Option (Grid 12) := box27141_11_gram34_run0Rows.map Grid.ofRows
private theorem box27141_11_gram34_run0_eq : (box27141_11_gram28_right.bind (run row27141Orientation.signs 30 0xa63232a0a287a8638261862182a78694a8638463a26398b1a65121603250b1658694a364a1649164a06484635043b691546152615061634160418631)) = box27141_11_gram34_run0 := by decide +kernel

private theorem box27141_11_gram34_run : box27141_11_gram28_right.bind (run row27141Orientation.signs 30 0xa63232a0a287a8638261862182a78694a8638463a26398b1a65121603250b1658694a364a1649164a06484635043b691546152615061634160418631) = box27141_11_gram34_run0 :=
  box27141_11_gram34_run0_eq

def box27141_11_gram34 : Tree 12 := .close 30 0xa63232a0a287a8638261862182a78694a8638463a26398b1a65121603250b1658694a364a1649164a06484635043b691546152615061634160418631
private theorem box27141_11_gram34_checked : box27141_11_gram34.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box27141_11_gram34_run (by decide +kernel)

def box27141_11_gram28 : Tree 12 := .split 14 0x86948463869484638694904393648493863193a463a46394a9646041 1 6 (130084915540918) box27141_11_gram29 box27141_11_gram34
private theorem box27141_11_gram28_checked : box27141_11_gram28.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box27141_11_gram28_run box27141_11_gram28_left_eq box27141_11_gram28_right_eq box27141_11_gram29_checked box27141_11_gram34_checked

private def box27141_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram27_right.bind (run row27141Orientation.signs 4 0x213093a46394a964))).map Grid.toRows)
private def box27141_11_gram35_run0 : Option (Grid 12) := box27141_11_gram35_run0Rows.map Grid.ofRows
private theorem box27141_11_gram35_run0_eq : (box27141_11_gram27_right.bind (run row27141Orientation.signs 4 0x213093a46394a964)) = box27141_11_gram35_run0 := by decide +kernel

private theorem box27141_11_gram35_run : box27141_11_gram27_right.bind (run row27141Orientation.signs 4 0x213093a46394a964) = box27141_11_gram35_run0 :=
  box27141_11_gram35_run0_eq

private def box27141_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram35_run0 0 0 1 6 (130084915540918) false).map Grid.toRows)
private def box27141_11_gram35_left : Option (Grid 12) := box27141_11_gram35_leftRows.map Grid.ofRows
private theorem box27141_11_gram35_left_eq : splitChild? row27141Orientation.signs box27141_11_gram35_run0 0 0 1 6 (130084915540918) false = box27141_11_gram35_left := by decide +kernel

private def box27141_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram35_run0 0 0 1 6 (130084915540918) true).map Grid.toRows)
private def box27141_11_gram35_right : Option (Grid 12) := box27141_11_gram35_rightRows.map Grid.ofRows
private theorem box27141_11_gram35_right_eq : splitChild? row27141Orientation.signs box27141_11_gram35_run0 0 0 1 6 (130084915540918) true = box27141_11_gram35_right := by decide +kernel

private def box27141_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram35_left.bind (run row27141Orientation.signs 7 0x5261213032505041546152615061))).map Grid.toRows)
private def box27141_11_gram36_run0 : Option (Grid 12) := box27141_11_gram36_run0Rows.map Grid.ofRows
private theorem box27141_11_gram36_run0_eq : (box27141_11_gram35_left.bind (run row27141Orientation.signs 7 0x5261213032505041546152615061)) = box27141_11_gram36_run0 := by decide +kernel

private theorem box27141_11_gram36_run : box27141_11_gram35_left.bind (run row27141Orientation.signs 7 0x5261213032505041546152615061) = box27141_11_gram36_run0 :=
  box27141_11_gram36_run0_eq

private def box27141_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram36_run0 0 0 4 6 (-59998870336091) false).map Grid.toRows)
private def box27141_11_gram36_left : Option (Grid 12) := box27141_11_gram36_leftRows.map Grid.ofRows
private theorem box27141_11_gram36_left_eq : splitChild? row27141Orientation.signs box27141_11_gram36_run0 0 0 4 6 (-59998870336091) false = box27141_11_gram36_left := by decide +kernel

private def box27141_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram36_run0 0 0 4 6 (-59998870336091) true).map Grid.toRows)
private def box27141_11_gram36_right : Option (Grid 12) := box27141_11_gram36_rightRows.map Grid.ofRows
private theorem box27141_11_gram36_right_eq : splitChild? row27141Orientation.signs box27141_11_gram36_run0 0 0 4 6 (-59998870336091) true = box27141_11_gram36_right := by decide +kernel

private def box27141_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram36_left.bind (run row27141Orientation.signs 32 0x9864863298b184b1b49082a7b1658694b684b084a8638463a263a6535341b490325086408430b065869480949064846354635263904353616341504186313250634063949364546150616041))).map Grid.toRows)
private def box27141_11_gram37_run0 : Option (Grid 12) := box27141_11_gram37_run0Rows.map Grid.ofRows
private theorem box27141_11_gram37_run0_eq : (box27141_11_gram36_left.bind (run row27141Orientation.signs 32 0x9864863298b184b1b49082a7b1658694b684b084a8638463a263a6535341b490325086408430b065869480949064846354635263904353616341504186313250634063949364546150616041)) = box27141_11_gram37_run0 := by decide +kernel

private def box27141_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram37_run0.bind (run row27141Orientation.signs 6 0x9864863298b184b1b49082a7))).map Grid.toRows)
private def box27141_11_gram37_run32 : Option (Grid 12) := box27141_11_gram37_run32Rows.map Grid.ofRows
private theorem box27141_11_gram37_run32_eq : (box27141_11_gram37_run0.bind (run row27141Orientation.signs 6 0x9864863298b184b1b49082a7)) = box27141_11_gram37_run32 := by decide +kernel

private theorem box27141_11_gram37_run : box27141_11_gram36_left.bind (run row27141Orientation.signs 38 0x9864863298b184b1b49082a7b1658694b684b084a8638463a263a6535341b490325086408430b065869480949064846354635263904353616341504186313250634063949364546150616041) = box27141_11_gram37_run32 :=
  run_from_eq row27141Orientation.signs 32 6 0x9864863298b184b1b49082a7b1658694b684b084a8638463a263a6535341b490325086408430b065869480949064846354635263904353616341504186313250634063949364546150616041 box27141_11_gram37_run0_eq (box27141_11_gram37_run32_eq)

def box27141_11_gram37 : Tree 12 := .close 38 0x9864863298b184b1b49082a7b1658694b684b084a8638463a263a6535341b490325086408430b065869480949064846354635263904353616341504186313250634063949364546150616041
private theorem box27141_11_gram37_checked : box27141_11_gram37.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box27141_11_gram37_run (by decide +kernel)

private def box27141_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram36_right.bind (run row27141Orientation.signs 29 0x32a773868694a3648463a263a653763298b186b1534132508640b16586946394a36473648064b654846354635263a65386535361506163416041))).map Grid.toRows)
private def box27141_11_gram38_run0 : Option (Grid 12) := box27141_11_gram38_run0Rows.map Grid.ofRows
private theorem box27141_11_gram38_run0_eq : (box27141_11_gram36_right.bind (run row27141Orientation.signs 29 0x32a773868694a3648463a263a653763298b186b1534132508640b16586946394a36473648064b654846354635263a65386535361506163416041)) = box27141_11_gram38_run0 := by decide +kernel

private theorem box27141_11_gram38_run : box27141_11_gram36_right.bind (run row27141Orientation.signs 29 0x32a773868694a3648463a263a653763298b186b1534132508640b16586946394a36473648064b654846354635263a65386535361506163416041) = box27141_11_gram38_run0 :=
  box27141_11_gram38_run0_eq

def box27141_11_gram38 : Tree 12 := .close 29 0x32a773868694a3648463a263a653763298b186b1534132508640b16586946394a36473648064b654846354635263a65386535361506163416041
private theorem box27141_11_gram38_checked : box27141_11_gram38.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box27141_11_gram38_run (by decide +kernel)

def box27141_11_gram36 : Tree 12 := .split 7 0x5261213032505041546152615061 4 6 (-59998870336091) box27141_11_gram37 box27141_11_gram38
private theorem box27141_11_gram36_checked : box27141_11_gram36.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box27141_11_gram36_run box27141_11_gram36_left_eq box27141_11_gram36_right_eq box27141_11_gram37_checked box27141_11_gram38_checked

private def box27141_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram35_right.bind (run row27141Orientation.signs 11 0x904386b186949364849398b16340b165b69163416041))).map Grid.toRows)
private def box27141_11_gram39_run0 : Option (Grid 12) := box27141_11_gram39_run0Rows.map Grid.ofRows
private theorem box27141_11_gram39_run0_eq : (box27141_11_gram35_right.bind (run row27141Orientation.signs 11 0x904386b186949364849398b16340b165b69163416041)) = box27141_11_gram39_run0 := by decide +kernel

private theorem box27141_11_gram39_run : box27141_11_gram35_right.bind (run row27141Orientation.signs 11 0x904386b186949364849398b16340b165b69163416041) = box27141_11_gram39_run0 :=
  box27141_11_gram39_run0_eq

private def box27141_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram39_run0 0 0 4 6 (-59998870336091) false).map Grid.toRows)
private def box27141_11_gram39_left : Option (Grid 12) := box27141_11_gram39_leftRows.map Grid.ofRows
private theorem box27141_11_gram39_left_eq : splitChild? row27141Orientation.signs box27141_11_gram39_run0 0 0 4 6 (-59998870336091) false = box27141_11_gram39_left := by decide +kernel

private def box27141_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram39_run0 0 0 4 6 (-59998870336091) true).map Grid.toRows)
private def box27141_11_gram39_right : Option (Grid 12) := box27141_11_gram39_rightRows.map Grid.ofRows
private theorem box27141_11_gram39_right_eq : splitChild? row27141Orientation.signs box27141_11_gram39_run0 0 0 4 6 (-59998870336091) true = box27141_11_gram39_right := by decide +kernel

private def box27141_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram39_left.bind (run row27141Orientation.signs 32 0xa263a65363a253a2a3525261532121303210a287216552a3a86382618621321082a7a2872165869452a38463a263a8918261534132a09840a28786948463a263a891826132a098408640a2878694809454a38463a253a891826132509840864086948094a96484635261a651a041863121609840843063a486948094a364a16490648463546150616341604186316340))).map Grid.toRows)
private def box27141_11_gram40_run0 : Option (Grid 12) := box27141_11_gram40_run0Rows.map Grid.ofRows
private theorem box27141_11_gram40_run0_eq : (box27141_11_gram39_left.bind (run row27141Orientation.signs 32 0xa263a65363a253a2a3525261532121303210a287216552a3a86382618621321082a7a2872165869452a38463a263a8918261534132a09840a28786948463a263a891826132a098408640a2878694809454a38463a253a891826132509840864086948094a96484635261a651a041863121609840843063a486948094a364a16490648463546150616341604186316340)) = box27141_11_gram40_run0 := by decide +kernel

private def box27141_11_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram40_run0.bind (run row27141Orientation.signs 32 0xa263a65363a253a2a3525261532121303210a287216552a3a86382618621321082a7a2872165869452a38463a263a8918261534132a09840a28786948463a263a891826132a098408640a28786948094))).map Grid.toRows)
private def box27141_11_gram40_run32 : Option (Grid 12) := box27141_11_gram40_run32Rows.map Grid.ofRows
private theorem box27141_11_gram40_run32_eq : (box27141_11_gram40_run0.bind (run row27141Orientation.signs 32 0xa263a65363a253a2a3525261532121303210a287216552a3a86382618621321082a7a2872165869452a38463a263a8918261534132a09840a28786948463a263a891826132a098408640a28786948094)) = box27141_11_gram40_run32 := by decide +kernel

private def box27141_11_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram40_run32.bind (run row27141Orientation.signs 8 0xa263a65363a253a2a352526153212130))).map Grid.toRows)
private def box27141_11_gram40_run64 : Option (Grid 12) := box27141_11_gram40_run64Rows.map Grid.ofRows
private theorem box27141_11_gram40_run64_eq : (box27141_11_gram40_run32.bind (run row27141Orientation.signs 8 0xa263a65363a253a2a352526153212130)) = box27141_11_gram40_run64 := by decide +kernel

private theorem box27141_11_gram40_run : box27141_11_gram39_left.bind (run row27141Orientation.signs 72 0xa263a65363a253a2a3525261532121303210a287216552a3a86382618621321082a7a2872165869452a38463a263a8918261534132a09840a28786948463a263a891826132a098408640a2878694809454a38463a253a891826132509840864086948094a96484635261a651a041863121609840843063a486948094a364a16490648463546150616341604186316340) = box27141_11_gram40_run64 :=
  run_from_eq row27141Orientation.signs 32 40 0xa263a65363a253a2a3525261532121303210a287216552a3a86382618621321082a7a2872165869452a38463a263a8918261534132a09840a28786948463a263a891826132a098408640a2878694809454a38463a253a891826132509840864086948094a96484635261a651a041863121609840843063a486948094a364a16490648463546150616341604186316340 box27141_11_gram40_run0_eq (run_from_eq row27141Orientation.signs 32 8 0xa263a65363a253a2a3525261532121303210a287216552a3a86382618621321082a7a2872165869452a38463a263a8918261534132a09840a28786948463a263a891826132a098408640a28786948094 box27141_11_gram40_run32_eq (box27141_11_gram40_run64_eq))

def box27141_11_gram40 : Tree 12 := .close 72 0xa263a65363a253a2a3525261532121303210a287216552a3a86382618621321082a7a2872165869452a38463a263a8918261534132a09840a28786948463a263a891826132a098408640a2878694809454a38463a253a891826132509840864086948094a96484635261a651a041863121609840843063a486948094a364a16490648463546150616341604186316340
private theorem box27141_11_gram40_checked : box27141_11_gram40.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box27141_11_gram40_run (by decide +kernel)

private def box27141_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram39_right.bind (run row27141Orientation.signs 9 0x869484638694846386948463634186316340))).map Grid.toRows)
private def box27141_11_gram41_run0 : Option (Grid 12) := box27141_11_gram41_run0Rows.map Grid.ofRows
private theorem box27141_11_gram41_run0_eq : (box27141_11_gram39_right.bind (run row27141Orientation.signs 9 0x869484638694846386948463634186316340)) = box27141_11_gram41_run0 := by decide +kernel

private theorem box27141_11_gram41_run : box27141_11_gram39_right.bind (run row27141Orientation.signs 9 0x869484638694846386948463634186316340) = box27141_11_gram41_run0 :=
  box27141_11_gram41_run0_eq

private def box27141_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram41_run0 0 0 1 6 (135666072575260) false).map Grid.toRows)
private def box27141_11_gram41_left : Option (Grid 12) := box27141_11_gram41_leftRows.map Grid.ofRows
private theorem box27141_11_gram41_left_eq : splitChild? row27141Orientation.signs box27141_11_gram41_run0 0 0 1 6 (135666072575260) false = box27141_11_gram41_left := by decide +kernel

private def box27141_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram41_run0 0 0 1 6 (135666072575260) true).map Grid.toRows)
private def box27141_11_gram41_right : Option (Grid 12) := box27141_11_gram41_rightRows.map Grid.ofRows
private theorem box27141_11_gram41_right_eq : splitChild? row27141Orientation.signs box27141_11_gram41_run0 0 0 1 6 (135666072575260) true = box27141_11_gram41_right := by decide +kernel

private def box27141_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram41_left.bind (run row27141Orientation.signs 21 0xa287a8648463a2638263a653534132508640541086948064846352638653546153615261506163416041))).map Grid.toRows)
private def box27141_11_gram42_run0 : Option (Grid 12) := box27141_11_gram42_run0Rows.map Grid.ofRows
private theorem box27141_11_gram42_run0_eq : (box27141_11_gram41_left.bind (run row27141Orientation.signs 21 0xa287a8648463a2638263a653534132508640541086948064846352638653546153615261506163416041)) = box27141_11_gram42_run0 := by decide +kernel

private theorem box27141_11_gram42_run : box27141_11_gram41_left.bind (run row27141Orientation.signs 21 0xa287a8648463a2638263a653534132508640541086948064846352638653546153615261506163416041) = box27141_11_gram42_run0 :=
  box27141_11_gram42_run0_eq

def box27141_11_gram42 : Tree 12 := .close 21 0xa287a8648463a2638263a653534132508640541086948064846352638653546153615261506163416041
private theorem box27141_11_gram42_checked : box27141_11_gram42.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box27141_11_gram42_run (by decide +kernel)

private def box27141_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram41_right.bind (run row27141Orientation.signs 32 0x521021b882a7b265b165216552a3a863a25363a2b681b281b2618261526186212130321082a7a287216552a3a263826132a0a28786948463a263a891826132509840864086948094a964846398b15261a651a04150412160984086406340b16586948094a364a164916490648463b69154615061634160418631))).map Grid.toRows)
private def box27141_11_gram43_run0 : Option (Grid 12) := box27141_11_gram43_run0Rows.map Grid.ofRows
private theorem box27141_11_gram43_run0_eq : (box27141_11_gram41_right.bind (run row27141Orientation.signs 32 0x521021b882a7b265b165216552a3a863a25363a2b681b281b2618261526186212130321082a7a287216552a3a263826132a0a28786948463a263a891826132509840864086948094a964846398b15261a651a04150412160984086406340b16586948094a364a164916490648463b69154615061634160418631)) = box27141_11_gram43_run0 := by decide +kernel

private def box27141_11_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram43_run0.bind (run row27141Orientation.signs 29 0x521021b882a7b265b165216552a3a863a25363a2b681b281b2618261526186212130321082a7a287216552a3a263826132a0a28786948463a263))).map Grid.toRows)
private def box27141_11_gram43_run32 : Option (Grid 12) := box27141_11_gram43_run32Rows.map Grid.ofRows
private theorem box27141_11_gram43_run32_eq : (box27141_11_gram43_run0.bind (run row27141Orientation.signs 29 0x521021b882a7b265b165216552a3a863a25363a2b681b281b2618261526186212130321082a7a287216552a3a263826132a0a28786948463a263)) = box27141_11_gram43_run32 := by decide +kernel

private theorem box27141_11_gram43_run : box27141_11_gram41_right.bind (run row27141Orientation.signs 61 0x521021b882a7b265b165216552a3a863a25363a2b681b281b2618261526186212130321082a7a287216552a3a263826132a0a28786948463a263a891826132509840864086948094a964846398b15261a651a04150412160984086406340b16586948094a364a164916490648463b69154615061634160418631) = box27141_11_gram43_run32 :=
  run_from_eq row27141Orientation.signs 32 29 0x521021b882a7b265b165216552a3a863a25363a2b681b281b2618261526186212130321082a7a287216552a3a263826132a0a28786948463a263a891826132509840864086948094a964846398b15261a651a04150412160984086406340b16586948094a364a164916490648463b69154615061634160418631 box27141_11_gram43_run0_eq (box27141_11_gram43_run32_eq)

def box27141_11_gram43 : Tree 12 := .close 61 0x521021b882a7b265b165216552a3a863a25363a2b681b281b2618261526186212130321082a7a287216552a3a263826132a0a28786948463a263a891826132509840864086948094a964846398b15261a651a04150412160984086406340b16586948094a364a164916490648463b69154615061634160418631
private theorem box27141_11_gram43_checked : box27141_11_gram43.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box27141_11_gram43_run (by decide +kernel)

def box27141_11_gram41 : Tree 12 := .split 9 0x869484638694846386948463634186316340 1 6 (135666072575260) box27141_11_gram42 box27141_11_gram43
private theorem box27141_11_gram41_checked : box27141_11_gram41.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram39_right = true :=
  Tree.checkToFrom_split_eq box27141_11_gram41_run box27141_11_gram41_left_eq box27141_11_gram41_right_eq box27141_11_gram42_checked box27141_11_gram43_checked

def box27141_11_gram39 : Tree 12 := .split 11 0x904386b186949364849398b16340b165b69163416041 4 6 (-59998870336091) box27141_11_gram40 box27141_11_gram41
private theorem box27141_11_gram39_checked : box27141_11_gram39.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box27141_11_gram39_run box27141_11_gram39_left_eq box27141_11_gram39_right_eq box27141_11_gram40_checked box27141_11_gram41_checked

def box27141_11_gram35 : Tree 12 := .split 4 0x213093a46394a964 1 6 (130084915540918) box27141_11_gram36 box27141_11_gram39
private theorem box27141_11_gram35_checked : box27141_11_gram35.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box27141_11_gram35_run box27141_11_gram35_left_eq box27141_11_gram35_right_eq box27141_11_gram36_checked box27141_11_gram39_checked

def box27141_11_gram27 : Tree 12 := .split 0 0x0 4 6 (-66899450322289) box27141_11_gram28 box27141_11_gram35
private theorem box27141_11_gram27_checked : box27141_11_gram27.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box27141_11_gram27_run box27141_11_gram27_left_eq box27141_11_gram27_right_eq box27141_11_gram28_checked box27141_11_gram35_checked

private def box27141_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram26_right.bind (run row27141Orientation.signs 32 0x869484638694846386948463869484a376a2a8913250a2635263a65398b1a04150418631325063406310b16570a4a364a164a0645043b69154615261506163416041))).map Grid.toRows)
private def box27141_11_gram44_run0 : Option (Grid 12) := box27141_11_gram44_run0Rows.map Grid.ofRows
private theorem box27141_11_gram44_run0_eq : (box27141_11_gram26_right.bind (run row27141Orientation.signs 32 0x869484638694846386948463869484a376a2a8913250a2635263a65398b1a04150418631325063406310b16570a4a364a164a0645043b69154615261506163416041)) = box27141_11_gram44_run0 := by decide +kernel

private def box27141_11_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram44_run0.bind (run row27141Orientation.signs 1 0x8694))).map Grid.toRows)
private def box27141_11_gram44_run32 : Option (Grid 12) := box27141_11_gram44_run32Rows.map Grid.ofRows
private theorem box27141_11_gram44_run32_eq : (box27141_11_gram44_run0.bind (run row27141Orientation.signs 1 0x8694)) = box27141_11_gram44_run32 := by decide +kernel

private theorem box27141_11_gram44_run : box27141_11_gram26_right.bind (run row27141Orientation.signs 33 0x869484638694846386948463869484a376a2a8913250a2635263a65398b1a04150418631325063406310b16570a4a364a164a0645043b69154615261506163416041) = box27141_11_gram44_run32 :=
  run_from_eq row27141Orientation.signs 32 1 0x869484638694846386948463869484a376a2a8913250a2635263a65398b1a04150418631325063406310b16570a4a364a164a0645043b69154615261506163416041 box27141_11_gram44_run0_eq (box27141_11_gram44_run32_eq)

private def box27141_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram44_run32 0 0 4 6 (-66899450322289) false).map Grid.toRows)
private def box27141_11_gram44_left : Option (Grid 12) := box27141_11_gram44_leftRows.map Grid.ofRows
private theorem box27141_11_gram44_left_eq : splitChild? row27141Orientation.signs box27141_11_gram44_run32 0 0 4 6 (-66899450322289) false = box27141_11_gram44_left := by decide +kernel

private def box27141_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram44_run32 0 0 4 6 (-66899450322289) true).map Grid.toRows)
private def box27141_11_gram44_right : Option (Grid 12) := box27141_11_gram44_rightRows.map Grid.ofRows
private theorem box27141_11_gram44_right_eq : splitChild? row27141Orientation.signs box27141_11_gram44_run32 0 0 4 6 (-66899450322289) true = box27141_11_gram44_right := by decide +kernel

private def box27141_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram44_left.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_11_gram45_run0 : Option (Grid 12) := box27141_11_gram45_run0Rows.map Grid.ofRows
private theorem box27141_11_gram45_run0_eq : (box27141_11_gram44_left.bind (run row27141Orientation.signs 1 0x6041)) = box27141_11_gram45_run0 := by decide +kernel

private theorem box27141_11_gram45_run : box27141_11_gram44_left.bind (run row27141Orientation.signs 1 0x6041) = box27141_11_gram45_run0 :=
  box27141_11_gram45_run0_eq

def box27141_11_gram45 : Tree 12 := .close 1 0x6041
private theorem box27141_11_gram45_checked : box27141_11_gram45.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram44_left = true :=
  Tree.checkToFrom_close_eq box27141_11_gram45_run (by decide +kernel)

private def box27141_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram44_right.bind (run row27141Orientation.signs 32 0xa083a073807370437062763274a032a080a9a08774a673a674867386a87670a486948094a273a8638463746386727062763282a7a28774a673a67386869484637632a8918261864073868694846376328640734070a48694809490648463a263a6537062763298b18640734090a48694a964a3649164806484637062634186316340))).map Grid.toRows)
private def box27141_11_gram46_run0 : Option (Grid 12) := box27141_11_gram46_run0Rows.map Grid.ofRows
private theorem box27141_11_gram46_run0_eq : (box27141_11_gram44_right.bind (run row27141Orientation.signs 32 0xa083a073807370437062763274a032a080a9a08774a673a674867386a87670a486948094a273a8638463746386727062763282a7a28774a673a67386869484637632a8918261864073868694846376328640734070a48694809490648463a263a6537062763298b18640734090a48694a964a3649164806484637062634186316340)) = box27141_11_gram46_run0 := by decide +kernel

private def box27141_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram46_run0.bind (run row27141Orientation.signs 32 0xa083a073807370437062763274a032a080a9a08774a673a674867386a87670a486948094a273a8638463746386727062763282a7a28774a673a67386869484637632))).map Grid.toRows)
private def box27141_11_gram46_run32 : Option (Grid 12) := box27141_11_gram46_run32Rows.map Grid.ofRows
private theorem box27141_11_gram46_run32_eq : (box27141_11_gram46_run0.bind (run row27141Orientation.signs 32 0xa083a073807370437062763274a032a080a9a08774a673a674867386a87670a486948094a273a8638463746386727062763282a7a28774a673a67386869484637632)) = box27141_11_gram46_run32 := by decide +kernel

private def box27141_11_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram46_run32.bind (run row27141Orientation.signs 1 0xa083))).map Grid.toRows)
private def box27141_11_gram46_run64 : Option (Grid 12) := box27141_11_gram46_run64Rows.map Grid.ofRows
private theorem box27141_11_gram46_run64_eq : (box27141_11_gram46_run32.bind (run row27141Orientation.signs 1 0xa083)) = box27141_11_gram46_run64 := by decide +kernel

private theorem box27141_11_gram46_run : box27141_11_gram44_right.bind (run row27141Orientation.signs 65 0xa083a073807370437062763274a032a080a9a08774a673a674867386a87670a486948094a273a8638463746386727062763282a7a28774a673a67386869484637632a8918261864073868694846376328640734070a48694809490648463a263a6537062763298b18640734090a48694a964a3649164806484637062634186316340) = box27141_11_gram46_run64 :=
  run_from_eq row27141Orientation.signs 32 33 0xa083a073807370437062763274a032a080a9a08774a673a674867386a87670a486948094a273a8638463746386727062763282a7a28774a673a67386869484637632a8918261864073868694846376328640734070a48694809490648463a263a6537062763298b18640734090a48694a964a3649164806484637062634186316340 box27141_11_gram46_run0_eq (run_from_eq row27141Orientation.signs 32 1 0xa083a073807370437062763274a032a080a9a08774a673a674867386a87670a486948094a273a8638463746386727062763282a7a28774a673a67386869484637632 box27141_11_gram46_run32_eq (box27141_11_gram46_run64_eq))

def box27141_11_gram46 : Tree 12 := .close 65 0xa083a073807370437062763274a032a080a9a08774a673a674867386a87670a486948094a273a8638463746386727062763282a7a28774a673a67386869484637632a8918261864073868694846376328640734070a48694809490648463a263a6537062763298b18640734090a48694a964a3649164806484637062634186316340
private theorem box27141_11_gram46_checked : box27141_11_gram46.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box27141_11_gram46_run (by decide +kernel)

def box27141_11_gram44 : Tree 12 := .split 33 0x869484638694846386948463869484a376a2a8913250a2635263a65398b1a04150418631325063406310b16570a4a364a164a0645043b69154615261506163416041 4 6 (-66899450322289) box27141_11_gram45 box27141_11_gram46
private theorem box27141_11_gram44_checked : box27141_11_gram44.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram26_right = true :=
  Tree.checkToFrom_split_eq box27141_11_gram44_run box27141_11_gram44_left_eq box27141_11_gram44_right_eq box27141_11_gram45_checked box27141_11_gram46_checked

def box27141_11_gram26 : Tree 12 := .split 4 0x74a693a463a4a964 1 6 (141247229609602) box27141_11_gram27 box27141_11_gram44
theorem box27141_11_gram26_checked : box27141_11_gram26.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram25_left = true :=
  Tree.checkToFrom_split_eq box27141_11_gram26_run box27141_11_gram26_left_eq box27141_11_gram26_right_eq box27141_11_gram27_checked box27141_11_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
