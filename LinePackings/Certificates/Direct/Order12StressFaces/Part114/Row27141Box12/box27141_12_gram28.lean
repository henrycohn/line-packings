module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box12.Bounds

/-! # Gram checks for row 27141 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram27_left.bind (run row27141Orientation.signs 3 0x93a463a4a964))).map Grid.toRows)
private def box27141_12_gram28_run0 : Option (Grid 12) := box27141_12_gram28_run0Rows.map Grid.ofRows
private theorem box27141_12_gram28_run0_eq : (box27141_12_gram27_left.bind (run row27141Orientation.signs 3 0x93a463a4a964)) = box27141_12_gram28_run0 := by decide +kernel

private theorem box27141_12_gram28_run : box27141_12_gram27_left.bind (run row27141Orientation.signs 3 0x93a463a4a964) = box27141_12_gram28_run0 :=
  box27141_12_gram28_run0_eq

private def box27141_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram28_run0 0 0 1 6 (141863825270063) false).map Grid.toRows)
private def box27141_12_gram28_left : Option (Grid 12) := box27141_12_gram28_leftRows.map Grid.ofRows
private theorem box27141_12_gram28_left_eq : splitChild? row27141Orientation.signs box27141_12_gram28_run0 0 0 1 6 (141863825270063) false = box27141_12_gram28_left := by decide +kernel

private def box27141_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram28_run0 0 0 1 6 (141863825270063) true).map Grid.toRows)
private def box27141_12_gram28_right : Option (Grid 12) := box27141_12_gram28_rightRows.map Grid.ofRows
private theorem box27141_12_gram28_right_eq : splitChild? row27141Orientation.signs box27141_12_gram28_run0 0 0 1 6 (141863825270063) true = box27141_12_gram28_right := by decide +kernel

private theorem box27141_12_gram29_run : box27141_12_gram28_left.bind (run row27141Orientation.signs 0 0x0) = box27141_12_gram28_left :=
  run_from_zero row27141Orientation.signs 0 box27141_12_gram28_left

private def box27141_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram28_left 0 0 4 6 (-67484119685929) false).map Grid.toRows)
private def box27141_12_gram29_left : Option (Grid 12) := box27141_12_gram29_leftRows.map Grid.ofRows
private theorem box27141_12_gram29_left_eq : splitChild? row27141Orientation.signs box27141_12_gram28_left 0 0 4 6 (-67484119685929) false = box27141_12_gram29_left := by decide +kernel

private def box27141_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram28_left 0 0 4 6 (-67484119685929) true).map Grid.toRows)
private def box27141_12_gram29_right : Option (Grid 12) := box27141_12_gram29_rightRows.map Grid.ofRows
private theorem box27141_12_gram29_right_eq : splitChild? row27141Orientation.signs box27141_12_gram28_left 0 0 4 6 (-67484119685929) true = box27141_12_gram29_right := by decide +kernel

private def box27141_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram29_left.bind (run row27141Orientation.signs 16 0x86948463b06586948463504154a38493863193a463a490a46394a96454616041))).map Grid.toRows)
private def box27141_12_gram30_run0 : Option (Grid 12) := box27141_12_gram30_run0Rows.map Grid.ofRows
private theorem box27141_12_gram30_run0_eq : (box27141_12_gram29_left.bind (run row27141Orientation.signs 16 0x86948463b06586948463504154a38493863193a463a490a46394a96454616041)) = box27141_12_gram30_run0 := by decide +kernel

private theorem box27141_12_gram30_run : box27141_12_gram29_left.bind (run row27141Orientation.signs 16 0x86948463b06586948463504154a38493863193a463a490a46394a96454616041) = box27141_12_gram30_run0 :=
  box27141_12_gram30_run0_eq

private def box27141_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram30_run0 0 0 1 6 (130742704493633) false).map Grid.toRows)
private def box27141_12_gram30_left : Option (Grid 12) := box27141_12_gram30_leftRows.map Grid.ofRows
private theorem box27141_12_gram30_left_eq : splitChild? row27141Orientation.signs box27141_12_gram30_run0 0 0 1 6 (130742704493633) false = box27141_12_gram30_left := by decide +kernel

private def box27141_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram30_run0 0 0 1 6 (130742704493633) true).map Grid.toRows)
private def box27141_12_gram30_right : Option (Grid 12) := box27141_12_gram30_rightRows.map Grid.ofRows
private theorem box27141_12_gram30_right_eq : splitChild? row27141Orientation.signs box27141_12_gram30_run0 0 0 1 6 (130742704493633) true = box27141_12_gram30_right := by decide +kernel

private def box27141_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram30_left.bind (run row27141Orientation.signs 2 0xb0618631))).map Grid.toRows)
private def box27141_12_gram31_run0 : Option (Grid 12) := box27141_12_gram31_run0Rows.map Grid.ofRows
private theorem box27141_12_gram31_run0_eq : (box27141_12_gram30_left.bind (run row27141Orientation.signs 2 0xb0618631)) = box27141_12_gram31_run0 := by decide +kernel

private theorem box27141_12_gram31_run : box27141_12_gram30_left.bind (run row27141Orientation.signs 2 0xb0618631) = box27141_12_gram31_run0 :=
  box27141_12_gram31_run0_eq

private def box27141_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram31_run0 0 0 4 6 (-74300112719508) false).map Grid.toRows)
private def box27141_12_gram31_left : Option (Grid 12) := box27141_12_gram31_leftRows.map Grid.ofRows
private theorem box27141_12_gram31_left_eq : splitChild? row27141Orientation.signs box27141_12_gram31_run0 0 0 4 6 (-74300112719508) false = box27141_12_gram31_left := by decide +kernel

private def box27141_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram31_run0 0 0 4 6 (-74300112719508) true).map Grid.toRows)
private def box27141_12_gram31_right : Option (Grid 12) := box27141_12_gram31_rightRows.map Grid.ofRows
private theorem box27141_12_gram31_right_eq : splitChild? row27141Orientation.signs box27141_12_gram31_run0 0 0 4 6 (-74300112719508) true = box27141_12_gram31_right := by decide +kernel

private def box27141_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram31_left.bind (run row27141Orientation.signs 32 0x1065506450a360a2a062a287a86382615341862182a78694a8638463a26398b1862132a082a7a287b165a263a891b691826132a0a287869454a38463a2539143a891826153413250984086948094a96493649064846352615061a651a04150418631216063a460a48694a364a1648463546163416041))).map Grid.toRows)
private def box27141_12_gram32_run0 : Option (Grid 12) := box27141_12_gram32_run0Rows.map Grid.ofRows
private theorem box27141_12_gram32_run0_eq : (box27141_12_gram31_left.bind (run row27141Orientation.signs 32 0x1065506450a360a2a062a287a86382615341862182a78694a8638463a26398b1862132a082a7a287b165a263a891b691826132a0a287869454a38463a2539143a891826153413250984086948094a96493649064846352615061a651a04150418631216063a460a48694a364a1648463546163416041)) = box27141_12_gram32_run0 := by decide +kernel

private def box27141_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram32_run0.bind (run row27141Orientation.signs 27 0x1065506450a360a2a062a287a86382615341862182a78694a8638463a26398b1862132a082a7a287b165a263a891b691826132a0a287))).map Grid.toRows)
private def box27141_12_gram32_run32 : Option (Grid 12) := box27141_12_gram32_run32Rows.map Grid.ofRows
private theorem box27141_12_gram32_run32_eq : (box27141_12_gram32_run0.bind (run row27141Orientation.signs 27 0x1065506450a360a2a062a287a86382615341862182a78694a8638463a26398b1862132a082a7a287b165a263a891b691826132a0a287)) = box27141_12_gram32_run32 := by decide +kernel

private theorem box27141_12_gram32_run : box27141_12_gram31_left.bind (run row27141Orientation.signs 59 0x1065506450a360a2a062a287a86382615341862182a78694a8638463a26398b1862132a082a7a287b165a263a891b691826132a0a287869454a38463a2539143a891826153413250984086948094a96493649064846352615061a651a04150418631216063a460a48694a364a1648463546163416041) = box27141_12_gram32_run32 :=
  run_from_eq row27141Orientation.signs 32 27 0x1065506450a360a2a062a287a86382615341862182a78694a8638463a26398b1862132a082a7a287b165a263a891b691826132a0a287869454a38463a2539143a891826153413250984086948094a96493649064846352615061a651a04150418631216063a460a48694a364a1648463546163416041 box27141_12_gram32_run0_eq (box27141_12_gram32_run32_eq)

def box27141_12_gram32 : Tree 12 := .close 59 0x1065506450a360a2a062a287a86382615341862182a78694a8638463a26398b1862132a082a7a287b165a263a891b691826132a0a287869454a38463a2539143a891826153413250984086948094a96493649064846352615061a651a04150418631216063a460a48694a364a1648463546163416041
private theorem box27141_12_gram32_checked : box27141_12_gram32.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box27141_12_gram32_run (by decide +kernel)

private def box27141_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram31_right.bind (run row27141Orientation.signs 12 0x869484638694809484639843b09186946394936490648463))).map Grid.toRows)
private def box27141_12_gram33_run0 : Option (Grid 12) := box27141_12_gram33_run0Rows.map Grid.ofRows
private theorem box27141_12_gram33_run0_eq : (box27141_12_gram31_right.bind (run row27141Orientation.signs 12 0x869484638694809484639843b09186946394936490648463)) = box27141_12_gram33_run0 := by decide +kernel

private theorem box27141_12_gram33_run : box27141_12_gram31_right.bind (run row27141Orientation.signs 12 0x869484638694809484639843b09186946394936490648463) = box27141_12_gram33_run0 :=
  box27141_12_gram33_run0_eq

private def box27141_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram33_run0 0 0 1 6 (125182144105418) false).map Grid.toRows)
private def box27141_12_gram33_left : Option (Grid 12) := box27141_12_gram33_leftRows.map Grid.ofRows
private theorem box27141_12_gram33_left_eq : splitChild? row27141Orientation.signs box27141_12_gram33_run0 0 0 1 6 (125182144105418) false = box27141_12_gram33_left := by decide +kernel

private def box27141_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram33_run0 0 0 1 6 (125182144105418) true).map Grid.toRows)
private def box27141_12_gram33_right : Option (Grid 12) := box27141_12_gram33_rightRows.map Grid.ofRows
private theorem box27141_12_gram33_right_eq : splitChild? row27141Orientation.signs box27141_12_gram33_run0 0 0 1 6 (125182144105418) true = box27141_12_gram33_right := by decide +kernel

private def box27141_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram33_left.bind (run row27141Orientation.signs 32 0x826182a72165869452a3a8638463a26398b1216032508640a287b165b6848064a8638463526382615261506160418631b490869490648463a6536043536163412160))).map Grid.toRows)
private def box27141_12_gram34_run0 : Option (Grid 12) := box27141_12_gram34_run0Rows.map Grid.ofRows
private theorem box27141_12_gram34_run0_eq : (box27141_12_gram33_left.bind (run row27141Orientation.signs 32 0x826182a72165869452a3a8638463a26398b1216032508640a287b165b6848064a8638463526382615261506160418631b490869490648463a6536043536163412160)) = box27141_12_gram34_run0 := by decide +kernel

private def box27141_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram34_run0.bind (run row27141Orientation.signs 1 0x8261))).map Grid.toRows)
private def box27141_12_gram34_run32 : Option (Grid 12) := box27141_12_gram34_run32Rows.map Grid.ofRows
private theorem box27141_12_gram34_run32_eq : (box27141_12_gram34_run0.bind (run row27141Orientation.signs 1 0x8261)) = box27141_12_gram34_run32 := by decide +kernel

private theorem box27141_12_gram34_run : box27141_12_gram33_left.bind (run row27141Orientation.signs 33 0x826182a72165869452a3a8638463a26398b1216032508640a287b165b6848064a8638463526382615261506160418631b490869490648463a6536043536163412160) = box27141_12_gram34_run32 :=
  run_from_eq row27141Orientation.signs 32 1 0x826182a72165869452a3a8638463a26398b1216032508640a287b165b6848064a8638463526382615261506160418631b490869490648463a6536043536163412160 box27141_12_gram34_run0_eq (box27141_12_gram34_run32_eq)

def box27141_12_gram34 : Tree 12 := .close 33 0x826182a72165869452a3a8638463a26398b1216032508640a287b165b6848064a8638463526382615261506160418631b490869490648463a6536043536163412160
private theorem box27141_12_gram34_checked : box27141_12_gram34.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box27141_12_gram34_run (by decide +kernel)

private def box27141_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram33_right.bind (run row27141Orientation.signs 32 0x60526042526142615061602142a02130612052103210a28742a6216552a3a263a0628261534132a0a287869454a38463a253a861826153413250869454a3846398b15261a651a041504121608640b1658694a364a1648463b691546153615061634160418631))).map Grid.toRows)
private def box27141_12_gram35_run0 : Option (Grid 12) := box27141_12_gram35_run0Rows.map Grid.ofRows
private theorem box27141_12_gram35_run0_eq : (box27141_12_gram33_right.bind (run row27141Orientation.signs 32 0x60526042526142615061602142a02130612052103210a28742a6216552a3a263a0628261534132a0a287869454a38463a253a861826153413250869454a3846398b15261a651a041504121608640b1658694a364a1648463b691546153615061634160418631)) = box27141_12_gram35_run0 := by decide +kernel

private def box27141_12_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram35_run0.bind (run row27141Orientation.signs 19 0x60526042526142615061602142a02130612052103210a28742a6216552a3a263a06282615341))).map Grid.toRows)
private def box27141_12_gram35_run32 : Option (Grid 12) := box27141_12_gram35_run32Rows.map Grid.ofRows
private theorem box27141_12_gram35_run32_eq : (box27141_12_gram35_run0.bind (run row27141Orientation.signs 19 0x60526042526142615061602142a02130612052103210a28742a6216552a3a263a06282615341)) = box27141_12_gram35_run32 := by decide +kernel

private theorem box27141_12_gram35_run : box27141_12_gram33_right.bind (run row27141Orientation.signs 51 0x60526042526142615061602142a02130612052103210a28742a6216552a3a263a0628261534132a0a287869454a38463a253a861826153413250869454a3846398b15261a651a041504121608640b1658694a364a1648463b691546153615061634160418631) = box27141_12_gram35_run32 :=
  run_from_eq row27141Orientation.signs 32 19 0x60526042526142615061602142a02130612052103210a28742a6216552a3a263a0628261534132a0a287869454a38463a253a861826153413250869454a3846398b15261a651a041504121608640b1658694a364a1648463b691546153615061634160418631 box27141_12_gram35_run0_eq (box27141_12_gram35_run32_eq)

def box27141_12_gram35 : Tree 12 := .close 51 0x60526042526142615061602142a02130612052103210a28742a6216552a3a263a0628261534132a0a287869454a38463a253a861826153413250869454a3846398b15261a651a041504121608640b1658694a364a1648463b691546153615061634160418631
private theorem box27141_12_gram35_checked : box27141_12_gram35.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box27141_12_gram35_run (by decide +kernel)

def box27141_12_gram33 : Tree 12 := .split 12 0x869484638694809484639843b09186946394936490648463 1 6 (125182144105418) box27141_12_gram34 box27141_12_gram35
private theorem box27141_12_gram33_checked : box27141_12_gram33.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box27141_12_gram33_run box27141_12_gram33_left_eq box27141_12_gram33_right_eq box27141_12_gram34_checked box27141_12_gram35_checked

def box27141_12_gram31 : Tree 12 := .split 2 0xb0618631 4 6 (-74300112719508) box27141_12_gram32 box27141_12_gram33
private theorem box27141_12_gram31_checked : box27141_12_gram31.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box27141_12_gram31_run box27141_12_gram31_left_eq box27141_12_gram31_right_eq box27141_12_gram32_checked box27141_12_gram33_checked

private def box27141_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram30_right.bind (run row27141Orientation.signs 32 0xa287a29692868694a9649264a8638463a6539281826153418621425082a7869454a3a8638463a263a65398b15261423121603250b1658694a364916484635043b6915461536152615061634160418631))).map Grid.toRows)
private def box27141_12_gram36_run0 : Option (Grid 12) := box27141_12_gram36_run0Rows.map Grid.ofRows
private theorem box27141_12_gram36_run0_eq : (box27141_12_gram30_right.bind (run row27141Orientation.signs 32 0xa287a29692868694a9649264a8638463a6539281826153418621425082a7869454a3a8638463a263a65398b15261423121603250b1658694a364916484635043b6915461536152615061634160418631)) = box27141_12_gram36_run0 := by decide +kernel

private def box27141_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram36_run0.bind (run row27141Orientation.signs 8 0xa287a29692868694a9649264a8638463))).map Grid.toRows)
private def box27141_12_gram36_run32 : Option (Grid 12) := box27141_12_gram36_run32Rows.map Grid.ofRows
private theorem box27141_12_gram36_run32_eq : (box27141_12_gram36_run0.bind (run row27141Orientation.signs 8 0xa287a29692868694a9649264a8638463)) = box27141_12_gram36_run32 := by decide +kernel

private theorem box27141_12_gram36_run : box27141_12_gram30_right.bind (run row27141Orientation.signs 40 0xa287a29692868694a9649264a8638463a6539281826153418621425082a7869454a3a8638463a263a65398b15261423121603250b1658694a364916484635043b6915461536152615061634160418631) = box27141_12_gram36_run32 :=
  run_from_eq row27141Orientation.signs 32 8 0xa287a29692868694a9649264a8638463a6539281826153418621425082a7869454a3a8638463a263a65398b15261423121603250b1658694a364916484635043b6915461536152615061634160418631 box27141_12_gram36_run0_eq (box27141_12_gram36_run32_eq)

def box27141_12_gram36 : Tree 12 := .close 40 0xa287a29692868694a9649264a8638463a6539281826153418621425082a7869454a3a8638463a263a65398b15261423121603250b1658694a364916484635043b6915461536152615061634160418631
private theorem box27141_12_gram36_checked : box27141_12_gram36.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box27141_12_gram36_run (by decide +kernel)

def box27141_12_gram30 : Tree 12 := .split 16 0x86948463b06586948463504154a38493863193a463a490a46394a96454616041 1 6 (130742704493633) box27141_12_gram31 box27141_12_gram36
private theorem box27141_12_gram30_checked : box27141_12_gram30.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box27141_12_gram30_run box27141_12_gram30_left_eq box27141_12_gram30_right_eq box27141_12_gram31_checked box27141_12_gram36_checked

private def box27141_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram29_right.bind (run row27141Orientation.signs 4 0x213093a46394a964))).map Grid.toRows)
private def box27141_12_gram37_run0 : Option (Grid 12) := box27141_12_gram37_run0Rows.map Grid.ofRows
private theorem box27141_12_gram37_run0_eq : (box27141_12_gram29_right.bind (run row27141Orientation.signs 4 0x213093a46394a964)) = box27141_12_gram37_run0 := by decide +kernel

private theorem box27141_12_gram37_run : box27141_12_gram29_right.bind (run row27141Orientation.signs 4 0x213093a46394a964) = box27141_12_gram37_run0 :=
  box27141_12_gram37_run0_eq

private def box27141_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram37_run0 0 0 1 6 (130742704493633) false).map Grid.toRows)
private def box27141_12_gram37_left : Option (Grid 12) := box27141_12_gram37_leftRows.map Grid.ofRows
private theorem box27141_12_gram37_left_eq : splitChild? row27141Orientation.signs box27141_12_gram37_run0 0 0 1 6 (130742704493633) false = box27141_12_gram37_left := by decide +kernel

private def box27141_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram37_run0 0 0 1 6 (130742704493633) true).map Grid.toRows)
private def box27141_12_gram37_right : Option (Grid 12) := box27141_12_gram37_rightRows.map Grid.ofRows
private theorem box27141_12_gram37_right_eq : splitChild? row27141Orientation.signs box27141_12_gram37_run0 0 0 1 6 (130742704493633) true = box27141_12_gram37_right := by decide +kernel

private def box27141_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram37_left.bind (run row27141Orientation.signs 7 0x5261213032505041546152615061))).map Grid.toRows)
private def box27141_12_gram38_run0 : Option (Grid 12) := box27141_12_gram38_run0Rows.map Grid.ofRows
private theorem box27141_12_gram38_run0_eq : (box27141_12_gram37_left.bind (run row27141Orientation.signs 7 0x5261213032505041546152615061)) = box27141_12_gram38_run0 := by decide +kernel

private theorem box27141_12_gram38_run : box27141_12_gram37_left.bind (run row27141Orientation.signs 7 0x5261213032505041546152615061) = box27141_12_gram38_run0 :=
  box27141_12_gram38_run0_eq

private def box27141_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram38_run0 0 0 4 6 (-60668126652351) false).map Grid.toRows)
private def box27141_12_gram38_left : Option (Grid 12) := box27141_12_gram38_leftRows.map Grid.ofRows
private theorem box27141_12_gram38_left_eq : splitChild? row27141Orientation.signs box27141_12_gram38_run0 0 0 4 6 (-60668126652351) false = box27141_12_gram38_left := by decide +kernel

private def box27141_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram38_run0 0 0 4 6 (-60668126652351) true).map Grid.toRows)
private def box27141_12_gram38_right : Option (Grid 12) := box27141_12_gram38_rightRows.map Grid.ofRows
private theorem box27141_12_gram38_right_eq : splitChild? row27141Orientation.signs box27141_12_gram38_run0 0 0 4 6 (-60668126652351) true = box27141_12_gram38_right := by decide +kernel

private def box27141_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram38_left.bind (run row27141Orientation.signs 32 0xa065609490849064806450a3a67360a2a062763298b132a0a098a2877386a876a6b5b16586946094b68491849084a8638463763298b1b4818261ba90b4903250984086407386b16586948094b684b084a964a0648463a2635263763298b1b091b4903250864073a6b165869480946094b684b0849064846376a25261b061506160418631b4902160b065869490648463a2635263a6538653904360435361634184a9b49663a490a46394a964a364))).map Grid.toRows)
private def box27141_12_gram39_run0 : Option (Grid 12) := box27141_12_gram39_run0Rows.map Grid.ofRows
private theorem box27141_12_gram39_run0_eq : (box27141_12_gram38_left.bind (run row27141Orientation.signs 32 0xa065609490849064806450a3a67360a2a062763298b132a0a098a2877386a876a6b5b16586946094b68491849084a8638463763298b1b4818261ba90b4903250984086407386b16586948094b684b084a964a0648463a2635263763298b1b091b4903250864073a6b165869480946094b684b0849064846376a25261b061506160418631b4902160b065869490648463a2635263a6538653904360435361634184a9b49663a490a46394a964a364)) = box27141_12_gram39_run0 := by decide +kernel

private def box27141_12_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram39_run0.bind (run row27141Orientation.signs 32 0xa065609490849064806450a3a67360a2a062763298b132a0a098a2877386a876a6b5b16586946094b68491849084a8638463763298b1b4818261ba90b4903250984086407386b16586948094b684b084a964a0648463a2635263763298b1b091b4903250864073a6b16586948094))).map Grid.toRows)
private def box27141_12_gram39_run32 : Option (Grid 12) := box27141_12_gram39_run32Rows.map Grid.ofRows
private theorem box27141_12_gram39_run32_eq : (box27141_12_gram39_run0.bind (run row27141Orientation.signs 32 0xa065609490849064806450a3a67360a2a062763298b132a0a098a2877386a876a6b5b16586946094b68491849084a8638463763298b1b4818261ba90b4903250984086407386b16586948094b684b084a964a0648463a2635263763298b1b091b4903250864073a6b16586948094)) = box27141_12_gram39_run32 := by decide +kernel

private def box27141_12_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram39_run32.bind (run row27141Orientation.signs 23 0xa065609490849064806450a3a67360a2a062763298b132a0a098a2877386a876a6b5b16586946094b68491849084))).map Grid.toRows)
private def box27141_12_gram39_run64 : Option (Grid 12) := box27141_12_gram39_run64Rows.map Grid.ofRows
private theorem box27141_12_gram39_run64_eq : (box27141_12_gram39_run32.bind (run row27141Orientation.signs 23 0xa065609490849064806450a3a67360a2a062763298b132a0a098a2877386a876a6b5b16586946094b68491849084)) = box27141_12_gram39_run64 := by decide +kernel

private theorem box27141_12_gram39_run : box27141_12_gram38_left.bind (run row27141Orientation.signs 87 0xa065609490849064806450a3a67360a2a062763298b132a0a098a2877386a876a6b5b16586946094b68491849084a8638463763298b1b4818261ba90b4903250984086407386b16586948094b684b084a964a0648463a2635263763298b1b091b4903250864073a6b165869480946094b684b0849064846376a25261b061506160418631b4902160b065869490648463a2635263a6538653904360435361634184a9b49663a490a46394a964a364) = box27141_12_gram39_run64 :=
  run_from_eq row27141Orientation.signs 32 55 0xa065609490849064806450a3a67360a2a062763298b132a0a098a2877386a876a6b5b16586946094b68491849084a8638463763298b1b4818261ba90b4903250984086407386b16586948094b684b084a964a0648463a2635263763298b1b091b4903250864073a6b165869480946094b684b0849064846376a25261b061506160418631b4902160b065869490648463a2635263a6538653904360435361634184a9b49663a490a46394a964a364 box27141_12_gram39_run0_eq (run_from_eq row27141Orientation.signs 32 23 0xa065609490849064806450a3a67360a2a062763298b132a0a098a2877386a876a6b5b16586946094b68491849084a8638463763298b1b4818261ba90b4903250984086407386b16586948094b684b084a964a0648463a2635263763298b1b091b4903250864073a6b16586948094 box27141_12_gram39_run32_eq (box27141_12_gram39_run64_eq))

def box27141_12_gram39 : Tree 12 := .close 87 0xa065609490849064806450a3a67360a2a062763298b132a0a098a2877386a876a6b5b16586946094b68491849084a8638463763298b1b4818261ba90b4903250984086407386b16586948094b684b084a964a0648463a2635263763298b1b091b4903250864073a6b165869480946094b684b0849064846376a25261b061506160418631b4902160b065869490648463a2635263a6538653904360435361634184a9b49663a490a46394a964a364
private theorem box27141_12_gram39_checked : box27141_12_gram39.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram38_left = true :=
  Tree.checkToFrom_close_eq box27141_12_gram39_run (by decide +kernel)

private def box27141_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram38_right.bind (run row27141Orientation.signs 32 0x106360a26382826186b982a7a287a8649864a0648463a2638263a65398b186b18641534132508640b16586946394a364b654846354635263a65386535361506163416041))).map Grid.toRows)
private def box27141_12_gram40_run0 : Option (Grid 12) := box27141_12_gram40_run0Rows.map Grid.ofRows
private theorem box27141_12_gram40_run0_eq : (box27141_12_gram38_right.bind (run row27141Orientation.signs 32 0x106360a26382826186b982a7a287a8649864a0648463a2638263a65398b186b18641534132508640b16586946394a364b654846354635263a65386535361506163416041)) = box27141_12_gram40_run0 := by decide +kernel

private def box27141_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram40_run0.bind (run row27141Orientation.signs 2 0x106360a2))).map Grid.toRows)
private def box27141_12_gram40_run32 : Option (Grid 12) := box27141_12_gram40_run32Rows.map Grid.ofRows
private theorem box27141_12_gram40_run32_eq : (box27141_12_gram40_run0.bind (run row27141Orientation.signs 2 0x106360a2)) = box27141_12_gram40_run32 := by decide +kernel

private theorem box27141_12_gram40_run : box27141_12_gram38_right.bind (run row27141Orientation.signs 34 0x106360a26382826186b982a7a287a8649864a0648463a2638263a65398b186b18641534132508640b16586946394a364b654846354635263a65386535361506163416041) = box27141_12_gram40_run32 :=
  run_from_eq row27141Orientation.signs 32 2 0x106360a26382826186b982a7a287a8649864a0648463a2638263a65398b186b18641534132508640b16586946394a364b654846354635263a65386535361506163416041 box27141_12_gram40_run0_eq (box27141_12_gram40_run32_eq)

def box27141_12_gram40 : Tree 12 := .close 34 0x106360a26382826186b982a7a287a8649864a0648463a2638263a65398b186b18641534132508640b16586946394a364b654846354635263a65386535361506163416041
private theorem box27141_12_gram40_checked : box27141_12_gram40.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box27141_12_gram40_run (by decide +kernel)

def box27141_12_gram38 : Tree 12 := .split 7 0x5261213032505041546152615061 4 6 (-60668126652351) box27141_12_gram39 box27141_12_gram40
private theorem box27141_12_gram38_checked : box27141_12_gram38.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram37_left = true :=
  Tree.checkToFrom_split_eq box27141_12_gram38_run box27141_12_gram38_left_eq box27141_12_gram38_right_eq box27141_12_gram39_checked box27141_12_gram40_checked

private def box27141_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram37_right.bind (run row27141Orientation.signs 8 0x8493904398b1b1659364b69163416041))).map Grid.toRows)
private def box27141_12_gram41_run0 : Option (Grid 12) := box27141_12_gram41_run0Rows.map Grid.ofRows
private theorem box27141_12_gram41_run0_eq : (box27141_12_gram37_right.bind (run row27141Orientation.signs 8 0x8493904398b1b1659364b69163416041)) = box27141_12_gram41_run0 := by decide +kernel

private theorem box27141_12_gram41_run : box27141_12_gram37_right.bind (run row27141Orientation.signs 8 0x8493904398b1b1659364b69163416041) = box27141_12_gram41_run0 :=
  box27141_12_gram41_run0_eq

private def box27141_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram41_run0 0 0 4 6 (-60668126652351) false).map Grid.toRows)
private def box27141_12_gram41_left : Option (Grid 12) := box27141_12_gram41_leftRows.map Grid.ofRows
private theorem box27141_12_gram41_left_eq : splitChild? row27141Orientation.signs box27141_12_gram41_run0 0 0 4 6 (-60668126652351) false = box27141_12_gram41_left := by decide +kernel

private def box27141_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram41_run0 0 0 4 6 (-60668126652351) true).map Grid.toRows)
private def box27141_12_gram41_right : Option (Grid 12) := box27141_12_gram41_rightRows.map Grid.ofRows
private theorem box27141_12_gram41_right_eq : splitChild? row27141Orientation.signs box27141_12_gram41_run0 0 0 4 6 (-60668126652351) true = box27141_12_gram41_right := by decide +kernel

private def box27141_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram41_left.bind (run row27141Orientation.signs 32 0x716575a37563763232a0a28773a6738671868694a8638463763286a773a671a673867632826153417386869454a38463a263763273867632862132a0734070a982a7a28797a6a26371637632a891826132a098407340a28786948463a263a89182618694809484639840864086948094846332509840864070a486948094a964846398b15261a651a04150418631216074a663a48694a364a1649164906470625461506163416041))).map Grid.toRows)
private def box27141_12_gram42_run0 : Option (Grid 12) := box27141_12_gram42_run0Rows.map Grid.ofRows
private theorem box27141_12_gram42_run0_eq : (box27141_12_gram41_left.bind (run row27141Orientation.signs 32 0x716575a37563763232a0a28773a6738671868694a8638463763286a773a671a673867632826153417386869454a38463a263763273867632862132a0734070a982a7a28797a6a26371637632a891826132a098407340a28786948463a263a89182618694809484639840864086948094846332509840864070a486948094a964846398b15261a651a04150418631216074a663a48694a364a1649164906470625461506163416041)) = box27141_12_gram42_run0 := by decide +kernel

private def box27141_12_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram42_run0.bind (run row27141Orientation.signs 32 0x716575a37563763232a0a28773a6738671868694a8638463763286a773a671a673867632826153417386869454a38463a263763273867632862132a0734070a982a7a28797a6a26371637632a891826132a098407340a28786948463a263a8918261869480948463))).map Grid.toRows)
private def box27141_12_gram42_run32 : Option (Grid 12) := box27141_12_gram42_run32Rows.map Grid.ofRows
private theorem box27141_12_gram42_run32_eq : (box27141_12_gram42_run0.bind (run row27141Orientation.signs 32 0x716575a37563763232a0a28773a6738671868694a8638463763286a773a671a673867632826153417386869454a38463a263763273867632862132a0734070a982a7a28797a6a26371637632a891826132a098407340a28786948463a263a8918261869480948463)) = box27141_12_gram42_run32 := by decide +kernel

private def box27141_12_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram42_run32.bind (run row27141Orientation.signs 20 0x716575a37563763232a0a28773a6738671868694a8638463763286a773a671a67386763282615341))).map Grid.toRows)
private def box27141_12_gram42_run64 : Option (Grid 12) := box27141_12_gram42_run64Rows.map Grid.ofRows
private theorem box27141_12_gram42_run64_eq : (box27141_12_gram42_run32.bind (run row27141Orientation.signs 20 0x716575a37563763232a0a28773a6738671868694a8638463763286a773a671a67386763282615341)) = box27141_12_gram42_run64 := by decide +kernel

private theorem box27141_12_gram42_run : box27141_12_gram41_left.bind (run row27141Orientation.signs 84 0x716575a37563763232a0a28773a6738671868694a8638463763286a773a671a673867632826153417386869454a38463a263763273867632862132a0734070a982a7a28797a6a26371637632a891826132a098407340a28786948463a263a89182618694809484639840864086948094846332509840864070a486948094a964846398b15261a651a04150418631216074a663a48694a364a1649164906470625461506163416041) = box27141_12_gram42_run64 :=
  run_from_eq row27141Orientation.signs 32 52 0x716575a37563763232a0a28773a6738671868694a8638463763286a773a671a673867632826153417386869454a38463a263763273867632862132a0734070a982a7a28797a6a26371637632a891826132a098407340a28786948463a263a89182618694809484639840864086948094846332509840864070a486948094a964846398b15261a651a04150418631216074a663a48694a364a1649164906470625461506163416041 box27141_12_gram42_run0_eq (run_from_eq row27141Orientation.signs 32 20 0x716575a37563763232a0a28773a6738671868694a8638463763286a773a671a673867632826153417386869454a38463a263763273867632862132a0734070a982a7a28797a6a26371637632a891826132a098407340a28786948463a263a8918261869480948463 box27141_12_gram42_run32_eq (box27141_12_gram42_run64_eq))

def box27141_12_gram42 : Tree 12 := .close 84 0x716575a37563763232a0a28773a6738671868694a8638463763286a773a671a673867632826153417386869454a38463a263763273867632862132a0734070a982a7a28797a6a26371637632a891826132a098407340a28786948463a263a89182618694809484639840864086948094846332509840864070a486948094a964846398b15261a651a04150418631216074a663a48694a364a1649164906470625461506163416041
private theorem box27141_12_gram42_checked : box27141_12_gram42.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram41_left = true :=
  Tree.checkToFrom_close_eq box27141_12_gram42_run (by decide +kernel)

private def box27141_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram41_right.bind (run row27141Orientation.signs 6 0x869484638694634186316340))).map Grid.toRows)
private def box27141_12_gram43_run0 : Option (Grid 12) := box27141_12_gram43_run0Rows.map Grid.ofRows
private theorem box27141_12_gram43_run0_eq : (box27141_12_gram41_right.bind (run row27141Orientation.signs 6 0x869484638694634186316340)) = box27141_12_gram43_run0 := by decide +kernel

private theorem box27141_12_gram43_run : box27141_12_gram41_right.bind (run row27141Orientation.signs 6 0x869484638694634186316340) = box27141_12_gram43_run0 :=
  box27141_12_gram43_run0_eq

private def box27141_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram43_run0 0 0 1 6 (136303264881848) false).map Grid.toRows)
private def box27141_12_gram43_left : Option (Grid 12) := box27141_12_gram43_leftRows.map Grid.ofRows
private theorem box27141_12_gram43_left_eq : splitChild? row27141Orientation.signs box27141_12_gram43_run0 0 0 1 6 (136303264881848) false = box27141_12_gram43_left := by decide +kernel

private def box27141_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram43_run0 0 0 1 6 (136303264881848) true).map Grid.toRows)
private def box27141_12_gram43_right : Option (Grid 12) := box27141_12_gram43_rightRows.map Grid.ofRows
private theorem box27141_12_gram43_right_eq : splitChild? row27141Orientation.signs box27141_12_gram43_run0 0 0 1 6 (136303264881848) true = box27141_12_gram43_right := by decide +kernel

private def box27141_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram43_left.bind (run row27141Orientation.signs 29 0xa86286328261325082a7a2878694a864a8638463a26382635263a653534132508640541086948094a36490648463546152615061634160418631))).map Grid.toRows)
private def box27141_12_gram44_run0 : Option (Grid 12) := box27141_12_gram44_run0Rows.map Grid.ofRows
private theorem box27141_12_gram44_run0_eq : (box27141_12_gram43_left.bind (run row27141Orientation.signs 29 0xa86286328261325082a7a2878694a864a8638463a26382635263a653534132508640541086948094a36490648463546152615061634160418631)) = box27141_12_gram44_run0 := by decide +kernel

private theorem box27141_12_gram44_run : box27141_12_gram43_left.bind (run row27141Orientation.signs 29 0xa86286328261325082a7a2878694a864a8638463a26382635263a653534132508640541086948094a36490648463546152615061634160418631) = box27141_12_gram44_run0 :=
  box27141_12_gram44_run0_eq

def box27141_12_gram44 : Tree 12 := .close 29 0xa86286328261325082a7a2878694a864a8638463a26382635263a653534132508640541086948094a36490648463546152615061634160418631
private theorem box27141_12_gram44_checked : box27141_12_gram44.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram43_left = true :=
  Tree.checkToFrom_close_eq box27141_12_gram44_run (by decide +kernel)

private def box27141_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram43_right.bind (run row27141Orientation.signs 32 0x60a2a287a8638261862182a72165869452a3a8638463a263862132a0984082a7a287869480948463a263a8918261862132a0984082a7a28786948463a263a891826132508640531086948094a964846398b15261a651a0415041216086406340b16586948094a364a164916490648463b69154615061634160418631))).map Grid.toRows)
private def box27141_12_gram45_run0 : Option (Grid 12) := box27141_12_gram45_run0Rows.map Grid.ofRows
private theorem box27141_12_gram45_run0_eq : (box27141_12_gram43_right.bind (run row27141Orientation.signs 32 0x60a2a287a8638261862182a72165869452a3a8638463a263862132a0984082a7a287869480948463a263a8918261862132a0984082a7a28786948463a263a891826132508640531086948094a964846398b15261a651a0415041216086406340b16586948094a364a164916490648463b69154615061634160418631)) = box27141_12_gram45_run0 := by decide +kernel

private def box27141_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram45_run0.bind (run row27141Orientation.signs 30 0x60a2a287a8638261862182a72165869452a3a8638463a263862132a0984082a7a287869480948463a263a8918261862132a0984082a7a28786948463))).map Grid.toRows)
private def box27141_12_gram45_run32 : Option (Grid 12) := box27141_12_gram45_run32Rows.map Grid.ofRows
private theorem box27141_12_gram45_run32_eq : (box27141_12_gram45_run0.bind (run row27141Orientation.signs 30 0x60a2a287a8638261862182a72165869452a3a8638463a263862132a0984082a7a287869480948463a263a8918261862132a0984082a7a28786948463)) = box27141_12_gram45_run32 := by decide +kernel

private theorem box27141_12_gram45_run : box27141_12_gram43_right.bind (run row27141Orientation.signs 62 0x60a2a287a8638261862182a72165869452a3a8638463a263862132a0984082a7a287869480948463a263a8918261862132a0984082a7a28786948463a263a891826132508640531086948094a964846398b15261a651a0415041216086406340b16586948094a364a164916490648463b69154615061634160418631) = box27141_12_gram45_run32 :=
  run_from_eq row27141Orientation.signs 32 30 0x60a2a287a8638261862182a72165869452a3a8638463a263862132a0984082a7a287869480948463a263a8918261862132a0984082a7a28786948463a263a891826132508640531086948094a964846398b15261a651a0415041216086406340b16586948094a364a164916490648463b69154615061634160418631 box27141_12_gram45_run0_eq (box27141_12_gram45_run32_eq)

def box27141_12_gram45 : Tree 12 := .close 62 0x60a2a287a8638261862182a72165869452a3a8638463a263862132a0984082a7a287869480948463a263a8918261862132a0984082a7a28786948463a263a891826132508640531086948094a964846398b15261a651a0415041216086406340b16586948094a364a164916490648463b69154615061634160418631
private theorem box27141_12_gram45_checked : box27141_12_gram45.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram43_right = true :=
  Tree.checkToFrom_close_eq box27141_12_gram45_run (by decide +kernel)

def box27141_12_gram43 : Tree 12 := .split 6 0x869484638694634186316340 1 6 (136303264881848) box27141_12_gram44 box27141_12_gram45
private theorem box27141_12_gram43_checked : box27141_12_gram43.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram41_right = true :=
  Tree.checkToFrom_split_eq box27141_12_gram43_run box27141_12_gram43_left_eq box27141_12_gram43_right_eq box27141_12_gram44_checked box27141_12_gram45_checked

def box27141_12_gram41 : Tree 12 := .split 8 0x8493904398b1b1659364b69163416041 4 6 (-60668126652351) box27141_12_gram42 box27141_12_gram43
private theorem box27141_12_gram41_checked : box27141_12_gram41.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram37_right = true :=
  Tree.checkToFrom_split_eq box27141_12_gram41_run box27141_12_gram41_left_eq box27141_12_gram41_right_eq box27141_12_gram42_checked box27141_12_gram43_checked

def box27141_12_gram37 : Tree 12 := .split 4 0x213093a46394a964 1 6 (130742704493633) box27141_12_gram38 box27141_12_gram41
private theorem box27141_12_gram37_checked : box27141_12_gram37.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram29_right = true :=
  Tree.checkToFrom_split_eq box27141_12_gram37_run box27141_12_gram37_left_eq box27141_12_gram37_right_eq box27141_12_gram38_checked box27141_12_gram41_checked

def box27141_12_gram29 : Tree 12 := .split 0 0x0 4 6 (-67484119685929) box27141_12_gram30 box27141_12_gram37
private theorem box27141_12_gram29_checked : box27141_12_gram29.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box27141_12_gram29_run box27141_12_gram29_left_eq box27141_12_gram29_right_eq box27141_12_gram30_checked box27141_12_gram37_checked

private def box27141_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram28_right.bind (run row27141Orientation.signs 32 0x706276325341734090a470a48694a96454a38463a653534174a63250869454a38493526398b12160325063406310b165a36493649164a06450437062b691546152615061634160418631))).map Grid.toRows)
private def box27141_12_gram46_run0 : Option (Grid 12) := box27141_12_gram46_run0Rows.map Grid.ofRows
private theorem box27141_12_gram46_run0_eq : (box27141_12_gram28_right.bind (run row27141Orientation.signs 32 0x706276325341734090a470a48694a96454a38463a653534174a63250869454a38493526398b12160325063406310b165a36493649164a06450437062b691546152615061634160418631)) = box27141_12_gram46_run0 := by decide +kernel

private def box27141_12_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram46_run0.bind (run row27141Orientation.signs 5 0x706276325341734090a4))).map Grid.toRows)
private def box27141_12_gram46_run32 : Option (Grid 12) := box27141_12_gram46_run32Rows.map Grid.ofRows
private theorem box27141_12_gram46_run32_eq : (box27141_12_gram46_run0.bind (run row27141Orientation.signs 5 0x706276325341734090a4)) = box27141_12_gram46_run32 := by decide +kernel

private theorem box27141_12_gram46_run : box27141_12_gram28_right.bind (run row27141Orientation.signs 37 0x706276325341734090a470a48694a96454a38463a653534174a63250869454a38493526398b12160325063406310b165a36493649164a06450437062b691546152615061634160418631) = box27141_12_gram46_run32 :=
  run_from_eq row27141Orientation.signs 32 5 0x706276325341734090a470a48694a96454a38463a653534174a63250869454a38493526398b12160325063406310b165a36493649164a06450437062b691546152615061634160418631 box27141_12_gram46_run0_eq (box27141_12_gram46_run32_eq)

private def box27141_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram46_run32 0 0 4 6 (-67484119685929) false).map Grid.toRows)
private def box27141_12_gram46_left : Option (Grid 12) := box27141_12_gram46_leftRows.map Grid.ofRows
private theorem box27141_12_gram46_left_eq : splitChild? row27141Orientation.signs box27141_12_gram46_run32 0 0 4 6 (-67484119685929) false = box27141_12_gram46_left := by decide +kernel

private def box27141_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram46_run32 0 0 4 6 (-67484119685929) true).map Grid.toRows)
private def box27141_12_gram46_right : Option (Grid 12) := box27141_12_gram46_rightRows.map Grid.ofRows
private theorem box27141_12_gram46_right_eq : splitChild? row27141Orientation.signs box27141_12_gram46_run32 0 0 4 6 (-67484119685929) true = box27141_12_gram46_right := by decide +kernel

private def box27141_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram46_left.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_12_gram47_run0 : Option (Grid 12) := box27141_12_gram47_run0Rows.map Grid.ofRows
private theorem box27141_12_gram47_run0_eq : (box27141_12_gram46_left.bind (run row27141Orientation.signs 1 0x6041)) = box27141_12_gram47_run0 := by decide +kernel

private theorem box27141_12_gram47_run : box27141_12_gram46_left.bind (run row27141Orientation.signs 1 0x6041) = box27141_12_gram47_run0 :=
  box27141_12_gram47_run0_eq

def box27141_12_gram47 : Tree 12 := .close 1 0x6041
private theorem box27141_12_gram47_checked : box27141_12_gram47.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram46_left = true :=
  Tree.checkToFrom_close_eq box27141_12_gram47_run (by decide +kernel)

private def box27141_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram46_right.bind (run row27141Orientation.signs 32 0x716571a4a16475a37563763232a0713070a9a287a08797a674a673a670a67386a87686948094a86384638263a653867297627062763292818261534170a982a797a67386869454a3a8638463a263a653763298b18640734070a997a686948094a964a364916490648463a65370627632863173406340))).map Grid.toRows)
private def box27141_12_gram48_run0 : Option (Grid 12) := box27141_12_gram48_run0Rows.map Grid.ofRows
private theorem box27141_12_gram48_run0_eq : (box27141_12_gram46_right.bind (run row27141Orientation.signs 32 0x716571a4a16475a37563763232a0713070a9a287a08797a674a673a670a67386a87686948094a86384638263a653867297627062763292818261534170a982a797a67386869454a3a8638463a263a653763298b18640734070a997a686948094a964a364916490648463a65370627632863173406340)) = box27141_12_gram48_run0 := by decide +kernel

private def box27141_12_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram48_run0.bind (run row27141Orientation.signs 27 0x716571a4a16475a37563763232a0713070a9a287a08797a674a673a670a67386a87686948094a86384638263a6538672976270627632))).map Grid.toRows)
private def box27141_12_gram48_run32 : Option (Grid 12) := box27141_12_gram48_run32Rows.map Grid.ofRows
private theorem box27141_12_gram48_run32_eq : (box27141_12_gram48_run0.bind (run row27141Orientation.signs 27 0x716571a4a16475a37563763232a0713070a9a287a08797a674a673a670a67386a87686948094a86384638263a6538672976270627632)) = box27141_12_gram48_run32 := by decide +kernel

private theorem box27141_12_gram48_run : box27141_12_gram46_right.bind (run row27141Orientation.signs 59 0x716571a4a16475a37563763232a0713070a9a287a08797a674a673a670a67386a87686948094a86384638263a653867297627062763292818261534170a982a797a67386869454a3a8638463a263a653763298b18640734070a997a686948094a964a364916490648463a65370627632863173406340) = box27141_12_gram48_run32 :=
  run_from_eq row27141Orientation.signs 32 27 0x716571a4a16475a37563763232a0713070a9a287a08797a674a673a670a67386a87686948094a86384638263a653867297627062763292818261534170a982a797a67386869454a3a8638463a263a653763298b18640734070a997a686948094a964a364916490648463a65370627632863173406340 box27141_12_gram48_run0_eq (box27141_12_gram48_run32_eq)

def box27141_12_gram48 : Tree 12 := .close 59 0x716571a4a16475a37563763232a0713070a9a287a08797a674a673a670a67386a87686948094a86384638263a653867297627062763292818261534170a982a797a67386869454a3a8638463a263a653763298b18640734070a997a686948094a964a364916490648463a65370627632863173406340
private theorem box27141_12_gram48_checked : box27141_12_gram48.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram46_right = true :=
  Tree.checkToFrom_close_eq box27141_12_gram48_run (by decide +kernel)

def box27141_12_gram46 : Tree 12 := .split 37 0x706276325341734090a470a48694a96454a38463a653534174a63250869454a38493526398b12160325063406310b165a36493649164a06450437062b691546152615061634160418631 4 6 (-67484119685929) box27141_12_gram47 box27141_12_gram48
private theorem box27141_12_gram46_checked : box27141_12_gram46.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box27141_12_gram46_run box27141_12_gram46_left_eq box27141_12_gram46_right_eq box27141_12_gram47_checked box27141_12_gram48_checked

def box27141_12_gram28 : Tree 12 := .split 3 0x93a463a4a964 1 6 (141863825270063) box27141_12_gram29 box27141_12_gram46
theorem box27141_12_gram28_checked : box27141_12_gram28.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram27_left = true :=
  Tree.checkToFrom_split_eq box27141_12_gram28_run box27141_12_gram28_left_eq box27141_12_gram28_right_eq box27141_12_gram29_checked box27141_12_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
