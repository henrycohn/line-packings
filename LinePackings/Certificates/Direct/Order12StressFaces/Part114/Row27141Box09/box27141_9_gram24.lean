module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box09.Bounds

/-! # Gram checks for row 27141 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram23_left.bind (run row27141Orientation.signs 3 0x93a463a4a964))).map Grid.toRows)
private def box27141_9_gram24_run0 : Option (Grid 12) := box27141_9_gram24_run0Rows.map Grid.ofRows
private theorem box27141_9_gram24_run0_eq : (box27141_9_gram23_left.bind (run row27141Orientation.signs 3 0x93a463a4a964)) = box27141_9_gram24_run0 := by decide +kernel

private theorem box27141_9_gram24_run : box27141_9_gram23_left.bind (run row27141Orientation.signs 3 0x93a463a4a964) = box27141_9_gram24_run0 :=
  box27141_9_gram24_run0_eq

private def box27141_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram24_run0 0 0 1 6 (140016987361936) false).map Grid.toRows)
private def box27141_9_gram24_left : Option (Grid 12) := box27141_9_gram24_leftRows.map Grid.ofRows
private theorem box27141_9_gram24_left_eq : splitChild? row27141Orientation.signs box27141_9_gram24_run0 0 0 1 6 (140016987361936) false = box27141_9_gram24_left := by decide +kernel

private def box27141_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram24_run0 0 0 1 6 (140016987361936) true).map Grid.toRows)
private def box27141_9_gram24_right : Option (Grid 12) := box27141_9_gram24_rightRows.map Grid.ofRows
private theorem box27141_9_gram24_right_eq : splitChild? row27141Orientation.signs box27141_9_gram24_run0 0 0 1 6 (140016987361936) true = box27141_9_gram24_right := by decide +kernel

private theorem box27141_9_gram25_run : box27141_9_gram24_left.bind (run row27141Orientation.signs 0 0x0) = box27141_9_gram24_left :=
  run_from_zero row27141Orientation.signs 0 box27141_9_gram24_left

private def box27141_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram24_left 0 0 4 6 (-65722717716022) false).map Grid.toRows)
private def box27141_9_gram25_left : Option (Grid 12) := box27141_9_gram25_leftRows.map Grid.ofRows
private theorem box27141_9_gram25_left_eq : splitChild? row27141Orientation.signs box27141_9_gram24_left 0 0 4 6 (-65722717716022) false = box27141_9_gram25_left := by decide +kernel

private def box27141_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram24_left 0 0 4 6 (-65722717716022) true).map Grid.toRows)
private def box27141_9_gram25_right : Option (Grid 12) := box27141_9_gram25_rightRows.map Grid.ofRows
private theorem box27141_9_gram25_right_eq : splitChild? row27141Orientation.signs box27141_9_gram24_left 0 0 4 6 (-65722717716022) true = box27141_9_gram25_right := by decide +kernel

private def box27141_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram25_left.bind (run row27141Orientation.signs 11 0x8694846386949064849390439364863163a463946041))).map Grid.toRows)
private def box27141_9_gram26_run0 : Option (Grid 12) := box27141_9_gram26_run0Rows.map Grid.ofRows
private theorem box27141_9_gram26_run0_eq : (box27141_9_gram25_left.bind (run row27141Orientation.signs 11 0x8694846386949064849390439364863163a463946041)) = box27141_9_gram26_run0 := by decide +kernel

private theorem box27141_9_gram26_run : box27141_9_gram25_left.bind (run row27141Orientation.signs 11 0x8694846386949064849390439364863163a463946041) = box27141_9_gram26_run0 :=
  box27141_9_gram26_run0_eq

private def box27141_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram26_run0 0 0 1 6 (128772778220952) false).map Grid.toRows)
private def box27141_9_gram26_left : Option (Grid 12) := box27141_9_gram26_leftRows.map Grid.ofRows
private theorem box27141_9_gram26_left_eq : splitChild? row27141Orientation.signs box27141_9_gram26_run0 0 0 1 6 (128772778220952) false = box27141_9_gram26_left := by decide +kernel

private def box27141_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram26_run0 0 0 1 6 (128772778220952) true).map Grid.toRows)
private def box27141_9_gram26_right : Option (Grid 12) := box27141_9_gram26_rightRows.map Grid.ofRows
private theorem box27141_9_gram26_right_eq : splitChild? row27141Orientation.signs box27141_9_gram26_run0 0 0 1 6 (128772778220952) true = box27141_9_gram26_right := by decide +kernel

private def box27141_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram26_left.bind (run row27141Orientation.signs 17 0x86948463984086948463869484639840869484638091325086948463526150618631))).map Grid.toRows)
private def box27141_9_gram27_run0 : Option (Grid 12) := box27141_9_gram27_run0Rows.map Grid.ofRows
private theorem box27141_9_gram27_run0_eq : (box27141_9_gram26_left.bind (run row27141Orientation.signs 17 0x86948463984086948463869484639840869484638091325086948463526150618631)) = box27141_9_gram27_run0 := by decide +kernel

private theorem box27141_9_gram27_run : box27141_9_gram26_left.bind (run row27141Orientation.signs 17 0x86948463984086948463869484639840869484638091325086948463526150618631) = box27141_9_gram27_run0 :=
  box27141_9_gram27_run0_eq

private def box27141_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram27_run0 0 0 4 6 (-72790269525040) false).map Grid.toRows)
private def box27141_9_gram27_left : Option (Grid 12) := box27141_9_gram27_leftRows.map Grid.ofRows
private theorem box27141_9_gram27_left_eq : splitChild? row27141Orientation.signs box27141_9_gram27_run0 0 0 4 6 (-72790269525040) false = box27141_9_gram27_left := by decide +kernel

private def box27141_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram27_run0 0 0 4 6 (-72790269525040) true).map Grid.toRows)
private def box27141_9_gram27_right : Option (Grid 12) := box27141_9_gram27_rightRows.map Grid.ofRows
private theorem box27141_9_gram27_right_eq : splitChild? row27141Orientation.signs box27141_9_gram27_run0 0 0 4 6 (-72790269525040) true = box27141_9_gram27_right := by decide +kernel

private def box27141_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram27_left.bind (run row27141Orientation.signs 32 0x826121306120321082a72165869452a3a8638463a2632163a65386325341862132a082a7a287869454a38463a263a653a043a8618261534132a08640a28786948094a36454a38463a89153618261a04186312160984063a4869463948094a964a364a16490648463546160419840))).map Grid.toRows)
private def box27141_9_gram28_run0 : Option (Grid 12) := box27141_9_gram28_run0Rows.map Grid.ofRows
private theorem box27141_9_gram28_run0_eq : (box27141_9_gram27_left.bind (run row27141Orientation.signs 32 0x826121306120321082a72165869452a3a8638463a2632163a65386325341862132a082a7a287869454a38463a263a653a043a8618261534132a08640a28786948094a36454a38463a89153618261a04186312160984063a4869463948094a964a364a16490648463546160419840)) = box27141_9_gram28_run0 := by decide +kernel

private def box27141_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram28_run0.bind (run row27141Orientation.signs 23 0x826121306120321082a72165869452a3a8638463a2632163a65386325341862132a082a7a287869454a38463a263))).map Grid.toRows)
private def box27141_9_gram28_run32 : Option (Grid 12) := box27141_9_gram28_run32Rows.map Grid.ofRows
private theorem box27141_9_gram28_run32_eq : (box27141_9_gram28_run0.bind (run row27141Orientation.signs 23 0x826121306120321082a72165869452a3a8638463a2632163a65386325341862132a082a7a287869454a38463a263)) = box27141_9_gram28_run32 := by decide +kernel

private theorem box27141_9_gram28_run : box27141_9_gram27_left.bind (run row27141Orientation.signs 55 0x826121306120321082a72165869452a3a8638463a2632163a65386325341862132a082a7a287869454a38463a263a653a043a8618261534132a08640a28786948094a36454a38463a89153618261a04186312160984063a4869463948094a964a364a16490648463546160419840) = box27141_9_gram28_run32 :=
  run_from_eq row27141Orientation.signs 32 23 0x826121306120321082a72165869452a3a8638463a2632163a65386325341862132a082a7a287869454a38463a263a653a043a8618261534132a08640a28786948094a36454a38463a89153618261a04186312160984063a4869463948094a964a364a16490648463546160419840 box27141_9_gram28_run0_eq (box27141_9_gram28_run32_eq)

def box27141_9_gram28 : Tree 12 := .close 55 0x826121306120321082a72165869452a3a8638463a2632163a65386325341862132a082a7a287869454a38463a263a653a043a8618261534132a08640a28786948094a36454a38463a89153618261a04186312160984063a4869463948094a964a364a16490648463546160419840
private theorem box27141_9_gram28_checked : box27141_9_gram28.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box27141_9_gram28_run (by decide +kernel)

private def box27141_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram27_right.bind (run row27141Orientation.signs 32 0x82a7a28786948463a2638261862132a0213082a7a28786948463a263a861826132a0a28786948463a263a861826132a086408694846386408621213082a78463a26332a0a287a263a891826132a09840a287869480948463a263a891826132a09840a2878694a9648463a653a043a8918261216098408694a964a3648463a0416031984086946394a16490648463))).map Grid.toRows)
private def box27141_9_gram29_run0 : Option (Grid 12) := box27141_9_gram29_run0Rows.map Grid.ofRows
private theorem box27141_9_gram29_run0_eq : (box27141_9_gram27_right.bind (run row27141Orientation.signs 32 0x82a7a28786948463a2638261862132a0213082a7a28786948463a263a861826132a0a28786948463a263a861826132a086408694846386408621213082a78463a26332a0a287a263a891826132a09840a287869480948463a263a891826132a09840a2878694a9648463a653a043a8918261216098408694a964a3648463a0416031984086946394a16490648463)) = box27141_9_gram29_run0 := by decide +kernel

private def box27141_9_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram29_run0.bind (run row27141Orientation.signs 32 0x82a7a28786948463a2638261862132a0213082a7a28786948463a263a861826132a0a28786948463a263a861826132a086408694846386408621213082a78463a26332a0a287a263a891826132a0))).map Grid.toRows)
private def box27141_9_gram29_run32 : Option (Grid 12) := box27141_9_gram29_run32Rows.map Grid.ofRows
private theorem box27141_9_gram29_run32_eq : (box27141_9_gram29_run0.bind (run row27141Orientation.signs 32 0x82a7a28786948463a2638261862132a0213082a7a28786948463a263a861826132a0a28786948463a263a861826132a086408694846386408621213082a78463a26332a0a287a263a891826132a0)) = box27141_9_gram29_run32 := by decide +kernel

private def box27141_9_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram29_run32.bind (run row27141Orientation.signs 7 0x82a7a28786948463a26382618621))).map Grid.toRows)
private def box27141_9_gram29_run64 : Option (Grid 12) := box27141_9_gram29_run64Rows.map Grid.ofRows
private theorem box27141_9_gram29_run64_eq : (box27141_9_gram29_run32.bind (run row27141Orientation.signs 7 0x82a7a28786948463a26382618621)) = box27141_9_gram29_run64 := by decide +kernel

private theorem box27141_9_gram29_run : box27141_9_gram27_right.bind (run row27141Orientation.signs 71 0x82a7a28786948463a2638261862132a0213082a7a28786948463a263a861826132a0a28786948463a263a861826132a086408694846386408621213082a78463a26332a0a287a263a891826132a09840a287869480948463a263a891826132a09840a2878694a9648463a653a043a8918261216098408694a964a3648463a0416031984086946394a16490648463) = box27141_9_gram29_run64 :=
  run_from_eq row27141Orientation.signs 32 39 0x82a7a28786948463a2638261862132a0213082a7a28786948463a263a861826132a0a28786948463a263a861826132a086408694846386408621213082a78463a26332a0a287a263a891826132a09840a287869480948463a263a891826132a09840a2878694a9648463a653a043a8918261216098408694a964a3648463a0416031984086946394a16490648463 box27141_9_gram29_run0_eq (run_from_eq row27141Orientation.signs 32 7 0x82a7a28786948463a2638261862132a0213082a7a28786948463a263a861826132a0a28786948463a263a861826132a086408694846386408621213082a78463a26332a0a287a263a891826132a0 box27141_9_gram29_run32_eq (box27141_9_gram29_run64_eq))

private def box27141_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram29_run64 0 0 1 6 (123150673650460) false).map Grid.toRows)
private def box27141_9_gram29_left : Option (Grid 12) := box27141_9_gram29_leftRows.map Grid.ofRows
private theorem box27141_9_gram29_left_eq : splitChild? row27141Orientation.signs box27141_9_gram29_run64 0 0 1 6 (123150673650460) false = box27141_9_gram29_left := by decide +kernel

private def box27141_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram29_run64 0 0 1 6 (123150673650460) true).map Grid.toRows)
private def box27141_9_gram29_right : Option (Grid 12) := box27141_9_gram29_rightRows.map Grid.ofRows
private theorem box27141_9_gram29_right_eq : splitChild? row27141Orientation.signs box27141_9_gram29_run64 0 0 1 6 (123150673650460) true = box27141_9_gram29_right := by decide +kernel

private def box27141_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram29_left.bind (run row27141Orientation.signs 14 0x3120219882a792a632a6a964a364a863a2638163a653536163418621))).map Grid.toRows)
private def box27141_9_gram30_run0 : Option (Grid 12) := box27141_9_gram30_run0Rows.map Grid.ofRows
private theorem box27141_9_gram30_run0_eq : (box27141_9_gram29_left.bind (run row27141Orientation.signs 14 0x3120219882a792a632a6a964a364a863a2638163a653536163418621)) = box27141_9_gram30_run0 := by decide +kernel

private theorem box27141_9_gram30_run : box27141_9_gram29_left.bind (run row27141Orientation.signs 14 0x3120219882a792a632a6a964a364a863a2638163a653536163418621) = box27141_9_gram30_run0 :=
  box27141_9_gram30_run0_eq

def box27141_9_gram30 : Tree 12 := .close 14 0x3120219882a792a632a6a964a364a863a2638163a653536163418621
private theorem box27141_9_gram30_checked : box27141_9_gram30.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box27141_9_gram30_run (by decide +kernel)

private def box27141_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram29_right.bind (run row27141Orientation.signs 32 0xa532526153213210a28721862165869452a3a8638463526382615341862132a0213082a7a2872165869454a352a3a8638463a26398b18261a6515341a041862132a0216082a7a287b1658694a164a06454a38463a263a653b691a8615461536182616041862132a02130))).map Grid.toRows)
private def box27141_9_gram31_run0 : Option (Grid 12) := box27141_9_gram31_run0Rows.map Grid.ofRows
private theorem box27141_9_gram31_run0_eq : (box27141_9_gram29_right.bind (run row27141Orientation.signs 32 0xa532526153213210a28721862165869452a3a8638463526382615341862132a0213082a7a2872165869454a352a3a8638463a26398b18261a6515341a041862132a0216082a7a287b1658694a164a06454a38463a263a653b691a8615461536182616041862132a02130)) = box27141_9_gram31_run0 := by decide +kernel

private def box27141_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram31_run0.bind (run row27141Orientation.signs 21 0xa532526153213210a28721862165869452a3a8638463526382615341862132a0213082a7a28721658694))).map Grid.toRows)
private def box27141_9_gram31_run32 : Option (Grid 12) := box27141_9_gram31_run32Rows.map Grid.ofRows
private theorem box27141_9_gram31_run32_eq : (box27141_9_gram31_run0.bind (run row27141Orientation.signs 21 0xa532526153213210a28721862165869452a3a8638463526382615341862132a0213082a7a28721658694)) = box27141_9_gram31_run32 := by decide +kernel

private theorem box27141_9_gram31_run : box27141_9_gram29_right.bind (run row27141Orientation.signs 53 0xa532526153213210a28721862165869452a3a8638463526382615341862132a0213082a7a2872165869454a352a3a8638463a26398b18261a6515341a041862132a0216082a7a287b1658694a164a06454a38463a263a653b691a8615461536182616041862132a02130) = box27141_9_gram31_run32 :=
  run_from_eq row27141Orientation.signs 32 21 0xa532526153213210a28721862165869452a3a8638463526382615341862132a0213082a7a2872165869454a352a3a8638463a26398b18261a6515341a041862132a0216082a7a287b1658694a164a06454a38463a263a653b691a8615461536182616041862132a02130 box27141_9_gram31_run0_eq (box27141_9_gram31_run32_eq)

def box27141_9_gram31 : Tree 12 := .close 53 0xa532526153213210a28721862165869452a3a8638463526382615341862132a0213082a7a2872165869454a352a3a8638463a26398b18261a6515341a041862132a0216082a7a287b1658694a164a06454a38463a263a653b691a8615461536182616041862132a02130
private theorem box27141_9_gram31_checked : box27141_9_gram31.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box27141_9_gram31_run (by decide +kernel)

def box27141_9_gram29 : Tree 12 := .split 71 0x82a7a28786948463a2638261862132a0213082a7a28786948463a263a861826132a0a28786948463a263a861826132a086408694846386408621213082a78463a26332a0a287a263a891826132a09840a287869480948463a263a891826132a09840a2878694a9648463a653a043a8918261216098408694a964a3648463a0416031984086946394a16490648463 1 6 (123150673650460) box27141_9_gram30 box27141_9_gram31
private theorem box27141_9_gram29_checked : box27141_9_gram29.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram27_right = true :=
  Tree.checkToFrom_split_eq box27141_9_gram29_run box27141_9_gram29_left_eq box27141_9_gram29_right_eq box27141_9_gram30_checked box27141_9_gram31_checked

def box27141_9_gram27 : Tree 12 := .split 17 0x86948463984086948463869484639840869484638091325086948463526150618631 4 6 (-72790269525040) box27141_9_gram28 box27141_9_gram29
private theorem box27141_9_gram27_checked : box27141_9_gram27.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box27141_9_gram27_run box27141_9_gram27_left_eq box27141_9_gram27_right_eq box27141_9_gram28_checked box27141_9_gram29_checked

private def box27141_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram26_right.bind (run row27141Orientation.signs 25 0x60a2a062a287a891826198408640843086948094a964846398b1a651a0419840b1658694a1648463b6918091634160418631))).map Grid.toRows)
private def box27141_9_gram32_run0 : Option (Grid 12) := box27141_9_gram32_run0Rows.map Grid.ofRows
private theorem box27141_9_gram32_run0_eq : (box27141_9_gram26_right.bind (run row27141Orientation.signs 25 0x60a2a062a287a891826198408640843086948094a964846398b1a651a0419840b1658694a1648463b6918091634160418631)) = box27141_9_gram32_run0 := by decide +kernel

private theorem box27141_9_gram32_run : box27141_9_gram26_right.bind (run row27141Orientation.signs 25 0x60a2a062a287a891826198408640843086948094a964846398b1a651a0419840b1658694a1648463b6918091634160418631) = box27141_9_gram32_run0 :=
  box27141_9_gram32_run0_eq

def box27141_9_gram32 : Tree 12 := .close 25 0x60a2a062a287a891826198408640843086948094a964846398b1a651a0419840b1658694a1648463b6918091634160418631
private theorem box27141_9_gram32_checked : box27141_9_gram32.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box27141_9_gram32_run (by decide +kernel)

def box27141_9_gram26 : Tree 12 := .split 11 0x8694846386949064849390439364863163a463946041 1 6 (128772778220952) box27141_9_gram27 box27141_9_gram32
private theorem box27141_9_gram26_checked : box27141_9_gram26.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box27141_9_gram26_run box27141_9_gram26_left_eq box27141_9_gram26_right_eq box27141_9_gram27_checked box27141_9_gram32_checked

private def box27141_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram25_right.bind (run row27141Orientation.signs 4 0x213093a46394a964))).map Grid.toRows)
private def box27141_9_gram33_run0 : Option (Grid 12) := box27141_9_gram33_run0Rows.map Grid.ofRows
private theorem box27141_9_gram33_run0_eq : (box27141_9_gram25_right.bind (run row27141Orientation.signs 4 0x213093a46394a964)) = box27141_9_gram33_run0 := by decide +kernel

private theorem box27141_9_gram33_run : box27141_9_gram25_right.bind (run row27141Orientation.signs 4 0x213093a46394a964) = box27141_9_gram33_run0 :=
  box27141_9_gram33_run0_eq

private def box27141_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram33_run0 0 0 1 6 (128772778220952) false).map Grid.toRows)
private def box27141_9_gram33_left : Option (Grid 12) := box27141_9_gram33_leftRows.map Grid.ofRows
private theorem box27141_9_gram33_left_eq : splitChild? row27141Orientation.signs box27141_9_gram33_run0 0 0 1 6 (128772778220952) false = box27141_9_gram33_left := by decide +kernel

private def box27141_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram33_run0 0 0 1 6 (128772778220952) true).map Grid.toRows)
private def box27141_9_gram33_right : Option (Grid 12) := box27141_9_gram33_rightRows.map Grid.ofRows
private theorem box27141_9_gram33_right_eq : splitChild? row27141Orientation.signs box27141_9_gram33_run0 0 0 1 6 (128772778220952) true = box27141_9_gram33_right := by decide +kernel

private def box27141_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram33_left.bind (run row27141Orientation.signs 32 0x869484636382863298b18261325082a7b1658694a8638463a2635263a65398b186b1b681534132508640b1658694a3648064b654846354635263a65386535461536152615061634160416031))).map Grid.toRows)
private def box27141_9_gram34_run0 : Option (Grid 12) := box27141_9_gram34_run0Rows.map Grid.ofRows
private theorem box27141_9_gram34_run0_eq : (box27141_9_gram33_left.bind (run row27141Orientation.signs 32 0x869484636382863298b18261325082a7b1658694a8638463a2635263a65398b186b1b681534132508640b1658694a3648064b654846354635263a65386535461536152615061634160416031)) = box27141_9_gram34_run0 := by decide +kernel

private def box27141_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram34_run0.bind (run row27141Orientation.signs 6 0x869484636382863298b18261))).map Grid.toRows)
private def box27141_9_gram34_run32 : Option (Grid 12) := box27141_9_gram34_run32Rows.map Grid.ofRows
private theorem box27141_9_gram34_run32_eq : (box27141_9_gram34_run0.bind (run row27141Orientation.signs 6 0x869484636382863298b18261)) = box27141_9_gram34_run32 := by decide +kernel

private theorem box27141_9_gram34_run : box27141_9_gram33_left.bind (run row27141Orientation.signs 38 0x869484636382863298b18261325082a7b1658694a8638463a2635263a65398b186b1b681534132508640b1658694a3648064b654846354635263a65386535461536152615061634160416031) = box27141_9_gram34_run32 :=
  run_from_eq row27141Orientation.signs 32 6 0x869484636382863298b18261325082a7b1658694a8638463a2635263a65398b186b1b681534132508640b1658694a3648064b654846354635263a65386535461536152615061634160416031 box27141_9_gram34_run0_eq (box27141_9_gram34_run32_eq)

def box27141_9_gram34 : Tree 12 := .close 38 0x869484636382863298b18261325082a7b1658694a8638463a2635263a65398b186b1b681534132508640b1658694a3648064b654846354635263a65386535461536152615061634160416031
private theorem box27141_9_gram34_checked : box27141_9_gram34.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram33_left = true :=
  Tree.checkToFrom_close_eq box27141_9_gram34_run (by decide +kernel)

private def box27141_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram33_right.bind (run row27141Orientation.signs 14 0x526186b121308694849398b150413250b165b6915461526150616041))).map Grid.toRows)
private def box27141_9_gram35_run0 : Option (Grid 12) := box27141_9_gram35_run0Rows.map Grid.ofRows
private theorem box27141_9_gram35_run0_eq : (box27141_9_gram33_right.bind (run row27141Orientation.signs 14 0x526186b121308694849398b150413250b165b6915461526150616041)) = box27141_9_gram35_run0 := by decide +kernel

private theorem box27141_9_gram35_run : box27141_9_gram33_right.bind (run row27141Orientation.signs 14 0x526186b121308694849398b150413250b165b6915461526150616041) = box27141_9_gram35_run0 :=
  box27141_9_gram35_run0_eq

private def box27141_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram35_run0 0 0 4 6 (-58655165907004) false).map Grid.toRows)
private def box27141_9_gram35_left : Option (Grid 12) := box27141_9_gram35_leftRows.map Grid.ofRows
private theorem box27141_9_gram35_left_eq : splitChild? row27141Orientation.signs box27141_9_gram35_run0 0 0 4 6 (-58655165907004) false = box27141_9_gram35_left := by decide +kernel

private def box27141_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram35_run0 0 0 4 6 (-58655165907004) true).map Grid.toRows)
private def box27141_9_gram35_right : Option (Grid 12) := box27141_9_gram35_rightRows.map Grid.ofRows
private theorem box27141_9_gram35_right_eq : splitChild? row27141Orientation.signs box27141_9_gram35_run0 0 0 4 6 (-58655165907004) true = box27141_9_gram35_right := by decide +kernel

private def box27141_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram35_left.bind (run row27141Orientation.signs 32 0xa3525261532121303210a287216552a3a891826132a0a28786948463a263826132a098408640a28786948094a36490648463a263a8918261863121603250634090a486946394a964a164a06484636341604186316340))).map Grid.toRows)
private def box27141_9_gram36_run0 : Option (Grid 12) := box27141_9_gram36_run0Rows.map Grid.ofRows
private theorem box27141_9_gram36_run0_eq : (box27141_9_gram35_left.bind (run row27141Orientation.signs 32 0xa3525261532121303210a287216552a3a891826132a0a28786948463a263826132a098408640a28786948094a36490648463a263a8918261863121603250634090a486946394a964a164a06484636341604186316340)) = box27141_9_gram36_run0 := by decide +kernel

private def box27141_9_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram36_run0.bind (run row27141Orientation.signs 11 0xa3525261532121303210a287216552a3a891826132a0))).map Grid.toRows)
private def box27141_9_gram36_run32 : Option (Grid 12) := box27141_9_gram36_run32Rows.map Grid.ofRows
private theorem box27141_9_gram36_run32_eq : (box27141_9_gram36_run0.bind (run row27141Orientation.signs 11 0xa3525261532121303210a287216552a3a891826132a0)) = box27141_9_gram36_run32 := by decide +kernel

private theorem box27141_9_gram36_run : box27141_9_gram35_left.bind (run row27141Orientation.signs 43 0xa3525261532121303210a287216552a3a891826132a0a28786948463a263826132a098408640a28786948094a36490648463a263a8918261863121603250634090a486946394a964a164a06484636341604186316340) = box27141_9_gram36_run32 :=
  run_from_eq row27141Orientation.signs 32 11 0xa3525261532121303210a287216552a3a891826132a0a28786948463a263826132a098408640a28786948094a36490648463a263a8918261863121603250634090a486946394a964a164a06484636341604186316340 box27141_9_gram36_run0_eq (box27141_9_gram36_run32_eq)

def box27141_9_gram36 : Tree 12 := .close 43 0xa3525261532121303210a287216552a3a891826132a0a28786948463a263826132a098408640a28786948094a36490648463a263a8918261863121603250634090a486946394a964a164a06484636341604186316340
private theorem box27141_9_gram36_checked : box27141_9_gram36.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box27141_9_gram36_run (by decide +kernel)

private def box27141_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram35_right.bind (run row27141Orientation.signs 27 0x604360a26382a0628632826182a7a2878694a8638463a263a65382615341325086408694639484635463806150616341604186316340))).map Grid.toRows)
private def box27141_9_gram37_run0 : Option (Grid 12) := box27141_9_gram37_run0Rows.map Grid.ofRows
private theorem box27141_9_gram37_run0_eq : (box27141_9_gram35_right.bind (run row27141Orientation.signs 27 0x604360a26382a0628632826182a7a2878694a8638463a263a65382615341325086408694639484635463806150616341604186316340)) = box27141_9_gram37_run0 := by decide +kernel

private theorem box27141_9_gram37_run : box27141_9_gram35_right.bind (run row27141Orientation.signs 27 0x604360a26382a0628632826182a7a2878694a8638463a263a65382615341325086408694639484635463806150616341604186316340) = box27141_9_gram37_run0 :=
  box27141_9_gram37_run0_eq

def box27141_9_gram37 : Tree 12 := .close 27 0x604360a26382a0628632826182a7a2878694a8638463a263a65382615341325086408694639484635463806150616341604186316340
private theorem box27141_9_gram37_checked : box27141_9_gram37.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box27141_9_gram37_run (by decide +kernel)

def box27141_9_gram35 : Tree 12 := .split 14 0x526186b121308694849398b150413250b165b6915461526150616041 4 6 (-58655165907004) box27141_9_gram36 box27141_9_gram37
private theorem box27141_9_gram35_checked : box27141_9_gram35.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram33_right = true :=
  Tree.checkToFrom_split_eq box27141_9_gram35_run box27141_9_gram35_left_eq box27141_9_gram35_right_eq box27141_9_gram36_checked box27141_9_gram37_checked

def box27141_9_gram33 : Tree 12 := .split 4 0x213093a46394a964 1 6 (128772778220952) box27141_9_gram34 box27141_9_gram35
private theorem box27141_9_gram33_checked : box27141_9_gram33.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box27141_9_gram33_run box27141_9_gram33_left_eq box27141_9_gram33_right_eq box27141_9_gram34_checked box27141_9_gram35_checked

def box27141_9_gram25 : Tree 12 := .split 0 0x0 4 6 (-65722717716022) box27141_9_gram26 box27141_9_gram33
private theorem box27141_9_gram25_checked : box27141_9_gram25.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box27141_9_gram25_run box27141_9_gram25_left_eq box27141_9_gram25_right_eq box27141_9_gram26_checked box27141_9_gram33_checked

private def box27141_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram24_right.bind (run row27141Orientation.signs 19 0x8694846384a9869484a3a891325098b15261a0418631216063406310b165a164b69150616041))).map Grid.toRows)
private def box27141_9_gram38_run0 : Option (Grid 12) := box27141_9_gram38_run0Rows.map Grid.ofRows
private theorem box27141_9_gram38_run0_eq : (box27141_9_gram24_right.bind (run row27141Orientation.signs 19 0x8694846384a9869484a3a891325098b15261a0418631216063406310b165a164b69150616041)) = box27141_9_gram38_run0 := by decide +kernel

private theorem box27141_9_gram38_run : box27141_9_gram24_right.bind (run row27141Orientation.signs 19 0x8694846384a9869484a3a891325098b15261a0418631216063406310b165a164b69150616041) = box27141_9_gram38_run0 :=
  box27141_9_gram38_run0_eq

private def box27141_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram38_run0 0 0 4 6 (-65722717716022) false).map Grid.toRows)
private def box27141_9_gram38_left : Option (Grid 12) := box27141_9_gram38_leftRows.map Grid.ofRows
private theorem box27141_9_gram38_left_eq : splitChild? row27141Orientation.signs box27141_9_gram38_run0 0 0 4 6 (-65722717716022) false = box27141_9_gram38_left := by decide +kernel

private def box27141_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram38_run0 0 0 4 6 (-65722717716022) true).map Grid.toRows)
private def box27141_9_gram38_right : Option (Grid 12) := box27141_9_gram38_rightRows.map Grid.ofRows
private theorem box27141_9_gram38_right_eq : splitChild? row27141Orientation.signs box27141_9_gram38_run0 0 0 4 6 (-65722717716022) true = box27141_9_gram38_right := by decide +kernel

private def box27141_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram38_left.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_9_gram39_run0 : Option (Grid 12) := box27141_9_gram39_run0Rows.map Grid.ofRows
private theorem box27141_9_gram39_run0_eq : (box27141_9_gram38_left.bind (run row27141Orientation.signs 1 0x6041)) = box27141_9_gram39_run0 := by decide +kernel

private theorem box27141_9_gram39_run : box27141_9_gram38_left.bind (run row27141Orientation.signs 1 0x6041) = box27141_9_gram39_run0 :=
  box27141_9_gram39_run0_eq

def box27141_9_gram39 : Tree 12 := .close 1 0x6041
private theorem box27141_9_gram39_checked : box27141_9_gram39.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram38_left = true :=
  Tree.checkToFrom_close_eq box27141_9_gram39_run (by decide +kernel)

private def box27141_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram38_right.bind (run row27141Orientation.signs 32 0x21862165869452a3846398b132a09840864082a7a287809491848463a26398b1a891826132a0a28786949184846398b1a891826198408640869480949184a96490648463a263a653904398b186408694a3649364916480648463634186316340))).map Grid.toRows)
private def box27141_9_gram40_run0 : Option (Grid 12) := box27141_9_gram40_run0Rows.map Grid.ofRows
private theorem box27141_9_gram40_run0_eq : (box27141_9_gram38_right.bind (run row27141Orientation.signs 32 0x21862165869452a3846398b132a09840864082a7a287809491848463a26398b1a891826132a0a28786949184846398b1a891826198408640869480949184a96490648463a263a653904398b186408694a3649364916480648463634186316340)) = box27141_9_gram40_run0 := by decide +kernel

private def box27141_9_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram40_run0.bind (run row27141Orientation.signs 16 0x21862165869452a3846398b132a09840864082a7a287809491848463a26398b1))).map Grid.toRows)
private def box27141_9_gram40_run32 : Option (Grid 12) := box27141_9_gram40_run32Rows.map Grid.ofRows
private theorem box27141_9_gram40_run32_eq : (box27141_9_gram40_run0.bind (run row27141Orientation.signs 16 0x21862165869452a3846398b132a09840864082a7a287809491848463a26398b1)) = box27141_9_gram40_run32 := by decide +kernel

private theorem box27141_9_gram40_run : box27141_9_gram38_right.bind (run row27141Orientation.signs 48 0x21862165869452a3846398b132a09840864082a7a287809491848463a26398b1a891826132a0a28786949184846398b1a891826198408640869480949184a96490648463a263a653904398b186408694a3649364916480648463634186316340) = box27141_9_gram40_run32 :=
  run_from_eq row27141Orientation.signs 32 16 0x21862165869452a3846398b132a09840864082a7a287809491848463a26398b1a891826132a0a28786949184846398b1a891826198408640869480949184a96490648463a263a653904398b186408694a3649364916480648463634186316340 box27141_9_gram40_run0_eq (box27141_9_gram40_run32_eq)

def box27141_9_gram40 : Tree 12 := .close 48 0x21862165869452a3846398b132a09840864082a7a287809491848463a26398b1a891826132a0a28786949184846398b1a891826198408640869480949184a96490648463a263a653904398b186408694a3649364916480648463634186316340
private theorem box27141_9_gram40_checked : box27141_9_gram40.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box27141_9_gram40_run (by decide +kernel)

def box27141_9_gram38 : Tree 12 := .split 19 0x8694846384a9869484a3a891325098b15261a0418631216063406310b165a164b69150616041 4 6 (-65722717716022) box27141_9_gram39 box27141_9_gram40
private theorem box27141_9_gram38_checked : box27141_9_gram38.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box27141_9_gram38_run box27141_9_gram38_left_eq box27141_9_gram38_right_eq box27141_9_gram39_checked box27141_9_gram40_checked

def box27141_9_gram24 : Tree 12 := .split 3 0x93a463a4a964 1 6 (140016987361936) box27141_9_gram25 box27141_9_gram38
theorem box27141_9_gram24_checked : box27141_9_gram24.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box27141_9_gram24_run box27141_9_gram24_left_eq box27141_9_gram24_right_eq box27141_9_gram25_checked box27141_9_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
