module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_5_gram1005_run : box17503_5_gram1004_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram1004_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram1004_left

private def box17503_5_gram1005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1004_left 0 0 8 10 (-69117883029707) false).map Grid.toRows)
private def box17503_5_gram1005_left : Option (Grid 11) := box17503_5_gram1005_leftRows.map Grid.ofRows
private theorem box17503_5_gram1005_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1004_left 0 0 8 10 (-69117883029707) false = box17503_5_gram1005_left := by decide +kernel

private def box17503_5_gram1005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1004_left 0 0 8 10 (-69117883029707) true).map Grid.toRows)
private def box17503_5_gram1005_right : Option (Grid 11) := box17503_5_gram1005_rightRows.map Grid.ofRows
private theorem box17503_5_gram1005_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1004_left 0 0 8 10 (-69117883029707) true = box17503_5_gram1005_right := by decide +kernel

private theorem box17503_5_gram1006_run : box17503_5_gram1005_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram1005_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram1005_left

private def box17503_5_gram1006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1005_left 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram1006_left : Option (Grid 11) := box17503_5_gram1006_leftRows.map Grid.ofRows
private theorem box17503_5_gram1006_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1005_left 0 0 1 8 (122614586246532) false = box17503_5_gram1006_left := by decide +kernel

private def box17503_5_gram1006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1005_left 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram1006_right : Option (Grid 11) := box17503_5_gram1006_rightRows.map Grid.ofRows
private theorem box17503_5_gram1006_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1005_left 0 0 1 8 (122614586246532) true = box17503_5_gram1006_right := by decide +kernel

private def box17503_5_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1006_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_5_gram1007_run0 : Option (Grid 11) := box17503_5_gram1007_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1007_run0_eq : (box17503_5_gram1006_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_5_gram1007_run0 := by decide +kernel

private theorem box17503_5_gram1007_run : box17503_5_gram1006_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_5_gram1007_run0 :=
  box17503_5_gram1007_run0_eq

private def box17503_5_gram1007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1007_run0 0 0 1 10 (158493211937338) false).map Grid.toRows)
private def box17503_5_gram1007_left : Option (Grid 11) := box17503_5_gram1007_leftRows.map Grid.ofRows
private theorem box17503_5_gram1007_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1007_run0 0 0 1 10 (158493211937338) false = box17503_5_gram1007_left := by decide +kernel

private def box17503_5_gram1007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1007_run0 0 0 1 10 (158493211937338) true).map Grid.toRows)
private def box17503_5_gram1007_right : Option (Grid 11) := box17503_5_gram1007_rightRows.map Grid.ofRows
private theorem box17503_5_gram1007_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1007_run0 0 0 1 10 (158493211937338) true = box17503_5_gram1007_right := by decide +kernel

private def box17503_5_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1007_left.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a081))).map Grid.toRows)
private def box17503_5_gram1008_run0 : Option (Grid 11) := box17503_5_gram1008_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1008_run0_eq : (box17503_5_gram1007_left.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a081)) = box17503_5_gram1008_run0 := by decide +kernel

private theorem box17503_5_gram1008_run : box17503_5_gram1007_left.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a081) = box17503_5_gram1008_run0 :=
  box17503_5_gram1008_run0_eq

private def box17503_5_gram1008_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1008_run0 0 0 8 10 (-81885787159369) false).map Grid.toRows)
private def box17503_5_gram1008_left : Option (Grid 11) := box17503_5_gram1008_leftRows.map Grid.ofRows
private theorem box17503_5_gram1008_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1008_run0 0 0 8 10 (-81885787159369) false = box17503_5_gram1008_left := by decide +kernel

private def box17503_5_gram1008_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1008_run0 0 0 8 10 (-81885787159369) true).map Grid.toRows)
private def box17503_5_gram1008_right : Option (Grid 11) := box17503_5_gram1008_rightRows.map Grid.ofRows
private theorem box17503_5_gram1008_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1008_run0 0 0 8 10 (-81885787159369) true = box17503_5_gram1008_right := by decide +kernel

private def box17503_5_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1008_left.bind (run row17503Orientation.signs 8 0xa84084104098905292a1a98121a0a920a28592859184954393814381908184a082a09062605254a14081a251215053a851a850a891849084a38184a0))).map Grid.toRows)
private def box17503_5_gram1009_run0 : Option (Grid 11) := box17503_5_gram1009_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1009_run0_eq : (box17503_5_gram1008_left.bind (run row17503Orientation.signs 8 0xa84084104098905292a1a98121a0a920a28592859184954393814381908184a082a09062605254a14081a251215053a851a850a891849084a38184a0)) = box17503_5_gram1009_run0 := by decide +kernel

private def box17503_5_gram1009_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1009_run0.bind (run row17503Orientation.signs 8 0xa84084104098905292a1a98121a0a920a28592859184954393814381908184a082a09062605254a14081a251))).map Grid.toRows)
private def box17503_5_gram1009_run8 : Option (Grid 11) := box17503_5_gram1009_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1009_run8_eq : (box17503_5_gram1009_run0.bind (run row17503Orientation.signs 8 0xa84084104098905292a1a98121a0a920a28592859184954393814381908184a082a09062605254a14081a251)) = box17503_5_gram1009_run8 := by decide +kernel

private def box17503_5_gram1009_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1009_run8.bind (run row17503Orientation.signs 8 0xa84084104098905292a1a98121a0a920a28592859184954393814381))).map Grid.toRows)
private def box17503_5_gram1009_run16 : Option (Grid 11) := box17503_5_gram1009_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1009_run16_eq : (box17503_5_gram1009_run8.bind (run row17503Orientation.signs 8 0xa84084104098905292a1a98121a0a920a28592859184954393814381)) = box17503_5_gram1009_run16 := by decide +kernel

private def box17503_5_gram1009_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1009_run16.bind (run row17503Orientation.signs 6 0xa84084104098905292a1a981))).map Grid.toRows)
private def box17503_5_gram1009_run24 : Option (Grid 11) := box17503_5_gram1009_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1009_run24_eq : (box17503_5_gram1009_run16.bind (run row17503Orientation.signs 6 0xa84084104098905292a1a981)) = box17503_5_gram1009_run24 := by decide +kernel

private theorem box17503_5_gram1009_run : box17503_5_gram1008_left.bind (run row17503Orientation.signs 30 0xa84084104098905292a1a98121a0a920a28592859184954393814381908184a082a09062605254a14081a251215053a851a850a891849084a38184a0) = box17503_5_gram1009_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa84084104098905292a1a98121a0a920a28592859184954393814381908184a082a09062605254a14081a251215053a851a850a891849084a38184a0 box17503_5_gram1009_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa84084104098905292a1a98121a0a920a28592859184954393814381908184a082a09062605254a14081a251 box17503_5_gram1009_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa84084104098905292a1a98121a0a920a28592859184954393814381 box17503_5_gram1009_run16_eq (box17503_5_gram1009_run24_eq)))

def box17503_5_gram1009 : Tree 11 := .close 30 0xa84084104098905292a1a98121a0a920a28592859184954393814381908184a082a09062605254a14081a251215053a851a850a891849084a38184a0
private theorem box17503_5_gram1009_checked : box17503_5_gram1009.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1008_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1009_run (by decide +kernel)

private def box17503_5_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1008_right.bind (run row17503Orientation.signs 8 0xa14242a021a04298a28592a1a98182a0a285918484a082a0a25050a8a081))).map Grid.toRows)
private def box17503_5_gram1010_run0 : Option (Grid 11) := box17503_5_gram1010_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1010_run0_eq : (box17503_5_gram1008_right.bind (run row17503Orientation.signs 8 0xa14242a021a04298a28592a1a98182a0a285918484a082a0a25050a8a081)) = box17503_5_gram1010_run0 := by decide +kernel

private def box17503_5_gram1010_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1010_run0.bind (run row17503Orientation.signs 7 0xa14242a021a04298a28592a1a981))).map Grid.toRows)
private def box17503_5_gram1010_run8 : Option (Grid 11) := box17503_5_gram1010_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1010_run8_eq : (box17503_5_gram1010_run0.bind (run row17503Orientation.signs 7 0xa14242a021a04298a28592a1a981)) = box17503_5_gram1010_run8 := by decide +kernel

private theorem box17503_5_gram1010_run : box17503_5_gram1008_right.bind (run row17503Orientation.signs 15 0xa14242a021a04298a28592a1a98182a0a285918484a082a0a25050a8a081) = box17503_5_gram1010_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa14242a021a04298a28592a1a98182a0a285918484a082a0a25050a8a081 box17503_5_gram1010_run0_eq (box17503_5_gram1010_run8_eq)

def box17503_5_gram1010 : Tree 11 := .close 15 0xa14242a021a04298a28592a1a98182a0a285918484a082a0a25050a8a081
private theorem box17503_5_gram1010_checked : box17503_5_gram1010.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1008_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1010_run (by decide +kernel)

def box17503_5_gram1008 : Tree 11 := .split 6 0x904151a4918484a140a1a081 8 10 (-81885787159369) box17503_5_gram1009 box17503_5_gram1010
private theorem box17503_5_gram1008_checked : box17503_5_gram1008.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1007_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1008_run box17503_5_gram1008_left_eq box17503_5_gram1008_right_eq box17503_5_gram1009_checked box17503_5_gram1010_checked

private def box17503_5_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1007_right.bind (run row17503Orientation.signs 3 0x51a4a081a041))).map Grid.toRows)
private def box17503_5_gram1011_run0 : Option (Grid 11) := box17503_5_gram1011_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1011_run0_eq : (box17503_5_gram1007_right.bind (run row17503Orientation.signs 3 0x51a4a081a041)) = box17503_5_gram1011_run0 := by decide +kernel

private theorem box17503_5_gram1011_run : box17503_5_gram1007_right.bind (run row17503Orientation.signs 3 0x51a4a081a041) = box17503_5_gram1011_run0 :=
  box17503_5_gram1011_run0_eq

private def box17503_5_gram1011_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1011_run0 0 0 8 10 (-81885787159369) false).map Grid.toRows)
private def box17503_5_gram1011_left : Option (Grid 11) := box17503_5_gram1011_leftRows.map Grid.ofRows
private theorem box17503_5_gram1011_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1011_run0 0 0 8 10 (-81885787159369) false = box17503_5_gram1011_left := by decide +kernel

private def box17503_5_gram1011_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1011_run0 0 0 8 10 (-81885787159369) true).map Grid.toRows)
private def box17503_5_gram1011_right : Option (Grid 11) := box17503_5_gram1011_rightRows.map Grid.ofRows
private theorem box17503_5_gram1011_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1011_run0 0 0 8 10 (-81885787159369) true = box17503_5_gram1011_right := by decide +kernel

private def box17503_5_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1011_left.bind (run row17503Orientation.signs 8 0x90419062928591a49543a9819381a28582a0a28591a4605254a14381408182a0a25053a851a850a884a1a381))).map Grid.toRows)
private def box17503_5_gram1012_run0 : Option (Grid 11) := box17503_5_gram1012_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1012_run0_eq : (box17503_5_gram1011_left.bind (run row17503Orientation.signs 8 0x90419062928591a49543a9819381a28582a0a28591a4605254a14381408182a0a25053a851a850a884a1a381)) = box17503_5_gram1012_run0 := by decide +kernel

private def box17503_5_gram1012_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1012_run0.bind (run row17503Orientation.signs 8 0x90419062928591a49543a9819381a28582a0a28591a4605254a14381))).map Grid.toRows)
private def box17503_5_gram1012_run8 : Option (Grid 11) := box17503_5_gram1012_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1012_run8_eq : (box17503_5_gram1012_run0.bind (run row17503Orientation.signs 8 0x90419062928591a49543a9819381a28582a0a28591a4605254a14381)) = box17503_5_gram1012_run8 := by decide +kernel

private def box17503_5_gram1012_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1012_run8.bind (run row17503Orientation.signs 6 0x90419062928591a49543a981))).map Grid.toRows)
private def box17503_5_gram1012_run16 : Option (Grid 11) := box17503_5_gram1012_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1012_run16_eq : (box17503_5_gram1012_run8.bind (run row17503Orientation.signs 6 0x90419062928591a49543a981)) = box17503_5_gram1012_run16 := by decide +kernel

private theorem box17503_5_gram1012_run : box17503_5_gram1011_left.bind (run row17503Orientation.signs 22 0x90419062928591a49543a9819381a28582a0a28591a4605254a14381408182a0a25053a851a850a884a1a381) = box17503_5_gram1012_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x90419062928591a49543a9819381a28582a0a28591a4605254a14381408182a0a25053a851a850a884a1a381 box17503_5_gram1012_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x90419062928591a49543a9819381a28582a0a28591a4605254a14381 box17503_5_gram1012_run8_eq (box17503_5_gram1012_run16_eq))

private def box17503_5_gram1012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1012_run16 0 0 1 8 (110250863233233) false).map Grid.toRows)
private def box17503_5_gram1012_left : Option (Grid 11) := box17503_5_gram1012_leftRows.map Grid.ofRows
private theorem box17503_5_gram1012_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1012_run16 0 0 1 8 (110250863233233) false = box17503_5_gram1012_left := by decide +kernel

private def box17503_5_gram1012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1012_run16 0 0 1 8 (110250863233233) true).map Grid.toRows)
private def box17503_5_gram1012_right : Option (Grid 11) := box17503_5_gram1012_rightRows.map Grid.ofRows
private theorem box17503_5_gram1012_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1012_run16 0 0 1 8 (110250863233233) true = box17503_5_gram1012_right := by decide +kernel

private def box17503_5_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1012_left.bind (run row17503Orientation.signs 8 0x905292a19081a94121a09180a920928591849084954384a14381a0818031))).map Grid.toRows)
private def box17503_5_gram1013_run0 : Option (Grid 11) := box17503_5_gram1013_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1013_run0_eq : (box17503_5_gram1012_left.bind (run row17503Orientation.signs 8 0x905292a19081a94121a09180a920928591849084954384a14381a0818031)) = box17503_5_gram1013_run0 := by decide +kernel

private def box17503_5_gram1013_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1013_run0.bind (run row17503Orientation.signs 7 0x905292a19081a94121a09180a920))).map Grid.toRows)
private def box17503_5_gram1013_run8 : Option (Grid 11) := box17503_5_gram1013_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1013_run8_eq : (box17503_5_gram1013_run0.bind (run row17503Orientation.signs 7 0x905292a19081a94121a09180a920)) = box17503_5_gram1013_run8 := by decide +kernel

private theorem box17503_5_gram1013_run : box17503_5_gram1012_left.bind (run row17503Orientation.signs 15 0x905292a19081a94121a09180a920928591849084954384a14381a0818031) = box17503_5_gram1013_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x905292a19081a94121a09180a920928591849084954384a14381a0818031 box17503_5_gram1013_run0_eq (box17503_5_gram1013_run8_eq)

def box17503_5_gram1013 : Tree 11 := .close 15 0x905292a19081a94121a09180a920928591849084954384a14381a0818031
private theorem box17503_5_gram1013_checked : box17503_5_gram1013.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1012_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1013_run (by decide +kernel)

private def box17503_5_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1012_right.bind (run row17503Orientation.signs 8 0x90a2905292a1908121a091a891849084a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram1014_run0 : Option (Grid 11) := box17503_5_gram1014_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1014_run0_eq : (box17503_5_gram1012_right.bind (run row17503Orientation.signs 8 0x90a2905292a1908121a091a891849084a94384a1a981a38193814381a0818031)) = box17503_5_gram1014_run0 := by decide +kernel

private def box17503_5_gram1014_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1014_run0.bind (run row17503Orientation.signs 8 0x90a2905292a1908121a091a891849084))).map Grid.toRows)
private def box17503_5_gram1014_run8 : Option (Grid 11) := box17503_5_gram1014_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1014_run8_eq : (box17503_5_gram1014_run0.bind (run row17503Orientation.signs 8 0x90a2905292a1908121a091a891849084)) = box17503_5_gram1014_run8 := by decide +kernel

private theorem box17503_5_gram1014_run : box17503_5_gram1012_right.bind (run row17503Orientation.signs 16 0x90a2905292a1908121a091a891849084a94384a1a981a38193814381a0818031) = box17503_5_gram1014_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x90a2905292a1908121a091a891849084a94384a1a981a38193814381a0818031 box17503_5_gram1014_run0_eq (box17503_5_gram1014_run8_eq)

def box17503_5_gram1014 : Tree 11 := .close 16 0x90a2905292a1908121a091a891849084a94384a1a981a38193814381a0818031
private theorem box17503_5_gram1014_checked : box17503_5_gram1014.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1012_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1014_run (by decide +kernel)

def box17503_5_gram1012 : Tree 11 := .split 22 0x90419062928591a49543a9819381a28582a0a28591a4605254a14381408182a0a25053a851a850a884a1a381 1 8 (110250863233233) box17503_5_gram1013 box17503_5_gram1014
private theorem box17503_5_gram1012_checked : box17503_5_gram1012.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1011_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1012_run box17503_5_gram1012_left_eq box17503_5_gram1012_right_eq box17503_5_gram1013_checked box17503_5_gram1014_checked

private def box17503_5_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1011_right.bind (run row17503Orientation.signs 8 0xa094905292a121a0a980a920a28592859543906292a1a9819381908182a0a28591849084605254a1904184a082a0a250431053a851a850a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_5_gram1015_run0 : Option (Grid 11) := box17503_5_gram1015_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1015_run0_eq : (box17503_5_gram1011_right.bind (run row17503Orientation.signs 8 0xa094905292a121a0a980a920a28592859543906292a1a9819381908182a0a28591849084605254a1904184a082a0a250431053a851a850a8918484a140a1a381a081)) = box17503_5_gram1015_run0 := by decide +kernel

private def box17503_5_gram1015_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1015_run0.bind (run row17503Orientation.signs 8 0xa094905292a121a0a980a920a28592859543906292a1a9819381908182a0a28591849084605254a1904184a082a0a2504310))).map Grid.toRows)
private def box17503_5_gram1015_run8 : Option (Grid 11) := box17503_5_gram1015_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1015_run8_eq : (box17503_5_gram1015_run0.bind (run row17503Orientation.signs 8 0xa094905292a121a0a980a920a28592859543906292a1a9819381908182a0a28591849084605254a1904184a082a0a2504310)) = box17503_5_gram1015_run8 := by decide +kernel

private def box17503_5_gram1015_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1015_run8.bind (run row17503Orientation.signs 8 0xa094905292a121a0a980a920a28592859543906292a1a9819381908182a0a2859184))).map Grid.toRows)
private def box17503_5_gram1015_run16 : Option (Grid 11) := box17503_5_gram1015_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1015_run16_eq : (box17503_5_gram1015_run8.bind (run row17503Orientation.signs 8 0xa094905292a121a0a980a920a28592859543906292a1a9819381908182a0a2859184)) = box17503_5_gram1015_run16 := by decide +kernel

private def box17503_5_gram1015_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1015_run16.bind (run row17503Orientation.signs 8 0xa094905292a121a0a980a920a28592859543))).map Grid.toRows)
private def box17503_5_gram1015_run24 : Option (Grid 11) := box17503_5_gram1015_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1015_run24_eq : (box17503_5_gram1015_run16.bind (run row17503Orientation.signs 8 0xa094905292a121a0a980a920a28592859543)) = box17503_5_gram1015_run24 := by decide +kernel

private def box17503_5_gram1015_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1015_run24.bind (run row17503Orientation.signs 1 0xa094))).map Grid.toRows)
private def box17503_5_gram1015_run32 : Option (Grid 11) := box17503_5_gram1015_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1015_run32_eq : (box17503_5_gram1015_run24.bind (run row17503Orientation.signs 1 0xa094)) = box17503_5_gram1015_run32 := by decide +kernel

private theorem box17503_5_gram1015_run : box17503_5_gram1011_right.bind (run row17503Orientation.signs 33 0xa094905292a121a0a980a920a28592859543906292a1a9819381908182a0a28591849084605254a1904184a082a0a250431053a851a850a8918484a140a1a381a081) = box17503_5_gram1015_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa094905292a121a0a980a920a28592859543906292a1a9819381908182a0a28591849084605254a1904184a082a0a250431053a851a850a8918484a140a1a381a081 box17503_5_gram1015_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa094905292a121a0a980a920a28592859543906292a1a9819381908182a0a28591849084605254a1904184a082a0a2504310 box17503_5_gram1015_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa094905292a121a0a980a920a28592859543906292a1a9819381908182a0a2859184 box17503_5_gram1015_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa094905292a121a0a980a920a28592859543 box17503_5_gram1015_run24_eq (box17503_5_gram1015_run32_eq))))

def box17503_5_gram1015 : Tree 11 := .close 33 0xa094905292a121a0a980a920a28592859543906292a1a9819381908182a0a28591849084605254a1904184a082a0a250431053a851a850a8918484a140a1a381a081
private theorem box17503_5_gram1015_checked : box17503_5_gram1015.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1011_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1015_run (by decide +kernel)

def box17503_5_gram1011 : Tree 11 := .split 3 0x51a4a081a041 8 10 (-81885787159369) box17503_5_gram1012 box17503_5_gram1015
private theorem box17503_5_gram1011_checked : box17503_5_gram1011.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1007_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1011_run box17503_5_gram1011_left_eq box17503_5_gram1011_right_eq box17503_5_gram1012_checked box17503_5_gram1015_checked

def box17503_5_gram1007 : Tree 11 := .split 1 0x8031 1 10 (158493211937338) box17503_5_gram1008 box17503_5_gram1011
private theorem box17503_5_gram1007_checked : box17503_5_gram1007.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1006_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1007_run box17503_5_gram1007_left_eq box17503_5_gram1007_right_eq box17503_5_gram1008_checked box17503_5_gram1011_checked

private def box17503_5_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1006_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_5_gram1016_run0 : Option (Grid 11) := box17503_5_gram1016_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1016_run0_eq : (box17503_5_gram1006_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_5_gram1016_run0 := by decide +kernel

private theorem box17503_5_gram1016_run : box17503_5_gram1006_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_5_gram1016_run0 :=
  box17503_5_gram1016_run0_eq

private def box17503_5_gram1016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1016_run0 0 0 1 10 (158493211937338) false).map Grid.toRows)
private def box17503_5_gram1016_left : Option (Grid 11) := box17503_5_gram1016_leftRows.map Grid.ofRows
private theorem box17503_5_gram1016_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1016_run0 0 0 1 10 (158493211937338) false = box17503_5_gram1016_left := by decide +kernel

private def box17503_5_gram1016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1016_run0 0 0 1 10 (158493211937338) true).map Grid.toRows)
private def box17503_5_gram1016_right : Option (Grid 11) := box17503_5_gram1016_rightRows.map Grid.ofRows
private theorem box17503_5_gram1016_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1016_run0 0 0 1 10 (158493211937338) true = box17503_5_gram1016_right := by decide +kernel

private def box17503_5_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1016_left.bind (run row17503Orientation.signs 8 0x91a4a981903191a4a981938191a451a4))).map Grid.toRows)
private def box17503_5_gram1017_run0 : Option (Grid 11) := box17503_5_gram1017_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1017_run0_eq : (box17503_5_gram1016_left.bind (run row17503Orientation.signs 8 0x91a4a981903191a4a981938191a451a4)) = box17503_5_gram1017_run0 := by decide +kernel

private theorem box17503_5_gram1017_run : box17503_5_gram1016_left.bind (run row17503Orientation.signs 8 0x91a4a981903191a4a981938191a451a4) = box17503_5_gram1017_run0 :=
  box17503_5_gram1017_run0_eq

private def box17503_5_gram1017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1017_run0 0 0 8 10 (-81885787159369) false).map Grid.toRows)
private def box17503_5_gram1017_left : Option (Grid 11) := box17503_5_gram1017_leftRows.map Grid.ofRows
private theorem box17503_5_gram1017_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1017_run0 0 0 8 10 (-81885787159369) false = box17503_5_gram1017_left := by decide +kernel

private def box17503_5_gram1017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1017_run0 0 0 8 10 (-81885787159369) true).map Grid.toRows)
private def box17503_5_gram1017_right : Option (Grid 11) := box17503_5_gram1017_rightRows.map Grid.ofRows
private theorem box17503_5_gram1017_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1017_run0 0 0 8 10 (-81885787159369) true = box17503_5_gram1017_right := by decide +kernel

private def box17503_5_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1017_left.bind (run row17503Orientation.signs 8 0x91a454a1a25153a891a851a884a1a981a381))).map Grid.toRows)
private def box17503_5_gram1018_run0 : Option (Grid 11) := box17503_5_gram1018_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1018_run0_eq : (box17503_5_gram1017_left.bind (run row17503Orientation.signs 8 0x91a454a1a25153a891a851a884a1a981a381)) = box17503_5_gram1018_run0 := by decide +kernel

private def box17503_5_gram1018_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1018_run0.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_5_gram1018_run8 : Option (Grid 11) := box17503_5_gram1018_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1018_run8_eq : (box17503_5_gram1018_run0.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_5_gram1018_run8 := by decide +kernel

private theorem box17503_5_gram1018_run : box17503_5_gram1017_left.bind (run row17503Orientation.signs 9 0x91a454a1a25153a891a851a884a1a981a381) = box17503_5_gram1018_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91a454a1a25153a891a851a884a1a981a381 box17503_5_gram1018_run0_eq (box17503_5_gram1018_run8_eq)

private def box17503_5_gram1018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1018_run8 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram1018_left : Option (Grid 11) := box17503_5_gram1018_leftRows.map Grid.ofRows
private theorem box17503_5_gram1018_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1018_run8 0 0 1 8 (134978309259830) false = box17503_5_gram1018_left := by decide +kernel

private def box17503_5_gram1018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1018_run8 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram1018_right : Option (Grid 11) := box17503_5_gram1018_rightRows.map Grid.ofRows
private theorem box17503_5_gram1018_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1018_run8 0 0 1 8 (134978309259830) true = box17503_5_gram1018_right := by decide +kernel

private def box17503_5_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1018_left.bind (run row17503Orientation.signs 8 0x953292a19381a9212130a920321032a921a995a893a8a985a285928591a4a94395439062605254a192a1938143819081a25182a0a250215053a891a851a850a8a9859543904384a1a38193814381a08140818031))).map Grid.toRows)
private def box17503_5_gram1019_run0 : Option (Grid 11) := box17503_5_gram1019_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1019_run0_eq : (box17503_5_gram1018_left.bind (run row17503Orientation.signs 8 0x953292a19381a9212130a920321032a921a995a893a8a985a285928591a4a94395439062605254a192a1938143819081a25182a0a250215053a891a851a850a8a9859543904384a1a38193814381a08140818031)) = box17503_5_gram1019_run0 := by decide +kernel

private def box17503_5_gram1019_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1019_run0.bind (run row17503Orientation.signs 8 0x953292a19381a9212130a920321032a921a995a893a8a985a285928591a4a94395439062605254a192a1938143819081a25182a0a250215053a891a851a850a8a9859543))).map Grid.toRows)
private def box17503_5_gram1019_run8 : Option (Grid 11) := box17503_5_gram1019_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1019_run8_eq : (box17503_5_gram1019_run0.bind (run row17503Orientation.signs 8 0x953292a19381a9212130a920321032a921a995a893a8a985a285928591a4a94395439062605254a192a1938143819081a25182a0a250215053a891a851a850a8a9859543)) = box17503_5_gram1019_run8 := by decide +kernel

private def box17503_5_gram1019_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1019_run8.bind (run row17503Orientation.signs 8 0x953292a19381a9212130a920321032a921a995a893a8a985a285928591a4a94395439062605254a192a1938143819081a25182a0))).map Grid.toRows)
private def box17503_5_gram1019_run16 : Option (Grid 11) := box17503_5_gram1019_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1019_run16_eq : (box17503_5_gram1019_run8.bind (run row17503Orientation.signs 8 0x953292a19381a9212130a920321032a921a995a893a8a985a285928591a4a94395439062605254a192a1938143819081a25182a0)) = box17503_5_gram1019_run16 := by decide +kernel

private def box17503_5_gram1019_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1019_run16.bind (run row17503Orientation.signs 8 0x953292a19381a9212130a920321032a921a995a893a8a985a285928591a4a94395439062))).map Grid.toRows)
private def box17503_5_gram1019_run24 : Option (Grid 11) := box17503_5_gram1019_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1019_run24_eq : (box17503_5_gram1019_run16.bind (run row17503Orientation.signs 8 0x953292a19381a9212130a920321032a921a995a893a8a985a285928591a4a94395439062)) = box17503_5_gram1019_run24 := by decide +kernel

private def box17503_5_gram1019_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1019_run24.bind (run row17503Orientation.signs 8 0x953292a19381a9212130a920321032a921a995a8))).map Grid.toRows)
private def box17503_5_gram1019_run32 : Option (Grid 11) := box17503_5_gram1019_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1019_run32_eq : (box17503_5_gram1019_run24.bind (run row17503Orientation.signs 8 0x953292a19381a9212130a920321032a921a995a8)) = box17503_5_gram1019_run32 := by decide +kernel

private def box17503_5_gram1019_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1019_run32.bind (run row17503Orientation.signs 2 0x953292a1))).map Grid.toRows)
private def box17503_5_gram1019_run40 : Option (Grid 11) := box17503_5_gram1019_run40Rows.map Grid.ofRows
private theorem box17503_5_gram1019_run40_eq : (box17503_5_gram1019_run32.bind (run row17503Orientation.signs 2 0x953292a1)) = box17503_5_gram1019_run40 := by decide +kernel

private theorem box17503_5_gram1019_run : box17503_5_gram1018_left.bind (run row17503Orientation.signs 42 0x953292a19381a9212130a920321032a921a995a893a8a985a285928591a4a94395439062605254a192a1938143819081a25182a0a250215053a891a851a850a8a9859543904384a1a38193814381a08140818031) = box17503_5_gram1019_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x953292a19381a9212130a920321032a921a995a893a8a985a285928591a4a94395439062605254a192a1938143819081a25182a0a250215053a891a851a850a8a9859543904384a1a38193814381a08140818031 box17503_5_gram1019_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x953292a19381a9212130a920321032a921a995a893a8a985a285928591a4a94395439062605254a192a1938143819081a25182a0a250215053a891a851a850a8a9859543 box17503_5_gram1019_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x953292a19381a9212130a920321032a921a995a893a8a985a285928591a4a94395439062605254a192a1938143819081a25182a0 box17503_5_gram1019_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x953292a19381a9212130a920321032a921a995a893a8a985a285928591a4a94395439062 box17503_5_gram1019_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x953292a19381a9212130a920321032a921a995a8 box17503_5_gram1019_run32_eq (box17503_5_gram1019_run40_eq)))))

def box17503_5_gram1019 : Tree 11 := .close 42 0x953292a19381a9212130a920321032a921a995a893a8a985a285928591a4a94395439062605254a192a1938143819081a25182a0a250215053a891a851a850a8a9859543904384a1a38193814381a08140818031
private theorem box17503_5_gram1019_checked : box17503_5_gram1019.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1018_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1019_run (by decide +kernel)

private def box17503_5_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1018_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a9439381438182a091a8a985954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram1020_run0 : Option (Grid 11) := box17503_5_gram1020_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1020_run0_eq : (box17503_5_gram1018_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a9439381438182a091a8a985954384a1a38193814381a0818031)) = box17503_5_gram1020_run0 := by decide +kernel

private def box17503_5_gram1020_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1020_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a9439381438182a091a8))).map Grid.toRows)
private def box17503_5_gram1020_run8 : Option (Grid 11) := box17503_5_gram1020_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1020_run8_eq : (box17503_5_gram1020_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a9439381438182a091a8)) = box17503_5_gram1020_run8 := by decide +kernel

private def box17503_5_gram1020_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1020_run8.bind (run row17503Orientation.signs 3 0x312032a921a9))).map Grid.toRows)
private def box17503_5_gram1020_run16 : Option (Grid 11) := box17503_5_gram1020_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1020_run16_eq : (box17503_5_gram1020_run8.bind (run row17503Orientation.signs 3 0x312032a921a9)) = box17503_5_gram1020_run16 := by decide +kernel

private theorem box17503_5_gram1020_run : box17503_5_gram1018_right.bind (run row17503Orientation.signs 19 0x312032a921a993a8a28591a4a9439381438182a091a8a985954384a1a38193814381a0818031) = box17503_5_gram1020_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x312032a921a993a8a28591a4a9439381438182a091a8a985954384a1a38193814381a0818031 box17503_5_gram1020_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x312032a921a993a8a28591a4a9439381438182a091a8 box17503_5_gram1020_run8_eq (box17503_5_gram1020_run16_eq))

def box17503_5_gram1020 : Tree 11 := .close 19 0x312032a921a993a8a28591a4a9439381438182a091a8a985954384a1a38193814381a0818031
private theorem box17503_5_gram1020_checked : box17503_5_gram1020.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1018_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1020_run (by decide +kernel)

def box17503_5_gram1018 : Tree 11 := .split 9 0x91a454a1a25153a891a851a884a1a981a381 1 8 (134978309259830) box17503_5_gram1019 box17503_5_gram1020
private theorem box17503_5_gram1018_checked : box17503_5_gram1018.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1017_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1018_run box17503_5_gram1018_left_eq box17503_5_gram1018_right_eq box17503_5_gram1019_checked box17503_5_gram1020_checked

private def box17503_5_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1017_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a1a25153a851a884a1a381a081))).map Grid.toRows)
private def box17503_5_gram1021_run0 : Option (Grid 11) := box17503_5_gram1021_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1021_run0_eq : (box17503_5_gram1017_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a1a25153a851a884a1a381a081)) = box17503_5_gram1021_run0 := by decide +kernel

private def box17503_5_gram1021_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1021_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_5_gram1021_run8 : Option (Grid 11) := box17503_5_gram1021_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1021_run8_eq : (box17503_5_gram1021_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_5_gram1021_run8 := by decide +kernel

private theorem box17503_5_gram1021_run : box17503_5_gram1017_right.bind (run row17503Orientation.signs 11 0xa28582a0a28582a054a1a25153a851a884a1a381a081) = box17503_5_gram1021_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a054a1a25153a851a884a1a381a081 box17503_5_gram1021_run0_eq (box17503_5_gram1021_run8_eq)

private def box17503_5_gram1021_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1021_run8 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram1021_left : Option (Grid 11) := box17503_5_gram1021_leftRows.map Grid.ofRows
private theorem box17503_5_gram1021_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1021_run8 0 0 1 8 (134978309259830) false = box17503_5_gram1021_left := by decide +kernel

private def box17503_5_gram1021_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1021_run8 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram1021_right : Option (Grid 11) := box17503_5_gram1021_rightRows.map Grid.ofRows
private theorem box17503_5_gram1021_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1021_run8 0 0 1 8 (134978309259830) true = box17503_5_gram1021_right := by decide +kernel

private def box17503_5_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1021_left.bind (run row17503Orientation.signs 8 0x4098905292a1a981408121a050a89184954384a14381a0818031))).map Grid.toRows)
private def box17503_5_gram1022_run0 : Option (Grid 11) := box17503_5_gram1022_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1022_run0_eq : (box17503_5_gram1021_left.bind (run row17503Orientation.signs 8 0x4098905292a1a981408121a050a89184954384a14381a0818031)) = box17503_5_gram1022_run0 := by decide +kernel

private def box17503_5_gram1022_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1022_run0.bind (run row17503Orientation.signs 5 0x4098905292a1a9814081))).map Grid.toRows)
private def box17503_5_gram1022_run8 : Option (Grid 11) := box17503_5_gram1022_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1022_run8_eq : (box17503_5_gram1022_run0.bind (run row17503Orientation.signs 5 0x4098905292a1a9814081)) = box17503_5_gram1022_run8 := by decide +kernel

private theorem box17503_5_gram1022_run : box17503_5_gram1021_left.bind (run row17503Orientation.signs 13 0x4098905292a1a981408121a050a89184954384a14381a0818031) = box17503_5_gram1022_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x4098905292a1a981408121a050a89184954384a14381a0818031 box17503_5_gram1022_run0_eq (box17503_5_gram1022_run8_eq)

def box17503_5_gram1022 : Tree 11 := .close 13 0x4098905292a1a981408121a050a89184954384a14381a0818031
private theorem box17503_5_gram1022_checked : box17503_5_gram1022.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1021_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1022_run (by decide +kernel)

private def box17503_5_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1021_right.bind (run row17503Orientation.signs 8 0x431040988094905292a14381408121a091a850a89184a943954384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram1023_run0 : Option (Grid 11) := box17503_5_gram1023_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1023_run0_eq : (box17503_5_gram1021_right.bind (run row17503Orientation.signs 8 0x431040988094905292a14381408121a091a850a89184a943954384a1a981a38193814381a0818031)) = box17503_5_gram1023_run0 := by decide +kernel

private def box17503_5_gram1023_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1023_run0.bind (run row17503Orientation.signs 8 0x431040988094905292a14381408121a091a850a89184a943))).map Grid.toRows)
private def box17503_5_gram1023_run8 : Option (Grid 11) := box17503_5_gram1023_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1023_run8_eq : (box17503_5_gram1023_run0.bind (run row17503Orientation.signs 8 0x431040988094905292a14381408121a091a850a89184a943)) = box17503_5_gram1023_run8 := by decide +kernel

private def box17503_5_gram1023_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1023_run8.bind (run row17503Orientation.signs 4 0x4310409880949052))).map Grid.toRows)
private def box17503_5_gram1023_run16 : Option (Grid 11) := box17503_5_gram1023_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1023_run16_eq : (box17503_5_gram1023_run8.bind (run row17503Orientation.signs 4 0x4310409880949052)) = box17503_5_gram1023_run16 := by decide +kernel

private theorem box17503_5_gram1023_run : box17503_5_gram1021_right.bind (run row17503Orientation.signs 20 0x431040988094905292a14381408121a091a850a89184a943954384a1a981a38193814381a0818031) = box17503_5_gram1023_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x431040988094905292a14381408121a091a850a89184a943954384a1a981a38193814381a0818031 box17503_5_gram1023_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x431040988094905292a14381408121a091a850a89184a943 box17503_5_gram1023_run8_eq (box17503_5_gram1023_run16_eq))

def box17503_5_gram1023 : Tree 11 := .close 20 0x431040988094905292a14381408121a091a850a89184a943954384a1a981a38193814381a0818031
private theorem box17503_5_gram1023_checked : box17503_5_gram1023.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1021_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1023_run (by decide +kernel)

def box17503_5_gram1021 : Tree 11 := .split 11 0xa28582a0a28582a054a1a25153a851a884a1a381a081 1 8 (134978309259830) box17503_5_gram1022 box17503_5_gram1023
private theorem box17503_5_gram1021_checked : box17503_5_gram1021.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1017_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1021_run box17503_5_gram1021_left_eq box17503_5_gram1021_right_eq box17503_5_gram1022_checked box17503_5_gram1023_checked

def box17503_5_gram1017 : Tree 11 := .split 8 0x91a4a981903191a4a981938191a451a4 8 10 (-81885787159369) box17503_5_gram1018 box17503_5_gram1021
private theorem box17503_5_gram1017_checked : box17503_5_gram1017.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1016_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1017_run box17503_5_gram1017_left_eq box17503_5_gram1017_right_eq box17503_5_gram1018_checked box17503_5_gram1021_checked

private def box17503_5_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1016_right.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a451a454a1a98191a451a4))).map Grid.toRows)
private def box17503_5_gram1024_run0 : Option (Grid 11) := box17503_5_gram1024_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1024_run0_eq : (box17503_5_gram1016_right.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a451a454a1a98191a451a4)) = box17503_5_gram1024_run0 := by decide +kernel

private def box17503_5_gram1024_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1024_run0.bind (run row17503Orientation.signs 2 0x91a4a981))).map Grid.toRows)
private def box17503_5_gram1024_run8 : Option (Grid 11) := box17503_5_gram1024_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1024_run8_eq : (box17503_5_gram1024_run0.bind (run row17503Orientation.signs 2 0x91a4a981)) = box17503_5_gram1024_run8 := by decide +kernel

private theorem box17503_5_gram1024_run : box17503_5_gram1016_right.bind (run row17503Orientation.signs 10 0x91a4a98191a4a98191a451a454a1a98191a451a4) = box17503_5_gram1024_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x91a4a98191a4a98191a451a454a1a98191a451a4 box17503_5_gram1024_run0_eq (box17503_5_gram1024_run8_eq)

private def box17503_5_gram1024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1024_run8 0 0 8 10 (-81885787159369) false).map Grid.toRows)
private def box17503_5_gram1024_left : Option (Grid 11) := box17503_5_gram1024_leftRows.map Grid.ofRows
private theorem box17503_5_gram1024_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1024_run8 0 0 8 10 (-81885787159369) false = box17503_5_gram1024_left := by decide +kernel

private def box17503_5_gram1024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1024_run8 0 0 8 10 (-81885787159369) true).map Grid.toRows)
private def box17503_5_gram1024_right : Option (Grid 11) := box17503_5_gram1024_rightRows.map Grid.ofRows
private theorem box17503_5_gram1024_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1024_run8 0 0 8 10 (-81885787159369) true = box17503_5_gram1024_right := by decide +kernel

private def box17503_5_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1024_left.bind (run row17503Orientation.signs 8 0x54a1903151a891a451a4504354a1a9819381438153a891a851a884a140a1a381))).map Grid.toRows)
private def box17503_5_gram1025_run0 : Option (Grid 11) := box17503_5_gram1025_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1025_run0_eq : (box17503_5_gram1024_left.bind (run row17503Orientation.signs 8 0x54a1903151a891a451a4504354a1a9819381438153a891a851a884a140a1a381)) = box17503_5_gram1025_run0 := by decide +kernel

private def box17503_5_gram1025_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1025_run0.bind (run row17503Orientation.signs 8 0x54a1903151a891a451a4504354a1a981))).map Grid.toRows)
private def box17503_5_gram1025_run8 : Option (Grid 11) := box17503_5_gram1025_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1025_run8_eq : (box17503_5_gram1025_run0.bind (run row17503Orientation.signs 8 0x54a1903151a891a451a4504354a1a981)) = box17503_5_gram1025_run8 := by decide +kernel

private theorem box17503_5_gram1025_run : box17503_5_gram1024_left.bind (run row17503Orientation.signs 16 0x54a1903151a891a451a4504354a1a9819381438153a891a851a884a140a1a381) = box17503_5_gram1025_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x54a1903151a891a451a4504354a1a9819381438153a891a851a884a140a1a381 box17503_5_gram1025_run0_eq (box17503_5_gram1025_run8_eq)

private def box17503_5_gram1025_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1025_run8 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram1025_left : Option (Grid 11) := box17503_5_gram1025_leftRows.map Grid.ofRows
private theorem box17503_5_gram1025_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1025_run8 0 0 1 8 (134978309259830) false = box17503_5_gram1025_left := by decide +kernel

private def box17503_5_gram1025_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1025_run8 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram1025_right : Option (Grid 11) := box17503_5_gram1025_rightRows.map Grid.ofRows
private theorem box17503_5_gram1025_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1025_run8 0 0 1 8 (134978309259830) true = box17503_5_gram1025_right := by decide +kernel

private def box17503_5_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1025_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a985a28591a4a9439381438182a0a25095a850a891a4a943954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram1026_run0 : Option (Grid 11) := box17503_5_gram1026_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1026_run0_eq : (box17503_5_gram1025_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a985a28591a4a9439381438182a0a25095a850a891a4a943954384a1a38193814381a0818031)) = box17503_5_gram1026_run0 := by decide +kernel

private def box17503_5_gram1026_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1026_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a985a28591a4a9439381438182a0a25095a850a891a4))).map Grid.toRows)
private def box17503_5_gram1026_run8 : Option (Grid 11) := box17503_5_gram1026_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1026_run8_eq : (box17503_5_gram1026_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a985a28591a4a9439381438182a0a25095a850a891a4)) = box17503_5_gram1026_run8 := by decide +kernel

private def box17503_5_gram1026_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1026_run8.bind (run row17503Orientation.signs 7 0x312032a921a993a8a985a28591a4))).map Grid.toRows)
private def box17503_5_gram1026_run16 : Option (Grid 11) := box17503_5_gram1026_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1026_run16_eq : (box17503_5_gram1026_run8.bind (run row17503Orientation.signs 7 0x312032a921a993a8a985a28591a4)) = box17503_5_gram1026_run16 := by decide +kernel

private theorem box17503_5_gram1026_run : box17503_5_gram1025_left.bind (run row17503Orientation.signs 23 0x312032a921a993a8a985a28591a4a9439381438182a0a25095a850a891a4a943954384a1a38193814381a0818031) = box17503_5_gram1026_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x312032a921a993a8a985a28591a4a9439381438182a0a25095a850a891a4a943954384a1a38193814381a0818031 box17503_5_gram1026_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x312032a921a993a8a985a28591a4a9439381438182a0a25095a850a891a4 box17503_5_gram1026_run8_eq (box17503_5_gram1026_run16_eq))

def box17503_5_gram1026 : Tree 11 := .close 23 0x312032a921a993a8a985a28591a4a9439381438182a0a25095a850a891a4a943954384a1a38193814381a0818031
private theorem box17503_5_gram1026_checked : box17503_5_gram1026.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1025_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1026_run (by decide +kernel)

private def box17503_5_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1025_right.bind (run row17503Orientation.signs 8 0x312032a921a991a492a3a2539381a251a9419180215032105198a98591a4905292a19081a251a941215095a853a891a851a850a8a98591a4a9439543a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram1027_run0 : Option (Grid 11) := box17503_5_gram1027_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1027_run0_eq : (box17503_5_gram1025_right.bind (run row17503Orientation.signs 8 0x312032a921a991a492a3a2539381a251a9419180215032105198a98591a4905292a19081a251a941215095a853a891a851a850a8a98591a4a9439543a38193814381a0818031)) = box17503_5_gram1027_run0 := by decide +kernel

private def box17503_5_gram1027_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1027_run0.bind (run row17503Orientation.signs 8 0x312032a921a991a492a3a2539381a251a9419180215032105198a98591a4905292a19081a251a941215095a853a891a851a850a8a985))).map Grid.toRows)
private def box17503_5_gram1027_run8 : Option (Grid 11) := box17503_5_gram1027_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1027_run8_eq : (box17503_5_gram1027_run0.bind (run row17503Orientation.signs 8 0x312032a921a991a492a3a2539381a251a9419180215032105198a98591a4905292a19081a251a941215095a853a891a851a850a8a985)) = box17503_5_gram1027_run8 := by decide +kernel

private def box17503_5_gram1027_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1027_run8.bind (run row17503Orientation.signs 8 0x312032a921a991a492a3a2539381a251a9419180215032105198a98591a4905292a19081a251))).map Grid.toRows)
private def box17503_5_gram1027_run16 : Option (Grid 11) := box17503_5_gram1027_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1027_run16_eq : (box17503_5_gram1027_run8.bind (run row17503Orientation.signs 8 0x312032a921a991a492a3a2539381a251a9419180215032105198a98591a4905292a19081a251)) = box17503_5_gram1027_run16 := by decide +kernel

private def box17503_5_gram1027_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1027_run16.bind (run row17503Orientation.signs 8 0x312032a921a991a492a3a2539381a251a94191802150))).map Grid.toRows)
private def box17503_5_gram1027_run24 : Option (Grid 11) := box17503_5_gram1027_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1027_run24_eq : (box17503_5_gram1027_run16.bind (run row17503Orientation.signs 8 0x312032a921a991a492a3a2539381a251a94191802150)) = box17503_5_gram1027_run24 := by decide +kernel

private def box17503_5_gram1027_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1027_run24.bind (run row17503Orientation.signs 3 0x312032a921a9))).map Grid.toRows)
private def box17503_5_gram1027_run32 : Option (Grid 11) := box17503_5_gram1027_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1027_run32_eq : (box17503_5_gram1027_run24.bind (run row17503Orientation.signs 3 0x312032a921a9)) = box17503_5_gram1027_run32 := by decide +kernel

private theorem box17503_5_gram1027_run : box17503_5_gram1025_right.bind (run row17503Orientation.signs 35 0x312032a921a991a492a3a2539381a251a9419180215032105198a98591a4905292a19081a251a941215095a853a891a851a850a8a98591a4a9439543a38193814381a0818031) = box17503_5_gram1027_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x312032a921a991a492a3a2539381a251a9419180215032105198a98591a4905292a19081a251a941215095a853a891a851a850a8a98591a4a9439543a38193814381a0818031 box17503_5_gram1027_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x312032a921a991a492a3a2539381a251a9419180215032105198a98591a4905292a19081a251a941215095a853a891a851a850a8a985 box17503_5_gram1027_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x312032a921a991a492a3a2539381a251a9419180215032105198a98591a4905292a19081a251 box17503_5_gram1027_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x312032a921a991a492a3a2539381a251a94191802150 box17503_5_gram1027_run24_eq (box17503_5_gram1027_run32_eq))))

def box17503_5_gram1027 : Tree 11 := .close 35 0x312032a921a991a492a3a2539381a251a9419180215032105198a98591a4905292a19081a251a941215095a853a891a851a850a8a98591a4a9439543a38193814381a0818031
private theorem box17503_5_gram1027_checked : box17503_5_gram1027.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1025_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1027_run (by decide +kernel)

def box17503_5_gram1025 : Tree 11 := .split 16 0x54a1903151a891a451a4504354a1a9819381438153a891a851a884a140a1a381 1 8 (134978309259830) box17503_5_gram1026 box17503_5_gram1027
private theorem box17503_5_gram1025_checked : box17503_5_gram1025.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1024_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1025_run box17503_5_gram1025_left_eq box17503_5_gram1025_right_eq box17503_5_gram1026_checked box17503_5_gram1027_checked

private def box17503_5_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1024_right.bind (run row17503Orientation.signs 8 0x903154a1938153a891a851a884a1a381))).map Grid.toRows)
private def box17503_5_gram1028_run0 : Option (Grid 11) := box17503_5_gram1028_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1028_run0_eq : (box17503_5_gram1024_right.bind (run row17503Orientation.signs 8 0x903154a1938153a891a851a884a1a381)) = box17503_5_gram1028_run0 := by decide +kernel

private theorem box17503_5_gram1028_run : box17503_5_gram1024_right.bind (run row17503Orientation.signs 8 0x903154a1938153a891a851a884a1a381) = box17503_5_gram1028_run0 :=
  box17503_5_gram1028_run0_eq

private def box17503_5_gram1028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1028_run0 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram1028_left : Option (Grid 11) := box17503_5_gram1028_leftRows.map Grid.ofRows
private theorem box17503_5_gram1028_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1028_run0 0 0 1 8 (134978309259830) false = box17503_5_gram1028_left := by decide +kernel

private def box17503_5_gram1028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1028_run0 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram1028_right : Option (Grid 11) := box17503_5_gram1028_rightRows.map Grid.ofRows
private theorem box17503_5_gram1028_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1028_run0 0 0 1 8 (134978309259830) true = box17503_5_gram1028_right := by decide +kernel

private def box17503_5_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1028_left.bind (run row17503Orientation.signs 8 0xa092905292a1a2919081a9212130321032a921a993a8a985a2859285a9439543438182a0a250215093a851a850a891849084a94384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram1029_run0 : Option (Grid 11) := box17503_5_gram1029_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1029_run0_eq : (box17503_5_gram1028_left.bind (run row17503Orientation.signs 8 0xa092905292a1a2919081a9212130321032a921a993a8a985a2859285a9439543438182a0a250215093a851a850a891849084a94384a140a1a38193814381a0818031)) = box17503_5_gram1029_run0 := by decide +kernel

private def box17503_5_gram1029_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1029_run0.bind (run row17503Orientation.signs 8 0xa092905292a1a2919081a9212130321032a921a993a8a985a2859285a9439543438182a0a250215093a851a850a891849084))).map Grid.toRows)
private def box17503_5_gram1029_run8 : Option (Grid 11) := box17503_5_gram1029_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1029_run8_eq : (box17503_5_gram1029_run0.bind (run row17503Orientation.signs 8 0xa092905292a1a2919081a9212130321032a921a993a8a985a2859285a9439543438182a0a250215093a851a850a891849084)) = box17503_5_gram1029_run8 := by decide +kernel

private def box17503_5_gram1029_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1029_run8.bind (run row17503Orientation.signs 8 0xa092905292a1a2919081a9212130321032a921a993a8a985a2859285a94395434381))).map Grid.toRows)
private def box17503_5_gram1029_run16 : Option (Grid 11) := box17503_5_gram1029_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1029_run16_eq : (box17503_5_gram1029_run8.bind (run row17503Orientation.signs 8 0xa092905292a1a2919081a9212130321032a921a993a8a985a2859285a94395434381)) = box17503_5_gram1029_run16 := by decide +kernel

private def box17503_5_gram1029_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1029_run16.bind (run row17503Orientation.signs 8 0xa092905292a1a2919081a9212130321032a9))).map Grid.toRows)
private def box17503_5_gram1029_run24 : Option (Grid 11) := box17503_5_gram1029_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1029_run24_eq : (box17503_5_gram1029_run16.bind (run row17503Orientation.signs 8 0xa092905292a1a2919081a9212130321032a9)) = box17503_5_gram1029_run24 := by decide +kernel

private def box17503_5_gram1029_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1029_run24.bind (run row17503Orientation.signs 1 0xa092))).map Grid.toRows)
private def box17503_5_gram1029_run32 : Option (Grid 11) := box17503_5_gram1029_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1029_run32_eq : (box17503_5_gram1029_run24.bind (run row17503Orientation.signs 1 0xa092)) = box17503_5_gram1029_run32 := by decide +kernel

private theorem box17503_5_gram1029_run : box17503_5_gram1028_left.bind (run row17503Orientation.signs 33 0xa092905292a1a2919081a9212130321032a921a993a8a985a2859285a9439543438182a0a250215093a851a850a891849084a94384a140a1a38193814381a0818031) = box17503_5_gram1029_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa092905292a1a2919081a9212130321032a921a993a8a985a2859285a9439543438182a0a250215093a851a850a891849084a94384a140a1a38193814381a0818031 box17503_5_gram1029_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa092905292a1a2919081a9212130321032a921a993a8a985a2859285a9439543438182a0a250215093a851a850a891849084 box17503_5_gram1029_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa092905292a1a2919081a9212130321032a921a993a8a985a2859285a94395434381 box17503_5_gram1029_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa092905292a1a2919081a9212130321032a9 box17503_5_gram1029_run24_eq (box17503_5_gram1029_run32_eq))))

def box17503_5_gram1029 : Tree 11 := .close 33 0xa092905292a1a2919081a9212130321032a921a993a8a985a2859285a9439543438182a0a250215093a851a850a891849084a94384a140a1a38193814381a0818031
private theorem box17503_5_gram1029_checked : box17503_5_gram1029.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1028_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1029_run (by decide +kernel)

private def box17503_5_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1028_right.bind (run row17503Orientation.signs 8 0xa941a92191802130321032a921a993a891a8a985a285928591a4a943905292a143819081a25182a0a250215095a893a891a851a890a850a8a985a943954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram1030_run0 : Option (Grid 11) := box17503_5_gram1030_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1030_run0_eq : (box17503_5_gram1028_right.bind (run row17503Orientation.signs 8 0xa941a92191802130321032a921a993a891a8a985a285928591a4a943905292a143819081a25182a0a250215095a893a891a851a890a850a8a985a943954384a1a38193814381a0818031)) = box17503_5_gram1030_run0 := by decide +kernel

private def box17503_5_gram1030_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1030_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130321032a921a993a891a8a985a285928591a4a943905292a143819081a25182a0a250215095a893a891a851a890a850a8a985))).map Grid.toRows)
private def box17503_5_gram1030_run8 : Option (Grid 11) := box17503_5_gram1030_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1030_run8_eq : (box17503_5_gram1030_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130321032a921a993a891a8a985a285928591a4a943905292a143819081a25182a0a250215095a893a891a851a890a850a8a985)) = box17503_5_gram1030_run8 := by decide +kernel

private def box17503_5_gram1030_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1030_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130321032a921a993a891a8a985a285928591a4a943905292a143819081a25182a0a250))).map Grid.toRows)
private def box17503_5_gram1030_run16 : Option (Grid 11) := box17503_5_gram1030_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1030_run16_eq : (box17503_5_gram1030_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130321032a921a993a891a8a985a285928591a4a943905292a143819081a25182a0a250)) = box17503_5_gram1030_run16 := by decide +kernel

private def box17503_5_gram1030_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1030_run16.bind (run row17503Orientation.signs 8 0xa941a92191802130321032a921a993a891a8a985a285928591a4))).map Grid.toRows)
private def box17503_5_gram1030_run24 : Option (Grid 11) := box17503_5_gram1030_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1030_run24_eq : (box17503_5_gram1030_run16.bind (run row17503Orientation.signs 8 0xa941a92191802130321032a921a993a891a8a985a285928591a4)) = box17503_5_gram1030_run24 := by decide +kernel

private def box17503_5_gram1030_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1030_run24.bind (run row17503Orientation.signs 5 0xa941a921918021303210))).map Grid.toRows)
private def box17503_5_gram1030_run32 : Option (Grid 11) := box17503_5_gram1030_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1030_run32_eq : (box17503_5_gram1030_run24.bind (run row17503Orientation.signs 5 0xa941a921918021303210)) = box17503_5_gram1030_run32 := by decide +kernel

private theorem box17503_5_gram1030_run : box17503_5_gram1028_right.bind (run row17503Orientation.signs 37 0xa941a92191802130321032a921a993a891a8a985a285928591a4a943905292a143819081a25182a0a250215095a893a891a851a890a850a8a985a943954384a1a38193814381a0818031) = box17503_5_gram1030_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa941a92191802130321032a921a993a891a8a985a285928591a4a943905292a143819081a25182a0a250215095a893a891a851a890a850a8a985a943954384a1a38193814381a0818031 box17503_5_gram1030_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa941a92191802130321032a921a993a891a8a985a285928591a4a943905292a143819081a25182a0a250215095a893a891a851a890a850a8a985 box17503_5_gram1030_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa941a92191802130321032a921a993a891a8a985a285928591a4a943905292a143819081a25182a0a250 box17503_5_gram1030_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa941a92191802130321032a921a993a891a8a985a285928591a4 box17503_5_gram1030_run24_eq (box17503_5_gram1030_run32_eq))))

def box17503_5_gram1030 : Tree 11 := .close 37 0xa941a92191802130321032a921a993a891a8a985a285928591a4a943905292a143819081a25182a0a250215095a893a891a851a890a850a8a985a943954384a1a38193814381a0818031
private theorem box17503_5_gram1030_checked : box17503_5_gram1030.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1028_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1030_run (by decide +kernel)

def box17503_5_gram1028 : Tree 11 := .split 8 0x903154a1938153a891a851a884a1a381 1 8 (134978309259830) box17503_5_gram1029 box17503_5_gram1030
private theorem box17503_5_gram1028_checked : box17503_5_gram1028.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1024_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1028_run box17503_5_gram1028_left_eq box17503_5_gram1028_right_eq box17503_5_gram1029_checked box17503_5_gram1030_checked

def box17503_5_gram1024 : Tree 11 := .split 10 0x91a4a98191a4a98191a451a454a1a98191a451a4 8 10 (-81885787159369) box17503_5_gram1025 box17503_5_gram1028
private theorem box17503_5_gram1024_checked : box17503_5_gram1024.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1016_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1024_run box17503_5_gram1024_left_eq box17503_5_gram1024_right_eq box17503_5_gram1025_checked box17503_5_gram1028_checked

def box17503_5_gram1016 : Tree 11 := .split 1 0x8031 1 10 (158493211937338) box17503_5_gram1017 box17503_5_gram1024
private theorem box17503_5_gram1016_checked : box17503_5_gram1016.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1006_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1016_run box17503_5_gram1016_left_eq box17503_5_gram1016_right_eq box17503_5_gram1017_checked box17503_5_gram1024_checked

def box17503_5_gram1006 : Tree 11 := .split 0 0x0 1 8 (122614586246532) box17503_5_gram1007 box17503_5_gram1016
private theorem box17503_5_gram1006_checked : box17503_5_gram1006.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1005_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1006_run box17503_5_gram1006_left_eq box17503_5_gram1006_right_eq box17503_5_gram1007_checked box17503_5_gram1016_checked

private theorem box17503_5_gram1031_run : box17503_5_gram1005_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram1005_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram1005_right

private def box17503_5_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1005_right 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram1031_left : Option (Grid 11) := box17503_5_gram1031_leftRows.map Grid.ofRows
private theorem box17503_5_gram1031_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1005_right 0 0 1 8 (122614586246532) false = box17503_5_gram1031_left := by decide +kernel

private def box17503_5_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1005_right 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram1031_right : Option (Grid 11) := box17503_5_gram1031_rightRows.map Grid.ofRows
private theorem box17503_5_gram1031_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1005_right 0 0 1 8 (122614586246532) true = box17503_5_gram1031_right := by decide +kernel

private def box17503_5_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1031_left.bind (run row17503Orientation.signs 7 0x904151a4918484a040a1a0818031))).map Grid.toRows)
private def box17503_5_gram1032_run0 : Option (Grid 11) := box17503_5_gram1032_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1032_run0_eq : (box17503_5_gram1031_left.bind (run row17503Orientation.signs 7 0x904151a4918484a040a1a0818031)) = box17503_5_gram1032_run0 := by decide +kernel

private theorem box17503_5_gram1032_run : box17503_5_gram1031_left.bind (run row17503Orientation.signs 7 0x904151a4918484a040a1a0818031) = box17503_5_gram1032_run0 :=
  box17503_5_gram1032_run0_eq

private def box17503_5_gram1032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1032_run0 0 0 8 10 (-56349978900045) false).map Grid.toRows)
private def box17503_5_gram1032_left : Option (Grid 11) := box17503_5_gram1032_leftRows.map Grid.ofRows
private theorem box17503_5_gram1032_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1032_run0 0 0 8 10 (-56349978900045) false = box17503_5_gram1032_left := by decide +kernel

private def box17503_5_gram1032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1032_run0 0 0 8 10 (-56349978900045) true).map Grid.toRows)
private def box17503_5_gram1032_right : Option (Grid 11) := box17503_5_gram1032_rightRows.map Grid.ofRows
private theorem box17503_5_gram1032_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1032_run0 0 0 8 10 (-56349978900045) true = box17503_5_gram1032_right := by decide +kernel

private def box17503_5_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1032_left.bind (run row17503Orientation.signs 8 0x409880949052923121a032404298a285928593814381408182a042a095804310a285918484a082a090814081a25184a051a850a8))).map Grid.toRows)
private def box17503_5_gram1033_run0 : Option (Grid 11) := box17503_5_gram1033_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1033_run0_eq : (box17503_5_gram1032_left.bind (run row17503Orientation.signs 8 0x409880949052923121a032404298a285928593814381408182a042a095804310a285918484a082a090814081a25184a051a850a8)) = box17503_5_gram1033_run0 := by decide +kernel

private def box17503_5_gram1033_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1033_run0.bind (run row17503Orientation.signs 8 0x409880949052923121a032404298a285928593814381408182a042a095804310a2859184))).map Grid.toRows)
private def box17503_5_gram1033_run8 : Option (Grid 11) := box17503_5_gram1033_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1033_run8_eq : (box17503_5_gram1033_run0.bind (run row17503Orientation.signs 8 0x409880949052923121a032404298a285928593814381408182a042a095804310a2859184)) = box17503_5_gram1033_run8 := by decide +kernel

private def box17503_5_gram1033_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1033_run8.bind (run row17503Orientation.signs 8 0x409880949052923121a032404298a28592859381))).map Grid.toRows)
private def box17503_5_gram1033_run16 : Option (Grid 11) := box17503_5_gram1033_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1033_run16_eq : (box17503_5_gram1033_run8.bind (run row17503Orientation.signs 8 0x409880949052923121a032404298a28592859381)) = box17503_5_gram1033_run16 := by decide +kernel

private def box17503_5_gram1033_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1033_run16.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_5_gram1033_run24 : Option (Grid 11) := box17503_5_gram1033_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1033_run24_eq : (box17503_5_gram1033_run16.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_5_gram1033_run24 := by decide +kernel

private theorem box17503_5_gram1033_run : box17503_5_gram1032_left.bind (run row17503Orientation.signs 26 0x409880949052923121a032404298a285928593814381408182a042a095804310a285918484a082a090814081a25184a051a850a8) = box17503_5_gram1033_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x409880949052923121a032404298a285928593814381408182a042a095804310a285918484a082a090814081a25184a051a850a8 box17503_5_gram1033_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x409880949052923121a032404298a285928593814381408182a042a095804310a2859184 box17503_5_gram1033_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x409880949052923121a032404298a28592859381 box17503_5_gram1033_run16_eq (box17503_5_gram1033_run24_eq)))

def box17503_5_gram1033 : Tree 11 := .close 26 0x409880949052923121a032404298a285928593814381408182a042a095804310a285918484a082a090814081a25184a051a850a8
private theorem box17503_5_gram1033_checked : box17503_5_gram1033.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1032_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1033_run (by decide +kernel)

private def box17503_5_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1032_right.bind (run row17503Orientation.signs 8 0xa0424031432142a021a0a24032404298a285923182a042a032a0a285918493814381408184a082a0a25050a8a381a0814081))).map Grid.toRows)
private def box17503_5_gram1034_run0 : Option (Grid 11) := box17503_5_gram1034_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1034_run0_eq : (box17503_5_gram1032_right.bind (run row17503Orientation.signs 8 0xa0424031432142a021a0a24032404298a285923182a042a032a0a285918493814381408184a082a0a25050a8a381a0814081)) = box17503_5_gram1034_run0 := by decide +kernel

private def box17503_5_gram1034_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1034_run0.bind (run row17503Orientation.signs 8 0xa0424031432142a021a0a24032404298a285923182a042a032a0a285918493814381))).map Grid.toRows)
private def box17503_5_gram1034_run8 : Option (Grid 11) := box17503_5_gram1034_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1034_run8_eq : (box17503_5_gram1034_run0.bind (run row17503Orientation.signs 8 0xa0424031432142a021a0a24032404298a285923182a042a032a0a285918493814381)) = box17503_5_gram1034_run8 := by decide +kernel

private def box17503_5_gram1034_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1034_run8.bind (run row17503Orientation.signs 8 0xa0424031432142a021a0a24032404298a285))).map Grid.toRows)
private def box17503_5_gram1034_run16 : Option (Grid 11) := box17503_5_gram1034_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1034_run16_eq : (box17503_5_gram1034_run8.bind (run row17503Orientation.signs 8 0xa0424031432142a021a0a24032404298a285)) = box17503_5_gram1034_run16 := by decide +kernel

private def box17503_5_gram1034_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1034_run16.bind (run row17503Orientation.signs 1 0xa042))).map Grid.toRows)
private def box17503_5_gram1034_run24 : Option (Grid 11) := box17503_5_gram1034_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1034_run24_eq : (box17503_5_gram1034_run16.bind (run row17503Orientation.signs 1 0xa042)) = box17503_5_gram1034_run24 := by decide +kernel

private theorem box17503_5_gram1034_run : box17503_5_gram1032_right.bind (run row17503Orientation.signs 25 0xa0424031432142a021a0a24032404298a285923182a042a032a0a285918493814381408184a082a0a25050a8a381a0814081) = box17503_5_gram1034_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa0424031432142a021a0a24032404298a285923182a042a032a0a285918493814381408184a082a0a25050a8a381a0814081 box17503_5_gram1034_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa0424031432142a021a0a24032404298a285923182a042a032a0a285918493814381 box17503_5_gram1034_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa0424031432142a021a0a24032404298a285 box17503_5_gram1034_run16_eq (box17503_5_gram1034_run24_eq)))

def box17503_5_gram1034 : Tree 11 := .close 25 0xa0424031432142a021a0a24032404298a285923182a042a032a0a285918493814381408184a082a0a25050a8a381a0814081
private theorem box17503_5_gram1034_checked : box17503_5_gram1034.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1032_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1034_run (by decide +kernel)

def box17503_5_gram1032 : Tree 11 := .split 7 0x904151a4918484a040a1a0818031 8 10 (-56349978900045) box17503_5_gram1033 box17503_5_gram1034
private theorem box17503_5_gram1032_checked : box17503_5_gram1032.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1031_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1032_run box17503_5_gram1032_left_eq box17503_5_gram1032_right_eq box17503_5_gram1033_checked box17503_5_gram1034_checked

private def box17503_5_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1031_right.bind (run row17503Orientation.signs 3 0x51a4a0838031))).map Grid.toRows)
private def box17503_5_gram1035_run0 : Option (Grid 11) := box17503_5_gram1035_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1035_run0_eq : (box17503_5_gram1031_right.bind (run row17503Orientation.signs 3 0x51a4a0838031)) = box17503_5_gram1035_run0 := by decide +kernel

private theorem box17503_5_gram1035_run : box17503_5_gram1031_right.bind (run row17503Orientation.signs 3 0x51a4a0838031) = box17503_5_gram1035_run0 :=
  box17503_5_gram1035_run0_eq

private def box17503_5_gram1035_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1035_run0 0 0 8 10 (-56349978900045) false).map Grid.toRows)
private def box17503_5_gram1035_left : Option (Grid 11) := box17503_5_gram1035_leftRows.map Grid.ofRows
private theorem box17503_5_gram1035_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1035_run0 0 0 8 10 (-56349978900045) false = box17503_5_gram1035_left := by decide +kernel

private def box17503_5_gram1035_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1035_run0 0 0 8 10 (-56349978900045) true).map Grid.toRows)
private def box17503_5_gram1035_right : Option (Grid 11) := box17503_5_gram1035_rightRows.map Grid.ofRows
private theorem box17503_5_gram1035_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1035_run0 0 0 8 10 (-56349978900045) true = box17503_5_gram1035_right := by decide +kernel

private def box17503_5_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1035_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_5_gram1036_run0 : Option (Grid 11) := box17503_5_gram1036_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1036_run0_eq : (box17503_5_gram1035_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_5_gram1036_run0 := by decide +kernel

private theorem box17503_5_gram1036_run : box17503_5_gram1035_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_5_gram1036_run0 :=
  box17503_5_gram1036_run0_eq

private def box17503_5_gram1036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1036_run0 0 0 1 10 (158493211937338) false).map Grid.toRows)
private def box17503_5_gram1036_left : Option (Grid 11) := box17503_5_gram1036_leftRows.map Grid.ofRows
private theorem box17503_5_gram1036_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1036_run0 0 0 1 10 (158493211937338) false = box17503_5_gram1036_left := by decide +kernel

private def box17503_5_gram1036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1036_run0 0 0 1 10 (158493211937338) true).map Grid.toRows)
private def box17503_5_gram1036_right : Option (Grid 11) := box17503_5_gram1036_rightRows.map Grid.ofRows
private theorem box17503_5_gram1036_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1036_run0 0 0 1 10 (158493211937338) true = box17503_5_gram1036_right := by decide +kernel

private def box17503_5_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1036_left.bind (run row17503Orientation.signs 8 0x9062a285928582a0a28582a09543605254a193814381a251904153a851a850a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_5_gram1037_run0 : Option (Grid 11) := box17503_5_gram1037_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1037_run0_eq : (box17503_5_gram1036_left.bind (run row17503Orientation.signs 8 0x9062a285928582a0a28582a09543605254a193814381a251904153a851a850a8918484a140a1a381a081)) = box17503_5_gram1037_run0 := by decide +kernel

private def box17503_5_gram1037_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1037_run0.bind (run row17503Orientation.signs 8 0x9062a285928582a0a28582a09543605254a193814381a2519041))).map Grid.toRows)
private def box17503_5_gram1037_run8 : Option (Grid 11) := box17503_5_gram1037_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1037_run8_eq : (box17503_5_gram1037_run0.bind (run row17503Orientation.signs 8 0x9062a285928582a0a28582a09543605254a193814381a2519041)) = box17503_5_gram1037_run8 := by decide +kernel

private def box17503_5_gram1037_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1037_run8.bind (run row17503Orientation.signs 5 0x9062a285928582a0a285))).map Grid.toRows)
private def box17503_5_gram1037_run16 : Option (Grid 11) := box17503_5_gram1037_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1037_run16_eq : (box17503_5_gram1037_run8.bind (run row17503Orientation.signs 5 0x9062a285928582a0a285)) = box17503_5_gram1037_run16 := by decide +kernel

private theorem box17503_5_gram1037_run : box17503_5_gram1036_left.bind (run row17503Orientation.signs 21 0x9062a285928582a0a28582a09543605254a193814381a251904153a851a850a8918484a140a1a381a081) = box17503_5_gram1037_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x9062a285928582a0a28582a09543605254a193814381a251904153a851a850a8918484a140a1a381a081 box17503_5_gram1037_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x9062a285928582a0a28582a09543605254a193814381a2519041 box17503_5_gram1037_run8_eq (box17503_5_gram1037_run16_eq))

private def box17503_5_gram1037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1037_run16 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram1037_left : Option (Grid 11) := box17503_5_gram1037_leftRows.map Grid.ofRows
private theorem box17503_5_gram1037_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1037_run16 0 0 1 8 (134978309259830) false = box17503_5_gram1037_left := by decide +kernel

private def box17503_5_gram1037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1037_run16 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram1037_right : Option (Grid 11) := box17503_5_gram1037_rightRows.map Grid.ofRows
private theorem box17503_5_gram1037_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1037_run16 0 0 1 8 (134978309259830) true = box17503_5_gram1037_right := by decide +kernel

private def box17503_5_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1037_left.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a0918484a140a1a0818031))).map Grid.toRows)
private def box17503_5_gram1038_run0 : Option (Grid 11) := box17503_5_gram1038_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1038_run0_eq : (box17503_5_gram1037_left.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a0918484a140a1a0818031)) = box17503_5_gram1038_run0 := by decide +kernel

private def box17503_5_gram1038_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1038_run0.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_5_gram1038_run8 : Option (Grid 11) := box17503_5_gram1038_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1038_run8_eq : (box17503_5_gram1038_run0.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_5_gram1038_run8 := by decide +kernel

private theorem box17503_5_gram1038_run : box17503_5_gram1037_left.bind (run row17503Orientation.signs 10 0x8094905292a1a98121a0918484a140a1a0818031) = box17503_5_gram1038_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x8094905292a1a98121a0918484a140a1a0818031 box17503_5_gram1038_run0_eq (box17503_5_gram1038_run8_eq)

def box17503_5_gram1038 : Tree 11 := .close 10 0x8094905292a1a98121a0918484a140a1a0818031
private theorem box17503_5_gram1038_checked : box17503_5_gram1038.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1037_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1038_run (by decide +kernel)

private def box17503_5_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1037_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a48294a943954342a1a9819381438182a042a021a0a9204298928591849084954384a1a38193814381a08140818031))).map Grid.toRows)
private def box17503_5_gram1039_run0 : Option (Grid 11) := box17503_5_gram1039_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1039_run0_eq : (box17503_5_gram1037_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a48294a943954342a1a9819381438182a042a021a0a9204298928591849084954384a1a38193814381a08140818031)) = box17503_5_gram1039_run0 := by decide +kernel

private def box17503_5_gram1039_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1039_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a48294a943954342a1a9819381438182a042a021a0a9204298928591849084))).map Grid.toRows)
private def box17503_5_gram1039_run8 : Option (Grid 11) := box17503_5_gram1039_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1039_run8_eq : (box17503_5_gram1039_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a48294a943954342a1a9819381438182a042a021a0a9204298928591849084)) = box17503_5_gram1039_run8 := by decide +kernel

private def box17503_5_gram1039_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1039_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a48294a943954342a1a98193814381))).map Grid.toRows)
private def box17503_5_gram1039_run16 : Option (Grid 11) := box17503_5_gram1039_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1039_run16_eq : (box17503_5_gram1039_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a48294a943954342a1a98193814381)) = box17503_5_gram1039_run16 := by decide +kernel

private def box17503_5_gram1039_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1039_run16.bind (run row17503Orientation.signs 7 0x321032a921a993a8a298a2859285))).map Grid.toRows)
private def box17503_5_gram1039_run24 : Option (Grid 11) := box17503_5_gram1039_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1039_run24_eq : (box17503_5_gram1039_run16.bind (run row17503Orientation.signs 7 0x321032a921a993a8a298a2859285)) = box17503_5_gram1039_run24 := by decide +kernel

private theorem box17503_5_gram1039_run : box17503_5_gram1037_right.bind (run row17503Orientation.signs 31 0x321032a921a993a8a298a285928591a48294a943954342a1a9819381438182a042a021a0a9204298928591849084954384a1a38193814381a08140818031) = box17503_5_gram1039_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x321032a921a993a8a298a285928591a48294a943954342a1a9819381438182a042a021a0a9204298928591849084954384a1a38193814381a08140818031 box17503_5_gram1039_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a921a993a8a298a285928591a48294a943954342a1a9819381438182a042a021a0a9204298928591849084 box17503_5_gram1039_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a993a8a298a285928591a48294a943954342a1a98193814381 box17503_5_gram1039_run16_eq (box17503_5_gram1039_run24_eq)))

def box17503_5_gram1039 : Tree 11 := .close 31 0x321032a921a993a8a298a285928591a48294a943954342a1a9819381438182a042a021a0a9204298928591849084954384a1a38193814381a08140818031
private theorem box17503_5_gram1039_checked : box17503_5_gram1039.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1037_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1039_run (by decide +kernel)

def box17503_5_gram1037 : Tree 11 := .split 21 0x9062a285928582a0a28582a09543605254a193814381a251904153a851a850a8918484a140a1a381a081 1 8 (134978309259830) box17503_5_gram1038 box17503_5_gram1039
private theorem box17503_5_gram1037_checked : box17503_5_gram1037.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1036_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1037_run box17503_5_gram1037_left_eq box17503_5_gram1037_right_eq box17503_5_gram1038_checked box17503_5_gram1039_checked

private def box17503_5_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1036_right.bind (run row17503Orientation.signs 7 0xa285904182a0a25151a840a1a041))).map Grid.toRows)
private def box17503_5_gram1040_run0 : Option (Grid 11) := box17503_5_gram1040_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1040_run0_eq : (box17503_5_gram1036_right.bind (run row17503Orientation.signs 7 0xa285904182a0a25151a840a1a041)) = box17503_5_gram1040_run0 := by decide +kernel

private theorem box17503_5_gram1040_run : box17503_5_gram1036_right.bind (run row17503Orientation.signs 7 0xa285904182a0a25151a840a1a041) = box17503_5_gram1040_run0 :=
  box17503_5_gram1040_run0_eq

private def box17503_5_gram1040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1040_run0 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram1040_left : Option (Grid 11) := box17503_5_gram1040_leftRows.map Grid.ofRows
private theorem box17503_5_gram1040_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1040_run0 0 0 1 8 (134978309259830) false = box17503_5_gram1040_left := by decide +kernel

private def box17503_5_gram1040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1040_run0 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram1040_right : Option (Grid 11) := box17503_5_gram1040_rightRows.map Grid.ofRows
private theorem box17503_5_gram1040_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1040_run0 0 0 1 8 (134978309259830) true = box17503_5_gram1040_right := by decide +kernel

private def box17503_5_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1040_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram1041_run0 : Option (Grid 11) := box17503_5_gram1041_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1041_run0_eq : (box17503_5_gram1040_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031)) = box17503_5_gram1041_run0 := by decide +kernel

private def box17503_5_gram1041_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1041_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a2859285a943954354a1a9819381))).map Grid.toRows)
private def box17503_5_gram1041_run8 : Option (Grid 11) := box17503_5_gram1041_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1041_run8_eq : (box17503_5_gram1041_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a2859285a943954354a1a9819381)) = box17503_5_gram1041_run8 := by decide +kernel

private def box17503_5_gram1041_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1041_run8.bind (run row17503Orientation.signs 4 0x312032a921a993a8))).map Grid.toRows)
private def box17503_5_gram1041_run16 : Option (Grid 11) := box17503_5_gram1041_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1041_run16_eq : (box17503_5_gram1041_run8.bind (run row17503Orientation.signs 4 0x312032a921a993a8)) = box17503_5_gram1041_run16 := by decide +kernel

private theorem box17503_5_gram1041_run : box17503_5_gram1040_left.bind (run row17503Orientation.signs 20 0x312032a921a993a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031) = box17503_5_gram1041_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x312032a921a993a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031 box17503_5_gram1041_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a921a993a8a298a2859285a943954354a1a9819381 box17503_5_gram1041_run8_eq (box17503_5_gram1041_run16_eq))

def box17503_5_gram1041 : Tree 11 := .close 20 0x312032a921a993a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031
private theorem box17503_5_gram1041_checked : box17503_5_gram1041.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1040_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1041_run (by decide +kernel)

private def box17503_5_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1040_right.bind (run row17503Orientation.signs 8 0x5092958292a182a1a2918231a9212130321032a921a993a890a8a298a985a285928591a4a943954354a1a9819381438182a0215053a891a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram1042_run0 : Option (Grid 11) := box17503_5_gram1042_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1042_run0_eq : (box17503_5_gram1040_right.bind (run row17503Orientation.signs 8 0x5092958292a182a1a2918231a9212130321032a921a993a890a8a298a985a285928591a4a943954354a1a9819381438182a0215053a891a851a850a8918484a1a381a0818031)) = box17503_5_gram1042_run0 := by decide +kernel

private def box17503_5_gram1042_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1042_run0.bind (run row17503Orientation.signs 8 0x5092958292a182a1a2918231a9212130321032a921a993a890a8a298a985a285928591a4a943954354a1a9819381438182a0215053a8))).map Grid.toRows)
private def box17503_5_gram1042_run8 : Option (Grid 11) := box17503_5_gram1042_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1042_run8_eq : (box17503_5_gram1042_run0.bind (run row17503Orientation.signs 8 0x5092958292a182a1a2918231a9212130321032a921a993a890a8a298a985a285928591a4a943954354a1a9819381438182a0215053a8)) = box17503_5_gram1042_run8 := by decide +kernel

private def box17503_5_gram1042_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1042_run8.bind (run row17503Orientation.signs 8 0x5092958292a182a1a2918231a9212130321032a921a993a890a8a298a985a285928591a4a943))).map Grid.toRows)
private def box17503_5_gram1042_run16 : Option (Grid 11) := box17503_5_gram1042_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1042_run16_eq : (box17503_5_gram1042_run8.bind (run row17503Orientation.signs 8 0x5092958292a182a1a2918231a9212130321032a921a993a890a8a298a985a285928591a4a943)) = box17503_5_gram1042_run16 := by decide +kernel

private def box17503_5_gram1042_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1042_run16.bind (run row17503Orientation.signs 8 0x5092958292a182a1a2918231a9212130321032a921a9))).map Grid.toRows)
private def box17503_5_gram1042_run24 : Option (Grid 11) := box17503_5_gram1042_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1042_run24_eq : (box17503_5_gram1042_run16.bind (run row17503Orientation.signs 8 0x5092958292a182a1a2918231a9212130321032a921a9)) = box17503_5_gram1042_run24 := by decide +kernel

private def box17503_5_gram1042_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1042_run24.bind (run row17503Orientation.signs 3 0x5092958292a1))).map Grid.toRows)
private def box17503_5_gram1042_run32 : Option (Grid 11) := box17503_5_gram1042_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1042_run32_eq : (box17503_5_gram1042_run24.bind (run row17503Orientation.signs 3 0x5092958292a1)) = box17503_5_gram1042_run32 := by decide +kernel

private theorem box17503_5_gram1042_run : box17503_5_gram1040_right.bind (run row17503Orientation.signs 35 0x5092958292a182a1a2918231a9212130321032a921a993a890a8a298a985a285928591a4a943954354a1a9819381438182a0215053a891a851a850a8918484a1a381a0818031) = box17503_5_gram1042_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x5092958292a182a1a2918231a9212130321032a921a993a890a8a298a985a285928591a4a943954354a1a9819381438182a0215053a891a851a850a8918484a1a381a0818031 box17503_5_gram1042_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x5092958292a182a1a2918231a9212130321032a921a993a890a8a298a985a285928591a4a943954354a1a9819381438182a0215053a8 box17503_5_gram1042_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x5092958292a182a1a2918231a9212130321032a921a993a890a8a298a985a285928591a4a943 box17503_5_gram1042_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x5092958292a182a1a2918231a9212130321032a921a9 box17503_5_gram1042_run24_eq (box17503_5_gram1042_run32_eq))))

def box17503_5_gram1042 : Tree 11 := .close 35 0x5092958292a182a1a2918231a9212130321032a921a993a890a8a298a985a285928591a4a943954354a1a9819381438182a0215053a891a851a850a8918484a1a381a0818031
private theorem box17503_5_gram1042_checked : box17503_5_gram1042.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1040_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1042_run (by decide +kernel)

def box17503_5_gram1040 : Tree 11 := .split 7 0xa285904182a0a25151a840a1a041 1 8 (134978309259830) box17503_5_gram1041 box17503_5_gram1042
private theorem box17503_5_gram1040_checked : box17503_5_gram1040.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1036_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1040_run box17503_5_gram1040_left_eq box17503_5_gram1040_right_eq box17503_5_gram1041_checked box17503_5_gram1042_checked

def box17503_5_gram1036 : Tree 11 := .split 1 0xa081 1 10 (158493211937338) box17503_5_gram1037 box17503_5_gram1040
private theorem box17503_5_gram1036_checked : box17503_5_gram1036.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1035_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1036_run box17503_5_gram1036_left_eq box17503_5_gram1036_right_eq box17503_5_gram1037_checked box17503_5_gram1040_checked

private def box17503_5_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1035_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a8a081))).map Grid.toRows)
private def box17503_5_gram1043_run0 : Option (Grid 11) := box17503_5_gram1043_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1043_run0_eq : (box17503_5_gram1035_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a8a081)) = box17503_5_gram1043_run0 := by decide +kernel

private def box17503_5_gram1043_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1043_run0.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_5_gram1043_run8 : Option (Grid 11) := box17503_5_gram1043_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1043_run8_eq : (box17503_5_gram1043_run0.bind (run row17503Orientation.signs 1 0xa285)) = box17503_5_gram1043_run8 := by decide +kernel

private theorem box17503_5_gram1043_run : box17503_5_gram1035_right.bind (run row17503Orientation.signs 9 0xa28582a0a28582a0a28582a0a25151a8a081) = box17503_5_gram1043_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a25151a8a081 box17503_5_gram1043_run0_eq (box17503_5_gram1043_run8_eq)

private def box17503_5_gram1043_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1043_run8 0 0 1 10 (158493211937338) false).map Grid.toRows)
private def box17503_5_gram1043_left : Option (Grid 11) := box17503_5_gram1043_leftRows.map Grid.ofRows
private theorem box17503_5_gram1043_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1043_run8 0 0 1 10 (158493211937338) false = box17503_5_gram1043_left := by decide +kernel

private def box17503_5_gram1043_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1043_run8 0 0 1 10 (158493211937338) true).map Grid.toRows)
private def box17503_5_gram1043_right : Option (Grid 11) := box17503_5_gram1043_rightRows.map Grid.ofRows
private theorem box17503_5_gram1043_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1043_run8 0 0 1 10 (158493211937338) true = box17503_5_gram1043_right := by decide +kernel

private def box17503_5_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1043_left.bind (run row17503Orientation.signs 8 0x40988094905292a1a981903191a421a4a9824298a2859285954354a19381438182a042a021a053a851a850a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_5_gram1044_run0 : Option (Grid 11) := box17503_5_gram1044_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1044_run0_eq : (box17503_5_gram1043_left.bind (run row17503Orientation.signs 8 0x40988094905292a1a981903191a421a4a9824298a2859285954354a19381438182a042a021a053a851a850a8918484a140a1a381a081)) = box17503_5_gram1044_run0 := by decide +kernel

private def box17503_5_gram1044_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1044_run0.bind (run row17503Orientation.signs 8 0x40988094905292a1a981903191a421a4a9824298a2859285954354a19381438182a042a021a0))).map Grid.toRows)
private def box17503_5_gram1044_run8 : Option (Grid 11) := box17503_5_gram1044_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1044_run8_eq : (box17503_5_gram1044_run0.bind (run row17503Orientation.signs 8 0x40988094905292a1a981903191a421a4a9824298a2859285954354a19381438182a042a021a0)) = box17503_5_gram1044_run8 := by decide +kernel

private def box17503_5_gram1044_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1044_run8.bind (run row17503Orientation.signs 8 0x40988094905292a1a981903191a421a4a9824298a285))).map Grid.toRows)
private def box17503_5_gram1044_run16 : Option (Grid 11) := box17503_5_gram1044_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1044_run16_eq : (box17503_5_gram1044_run8.bind (run row17503Orientation.signs 8 0x40988094905292a1a981903191a421a4a9824298a285)) = box17503_5_gram1044_run16 := by decide +kernel

private def box17503_5_gram1044_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1044_run16.bind (run row17503Orientation.signs 3 0x409880949052))).map Grid.toRows)
private def box17503_5_gram1044_run24 : Option (Grid 11) := box17503_5_gram1044_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1044_run24_eq : (box17503_5_gram1044_run16.bind (run row17503Orientation.signs 3 0x409880949052)) = box17503_5_gram1044_run24 := by decide +kernel

private theorem box17503_5_gram1044_run : box17503_5_gram1043_left.bind (run row17503Orientation.signs 27 0x40988094905292a1a981903191a421a4a9824298a2859285954354a19381438182a042a021a053a851a850a8918484a140a1a381a081) = box17503_5_gram1044_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x40988094905292a1a981903191a421a4a9824298a2859285954354a19381438182a042a021a053a851a850a8918484a140a1a381a081 box17503_5_gram1044_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x40988094905292a1a981903191a421a4a9824298a2859285954354a19381438182a042a021a0 box17503_5_gram1044_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x40988094905292a1a981903191a421a4a9824298a285 box17503_5_gram1044_run16_eq (box17503_5_gram1044_run24_eq)))

def box17503_5_gram1044 : Tree 11 := .close 27 0x40988094905292a1a981903191a421a4a9824298a2859285954354a19381438182a042a021a053a851a850a8918484a140a1a381a081
private theorem box17503_5_gram1044_checked : box17503_5_gram1044.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1043_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1044_run (by decide +kernel)

private def box17503_5_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1043_right.bind (run row17503Orientation.signs 8 0x54a1904182a053a851a8918484a1a381a041))).map Grid.toRows)
private def box17503_5_gram1045_run0 : Option (Grid 11) := box17503_5_gram1045_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1045_run0_eq : (box17503_5_gram1043_right.bind (run row17503Orientation.signs 8 0x54a1904182a053a851a8918484a1a381a041)) = box17503_5_gram1045_run0 := by decide +kernel

private def box17503_5_gram1045_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1045_run0.bind (run row17503Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box17503_5_gram1045_run8 : Option (Grid 11) := box17503_5_gram1045_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1045_run8_eq : (box17503_5_gram1045_run0.bind (run row17503Orientation.signs 1 0x54a1)) = box17503_5_gram1045_run8 := by decide +kernel

private theorem box17503_5_gram1045_run : box17503_5_gram1043_right.bind (run row17503Orientation.signs 9 0x54a1904182a053a851a8918484a1a381a041) = box17503_5_gram1045_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x54a1904182a053a851a8918484a1a381a041 box17503_5_gram1045_run0_eq (box17503_5_gram1045_run8_eq)

private def box17503_5_gram1045_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1045_run8 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram1045_left : Option (Grid 11) := box17503_5_gram1045_leftRows.map Grid.ofRows
private theorem box17503_5_gram1045_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1045_run8 0 0 1 8 (134978309259830) false = box17503_5_gram1045_left := by decide +kernel

private def box17503_5_gram1045_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1045_run8 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram1045_right : Option (Grid 11) := box17503_5_gram1045_rightRows.map Grid.ofRows
private theorem box17503_5_gram1045_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1045_run8 0 0 1 8 (134978309259830) true = box17503_5_gram1045_right := by decide +kernel

private def box17503_5_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1045_left.bind (run row17503Orientation.signs 8 0x421021a9a2984098a985a285928591a4a9439543a98295829052a9819381438184a082a042a050a892859184954384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram1046_run0 : Option (Grid 11) := box17503_5_gram1046_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1046_run0_eq : (box17503_5_gram1045_left.bind (run row17503Orientation.signs 8 0x421021a9a2984098a985a285928591a4a9439543a98295829052a9819381438184a082a042a050a892859184954384a140a1a38193814381a0818031)) = box17503_5_gram1046_run0 := by decide +kernel

private def box17503_5_gram1046_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1046_run0.bind (run row17503Orientation.signs 8 0x421021a9a2984098a985a285928591a4a9439543a98295829052a9819381438184a082a042a050a892859184))).map Grid.toRows)
private def box17503_5_gram1046_run8 : Option (Grid 11) := box17503_5_gram1046_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1046_run8_eq : (box17503_5_gram1046_run0.bind (run row17503Orientation.signs 8 0x421021a9a2984098a985a285928591a4a9439543a98295829052a9819381438184a082a042a050a892859184)) = box17503_5_gram1046_run8 := by decide +kernel

private def box17503_5_gram1046_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1046_run8.bind (run row17503Orientation.signs 8 0x421021a9a2984098a985a285928591a4a9439543a98295829052a981))).map Grid.toRows)
private def box17503_5_gram1046_run16 : Option (Grid 11) := box17503_5_gram1046_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1046_run16_eq : (box17503_5_gram1046_run8.bind (run row17503Orientation.signs 8 0x421021a9a2984098a985a285928591a4a9439543a98295829052a981)) = box17503_5_gram1046_run16 := by decide +kernel

private def box17503_5_gram1046_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1046_run16.bind (run row17503Orientation.signs 6 0x421021a9a2984098a985a285))).map Grid.toRows)
private def box17503_5_gram1046_run24 : Option (Grid 11) := box17503_5_gram1046_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1046_run24_eq : (box17503_5_gram1046_run16.bind (run row17503Orientation.signs 6 0x421021a9a2984098a985a285)) = box17503_5_gram1046_run24 := by decide +kernel

private theorem box17503_5_gram1046_run : box17503_5_gram1045_left.bind (run row17503Orientation.signs 30 0x421021a9a2984098a985a285928591a4a9439543a98295829052a9819381438184a082a042a050a892859184954384a140a1a38193814381a0818031) = box17503_5_gram1046_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x421021a9a2984098a985a285928591a4a9439543a98295829052a9819381438184a082a042a050a892859184954384a140a1a38193814381a0818031 box17503_5_gram1046_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x421021a9a2984098a985a285928591a4a9439543a98295829052a9819381438184a082a042a050a892859184 box17503_5_gram1046_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x421021a9a2984098a985a285928591a4a9439543a98295829052a981 box17503_5_gram1046_run16_eq (box17503_5_gram1046_run24_eq)))

def box17503_5_gram1046 : Tree 11 := .close 30 0x421021a9a2984098a985a285928591a4a9439543a98295829052a9819381438184a082a042a050a892859184954384a140a1a38193814381a0818031
private theorem box17503_5_gram1046_checked : box17503_5_gram1046.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1045_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1046_run (by decide +kernel)

private def box17503_5_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1045_right.bind (run row17503Orientation.signs 8 0x84104098905250a89285954384a140a193814381a0818031))).map Grid.toRows)
private def box17503_5_gram1047_run0 : Option (Grid 11) := box17503_5_gram1047_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1047_run0_eq : (box17503_5_gram1045_right.bind (run row17503Orientation.signs 8 0x84104098905250a89285954384a140a193814381a0818031)) = box17503_5_gram1047_run0 := by decide +kernel

private def box17503_5_gram1047_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1047_run0.bind (run row17503Orientation.signs 4 0x84104098905250a8))).map Grid.toRows)
private def box17503_5_gram1047_run8 : Option (Grid 11) := box17503_5_gram1047_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1047_run8_eq : (box17503_5_gram1047_run0.bind (run row17503Orientation.signs 4 0x84104098905250a8)) = box17503_5_gram1047_run8 := by decide +kernel

private theorem box17503_5_gram1047_run : box17503_5_gram1045_right.bind (run row17503Orientation.signs 12 0x84104098905250a89285954384a140a193814381a0818031) = box17503_5_gram1047_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x84104098905250a89285954384a140a193814381a0818031 box17503_5_gram1047_run0_eq (box17503_5_gram1047_run8_eq)

def box17503_5_gram1047 : Tree 11 := .close 12 0x84104098905250a89285954384a140a193814381a0818031
private theorem box17503_5_gram1047_checked : box17503_5_gram1047.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1045_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1047_run (by decide +kernel)

def box17503_5_gram1045 : Tree 11 := .split 9 0x54a1904182a053a851a8918484a1a381a041 1 8 (134978309259830) box17503_5_gram1046 box17503_5_gram1047
private theorem box17503_5_gram1045_checked : box17503_5_gram1045.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1043_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1045_run box17503_5_gram1045_left_eq box17503_5_gram1045_right_eq box17503_5_gram1046_checked box17503_5_gram1047_checked

def box17503_5_gram1043 : Tree 11 := .split 9 0xa28582a0a28582a0a28582a0a25151a8a081 1 10 (158493211937338) box17503_5_gram1044 box17503_5_gram1045
private theorem box17503_5_gram1043_checked : box17503_5_gram1043.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1035_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1043_run box17503_5_gram1043_left_eq box17503_5_gram1043_right_eq box17503_5_gram1044_checked box17503_5_gram1045_checked

def box17503_5_gram1035 : Tree 11 := .split 3 0x51a4a0838031 8 10 (-56349978900045) box17503_5_gram1036 box17503_5_gram1043
private theorem box17503_5_gram1035_checked : box17503_5_gram1035.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1031_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1035_run box17503_5_gram1035_left_eq box17503_5_gram1035_right_eq box17503_5_gram1036_checked box17503_5_gram1043_checked

def box17503_5_gram1031 : Tree 11 := .split 0 0x0 1 8 (122614586246532) box17503_5_gram1032 box17503_5_gram1035
private theorem box17503_5_gram1031_checked : box17503_5_gram1031.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1005_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1031_run box17503_5_gram1031_left_eq box17503_5_gram1031_right_eq box17503_5_gram1032_checked box17503_5_gram1035_checked

def box17503_5_gram1005 : Tree 11 := .split 0 0x0 8 10 (-69117883029707) box17503_5_gram1006 box17503_5_gram1031
theorem box17503_5_gram1005_checked : box17503_5_gram1005.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1004_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1005_run box17503_5_gram1005_left_eq box17503_5_gram1005_right_eq box17503_5_gram1006_checked box17503_5_gram1031_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
