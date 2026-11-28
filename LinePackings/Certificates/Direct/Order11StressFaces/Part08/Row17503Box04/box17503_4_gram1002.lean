module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_4_gram1002_run : box17503_4_gram978_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram978_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram978_right

private def box17503_4_gram1002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram978_right 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram1002_left : Option (Grid 11) := box17503_4_gram1002_leftRows.map Grid.ofRows
private theorem box17503_4_gram1002_left_eq : splitChild? row17503Orientation.signs box17503_4_gram978_right 0 0 1 8 (121934801418028) false = box17503_4_gram1002_left := by decide +kernel

private def box17503_4_gram1002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram978_right 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram1002_right : Option (Grid 11) := box17503_4_gram1002_rightRows.map Grid.ofRows
private theorem box17503_4_gram1002_right_eq : splitChild? row17503Orientation.signs box17503_4_gram978_right 0 0 1 8 (121934801418028) true = box17503_4_gram1002_right := by decide +kernel

private def box17503_4_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1002_left.bind (run row17503Orientation.signs 6 0x51a454a151a451a8a0818031))).map Grid.toRows)
private def box17503_4_gram1003_run0 : Option (Grid 11) := box17503_4_gram1003_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1003_run0_eq : (box17503_4_gram1002_left.bind (run row17503Orientation.signs 6 0x51a454a151a451a8a0818031)) = box17503_4_gram1003_run0 := by decide +kernel

private theorem box17503_4_gram1003_run : box17503_4_gram1002_left.bind (run row17503Orientation.signs 6 0x51a454a151a451a8a0818031) = box17503_4_gram1003_run0 :=
  box17503_4_gram1003_run0_eq

private def box17503_4_gram1003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1003_run0 0 0 1 10 (183551131428281) false).map Grid.toRows)
private def box17503_4_gram1003_left : Option (Grid 11) := box17503_4_gram1003_leftRows.map Grid.ofRows
private theorem box17503_4_gram1003_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1003_run0 0 0 1 10 (183551131428281) false = box17503_4_gram1003_left := by decide +kernel

private def box17503_4_gram1003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1003_run0 0 0 1 10 (183551131428281) true).map Grid.toRows)
private def box17503_4_gram1003_right : Option (Grid 11) := box17503_4_gram1003_rightRows.map Grid.ofRows
private theorem box17503_4_gram1003_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1003_run0 0 0 1 10 (183551131428281) true = box17503_4_gram1003_right := by decide +kernel

private def box17503_4_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1003_left.bind (run row17503Orientation.signs 8 0xa941a921918091a490a4a980a920905221a0a285928595439381908182a053a8a2859184908454a14381904184a082a0a310431051a850a851a4918484a154a140a1a081))).map Grid.toRows)
private def box17503_4_gram1004_run0 : Option (Grid 11) := box17503_4_gram1004_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1004_run0_eq : (box17503_4_gram1003_left.bind (run row17503Orientation.signs 8 0xa941a921918091a490a4a980a920905221a0a285928595439381908182a053a8a2859184908454a14381904184a082a0a310431051a850a851a4918484a154a140a1a081)) = box17503_4_gram1004_run0 := by decide +kernel

private def box17503_4_gram1004_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1004_run0.bind (run row17503Orientation.signs 8 0xa941a921918091a490a4a980a920905221a0a285928595439381908182a053a8a2859184908454a14381904184a082a0a3104310))).map Grid.toRows)
private def box17503_4_gram1004_run8 : Option (Grid 11) := box17503_4_gram1004_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1004_run8_eq : (box17503_4_gram1004_run0.bind (run row17503Orientation.signs 8 0xa941a921918091a490a4a980a920905221a0a285928595439381908182a053a8a2859184908454a14381904184a082a0a3104310)) = box17503_4_gram1004_run8 := by decide +kernel

private def box17503_4_gram1004_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1004_run8.bind (run row17503Orientation.signs 8 0xa941a921918091a490a4a980a920905221a0a285928595439381908182a053a8a2859184))).map Grid.toRows)
private def box17503_4_gram1004_run16 : Option (Grid 11) := box17503_4_gram1004_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1004_run16_eq : (box17503_4_gram1004_run8.bind (run row17503Orientation.signs 8 0xa941a921918091a490a4a980a920905221a0a285928595439381908182a053a8a2859184)) = box17503_4_gram1004_run16 := by decide +kernel

private def box17503_4_gram1004_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1004_run16.bind (run row17503Orientation.signs 8 0xa941a921918091a490a4a980a920905221a0a285))).map Grid.toRows)
private def box17503_4_gram1004_run24 : Option (Grid 11) := box17503_4_gram1004_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1004_run24_eq : (box17503_4_gram1004_run16.bind (run row17503Orientation.signs 8 0xa941a921918091a490a4a980a920905221a0a285)) = box17503_4_gram1004_run24 := by decide +kernel

private def box17503_4_gram1004_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1004_run24.bind (run row17503Orientation.signs 2 0xa941a921))).map Grid.toRows)
private def box17503_4_gram1004_run32 : Option (Grid 11) := box17503_4_gram1004_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1004_run32_eq : (box17503_4_gram1004_run24.bind (run row17503Orientation.signs 2 0xa941a921)) = box17503_4_gram1004_run32 := by decide +kernel

private theorem box17503_4_gram1004_run : box17503_4_gram1003_left.bind (run row17503Orientation.signs 34 0xa941a921918091a490a4a980a920905221a0a285928595439381908182a053a8a2859184908454a14381904184a082a0a310431051a850a851a4918484a154a140a1a081) = box17503_4_gram1004_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa941a921918091a490a4a980a920905221a0a285928595439381908182a053a8a2859184908454a14381904184a082a0a310431051a850a851a4918484a154a140a1a081 box17503_4_gram1004_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa941a921918091a490a4a980a920905221a0a285928595439381908182a053a8a2859184908454a14381904184a082a0a3104310 box17503_4_gram1004_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa941a921918091a490a4a980a920905221a0a285928595439381908182a053a8a2859184 box17503_4_gram1004_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa941a921918091a490a4a980a920905221a0a285 box17503_4_gram1004_run24_eq (box17503_4_gram1004_run32_eq))))

def box17503_4_gram1004 : Tree 11 := .close 34 0xa941a921918091a490a4a980a920905221a0a285928595439381908182a053a8a2859184908454a14381904184a082a0a310431051a850a851a4918484a154a140a1a081
private theorem box17503_4_gram1004_checked : box17503_4_gram1004.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1003_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1004_run (by decide +kernel)

private def box17503_4_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1003_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a310431051a454a140a1a041))).map Grid.toRows)
private def box17503_4_gram1005_run0 : Option (Grid 11) := box17503_4_gram1005_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1005_run0_eq : (box17503_4_gram1003_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a310431051a454a140a1a041)) = box17503_4_gram1005_run0 := by decide +kernel

private def box17503_4_gram1005_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1005_run0.bind (run row17503Orientation.signs 1 0x82a0))).map Grid.toRows)
private def box17503_4_gram1005_run8 : Option (Grid 11) := box17503_4_gram1005_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1005_run8_eq : (box17503_4_gram1005_run0.bind (run row17503Orientation.signs 1 0x82a0)) = box17503_4_gram1005_run8 := by decide +kernel

private theorem box17503_4_gram1005_run : box17503_4_gram1003_right.bind (run row17503Orientation.signs 9 0x82a0a28582a0a310431051a454a140a1a041) = box17503_4_gram1005_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x82a0a28582a0a310431051a454a140a1a041 box17503_4_gram1005_run0_eq (box17503_4_gram1005_run8_eq)

private def box17503_4_gram1005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1005_run8 0 0 8 10 (-55391853107821) false).map Grid.toRows)
private def box17503_4_gram1005_left : Option (Grid 11) := box17503_4_gram1005_leftRows.map Grid.ofRows
private theorem box17503_4_gram1005_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1005_run8 0 0 8 10 (-55391853107821) false = box17503_4_gram1005_left := by decide +kernel

private def box17503_4_gram1005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1005_run8 0 0 8 10 (-55391853107821) true).map Grid.toRows)
private def box17503_4_gram1005_right : Option (Grid 11) := box17503_4_gram1005_rightRows.map Grid.ofRows
private theorem box17503_4_gram1005_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1005_run8 0 0 8 10 (-55391853107821) true = box17503_4_gram1005_right := by decide +kernel

private def box17503_4_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1005_left.bind (run row17503Orientation.signs 8 0x928591a49543a981938191a4605254a1a98153a851a850a8a28591a484a1))).map Grid.toRows)
private def box17503_4_gram1006_run0 : Option (Grid 11) := box17503_4_gram1006_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1006_run0_eq : (box17503_4_gram1005_left.bind (run row17503Orientation.signs 8 0x928591a49543a981938191a4605254a1a98153a851a850a8a28591a484a1)) = box17503_4_gram1006_run0 := by decide +kernel

private def box17503_4_gram1006_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1006_run0.bind (run row17503Orientation.signs 7 0x928591a49543a981938191a46052))).map Grid.toRows)
private def box17503_4_gram1006_run8 : Option (Grid 11) := box17503_4_gram1006_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1006_run8_eq : (box17503_4_gram1006_run0.bind (run row17503Orientation.signs 7 0x928591a49543a981938191a46052)) = box17503_4_gram1006_run8 := by decide +kernel

private theorem box17503_4_gram1006_run : box17503_4_gram1005_left.bind (run row17503Orientation.signs 15 0x928591a49543a981938191a4605254a1a98153a851a850a8a28591a484a1) = box17503_4_gram1006_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x928591a49543a981938191a4605254a1a98153a851a850a8a28591a484a1 box17503_4_gram1006_run0_eq (box17503_4_gram1006_run8_eq)

private def box17503_4_gram1006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1006_run8 0 0 1 8 (109529425110978) false).map Grid.toRows)
private def box17503_4_gram1006_left : Option (Grid 11) := box17503_4_gram1006_leftRows.map Grid.ofRows
private theorem box17503_4_gram1006_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1006_run8 0 0 1 8 (109529425110978) false = box17503_4_gram1006_left := by decide +kernel

private def box17503_4_gram1006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1006_run8 0 0 1 8 (109529425110978) true).map Grid.toRows)
private def box17503_4_gram1006_right : Option (Grid 11) := box17503_4_gram1006_rightRows.map Grid.ofRows
private theorem box17503_4_gram1006_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1006_run8 0 0 1 8 (109529425110978) true = box17503_4_gram1006_right := by decide +kernel

private def box17503_4_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1006_left.bind (run row17503Orientation.signs 8 0x90a2905292a19081a94121a09180a92092859184908490839543906284a140a193814381a0818031))).map Grid.toRows)
private def box17503_4_gram1007_run0 : Option (Grid 11) := box17503_4_gram1007_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1007_run0_eq : (box17503_4_gram1006_left.bind (run row17503Orientation.signs 8 0x90a2905292a19081a94121a09180a92092859184908490839543906284a140a193814381a0818031)) = box17503_4_gram1007_run0 := by decide +kernel

private def box17503_4_gram1007_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1007_run0.bind (run row17503Orientation.signs 8 0x90a2905292a19081a94121a09180a9209285918490849083))).map Grid.toRows)
private def box17503_4_gram1007_run8 : Option (Grid 11) := box17503_4_gram1007_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1007_run8_eq : (box17503_4_gram1007_run0.bind (run row17503Orientation.signs 8 0x90a2905292a19081a94121a09180a9209285918490849083)) = box17503_4_gram1007_run8 := by decide +kernel

private def box17503_4_gram1007_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1007_run8.bind (run row17503Orientation.signs 4 0x90a2905292a19081))).map Grid.toRows)
private def box17503_4_gram1007_run16 : Option (Grid 11) := box17503_4_gram1007_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1007_run16_eq : (box17503_4_gram1007_run8.bind (run row17503Orientation.signs 4 0x90a2905292a19081)) = box17503_4_gram1007_run16 := by decide +kernel

private theorem box17503_4_gram1007_run : box17503_4_gram1006_left.bind (run row17503Orientation.signs 20 0x90a2905292a19081a94121a09180a92092859184908490839543906284a140a193814381a0818031) = box17503_4_gram1007_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x90a2905292a19081a94121a09180a92092859184908490839543906284a140a193814381a0818031 box17503_4_gram1007_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x90a2905292a19081a94121a09180a9209285918490849083 box17503_4_gram1007_run8_eq (box17503_4_gram1007_run16_eq))

def box17503_4_gram1007 : Tree 11 := .close 20 0x90a2905292a19081a94121a09180a92092859184908490839543906284a140a193814381a0818031
private theorem box17503_4_gram1007_checked : box17503_4_gram1007.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1006_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1007_run (by decide +kernel)

private def box17503_4_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1006_right.bind (run row17503Orientation.signs 8 0x93219180324042302130432032a993a890a84298a285928591a4a9439543905254a1a981938143814081904182a0328053a851a892859184954384a1a381938143818031))).map Grid.toRows)
private def box17503_4_gram1008_run0 : Option (Grid 11) := box17503_4_gram1008_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1008_run0_eq : (box17503_4_gram1006_right.bind (run row17503Orientation.signs 8 0x93219180324042302130432032a993a890a84298a285928591a4a9439543905254a1a981938143814081904182a0328053a851a892859184954384a1a381938143818031)) = box17503_4_gram1008_run0 := by decide +kernel

private def box17503_4_gram1008_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1008_run0.bind (run row17503Orientation.signs 8 0x93219180324042302130432032a993a890a84298a285928591a4a9439543905254a1a981938143814081904182a0328053a851a8))).map Grid.toRows)
private def box17503_4_gram1008_run8 : Option (Grid 11) := box17503_4_gram1008_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1008_run8_eq : (box17503_4_gram1008_run0.bind (run row17503Orientation.signs 8 0x93219180324042302130432032a993a890a84298a285928591a4a9439543905254a1a981938143814081904182a0328053a851a8)) = box17503_4_gram1008_run8 := by decide +kernel

private def box17503_4_gram1008_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1008_run8.bind (run row17503Orientation.signs 8 0x93219180324042302130432032a993a890a84298a285928591a4a9439543905254a1a981))).map Grid.toRows)
private def box17503_4_gram1008_run16 : Option (Grid 11) := box17503_4_gram1008_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1008_run16_eq : (box17503_4_gram1008_run8.bind (run row17503Orientation.signs 8 0x93219180324042302130432032a993a890a84298a285928591a4a9439543905254a1a981)) = box17503_4_gram1008_run16 := by decide +kernel

private def box17503_4_gram1008_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1008_run16.bind (run row17503Orientation.signs 8 0x93219180324042302130432032a993a890a84298))).map Grid.toRows)
private def box17503_4_gram1008_run24 : Option (Grid 11) := box17503_4_gram1008_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1008_run24_eq : (box17503_4_gram1008_run16.bind (run row17503Orientation.signs 8 0x93219180324042302130432032a993a890a84298)) = box17503_4_gram1008_run24 := by decide +kernel

private def box17503_4_gram1008_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1008_run24.bind (run row17503Orientation.signs 2 0x93219180))).map Grid.toRows)
private def box17503_4_gram1008_run32 : Option (Grid 11) := box17503_4_gram1008_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1008_run32_eq : (box17503_4_gram1008_run24.bind (run row17503Orientation.signs 2 0x93219180)) = box17503_4_gram1008_run32 := by decide +kernel

private theorem box17503_4_gram1008_run : box17503_4_gram1006_right.bind (run row17503Orientation.signs 34 0x93219180324042302130432032a993a890a84298a285928591a4a9439543905254a1a981938143814081904182a0328053a851a892859184954384a1a381938143818031) = box17503_4_gram1008_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x93219180324042302130432032a993a890a84298a285928591a4a9439543905254a1a981938143814081904182a0328053a851a892859184954384a1a381938143818031 box17503_4_gram1008_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x93219180324042302130432032a993a890a84298a285928591a4a9439543905254a1a981938143814081904182a0328053a851a8 box17503_4_gram1008_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x93219180324042302130432032a993a890a84298a285928591a4a9439543905254a1a981 box17503_4_gram1008_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x93219180324042302130432032a993a890a84298 box17503_4_gram1008_run24_eq (box17503_4_gram1008_run32_eq))))

def box17503_4_gram1008 : Tree 11 := .close 34 0x93219180324042302130432032a993a890a84298a285928591a4a9439543905254a1a981938143814081904182a0328053a851a892859184954384a1a381938143818031
private theorem box17503_4_gram1008_checked : box17503_4_gram1008.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1006_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1008_run (by decide +kernel)

def box17503_4_gram1006 : Tree 11 := .split 15 0x928591a49543a981938191a4605254a1a98153a851a850a8a28591a484a1 1 8 (109529425110978) box17503_4_gram1007 box17503_4_gram1008
private theorem box17503_4_gram1006_checked : box17503_4_gram1006.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1005_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1006_run box17503_4_gram1006_left_eq box17503_4_gram1006_right_eq box17503_4_gram1007_checked box17503_4_gram1008_checked

private def box17503_4_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1005_right.bind (run row17503Orientation.signs 8 0x809490529285954354a19381438182a053a851a850a8918484a140a1a0819041))).map Grid.toRows)
private def box17503_4_gram1009_run0 : Option (Grid 11) := box17503_4_gram1009_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1009_run0_eq : (box17503_4_gram1005_right.bind (run row17503Orientation.signs 8 0x809490529285954354a19381438182a053a851a850a8918484a140a1a0819041)) = box17503_4_gram1009_run0 := by decide +kernel

private def box17503_4_gram1009_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1009_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a19381438182a0))).map Grid.toRows)
private def box17503_4_gram1009_run8 : Option (Grid 11) := box17503_4_gram1009_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1009_run8_eq : (box17503_4_gram1009_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a19381438182a0)) = box17503_4_gram1009_run8 := by decide +kernel

private theorem box17503_4_gram1009_run : box17503_4_gram1005_right.bind (run row17503Orientation.signs 16 0x809490529285954354a19381438182a053a851a850a8918484a140a1a0819041) = box17503_4_gram1009_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490529285954354a19381438182a053a851a850a8918484a140a1a0819041 box17503_4_gram1009_run0_eq (box17503_4_gram1009_run8_eq)

def box17503_4_gram1009 : Tree 11 := .close 16 0x809490529285954354a19381438182a053a851a850a8918484a140a1a0819041
private theorem box17503_4_gram1009_checked : box17503_4_gram1009.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1005_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1009_run (by decide +kernel)

def box17503_4_gram1005 : Tree 11 := .split 9 0x82a0a28582a0a310431051a454a140a1a041 8 10 (-55391853107821) box17503_4_gram1006 box17503_4_gram1009
private theorem box17503_4_gram1005_checked : box17503_4_gram1005.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1003_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1005_run box17503_4_gram1005_left_eq box17503_4_gram1005_right_eq box17503_4_gram1006_checked box17503_4_gram1009_checked

def box17503_4_gram1003 : Tree 11 := .split 6 0x51a454a151a451a8a0818031 1 10 (183551131428281) box17503_4_gram1004 box17503_4_gram1005
private theorem box17503_4_gram1003_checked : box17503_4_gram1003.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1002_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1003_run box17503_4_gram1003_left_eq box17503_4_gram1003_right_eq box17503_4_gram1004_checked box17503_4_gram1005_checked

private def box17503_4_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1002_right.bind (run row17503Orientation.signs 3 0x51a451a88031))).map Grid.toRows)
private def box17503_4_gram1010_run0 : Option (Grid 11) := box17503_4_gram1010_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1010_run0_eq : (box17503_4_gram1002_right.bind (run row17503Orientation.signs 3 0x51a451a88031)) = box17503_4_gram1010_run0 := by decide +kernel

private theorem box17503_4_gram1010_run : box17503_4_gram1002_right.bind (run row17503Orientation.signs 3 0x51a451a88031) = box17503_4_gram1010_run0 :=
  box17503_4_gram1010_run0_eq

private def box17503_4_gram1010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1010_run0 0 0 1 10 (183551131428281) false).map Grid.toRows)
private def box17503_4_gram1010_left : Option (Grid 11) := box17503_4_gram1010_leftRows.map Grid.ofRows
private theorem box17503_4_gram1010_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1010_run0 0 0 1 10 (183551131428281) false = box17503_4_gram1010_left := by decide +kernel

private def box17503_4_gram1010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1010_run0 0 0 1 10 (183551131428281) true).map Grid.toRows)
private def box17503_4_gram1010_right : Option (Grid 11) := box17503_4_gram1010_rightRows.map Grid.ofRows
private theorem box17503_4_gram1010_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1010_run0 0 0 1 10 (183551131428281) true = box17503_4_gram1010_right := by decide +kernel

private def box17503_4_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1010_left.bind (run row17503Orientation.signs 5 0x50a184a051a454a1a081))).map Grid.toRows)
private def box17503_4_gram1011_run0 : Option (Grid 11) := box17503_4_gram1011_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1011_run0_eq : (box17503_4_gram1010_left.bind (run row17503Orientation.signs 5 0x50a184a051a454a1a081)) = box17503_4_gram1011_run0 := by decide +kernel

private theorem box17503_4_gram1011_run : box17503_4_gram1010_left.bind (run row17503Orientation.signs 5 0x50a184a051a454a1a081) = box17503_4_gram1011_run0 :=
  box17503_4_gram1011_run0_eq

private def box17503_4_gram1011_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1011_run0 0 0 8 10 (-55391853107821) false).map Grid.toRows)
private def box17503_4_gram1011_left : Option (Grid 11) := box17503_4_gram1011_leftRows.map Grid.ofRows
private theorem box17503_4_gram1011_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1011_run0 0 0 8 10 (-55391853107821) false = box17503_4_gram1011_left := by decide +kernel

private def box17503_4_gram1011_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1011_run0 0 0 8 10 (-55391853107821) true).map Grid.toRows)
private def box17503_4_gram1011_right : Option (Grid 11) := box17503_4_gram1011_rightRows.map Grid.ofRows
private theorem box17503_4_gram1011_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1011_run0 0 0 8 10 (-55391853107821) true = box17503_4_gram1011_right := by decide +kernel

private def box17503_4_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1011_left.bind (run row17503Orientation.signs 8 0x91a4a98191a450a1a98191a851a891a484a1a981))).map Grid.toRows)
private def box17503_4_gram1012_run0 : Option (Grid 11) := box17503_4_gram1012_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1012_run0_eq : (box17503_4_gram1011_left.bind (run row17503Orientation.signs 8 0x91a4a98191a450a1a98191a851a891a484a1a981)) = box17503_4_gram1012_run0 := by decide +kernel

private def box17503_4_gram1012_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1012_run0.bind (run row17503Orientation.signs 2 0x91a4a981))).map Grid.toRows)
private def box17503_4_gram1012_run8 : Option (Grid 11) := box17503_4_gram1012_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1012_run8_eq : (box17503_4_gram1012_run0.bind (run row17503Orientation.signs 2 0x91a4a981)) = box17503_4_gram1012_run8 := by decide +kernel

private theorem box17503_4_gram1012_run : box17503_4_gram1011_left.bind (run row17503Orientation.signs 10 0x91a4a98191a450a1a98191a851a891a484a1a981) = box17503_4_gram1012_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x91a4a98191a450a1a98191a851a891a484a1a981 box17503_4_gram1012_run0_eq (box17503_4_gram1012_run8_eq)

private def box17503_4_gram1012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1012_run8 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram1012_left : Option (Grid 11) := box17503_4_gram1012_leftRows.map Grid.ofRows
private theorem box17503_4_gram1012_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1012_run8 0 0 1 8 (134340177725078) false = box17503_4_gram1012_left := by decide +kernel

private def box17503_4_gram1012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1012_run8 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram1012_right : Option (Grid 11) := box17503_4_gram1012_rightRows.map Grid.ofRows
private theorem box17503_4_gram1012_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1012_run8 0 0 1 8 (134340177725078) true = box17503_4_gram1012_right := by decide +kernel

private def box17503_4_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1012_left.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a985a285928591a4a943954354a1438182a0a25093a853a850a8a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram1013_run0 : Option (Grid 11) := box17503_4_gram1013_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1013_run0_eq : (box17503_4_gram1012_left.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a985a285928591a4a943954354a1438182a0a25093a853a850a8a94384a1a981a38193814381a0818031)) = box17503_4_gram1013_run0 := by decide +kernel

private def box17503_4_gram1013_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1013_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a985a285928591a4a943954354a1438182a0a25093a853a850a8))).map Grid.toRows)
private def box17503_4_gram1013_run8 : Option (Grid 11) := box17503_4_gram1013_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1013_run8_eq : (box17503_4_gram1013_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a985a285928591a4a943954354a1438182a0a25093a853a850a8)) = box17503_4_gram1013_run8 := by decide +kernel

private def box17503_4_gram1013_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1013_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a985a285928591a4a943))).map Grid.toRows)
private def box17503_4_gram1013_run16 : Option (Grid 11) := box17503_4_gram1013_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1013_run16_eq : (box17503_4_gram1013_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a985a285928591a4a943)) = box17503_4_gram1013_run16 := by decide +kernel

private def box17503_4_gram1013_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1013_run16.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_4_gram1013_run24 : Option (Grid 11) := box17503_4_gram1013_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1013_run24_eq : (box17503_4_gram1013_run16.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_4_gram1013_run24 := by decide +kernel

private theorem box17503_4_gram1013_run : box17503_4_gram1012_left.bind (run row17503Orientation.signs 26 0x312032a921a993a891a8a985a285928591a4a943954354a1438182a0a25093a853a850a8a94384a1a981a38193814381a0818031) = box17503_4_gram1013_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x312032a921a993a891a8a985a285928591a4a943954354a1438182a0a25093a853a850a8a94384a1a981a38193814381a0818031 box17503_4_gram1013_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x312032a921a993a891a8a985a285928591a4a943954354a1438182a0a25093a853a850a8 box17503_4_gram1013_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a993a891a8a985a285928591a4a943 box17503_4_gram1013_run16_eq (box17503_4_gram1013_run24_eq)))

def box17503_4_gram1013 : Tree 11 := .close 26 0x312032a921a993a891a8a985a285928591a4a943954354a1438182a0a25093a853a850a8a94384a1a981a38193814381a0818031
private theorem box17503_4_gram1013_checked : box17503_4_gram1013.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1012_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1013_run (by decide +kernel)

private def box17503_4_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1012_right.bind (run row17503Orientation.signs 8 0x50a25092905292a1a29190812130321032a993a891a8a985a28591a495a3a9434381903182a0a250215093a853a850a8a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram1014_run0 : Option (Grid 11) := box17503_4_gram1014_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1014_run0_eq : (box17503_4_gram1012_right.bind (run row17503Orientation.signs 8 0x50a25092905292a1a29190812130321032a993a891a8a985a28591a495a3a9434381903182a0a250215093a853a850a8a94384a1a38193814381a0818031)) = box17503_4_gram1014_run0 := by decide +kernel

private def box17503_4_gram1014_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1014_run0.bind (run row17503Orientation.signs 8 0x50a25092905292a1a29190812130321032a993a891a8a985a28591a495a3a9434381903182a0a250215093a853a8))).map Grid.toRows)
private def box17503_4_gram1014_run8 : Option (Grid 11) := box17503_4_gram1014_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1014_run8_eq : (box17503_4_gram1014_run0.bind (run row17503Orientation.signs 8 0x50a25092905292a1a29190812130321032a993a891a8a985a28591a495a3a9434381903182a0a250215093a853a8)) = box17503_4_gram1014_run8 := by decide +kernel

private def box17503_4_gram1014_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1014_run8.bind (run row17503Orientation.signs 8 0x50a25092905292a1a29190812130321032a993a891a8a985a28591a495a3))).map Grid.toRows)
private def box17503_4_gram1014_run16 : Option (Grid 11) := box17503_4_gram1014_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1014_run16_eq : (box17503_4_gram1014_run8.bind (run row17503Orientation.signs 8 0x50a25092905292a1a29190812130321032a993a891a8a985a28591a495a3)) = box17503_4_gram1014_run16 := by decide +kernel

private def box17503_4_gram1014_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1014_run16.bind (run row17503Orientation.signs 7 0x50a25092905292a1a29190812130))).map Grid.toRows)
private def box17503_4_gram1014_run24 : Option (Grid 11) := box17503_4_gram1014_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1014_run24_eq : (box17503_4_gram1014_run16.bind (run row17503Orientation.signs 7 0x50a25092905292a1a29190812130)) = box17503_4_gram1014_run24 := by decide +kernel

private theorem box17503_4_gram1014_run : box17503_4_gram1012_right.bind (run row17503Orientation.signs 31 0x50a25092905292a1a29190812130321032a993a891a8a985a28591a495a3a9434381903182a0a250215093a853a850a8a94384a1a38193814381a0818031) = box17503_4_gram1014_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x50a25092905292a1a29190812130321032a993a891a8a985a28591a495a3a9434381903182a0a250215093a853a850a8a94384a1a38193814381a0818031 box17503_4_gram1014_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x50a25092905292a1a29190812130321032a993a891a8a985a28591a495a3a9434381903182a0a250215093a853a8 box17503_4_gram1014_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x50a25092905292a1a29190812130321032a993a891a8a985a28591a495a3 box17503_4_gram1014_run16_eq (box17503_4_gram1014_run24_eq)))

def box17503_4_gram1014 : Tree 11 := .close 31 0x50a25092905292a1a29190812130321032a993a891a8a985a28591a495a3a9434381903182a0a250215093a853a850a8a94384a1a38193814381a0818031
private theorem box17503_4_gram1014_checked : box17503_4_gram1014.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1012_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1014_run (by decide +kernel)

def box17503_4_gram1012 : Tree 11 := .split 10 0x91a4a98191a450a1a98191a851a891a484a1a981 1 8 (134340177725078) box17503_4_gram1013 box17503_4_gram1014
private theorem box17503_4_gram1012_checked : box17503_4_gram1012.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1011_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1012_run box17503_4_gram1012_left_eq box17503_4_gram1012_right_eq box17503_4_gram1013_checked box17503_4_gram1014_checked

private def box17503_4_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1011_right.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a25151a8))).map Grid.toRows)
private def box17503_4_gram1015_run0 : Option (Grid 11) := box17503_4_gram1015_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1015_run0_eq : (box17503_4_gram1011_right.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a25151a8)) = box17503_4_gram1015_run0 := by decide +kernel

private theorem box17503_4_gram1015_run : box17503_4_gram1011_right.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a25151a8) = box17503_4_gram1015_run0 :=
  box17503_4_gram1015_run0_eq

private def box17503_4_gram1015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1015_run0 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram1015_left : Option (Grid 11) := box17503_4_gram1015_leftRows.map Grid.ofRows
private theorem box17503_4_gram1015_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1015_run0 0 0 1 8 (134340177725078) false = box17503_4_gram1015_left := by decide +kernel

private def box17503_4_gram1015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1015_run0 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram1015_right : Option (Grid 11) := box17503_4_gram1015_rightRows.map Grid.ofRows
private theorem box17503_4_gram1015_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1015_run0 0 0 1 8 (134340177725078) true = box17503_4_gram1015_right := by decide +kernel

private def box17503_4_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1015_left.bind (run row17503Orientation.signs 8 0x312032a993a82198a2859285a943954354a1a9819381438182a053a851a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_4_gram1016_run0 : Option (Grid 11) := box17503_4_gram1016_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1016_run0_eq : (box17503_4_gram1015_left.bind (run row17503Orientation.signs 8 0x312032a993a82198a2859285a943954354a1a9819381438182a053a851a8918484a1a381a0818031)) = box17503_4_gram1016_run0 := by decide +kernel

private def box17503_4_gram1016_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1016_run0.bind (run row17503Orientation.signs 8 0x312032a993a82198a2859285a943954354a1a98193814381))).map Grid.toRows)
private def box17503_4_gram1016_run8 : Option (Grid 11) := box17503_4_gram1016_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1016_run8_eq : (box17503_4_gram1016_run0.bind (run row17503Orientation.signs 8 0x312032a993a82198a2859285a943954354a1a98193814381)) = box17503_4_gram1016_run8 := by decide +kernel

private def box17503_4_gram1016_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1016_run8.bind (run row17503Orientation.signs 4 0x312032a993a82198))).map Grid.toRows)
private def box17503_4_gram1016_run16 : Option (Grid 11) := box17503_4_gram1016_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1016_run16_eq : (box17503_4_gram1016_run8.bind (run row17503Orientation.signs 4 0x312032a993a82198)) = box17503_4_gram1016_run16 := by decide +kernel

private theorem box17503_4_gram1016_run : box17503_4_gram1015_left.bind (run row17503Orientation.signs 20 0x312032a993a82198a2859285a943954354a1a9819381438182a053a851a8918484a1a381a0818031) = box17503_4_gram1016_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x312032a993a82198a2859285a943954354a1a9819381438182a053a851a8918484a1a381a0818031 box17503_4_gram1016_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a993a82198a2859285a943954354a1a98193814381 box17503_4_gram1016_run8_eq (box17503_4_gram1016_run16_eq))

def box17503_4_gram1016 : Tree 11 := .close 20 0x312032a993a82198a2859285a943954354a1a9819381438182a053a851a8918484a1a381a0818031
private theorem box17503_4_gram1016_checked : box17503_4_gram1016.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1015_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1016_run (by decide +kernel)

private def box17503_4_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1015_right.bind (run row17503Orientation.signs 8 0x90a2a0929052a291a9212130a920321032a993a892a891a890a8a298a2859285a94395439062605254a1a98193814381903182a0215053a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_4_gram1017_run0 : Option (Grid 11) := box17503_4_gram1017_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1017_run0_eq : (box17503_4_gram1015_right.bind (run row17503Orientation.signs 8 0x90a2a0929052a291a9212130a920321032a993a892a891a890a8a298a2859285a94395439062605254a1a98193814381903182a0215053a851a850a8918484a1a3819381a0818031)) = box17503_4_gram1017_run0 := by decide +kernel

private def box17503_4_gram1017_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1017_run0.bind (run row17503Orientation.signs 8 0x90a2a0929052a291a9212130a920321032a993a892a891a890a8a298a2859285a94395439062605254a1a98193814381903182a0215053a8))).map Grid.toRows)
private def box17503_4_gram1017_run8 : Option (Grid 11) := box17503_4_gram1017_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1017_run8_eq : (box17503_4_gram1017_run0.bind (run row17503Orientation.signs 8 0x90a2a0929052a291a9212130a920321032a993a892a891a890a8a298a2859285a94395439062605254a1a98193814381903182a0215053a8)) = box17503_4_gram1017_run8 := by decide +kernel

private def box17503_4_gram1017_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1017_run8.bind (run row17503Orientation.signs 8 0x90a2a0929052a291a9212130a920321032a993a892a891a890a8a298a2859285a943954390626052))).map Grid.toRows)
private def box17503_4_gram1017_run16 : Option (Grid 11) := box17503_4_gram1017_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1017_run16_eq : (box17503_4_gram1017_run8.bind (run row17503Orientation.signs 8 0x90a2a0929052a291a9212130a920321032a993a892a891a890a8a298a2859285a943954390626052)) = box17503_4_gram1017_run16 := by decide +kernel

private def box17503_4_gram1017_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1017_run16.bind (run row17503Orientation.signs 8 0x90a2a0929052a291a9212130a920321032a993a892a891a8))).map Grid.toRows)
private def box17503_4_gram1017_run24 : Option (Grid 11) := box17503_4_gram1017_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1017_run24_eq : (box17503_4_gram1017_run16.bind (run row17503Orientation.signs 8 0x90a2a0929052a291a9212130a920321032a993a892a891a8)) = box17503_4_gram1017_run24 := by decide +kernel

private def box17503_4_gram1017_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1017_run24.bind (run row17503Orientation.signs 4 0x90a2a0929052a291))).map Grid.toRows)
private def box17503_4_gram1017_run32 : Option (Grid 11) := box17503_4_gram1017_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1017_run32_eq : (box17503_4_gram1017_run24.bind (run row17503Orientation.signs 4 0x90a2a0929052a291)) = box17503_4_gram1017_run32 := by decide +kernel

private theorem box17503_4_gram1017_run : box17503_4_gram1015_right.bind (run row17503Orientation.signs 36 0x90a2a0929052a291a9212130a920321032a993a892a891a890a8a298a2859285a94395439062605254a1a98193814381903182a0215053a851a850a8918484a1a3819381a0818031) = box17503_4_gram1017_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x90a2a0929052a291a9212130a920321032a993a892a891a890a8a298a2859285a94395439062605254a1a98193814381903182a0215053a851a850a8918484a1a3819381a0818031 box17503_4_gram1017_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x90a2a0929052a291a9212130a920321032a993a892a891a890a8a298a2859285a94395439062605254a1a98193814381903182a0215053a8 box17503_4_gram1017_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x90a2a0929052a291a9212130a920321032a993a892a891a890a8a298a2859285a943954390626052 box17503_4_gram1017_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x90a2a0929052a291a9212130a920321032a993a892a891a8 box17503_4_gram1017_run24_eq (box17503_4_gram1017_run32_eq))))

def box17503_4_gram1017 : Tree 11 := .close 36 0x90a2a0929052a291a9212130a920321032a993a892a891a890a8a298a2859285a94395439062605254a1a98193814381903182a0215053a851a850a8918484a1a3819381a0818031
private theorem box17503_4_gram1017_checked : box17503_4_gram1017.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1015_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1017_run (by decide +kernel)

def box17503_4_gram1015 : Tree 11 := .split 6 0xa28582a0a28582a0a25151a8 1 8 (134340177725078) box17503_4_gram1016 box17503_4_gram1017
private theorem box17503_4_gram1015_checked : box17503_4_gram1015.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1011_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1015_run box17503_4_gram1015_left_eq box17503_4_gram1015_right_eq box17503_4_gram1016_checked box17503_4_gram1017_checked

def box17503_4_gram1011 : Tree 11 := .split 5 0x50a184a051a454a1a081 8 10 (-55391853107821) box17503_4_gram1012 box17503_4_gram1015
private theorem box17503_4_gram1011_checked : box17503_4_gram1011.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1010_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1011_run box17503_4_gram1011_left_eq box17503_4_gram1011_right_eq box17503_4_gram1012_checked box17503_4_gram1015_checked

private def box17503_4_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1010_right.bind (run row17503Orientation.signs 8 0x91a451a454a1a98191a451a454a1a98191a451a4a981a37151a891a4718387a154a1a041a031))).map Grid.toRows)
private def box17503_4_gram1018_run0 : Option (Grid 11) := box17503_4_gram1018_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1018_run0_eq : (box17503_4_gram1010_right.bind (run row17503Orientation.signs 8 0x91a451a454a1a98191a451a454a1a98191a451a4a981a37151a891a4718387a154a1a041a031)) = box17503_4_gram1018_run0 := by decide +kernel

private def box17503_4_gram1018_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1018_run0.bind (run row17503Orientation.signs 8 0x91a451a454a1a98191a451a454a1a98191a451a4a981))).map Grid.toRows)
private def box17503_4_gram1018_run8 : Option (Grid 11) := box17503_4_gram1018_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1018_run8_eq : (box17503_4_gram1018_run0.bind (run row17503Orientation.signs 8 0x91a451a454a1a98191a451a454a1a98191a451a4a981)) = box17503_4_gram1018_run8 := by decide +kernel

private def box17503_4_gram1018_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1018_run8.bind (run row17503Orientation.signs 3 0x91a451a454a1))).map Grid.toRows)
private def box17503_4_gram1018_run16 : Option (Grid 11) := box17503_4_gram1018_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1018_run16_eq : (box17503_4_gram1018_run8.bind (run row17503Orientation.signs 3 0x91a451a454a1)) = box17503_4_gram1018_run16 := by decide +kernel

private theorem box17503_4_gram1018_run : box17503_4_gram1010_right.bind (run row17503Orientation.signs 19 0x91a451a454a1a98191a451a454a1a98191a451a4a981a37151a891a4718387a154a1a041a031) = box17503_4_gram1018_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x91a451a454a1a98191a451a454a1a98191a451a4a981a37151a891a4718387a154a1a041a031 box17503_4_gram1018_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x91a451a454a1a98191a451a454a1a98191a451a4a981 box17503_4_gram1018_run8_eq (box17503_4_gram1018_run16_eq))

private def box17503_4_gram1018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1018_run16 0 0 8 10 (-55391853107821) false).map Grid.toRows)
private def box17503_4_gram1018_left : Option (Grid 11) := box17503_4_gram1018_leftRows.map Grid.ofRows
private theorem box17503_4_gram1018_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1018_run16 0 0 8 10 (-55391853107821) false = box17503_4_gram1018_left := by decide +kernel

private def box17503_4_gram1018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1018_run16 0 0 8 10 (-55391853107821) true).map Grid.toRows)
private def box17503_4_gram1018_right : Option (Grid 11) := box17503_4_gram1018_rightRows.map Grid.ofRows
private theorem box17503_4_gram1018_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1018_run16 0 0 8 10 (-55391853107821) true = box17503_4_gram1018_right := by decide +kernel

private def box17503_4_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1018_left.bind (run row17503Orientation.signs 8 0x90529231903191802130329591a4905292319031321095a893a891a8a98591a4a943215095a893a853a850a8a98595a3a94393814381a371503153a891a851a884a591a4718387a184a154a1a981))).map Grid.toRows)
private def box17503_4_gram1019_run0 : Option (Grid 11) := box17503_4_gram1019_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1019_run0_eq : (box17503_4_gram1018_left.bind (run row17503Orientation.signs 8 0x90529231903191802130329591a4905292319031321095a893a891a8a98591a4a943215095a893a853a850a8a98595a3a94393814381a371503153a891a851a884a591a4718387a184a154a1a981)) = box17503_4_gram1019_run0 := by decide +kernel

private def box17503_4_gram1019_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1019_run0.bind (run row17503Orientation.signs 8 0x90529231903191802130329591a4905292319031321095a893a891a8a98591a4a943215095a893a853a850a8a98595a3a94393814381a371503153a891a8))).map Grid.toRows)
private def box17503_4_gram1019_run8 : Option (Grid 11) := box17503_4_gram1019_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1019_run8_eq : (box17503_4_gram1019_run0.bind (run row17503Orientation.signs 8 0x90529231903191802130329591a4905292319031321095a893a891a8a98591a4a943215095a893a853a850a8a98595a3a94393814381a371503153a891a8)) = box17503_4_gram1019_run8 := by decide +kernel

private def box17503_4_gram1019_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1019_run8.bind (run row17503Orientation.signs 8 0x90529231903191802130329591a4905292319031321095a893a891a8a98591a4a943215095a893a853a850a8a985))).map Grid.toRows)
private def box17503_4_gram1019_run16 : Option (Grid 11) := box17503_4_gram1019_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1019_run16_eq : (box17503_4_gram1019_run8.bind (run row17503Orientation.signs 8 0x90529231903191802130329591a4905292319031321095a893a891a8a98591a4a943215095a893a853a850a8a985)) = box17503_4_gram1019_run16 := by decide +kernel

private def box17503_4_gram1019_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1019_run16.bind (run row17503Orientation.signs 8 0x90529231903191802130329591a4905292319031321095a893a891a8a985))).map Grid.toRows)
private def box17503_4_gram1019_run24 : Option (Grid 11) := box17503_4_gram1019_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1019_run24_eq : (box17503_4_gram1019_run16.bind (run row17503Orientation.signs 8 0x90529231903191802130329591a4905292319031321095a893a891a8a985)) = box17503_4_gram1019_run24 := by decide +kernel

private def box17503_4_gram1019_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1019_run24.bind (run row17503Orientation.signs 7 0x90529231903191802130329591a4))).map Grid.toRows)
private def box17503_4_gram1019_run32 : Option (Grid 11) := box17503_4_gram1019_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1019_run32_eq : (box17503_4_gram1019_run24.bind (run row17503Orientation.signs 7 0x90529231903191802130329591a4)) = box17503_4_gram1019_run32 := by decide +kernel

private theorem box17503_4_gram1019_run : box17503_4_gram1018_left.bind (run row17503Orientation.signs 39 0x90529231903191802130329591a4905292319031321095a893a891a8a98591a4a943215095a893a853a850a8a98595a3a94393814381a371503153a891a851a884a591a4718387a184a154a1a981) = box17503_4_gram1019_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x90529231903191802130329591a4905292319031321095a893a891a8a98591a4a943215095a893a853a850a8a98595a3a94393814381a371503153a891a851a884a591a4718387a184a154a1a981 box17503_4_gram1019_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x90529231903191802130329591a4905292319031321095a893a891a8a98591a4a943215095a893a853a850a8a98595a3a94393814381a371503153a891a8 box17503_4_gram1019_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x90529231903191802130329591a4905292319031321095a893a891a8a98591a4a943215095a893a853a850a8a985 box17503_4_gram1019_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x90529231903191802130329591a4905292319031321095a893a891a8a985 box17503_4_gram1019_run24_eq (box17503_4_gram1019_run32_eq))))

def box17503_4_gram1019 : Tree 11 := .close 39 0x90529231903191802130329591a4905292319031321095a893a891a8a98591a4a943215095a893a853a850a8a98595a3a94393814381a371503153a891a851a884a591a4718387a184a154a1a981
private theorem box17503_4_gram1019_checked : box17503_4_gram1019.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1018_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1019_run (by decide +kernel)

private def box17503_4_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1018_right.bind (run row17503Orientation.signs 3 0x87a350a184a0))).map Grid.toRows)
private def box17503_4_gram1020_run0 : Option (Grid 11) := box17503_4_gram1020_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1020_run0_eq : (box17503_4_gram1018_right.bind (run row17503Orientation.signs 3 0x87a350a184a0)) = box17503_4_gram1020_run0 := by decide +kernel

private theorem box17503_4_gram1020_run : box17503_4_gram1018_right.bind (run row17503Orientation.signs 3 0x87a350a184a0) = box17503_4_gram1020_run0 :=
  box17503_4_gram1020_run0_eq

private def box17503_4_gram1020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1020_run0 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram1020_left : Option (Grid 11) := box17503_4_gram1020_leftRows.map Grid.ofRows
private theorem box17503_4_gram1020_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1020_run0 0 0 1 8 (134340177725078) false = box17503_4_gram1020_left := by decide +kernel

private def box17503_4_gram1020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1020_run0 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram1020_right : Option (Grid 11) := box17503_4_gram1020_rightRows.map Grid.ofRows
private theorem box17503_4_gram1020_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1020_run0 0 0 1 8 (134340177725078) true = box17503_4_gram1020_right := by decide +kernel

private def box17503_4_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1020_left.bind (run row17503Orientation.signs 8 0x1094409393a291a290a291529052a932a28192818231a3212130321032a993a890a8a285928591a4a9439543938143814081903182a0a250215053a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_4_gram1021_run0 : Option (Grid 11) := box17503_4_gram1021_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1021_run0_eq : (box17503_4_gram1020_left.bind (run row17503Orientation.signs 8 0x1094409393a291a290a291529052a932a28192818231a3212130321032a993a890a8a285928591a4a9439543938143814081903182a0a250215053a851a850a8918484a1a3819381a0818031)) = box17503_4_gram1021_run0 := by decide +kernel

private def box17503_4_gram1021_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1021_run0.bind (run row17503Orientation.signs 8 0x1094409393a291a290a291529052a932a28192818231a3212130321032a993a890a8a285928591a4a9439543938143814081903182a0a250215053a8))).map Grid.toRows)
private def box17503_4_gram1021_run8 : Option (Grid 11) := box17503_4_gram1021_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1021_run8_eq : (box17503_4_gram1021_run0.bind (run row17503Orientation.signs 8 0x1094409393a291a290a291529052a932a28192818231a3212130321032a993a890a8a285928591a4a9439543938143814081903182a0a250215053a8)) = box17503_4_gram1021_run8 := by decide +kernel

private def box17503_4_gram1021_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1021_run8.bind (run row17503Orientation.signs 8 0x1094409393a291a290a291529052a932a28192818231a3212130321032a993a890a8a285928591a4a9439543))).map Grid.toRows)
private def box17503_4_gram1021_run16 : Option (Grid 11) := box17503_4_gram1021_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1021_run16_eq : (box17503_4_gram1021_run8.bind (run row17503Orientation.signs 8 0x1094409393a291a290a291529052a932a28192818231a3212130321032a993a890a8a285928591a4a9439543)) = box17503_4_gram1021_run16 := by decide +kernel

private def box17503_4_gram1021_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1021_run16.bind (run row17503Orientation.signs 8 0x1094409393a291a290a291529052a932a28192818231a32121303210))).map Grid.toRows)
private def box17503_4_gram1021_run24 : Option (Grid 11) := box17503_4_gram1021_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1021_run24_eq : (box17503_4_gram1021_run16.bind (run row17503Orientation.signs 8 0x1094409393a291a290a291529052a932a28192818231a32121303210)) = box17503_4_gram1021_run24 := by decide +kernel

private def box17503_4_gram1021_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1021_run24.bind (run row17503Orientation.signs 6 0x1094409393a291a290a29152))).map Grid.toRows)
private def box17503_4_gram1021_run32 : Option (Grid 11) := box17503_4_gram1021_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1021_run32_eq : (box17503_4_gram1021_run24.bind (run row17503Orientation.signs 6 0x1094409393a291a290a29152)) = box17503_4_gram1021_run32 := by decide +kernel

private theorem box17503_4_gram1021_run : box17503_4_gram1020_left.bind (run row17503Orientation.signs 38 0x1094409393a291a290a291529052a932a28192818231a3212130321032a993a890a8a285928591a4a9439543938143814081903182a0a250215053a851a850a8918484a1a3819381a0818031) = box17503_4_gram1021_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x1094409393a291a290a291529052a932a28192818231a3212130321032a993a890a8a285928591a4a9439543938143814081903182a0a250215053a851a850a8918484a1a3819381a0818031 box17503_4_gram1021_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x1094409393a291a290a291529052a932a28192818231a3212130321032a993a890a8a285928591a4a9439543938143814081903182a0a250215053a8 box17503_4_gram1021_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x1094409393a291a290a291529052a932a28192818231a3212130321032a993a890a8a285928591a4a9439543 box17503_4_gram1021_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x1094409393a291a290a291529052a932a28192818231a32121303210 box17503_4_gram1021_run24_eq (box17503_4_gram1021_run32_eq))))

def box17503_4_gram1021 : Tree 11 := .close 38 0x1094409393a291a290a291529052a932a28192818231a3212130321032a993a890a8a285928591a4a9439543938143814081903182a0a250215053a851a850a8918484a1a3819381a0818031
private theorem box17503_4_gram1021_checked : box17503_4_gram1021.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1020_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1021_run (by decide +kernel)

private def box17503_4_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1020_right.bind (run row17503Orientation.signs 8 0x9052927172612130321032a997a893a890a8619886a77296a285928591a495a3a94361524381a371903182a0a250215093a853a851a850a87183a94387a184a150a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram1022_run0 : Option (Grid 11) := box17503_4_gram1022_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1022_run0_eq : (box17503_4_gram1020_right.bind (run row17503Orientation.signs 8 0x9052927172612130321032a997a893a890a8619886a77296a285928591a495a3a94361524381a371903182a0a250215093a853a851a850a87183a94387a184a150a1a981a38193814381a0818031)) = box17503_4_gram1022_run0 := by decide +kernel

private def box17503_4_gram1022_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1022_run0.bind (run row17503Orientation.signs 8 0x9052927172612130321032a997a893a890a8619886a77296a285928591a495a3a94361524381a371903182a0a250215093a853a851a850a87183a94387a1))).map Grid.toRows)
private def box17503_4_gram1022_run8 : Option (Grid 11) := box17503_4_gram1022_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1022_run8_eq : (box17503_4_gram1022_run0.bind (run row17503Orientation.signs 8 0x9052927172612130321032a997a893a890a8619886a77296a285928591a495a3a94361524381a371903182a0a250215093a853a851a850a87183a94387a1)) = box17503_4_gram1022_run8 := by decide +kernel

private def box17503_4_gram1022_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1022_run8.bind (run row17503Orientation.signs 8 0x9052927172612130321032a997a893a890a8619886a77296a285928591a495a3a94361524381a371903182a0a250))).map Grid.toRows)
private def box17503_4_gram1022_run16 : Option (Grid 11) := box17503_4_gram1022_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1022_run16_eq : (box17503_4_gram1022_run8.bind (run row17503Orientation.signs 8 0x9052927172612130321032a997a893a890a8619886a77296a285928591a495a3a94361524381a371903182a0a250)) = box17503_4_gram1022_run16 := by decide +kernel

private def box17503_4_gram1022_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1022_run16.bind (run row17503Orientation.signs 8 0x9052927172612130321032a997a893a890a8619886a77296a285928591a4))).map Grid.toRows)
private def box17503_4_gram1022_run24 : Option (Grid 11) := box17503_4_gram1022_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1022_run24_eq : (box17503_4_gram1022_run16.bind (run row17503Orientation.signs 8 0x9052927172612130321032a997a893a890a8619886a77296a285928591a4)) = box17503_4_gram1022_run24 := by decide +kernel

private def box17503_4_gram1022_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1022_run24.bind (run row17503Orientation.signs 7 0x9052927172612130321032a997a8))).map Grid.toRows)
private def box17503_4_gram1022_run32 : Option (Grid 11) := box17503_4_gram1022_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1022_run32_eq : (box17503_4_gram1022_run24.bind (run row17503Orientation.signs 7 0x9052927172612130321032a997a8)) = box17503_4_gram1022_run32 := by decide +kernel

private theorem box17503_4_gram1022_run : box17503_4_gram1020_right.bind (run row17503Orientation.signs 39 0x9052927172612130321032a997a893a890a8619886a77296a285928591a495a3a94361524381a371903182a0a250215093a853a851a850a87183a94387a184a150a1a981a38193814381a0818031) = box17503_4_gram1022_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x9052927172612130321032a997a893a890a8619886a77296a285928591a495a3a94361524381a371903182a0a250215093a853a851a850a87183a94387a184a150a1a981a38193814381a0818031 box17503_4_gram1022_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x9052927172612130321032a997a893a890a8619886a77296a285928591a495a3a94361524381a371903182a0a250215093a853a851a850a87183a94387a1 box17503_4_gram1022_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x9052927172612130321032a997a893a890a8619886a77296a285928591a495a3a94361524381a371903182a0a250 box17503_4_gram1022_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x9052927172612130321032a997a893a890a8619886a77296a285928591a4 box17503_4_gram1022_run24_eq (box17503_4_gram1022_run32_eq))))

def box17503_4_gram1022 : Tree 11 := .close 39 0x9052927172612130321032a997a893a890a8619886a77296a285928591a495a3a94361524381a371903182a0a250215093a853a851a850a87183a94387a184a150a1a981a38193814381a0818031
private theorem box17503_4_gram1022_checked : box17503_4_gram1022.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1020_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1022_run (by decide +kernel)

def box17503_4_gram1020 : Tree 11 := .split 3 0x87a350a184a0 1 8 (134340177725078) box17503_4_gram1021 box17503_4_gram1022
private theorem box17503_4_gram1020_checked : box17503_4_gram1020.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1018_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1020_run box17503_4_gram1020_left_eq box17503_4_gram1020_right_eq box17503_4_gram1021_checked box17503_4_gram1022_checked

def box17503_4_gram1018 : Tree 11 := .split 19 0x91a451a454a1a98191a451a454a1a98191a451a4a981a37151a891a4718387a154a1a041a031 8 10 (-55391853107821) box17503_4_gram1019 box17503_4_gram1020
private theorem box17503_4_gram1018_checked : box17503_4_gram1018.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1010_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1018_run box17503_4_gram1018_left_eq box17503_4_gram1018_right_eq box17503_4_gram1019_checked box17503_4_gram1020_checked

def box17503_4_gram1010 : Tree 11 := .split 3 0x51a451a88031 1 10 (183551131428281) box17503_4_gram1011 box17503_4_gram1018
private theorem box17503_4_gram1010_checked : box17503_4_gram1010.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1002_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1010_run box17503_4_gram1010_left_eq box17503_4_gram1010_right_eq box17503_4_gram1011_checked box17503_4_gram1018_checked

def box17503_4_gram1002 : Tree 11 := .split 0 0x0 1 8 (121934801418028) box17503_4_gram1003 box17503_4_gram1010
theorem box17503_4_gram1002_checked : box17503_4_gram1002.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram978_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1002_run box17503_4_gram1002_left_eq box17503_4_gram1002_right_eq box17503_4_gram1003_checked box17503_4_gram1010_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
