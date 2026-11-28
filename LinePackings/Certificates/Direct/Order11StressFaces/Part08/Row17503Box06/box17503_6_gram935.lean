module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_6_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram934_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_6_gram935_run0 : Option (Grid 11) := box17503_6_gram935_run0Rows.map Grid.ofRows
private theorem box17503_6_gram935_run0_eq : (box17503_6_gram934_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_6_gram935_run0 := by decide +kernel

private theorem box17503_6_gram935_run : box17503_6_gram934_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_6_gram935_run0 :=
  box17503_6_gram935_run0_eq

private def box17503_6_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram935_run0 0 0 1 10 (133628207861626) false).map Grid.toRows)
private def box17503_6_gram935_left : Option (Grid 11) := box17503_6_gram935_leftRows.map Grid.ofRows
private theorem box17503_6_gram935_left_eq : splitChild? row17503Orientation.signs box17503_6_gram935_run0 0 0 1 10 (133628207861626) false = box17503_6_gram935_left := by decide +kernel

private def box17503_6_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram935_run0 0 0 1 10 (133628207861626) true).map Grid.toRows)
private def box17503_6_gram935_right : Option (Grid 11) := box17503_6_gram935_rightRows.map Grid.ofRows
private theorem box17503_6_gram935_right_eq : splitChild? row17503Orientation.signs box17503_6_gram935_run0 0 0 1 10 (133628207861626) true = box17503_6_gram935_right := by decide +kernel

private def box17503_6_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram935_left.bind (run row17503Orientation.signs 3 0xa083a381a371))).map Grid.toRows)
private def box17503_6_gram936_run0 : Option (Grid 11) := box17503_6_gram936_run0Rows.map Grid.ofRows
private theorem box17503_6_gram936_run0_eq : (box17503_6_gram935_left.bind (run row17503Orientation.signs 3 0xa083a381a371)) = box17503_6_gram936_run0 := by decide +kernel

private theorem box17503_6_gram936_run : box17503_6_gram935_left.bind (run row17503Orientation.signs 3 0xa083a381a371) = box17503_6_gram936_run0 :=
  box17503_6_gram936_run0_eq

private def box17503_6_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram936_run0 0 0 8 10 (-57309910024797) false).map Grid.toRows)
private def box17503_6_gram936_left : Option (Grid 11) := box17503_6_gram936_leftRows.map Grid.ofRows
private theorem box17503_6_gram936_left_eq : splitChild? row17503Orientation.signs box17503_6_gram936_run0 0 0 8 10 (-57309910024797) false = box17503_6_gram936_left := by decide +kernel

private def box17503_6_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram936_run0 0 0 8 10 (-57309910024797) true).map Grid.toRows)
private def box17503_6_gram936_right : Option (Grid 11) := box17503_6_gram936_rightRows.map Grid.ofRows
private theorem box17503_6_gram936_right_eq : splitChild? row17503Orientation.signs box17503_6_gram936_run0 0 0 8 10 (-57309910024797) true = box17503_6_gram936_right := by decide +kernel

private def box17503_6_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram936_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a087a575a1a25175a851a887a3a081))).map Grid.toRows)
private def box17503_6_gram937_run0 : Option (Grid 11) := box17503_6_gram937_run0Rows.map Grid.ofRows
private theorem box17503_6_gram937_run0_eq : (box17503_6_gram936_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a087a575a1a25175a851a887a3a081)) = box17503_6_gram937_run0 := by decide +kernel

private def box17503_6_gram937_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram937_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_6_gram937_run8 : Option (Grid 11) := box17503_6_gram937_run8Rows.map Grid.ofRows
private theorem box17503_6_gram937_run8_eq : (box17503_6_gram937_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285)) = box17503_6_gram937_run8 := by decide +kernel

private theorem box17503_6_gram937_run : box17503_6_gram936_left.bind (run row17503Orientation.signs 15 0xa28582a0a28582a0a28582a0a28582a087a575a1a25175a851a887a3a081) = box17503_6_gram937_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a28582a0a28582a087a575a1a25175a851a887a3a081 box17503_6_gram937_run0_eq (box17503_6_gram937_run8_eq)

private def box17503_6_gram937_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram937_run8 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram937_left : Option (Grid 11) := box17503_6_gram937_leftRows.map Grid.ofRows
private theorem box17503_6_gram937_left_eq : splitChild? row17503Orientation.signs box17503_6_gram937_run8 0 0 1 8 (160261277774816) false = box17503_6_gram937_left := by decide +kernel

private def box17503_6_gram937_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram937_run8 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram937_right : Option (Grid 11) := box17503_6_gram937_rightRows.map Grid.ofRows
private theorem box17503_6_gram937_right_eq : splitChild? row17503Orientation.signs box17503_6_gram937_run8 0 0 1 8 (160261277774816) true = box17503_6_gram937_right := by decide +kernel

private def box17503_6_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram937_left.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a053a851a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_6_gram938_run0 : Option (Grid 11) := box17503_6_gram938_run0Rows.map Grid.ofRows
private theorem box17503_6_gram938_run0_eq : (box17503_6_gram937_left.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a053a851a89184918387a184a1a3819381a0818031)) = box17503_6_gram938_run0 := by decide +kernel

private def box17503_6_gram938_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram938_run0.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a053a851a8))).map Grid.toRows)
private def box17503_6_gram938_run8 : Option (Grid 11) := box17503_6_gram938_run8Rows.map Grid.ofRows
private theorem box17503_6_gram938_run8_eq : (box17503_6_gram938_run0.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a053a851a8)) = box17503_6_gram938_run8 := by decide +kernel

private def box17503_6_gram938_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram938_run8.bind (run row17503Orientation.signs 4 0x92769285954354a1))).map Grid.toRows)
private def box17503_6_gram938_run16 : Option (Grid 11) := box17503_6_gram938_run16Rows.map Grid.ofRows
private theorem box17503_6_gram938_run16_eq : (box17503_6_gram938_run8.bind (run row17503Orientation.signs 4 0x92769285954354a1)) = box17503_6_gram938_run16 := by decide +kernel

private theorem box17503_6_gram938_run : box17503_6_gram937_left.bind (run row17503Orientation.signs 20 0x92769285954354a1978193814381725182a021a053a851a89184918387a184a1a3819381a0818031) = box17503_6_gram938_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x92769285954354a1978193814381725182a021a053a851a89184918387a184a1a3819381a0818031 box17503_6_gram938_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x92769285954354a1978193814381725182a021a053a851a8 box17503_6_gram938_run8_eq (box17503_6_gram938_run16_eq))

def box17503_6_gram938 : Tree 11 := .close 20 0x92769285954354a1978193814381725182a021a053a851a89184918387a184a1a3819381a0818031
private theorem box17503_6_gram938_checked : box17503_6_gram938.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram937_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram938_run (by decide +kernel)

private def box17503_6_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram937_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a89184918384a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram939_run0 : Option (Grid 11) := box17503_6_gram939_run0Rows.map Grid.ofRows
private theorem box17503_6_gram939_run0_eq : (box17503_6_gram937_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a89184918384a1a381a0818031)) = box17503_6_gram939_run0 := by decide +kernel

private def box17503_6_gram939_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram939_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a8))).map Grid.toRows)
private def box17503_6_gram939_run8 : Option (Grid 11) := box17503_6_gram939_run8Rows.map Grid.ofRows
private theorem box17503_6_gram939_run8_eq : (box17503_6_gram939_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a8)) = box17503_6_gram939_run8 := by decide +kernel

private def box17503_6_gram939_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram939_run8.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_6_gram939_run16 : Option (Grid 11) := box17503_6_gram939_run16Rows.map Grid.ofRows
private theorem box17503_6_gram939_run16_eq : (box17503_6_gram939_run8.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_6_gram939_run16 := by decide +kernel

private theorem box17503_6_gram939_run : box17503_6_gram937_right.bind (run row17503Orientation.signs 18 0x809490529285954354a193814381408182a053a851a850a89184918384a1a381a0818031) = box17503_6_gram939_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x809490529285954354a193814381408182a053a851a850a89184918384a1a381a0818031 box17503_6_gram939_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x809490529285954354a193814381408182a053a8 box17503_6_gram939_run8_eq (box17503_6_gram939_run16_eq))

def box17503_6_gram939 : Tree 11 := .close 18 0x809490529285954354a193814381408182a053a851a850a89184918384a1a381a0818031
private theorem box17503_6_gram939_checked : box17503_6_gram939.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram937_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram939_run (by decide +kernel)

def box17503_6_gram937 : Tree 11 := .split 15 0xa28582a0a28582a0a28582a0a28582a087a575a1a25175a851a887a3a081 1 8 (160261277774816) box17503_6_gram938 box17503_6_gram939
private theorem box17503_6_gram937_checked : box17503_6_gram937.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram936_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram937_run box17503_6_gram937_left_eq box17503_6_gram937_right_eq box17503_6_gram938_checked box17503_6_gram939_checked

private def box17503_6_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram936_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28591839381903182a0a2859183938182a075a8a285918387a174a193817451425182a087a5918375a154a1a25175a853a851a8918487a384a1a081))).map Grid.toRows)
private def box17503_6_gram940_run0 : Option (Grid 11) := box17503_6_gram940_run0Rows.map Grid.ofRows
private theorem box17503_6_gram940_run0_eq : (box17503_6_gram936_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28591839381903182a0a2859183938182a075a8a285918387a174a193817451425182a087a5918375a154a1a25175a853a851a8918487a384a1a081)) = box17503_6_gram940_run0 := by decide +kernel

private def box17503_6_gram940_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram940_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28591839381903182a0a2859183938182a075a8a285918387a174a193817451425182a087a5918375a154a1))).map Grid.toRows)
private def box17503_6_gram940_run8 : Option (Grid 11) := box17503_6_gram940_run8Rows.map Grid.ofRows
private theorem box17503_6_gram940_run8_eq : (box17503_6_gram940_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28591839381903182a0a2859183938182a075a8a285918387a174a193817451425182a087a5918375a154a1)) = box17503_6_gram940_run8 := by decide +kernel

private def box17503_6_gram940_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram940_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28591839381903182a0a2859183938182a075a8a285918387a174a1))).map Grid.toRows)
private def box17503_6_gram940_run16 : Option (Grid 11) := box17503_6_gram940_run16Rows.map Grid.ofRows
private theorem box17503_6_gram940_run16_eq : (box17503_6_gram940_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28591839381903182a0a2859183938182a075a8a285918387a174a1)) = box17503_6_gram940_run16 := by decide +kernel

private def box17503_6_gram940_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram940_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28591839381903182a0a285))).map Grid.toRows)
private def box17503_6_gram940_run24 : Option (Grid 11) := box17503_6_gram940_run24Rows.map Grid.ofRows
private theorem box17503_6_gram940_run24_eq : (box17503_6_gram940_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28591839381903182a0a285)) = box17503_6_gram940_run24 := by decide +kernel

private def box17503_6_gram940_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram940_run24.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_6_gram940_run32 : Option (Grid 11) := box17503_6_gram940_run32Rows.map Grid.ofRows
private theorem box17503_6_gram940_run32_eq : (box17503_6_gram940_run24.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_6_gram940_run32 := by decide +kernel

private theorem box17503_6_gram940_run : box17503_6_gram936_right.bind (run row17503Orientation.signs 38 0xa28582a0a28582a0a28582a0a28582a0a28591839381903182a0a2859183938182a075a8a285918387a174a193817451425182a087a5918375a154a1a25175a853a851a8918487a384a1a081) = box17503_6_gram940_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa28582a0a28582a0a28582a0a28582a0a28591839381903182a0a2859183938182a075a8a285918387a174a193817451425182a087a5918375a154a1a25175a853a851a8918487a384a1a081 box17503_6_gram940_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa28582a0a28582a0a28582a0a28582a0a28591839381903182a0a2859183938182a075a8a285918387a174a193817451425182a087a5918375a154a1 box17503_6_gram940_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa28582a0a28582a0a28582a0a28582a0a28591839381903182a0a2859183938182a075a8a285918387a174a1 box17503_6_gram940_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a28582a0a28591839381903182a0a285 box17503_6_gram940_run24_eq (box17503_6_gram940_run32_eq))))

private def box17503_6_gram940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram940_run32 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram940_left : Option (Grid 11) := box17503_6_gram940_leftRows.map Grid.ofRows
private theorem box17503_6_gram940_left_eq : splitChild? row17503Orientation.signs box17503_6_gram940_run32 0 0 1 8 (160261277774816) false = box17503_6_gram940_left := by decide +kernel

private def box17503_6_gram940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram940_run32 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram940_right : Option (Grid 11) := box17503_6_gram940_rightRows.map Grid.ofRows
private theorem box17503_6_gram940_right_eq : splitChild? row17503Orientation.signs box17503_6_gram940_run32 0 0 1 8 (160261277774816) true = box17503_6_gram940_right := by decide +kernel

private def box17503_6_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram940_left.bind (run row17503Orientation.signs 8 0x2054429350929582905254a192a142a1a981938143819081408184a082a021a0324051a850a842989276a28592857285918490849183954387a184a140a1978193814381a081803182a0))).map Grid.toRows)
private def box17503_6_gram941_run0 : Option (Grid 11) := box17503_6_gram941_run0Rows.map Grid.ofRows
private theorem box17503_6_gram941_run0_eq : (box17503_6_gram940_left.bind (run row17503Orientation.signs 8 0x2054429350929582905254a192a142a1a981938143819081408184a082a021a0324051a850a842989276a28592857285918490849183954387a184a140a1978193814381a081803182a0)) = box17503_6_gram941_run0 := by decide +kernel

private def box17503_6_gram941_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram941_run0.bind (run row17503Orientation.signs 8 0x2054429350929582905254a192a142a1a981938143819081408184a082a021a0324051a850a842989276a28592857285918490849183954387a1))).map Grid.toRows)
private def box17503_6_gram941_run8 : Option (Grid 11) := box17503_6_gram941_run8Rows.map Grid.ofRows
private theorem box17503_6_gram941_run8_eq : (box17503_6_gram941_run0.bind (run row17503Orientation.signs 8 0x2054429350929582905254a192a142a1a981938143819081408184a082a021a0324051a850a842989276a28592857285918490849183954387a1)) = box17503_6_gram941_run8 := by decide +kernel

private def box17503_6_gram941_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram941_run8.bind (run row17503Orientation.signs 8 0x2054429350929582905254a192a142a1a981938143819081408184a082a021a0324051a850a842989276))).map Grid.toRows)
private def box17503_6_gram941_run16 : Option (Grid 11) := box17503_6_gram941_run16Rows.map Grid.ofRows
private theorem box17503_6_gram941_run16_eq : (box17503_6_gram941_run8.bind (run row17503Orientation.signs 8 0x2054429350929582905254a192a142a1a981938143819081408184a082a021a0324051a850a842989276)) = box17503_6_gram941_run16 := by decide +kernel

private def box17503_6_gram941_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram941_run16.bind (run row17503Orientation.signs 8 0x2054429350929582905254a192a142a1a9819381438190814081))).map Grid.toRows)
private def box17503_6_gram941_run24 : Option (Grid 11) := box17503_6_gram941_run24Rows.map Grid.ofRows
private theorem box17503_6_gram941_run24_eq : (box17503_6_gram941_run16.bind (run row17503Orientation.signs 8 0x2054429350929582905254a192a142a1a9819381438190814081)) = box17503_6_gram941_run24 := by decide +kernel

private def box17503_6_gram941_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram941_run24.bind (run row17503Orientation.signs 5 0x20544293509295829052))).map Grid.toRows)
private def box17503_6_gram941_run32 : Option (Grid 11) := box17503_6_gram941_run32Rows.map Grid.ofRows
private theorem box17503_6_gram941_run32_eq : (box17503_6_gram941_run24.bind (run row17503Orientation.signs 5 0x20544293509295829052)) = box17503_6_gram941_run32 := by decide +kernel

private theorem box17503_6_gram941_run : box17503_6_gram940_left.bind (run row17503Orientation.signs 37 0x2054429350929582905254a192a142a1a981938143819081408184a082a021a0324051a850a842989276a28592857285918490849183954387a184a140a1978193814381a081803182a0) = box17503_6_gram941_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x2054429350929582905254a192a142a1a981938143819081408184a082a021a0324051a850a842989276a28592857285918490849183954387a184a140a1978193814381a081803182a0 box17503_6_gram941_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x2054429350929582905254a192a142a1a981938143819081408184a082a021a0324051a850a842989276a28592857285918490849183954387a1 box17503_6_gram941_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x2054429350929582905254a192a142a1a981938143819081408184a082a021a0324051a850a842989276 box17503_6_gram941_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x2054429350929582905254a192a142a1a9819381438190814081 box17503_6_gram941_run24_eq (box17503_6_gram941_run32_eq))))

def box17503_6_gram941 : Tree 11 := .close 37 0x2054429350929582905254a192a142a1a981938143819081408184a082a021a0324051a850a842989276a28592857285918490849183954387a184a140a1978193814381a081803182a0
private theorem box17503_6_gram941_checked : box17503_6_gram941.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram940_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram941_run (by decide +kernel)

private def box17503_6_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram940_right.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592859543976254a192a19781938143817251a94182a021a051a89184918384a19381a0818031))).map Grid.toRows)
private def box17503_6_gram942_run0 : Option (Grid 11) := box17503_6_gram942_run0Rows.map Grid.ofRows
private theorem box17503_6_gram942_run0_eq : (box17503_6_gram940_right.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592859543976254a192a19781938143817251a94182a021a051a89184918384a19381a0818031)) = box17503_6_gram942_run0 := by decide +kernel

private def box17503_6_gram942_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram942_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592859543976254a192a19781938143817251a94182a0))).map Grid.toRows)
private def box17503_6_gram942_run8 : Option (Grid 11) := box17503_6_gram942_run8Rows.map Grid.ofRows
private theorem box17503_6_gram942_run8_eq : (box17503_6_gram942_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592859543976254a192a19781938143817251a94182a0)) = box17503_6_gram942_run8 := by decide +kernel

private def box17503_6_gram942_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram942_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928595439762))).map Grid.toRows)
private def box17503_6_gram942_run16 : Option (Grid 11) := box17503_6_gram942_run16Rows.map Grid.ofRows
private theorem box17503_6_gram942_run16_eq : (box17503_6_gram942_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928595439762)) = box17503_6_gram942_run16 := by decide +kernel

private def box17503_6_gram942_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram942_run16.bind (run row17503Orientation.signs 1 0x4298))).map Grid.toRows)
private def box17503_6_gram942_run24 : Option (Grid 11) := box17503_6_gram942_run24Rows.map Grid.ofRows
private theorem box17503_6_gram942_run24_eq : (box17503_6_gram942_run16.bind (run row17503Orientation.signs 1 0x4298)) = box17503_6_gram942_run24 := by decide +kernel

private theorem box17503_6_gram942_run : box17503_6_gram940_right.bind (run row17503Orientation.signs 25 0x429882a742a772969276a28592859543976254a192a19781938143817251a94182a021a051a89184918384a19381a0818031) = box17503_6_gram942_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x429882a742a772969276a28592859543976254a192a19781938143817251a94182a021a051a89184918384a19381a0818031 box17503_6_gram942_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x429882a742a772969276a28592859543976254a192a19781938143817251a94182a0 box17503_6_gram942_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x429882a742a772969276a285928595439762 box17503_6_gram942_run16_eq (box17503_6_gram942_run24_eq)))

def box17503_6_gram942 : Tree 11 := .close 25 0x429882a742a772969276a28592859543976254a192a19781938143817251a94182a021a051a89184918384a19381a0818031
private theorem box17503_6_gram942_checked : box17503_6_gram942.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram940_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram942_run (by decide +kernel)

def box17503_6_gram940 : Tree 11 := .split 38 0xa28582a0a28582a0a28582a0a28582a0a28591839381903182a0a2859183938182a075a8a285918387a174a193817451425182a087a5918375a154a1a25175a853a851a8918487a384a1a081 1 8 (160261277774816) box17503_6_gram941 box17503_6_gram942
private theorem box17503_6_gram940_checked : box17503_6_gram940.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram936_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram940_run box17503_6_gram940_left_eq box17503_6_gram940_right_eq box17503_6_gram941_checked box17503_6_gram942_checked

def box17503_6_gram936 : Tree 11 := .split 3 0xa083a381a371 8 10 (-57309910024797) box17503_6_gram937 box17503_6_gram940
private theorem box17503_6_gram936_checked : box17503_6_gram936.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram935_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram936_run box17503_6_gram936_left_eq box17503_6_gram936_right_eq box17503_6_gram937_checked box17503_6_gram940_checked

private def box17503_6_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram935_right.bind (run row17503Orientation.signs 4 0x9031938191a4a041))).map Grid.toRows)
private def box17503_6_gram943_run0 : Option (Grid 11) := box17503_6_gram943_run0Rows.map Grid.ofRows
private theorem box17503_6_gram943_run0_eq : (box17503_6_gram935_right.bind (run row17503Orientation.signs 4 0x9031938191a4a041)) = box17503_6_gram943_run0 := by decide +kernel

private theorem box17503_6_gram943_run : box17503_6_gram935_right.bind (run row17503Orientation.signs 4 0x9031938191a4a041) = box17503_6_gram943_run0 :=
  box17503_6_gram943_run0_eq

private def box17503_6_gram943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram943_run0 0 0 8 10 (-57309910024797) false).map Grid.toRows)
private def box17503_6_gram943_left : Option (Grid 11) := box17503_6_gram943_leftRows.map Grid.ofRows
private theorem box17503_6_gram943_left_eq : splitChild? row17503Orientation.signs box17503_6_gram943_run0 0 0 8 10 (-57309910024797) false = box17503_6_gram943_left := by decide +kernel

private def box17503_6_gram943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram943_run0 0 0 8 10 (-57309910024797) true).map Grid.toRows)
private def box17503_6_gram943_right : Option (Grid 11) := box17503_6_gram943_rightRows.map Grid.ofRows
private theorem box17503_6_gram943_right_eq : splitChild? row17503Orientation.signs box17503_6_gram943_run0 0 0 8 10 (-57309910024797) true = box17503_6_gram943_right := by decide +kernel

private def box17503_6_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram943_left.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_6_gram944_run0 : Option (Grid 11) := box17503_6_gram944_run0Rows.map Grid.ofRows
private theorem box17503_6_gram944_run0_eq : (box17503_6_gram943_left.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_6_gram944_run0 := by decide +kernel

private theorem box17503_6_gram944_run : box17503_6_gram943_left.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_6_gram944_run0 :=
  box17503_6_gram944_run0_eq

private def box17503_6_gram944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram944_run0 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram944_left : Option (Grid 11) := box17503_6_gram944_leftRows.map Grid.ofRows
private theorem box17503_6_gram944_left_eq : splitChild? row17503Orientation.signs box17503_6_gram944_run0 0 0 1 8 (160261277774816) false = box17503_6_gram944_left := by decide +kernel

private def box17503_6_gram944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram944_run0 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram944_right : Option (Grid 11) := box17503_6_gram944_rightRows.map Grid.ofRows
private theorem box17503_6_gram944_right_eq : splitChild? row17503Orientation.signs box17503_6_gram944_run0 0 0 1 8 (160261277774816) true = box17503_6_gram944_right := by decide +kernel

private def box17503_6_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram944_left.bind (run row17503Orientation.signs 8 0x504250a140a1a041429840989285905282a095a8a2859285a943954354a1a9819381438182a053a851a850a89184918384a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram945_run0 : Option (Grid 11) := box17503_6_gram945_run0Rows.map Grid.ofRows
private theorem box17503_6_gram945_run0_eq : (box17503_6_gram944_left.bind (run row17503Orientation.signs 8 0x504250a140a1a041429840989285905282a095a8a2859285a943954354a1a9819381438182a053a851a850a89184918384a1a381a0818031)) = box17503_6_gram945_run0 := by decide +kernel

private def box17503_6_gram945_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram945_run0.bind (run row17503Orientation.signs 8 0x504250a140a1a041429840989285905282a095a8a2859285a943954354a1a9819381438182a053a8))).map Grid.toRows)
private def box17503_6_gram945_run8 : Option (Grid 11) := box17503_6_gram945_run8Rows.map Grid.ofRows
private theorem box17503_6_gram945_run8_eq : (box17503_6_gram945_run0.bind (run row17503Orientation.signs 8 0x504250a140a1a041429840989285905282a095a8a2859285a943954354a1a9819381438182a053a8)) = box17503_6_gram945_run8 := by decide +kernel

private def box17503_6_gram945_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram945_run8.bind (run row17503Orientation.signs 8 0x504250a140a1a041429840989285905282a095a8a2859285))).map Grid.toRows)
private def box17503_6_gram945_run16 : Option (Grid 11) := box17503_6_gram945_run16Rows.map Grid.ofRows
private theorem box17503_6_gram945_run16_eq : (box17503_6_gram945_run8.bind (run row17503Orientation.signs 8 0x504250a140a1a041429840989285905282a095a8a2859285)) = box17503_6_gram945_run16 := by decide +kernel

private def box17503_6_gram945_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram945_run16.bind (run row17503Orientation.signs 4 0x504250a140a1a041))).map Grid.toRows)
private def box17503_6_gram945_run24 : Option (Grid 11) := box17503_6_gram945_run24Rows.map Grid.ofRows
private theorem box17503_6_gram945_run24_eq : (box17503_6_gram945_run16.bind (run row17503Orientation.signs 4 0x504250a140a1a041)) = box17503_6_gram945_run24 := by decide +kernel

private theorem box17503_6_gram945_run : box17503_6_gram944_left.bind (run row17503Orientation.signs 28 0x504250a140a1a041429840989285905282a095a8a2859285a943954354a1a9819381438182a053a851a850a89184918384a1a381a0818031) = box17503_6_gram945_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x504250a140a1a041429840989285905282a095a8a2859285a943954354a1a9819381438182a053a851a850a89184918384a1a381a0818031 box17503_6_gram945_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x504250a140a1a041429840989285905282a095a8a2859285a943954354a1a9819381438182a053a8 box17503_6_gram945_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x504250a140a1a041429840989285905282a095a8a2859285 box17503_6_gram945_run16_eq (box17503_6_gram945_run24_eq)))

def box17503_6_gram945 : Tree 11 := .close 28 0x504250a140a1a041429840989285905282a095a8a2859285a943954354a1a9819381438182a053a851a850a89184918384a1a381a0818031
private theorem box17503_6_gram945_checked : box17503_6_gram945.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram944_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram945_run (by decide +kernel)

private def box17503_6_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram944_right.bind (run row17503Orientation.signs 8 0x1043439292a142a14381408184902130321032a921a993a842988295a285928591a4a9439043905292a1425182a021a095a893a8a985a285a943954354a193814381a94182a053a891a850a884a140a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram946_run0 : Option (Grid 11) := box17503_6_gram946_run0Rows.map Grid.ofRows
private theorem box17503_6_gram946_run0_eq : (box17503_6_gram944_right.bind (run row17503Orientation.signs 8 0x1043439292a142a14381408184902130321032a921a993a842988295a285928591a4a9439043905292a1425182a021a095a893a8a985a285a943954354a193814381a94182a053a891a850a884a140a1a381a0818031)) = box17503_6_gram946_run0 := by decide +kernel

private def box17503_6_gram946_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram946_run0.bind (run row17503Orientation.signs 8 0x1043439292a142a14381408184902130321032a921a993a842988295a285928591a4a9439043905292a1425182a021a095a893a8a985a285a943954354a193814381a94182a0))).map Grid.toRows)
private def box17503_6_gram946_run8 : Option (Grid 11) := box17503_6_gram946_run8Rows.map Grid.ofRows
private theorem box17503_6_gram946_run8_eq : (box17503_6_gram946_run0.bind (run row17503Orientation.signs 8 0x1043439292a142a14381408184902130321032a921a993a842988295a285928591a4a9439043905292a1425182a021a095a893a8a985a285a943954354a193814381a94182a0)) = box17503_6_gram946_run8 := by decide +kernel

private def box17503_6_gram946_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram946_run8.bind (run row17503Orientation.signs 8 0x1043439292a142a14381408184902130321032a921a993a842988295a285928591a4a9439043905292a1425182a021a095a893a8a985))).map Grid.toRows)
private def box17503_6_gram946_run16 : Option (Grid 11) := box17503_6_gram946_run16Rows.map Grid.ofRows
private theorem box17503_6_gram946_run16_eq : (box17503_6_gram946_run8.bind (run row17503Orientation.signs 8 0x1043439292a142a14381408184902130321032a921a993a842988295a285928591a4a9439043905292a1425182a021a095a893a8a985)) = box17503_6_gram946_run16 := by decide +kernel

private def box17503_6_gram946_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram946_run16.bind (run row17503Orientation.signs 8 0x1043439292a142a14381408184902130321032a921a993a842988295a285928591a4a9439043))).map Grid.toRows)
private def box17503_6_gram946_run24 : Option (Grid 11) := box17503_6_gram946_run24Rows.map Grid.ofRows
private theorem box17503_6_gram946_run24_eq : (box17503_6_gram946_run16.bind (run row17503Orientation.signs 8 0x1043439292a142a14381408184902130321032a921a993a842988295a285928591a4a9439043)) = box17503_6_gram946_run24 := by decide +kernel

private def box17503_6_gram946_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram946_run24.bind (run row17503Orientation.signs 8 0x1043439292a142a14381408184902130321032a921a9))).map Grid.toRows)
private def box17503_6_gram946_run32 : Option (Grid 11) := box17503_6_gram946_run32Rows.map Grid.ofRows
private theorem box17503_6_gram946_run32_eq : (box17503_6_gram946_run24.bind (run row17503Orientation.signs 8 0x1043439292a142a14381408184902130321032a921a9)) = box17503_6_gram946_run32 := by decide +kernel

private def box17503_6_gram946_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram946_run32.bind (run row17503Orientation.signs 3 0x1043439292a1))).map Grid.toRows)
private def box17503_6_gram946_run40 : Option (Grid 11) := box17503_6_gram946_run40Rows.map Grid.ofRows
private theorem box17503_6_gram946_run40_eq : (box17503_6_gram946_run32.bind (run row17503Orientation.signs 3 0x1043439292a1)) = box17503_6_gram946_run40 := by decide +kernel

private theorem box17503_6_gram946_run : box17503_6_gram944_right.bind (run row17503Orientation.signs 43 0x1043439292a142a14381408184902130321032a921a993a842988295a285928591a4a9439043905292a1425182a021a095a893a8a985a285a943954354a193814381a94182a053a891a850a884a140a1a381a0818031) = box17503_6_gram946_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x1043439292a142a14381408184902130321032a921a993a842988295a285928591a4a9439043905292a1425182a021a095a893a8a985a285a943954354a193814381a94182a053a891a850a884a140a1a381a0818031 box17503_6_gram946_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x1043439292a142a14381408184902130321032a921a993a842988295a285928591a4a9439043905292a1425182a021a095a893a8a985a285a943954354a193814381a94182a0 box17503_6_gram946_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x1043439292a142a14381408184902130321032a921a993a842988295a285928591a4a9439043905292a1425182a021a095a893a8a985 box17503_6_gram946_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x1043439292a142a14381408184902130321032a921a993a842988295a285928591a4a9439043 box17503_6_gram946_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x1043439292a142a14381408184902130321032a921a9 box17503_6_gram946_run32_eq (box17503_6_gram946_run40_eq)))))

def box17503_6_gram946 : Tree 11 := .close 43 0x1043439292a142a14381408184902130321032a921a993a842988295a285928591a4a9439043905292a1425182a021a095a893a8a985a285a943954354a193814381a94182a053a891a850a884a140a1a381a0818031
private theorem box17503_6_gram946_checked : box17503_6_gram946.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram944_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram946_run (by decide +kernel)

def box17503_6_gram944 : Tree 11 := .split 2 0xa25151a8 1 8 (160261277774816) box17503_6_gram945 box17503_6_gram946
private theorem box17503_6_gram944_checked : box17503_6_gram944.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram943_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram944_run box17503_6_gram944_left_eq box17503_6_gram944_right_eq box17503_6_gram945_checked box17503_6_gram946_checked

private def box17503_6_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram943_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a081a25151a8a083a381))).map Grid.toRows)
private def box17503_6_gram947_run0 : Option (Grid 11) := box17503_6_gram947_run0Rows.map Grid.ofRows
private theorem box17503_6_gram947_run0_eq : (box17503_6_gram943_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a081a25151a8a083a381)) = box17503_6_gram947_run0 := by decide +kernel

private def box17503_6_gram947_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram947_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_6_gram947_run8 : Option (Grid 11) := box17503_6_gram947_run8Rows.map Grid.ofRows
private theorem box17503_6_gram947_run8_eq : (box17503_6_gram947_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285)) = box17503_6_gram947_run8 := by decide +kernel

private def box17503_6_gram947_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram947_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_6_gram947_run16 : Option (Grid 11) := box17503_6_gram947_run16Rows.map Grid.ofRows
private theorem box17503_6_gram947_run16_eq : (box17503_6_gram947_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_6_gram947_run16 := by decide +kernel

private theorem box17503_6_gram947_run : box17503_6_gram943_right.bind (run row17503Orientation.signs 17 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a081a25151a8a083a381) = box17503_6_gram947_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a081a25151a8a083a381 box17503_6_gram947_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a28582a0a285 box17503_6_gram947_run8_eq (box17503_6_gram947_run16_eq))

private def box17503_6_gram947_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram947_run16 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram947_left : Option (Grid 11) := box17503_6_gram947_leftRows.map Grid.ofRows
private theorem box17503_6_gram947_left_eq : splitChild? row17503Orientation.signs box17503_6_gram947_run16 0 0 1 8 (160261277774816) false = box17503_6_gram947_left := by decide +kernel

private def box17503_6_gram947_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram947_run16 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram947_right : Option (Grid 11) := box17503_6_gram947_rightRows.map Grid.ofRows
private theorem box17503_6_gram947_right_eq : splitChild? row17503Orientation.signs box17503_6_gram947_run16 0 0 1 8 (160261277774816) true = box17503_6_gram947_right := by decide +kernel

private def box17503_6_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram947_left.bind (run row17503Orientation.signs 8 0x9183934242a121a032404298a2859285954354a19381438182a042a053a851a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram948_run0 : Option (Grid 11) := box17503_6_gram948_run0Rows.map Grid.ofRows
private theorem box17503_6_gram948_run0_eq : (box17503_6_gram947_left.bind (run row17503Orientation.signs 8 0x9183934242a121a032404298a2859285954354a19381438182a042a053a851a8918484a140a1a381a0818031)) = box17503_6_gram948_run0 := by decide +kernel

private def box17503_6_gram948_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram948_run0.bind (run row17503Orientation.signs 8 0x9183934242a121a032404298a2859285954354a19381438182a042a0))).map Grid.toRows)
private def box17503_6_gram948_run8 : Option (Grid 11) := box17503_6_gram948_run8Rows.map Grid.ofRows
private theorem box17503_6_gram948_run8_eq : (box17503_6_gram948_run0.bind (run row17503Orientation.signs 8 0x9183934242a121a032404298a2859285954354a19381438182a042a0)) = box17503_6_gram948_run8 := by decide +kernel

private def box17503_6_gram948_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram948_run8.bind (run row17503Orientation.signs 6 0x9183934242a121a032404298))).map Grid.toRows)
private def box17503_6_gram948_run16 : Option (Grid 11) := box17503_6_gram948_run16Rows.map Grid.ofRows
private theorem box17503_6_gram948_run16_eq : (box17503_6_gram948_run8.bind (run row17503Orientation.signs 6 0x9183934242a121a032404298)) = box17503_6_gram948_run16 := by decide +kernel

private theorem box17503_6_gram948_run : box17503_6_gram947_left.bind (run row17503Orientation.signs 22 0x9183934242a121a032404298a2859285954354a19381438182a042a053a851a8918484a140a1a381a0818031) = box17503_6_gram948_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9183934242a121a032404298a2859285954354a19381438182a042a053a851a8918484a140a1a381a0818031 box17503_6_gram948_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9183934242a121a032404298a2859285954354a19381438182a042a0 box17503_6_gram948_run8_eq (box17503_6_gram948_run16_eq))

def box17503_6_gram948 : Tree 11 := .close 22 0x9183934242a121a032404298a2859285954354a19381438182a042a053a851a8918484a140a1a381a0818031
private theorem box17503_6_gram948_checked : box17503_6_gram948.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram947_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram948_run (by decide +kernel)

private def box17503_6_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram947_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8918384a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram949_run0 : Option (Grid 11) := box17503_6_gram949_run0Rows.map Grid.ofRows
private theorem box17503_6_gram949_run0_eq : (box17503_6_gram947_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8918384a1a381a0818031)) = box17503_6_gram949_run0 := by decide +kernel

private def box17503_6_gram949_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram949_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a0))).map Grid.toRows)
private def box17503_6_gram949_run8 : Option (Grid 11) := box17503_6_gram949_run8Rows.map Grid.ofRows
private theorem box17503_6_gram949_run8_eq : (box17503_6_gram949_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a0)) = box17503_6_gram949_run8 := by decide +kernel

private def box17503_6_gram949_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram949_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_6_gram949_run16 : Option (Grid 11) := box17503_6_gram949_run16Rows.map Grid.ofRows
private theorem box17503_6_gram949_run16_eq : (box17503_6_gram949_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_6_gram949_run16 := by decide +kernel

private theorem box17503_6_gram949_run : box17503_6_gram947_right.bind (run row17503Orientation.signs 17 0x809490529285954354a193814381408182a053a851a850a8918384a1a381a0818031) = box17503_6_gram949_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490529285954354a193814381408182a053a851a850a8918384a1a381a0818031 box17503_6_gram949_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490529285954354a193814381408182a0 box17503_6_gram949_run8_eq (box17503_6_gram949_run16_eq))

def box17503_6_gram949 : Tree 11 := .close 17 0x809490529285954354a193814381408182a053a851a850a8918384a1a381a0818031
private theorem box17503_6_gram949_checked : box17503_6_gram949.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram947_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram949_run (by decide +kernel)

def box17503_6_gram947 : Tree 11 := .split 17 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a081a25151a8a083a381 1 8 (160261277774816) box17503_6_gram948 box17503_6_gram949
private theorem box17503_6_gram947_checked : box17503_6_gram947.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram943_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram947_run box17503_6_gram947_left_eq box17503_6_gram947_right_eq box17503_6_gram948_checked box17503_6_gram949_checked

def box17503_6_gram943 : Tree 11 := .split 4 0x9031938191a4a041 8 10 (-57309910024797) box17503_6_gram944 box17503_6_gram947
private theorem box17503_6_gram943_checked : box17503_6_gram943.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram935_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram943_run box17503_6_gram943_left_eq box17503_6_gram943_right_eq box17503_6_gram944_checked box17503_6_gram947_checked

def box17503_6_gram935 : Tree 11 := .split 1 0x8031 1 10 (133628207861626) box17503_6_gram936 box17503_6_gram943
theorem box17503_6_gram935_checked : box17503_6_gram935.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram934_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram935_run box17503_6_gram935_left_eq box17503_6_gram935_right_eq box17503_6_gram936_checked box17503_6_gram943_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
