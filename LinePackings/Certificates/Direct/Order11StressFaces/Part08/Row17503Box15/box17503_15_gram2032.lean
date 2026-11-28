module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram2032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2031_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_15_gram2032_run0 : Option (Grid 11) := box17503_15_gram2032_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2032_run0_eq : (box17503_15_gram2031_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_15_gram2032_run0 := by decide +kernel

private theorem box17503_15_gram2032_run : box17503_15_gram2031_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_15_gram2032_run0 :=
  box17503_15_gram2032_run0_eq

private def box17503_15_gram2032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2032_run0 0 0 1 10 (115145091884018) false).map Grid.toRows)
private def box17503_15_gram2032_left : Option (Grid 11) := box17503_15_gram2032_leftRows.map Grid.ofRows
private theorem box17503_15_gram2032_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2032_run0 0 0 1 10 (115145091884018) false = box17503_15_gram2032_left := by decide +kernel

private def box17503_15_gram2032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2032_run0 0 0 1 10 (115145091884018) true).map Grid.toRows)
private def box17503_15_gram2032_right : Option (Grid 11) := box17503_15_gram2032_rightRows.map Grid.ofRows
private theorem box17503_15_gram2032_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2032_run0 0 0 1 10 (115145091884018) true = box17503_15_gram2032_right := by decide +kernel

private def box17503_15_gram2033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2032_left.bind (run row17503Orientation.signs 1 0x40a1))).map Grid.toRows)
private def box17503_15_gram2033_run0 : Option (Grid 11) := box17503_15_gram2033_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2033_run0_eq : (box17503_15_gram2032_left.bind (run row17503Orientation.signs 1 0x40a1)) = box17503_15_gram2033_run0 := by decide +kernel

private theorem box17503_15_gram2033_run : box17503_15_gram2032_left.bind (run row17503Orientation.signs 1 0x40a1) = box17503_15_gram2033_run0 :=
  box17503_15_gram2033_run0_eq

private def box17503_15_gram2033_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2033_run0 0 0 8 10 (-41473249224938) false).map Grid.toRows)
private def box17503_15_gram2033_left : Option (Grid 11) := box17503_15_gram2033_leftRows.map Grid.ofRows
private theorem box17503_15_gram2033_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2033_run0 0 0 8 10 (-41473249224938) false = box17503_15_gram2033_left := by decide +kernel

private def box17503_15_gram2033_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2033_run0 0 0 8 10 (-41473249224938) true).map Grid.toRows)
private def box17503_15_gram2033_right : Option (Grid 11) := box17503_15_gram2033_rightRows.map Grid.ofRows
private theorem box17503_15_gram2033_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2033_run0 0 0 8 10 (-41473249224938) true = box17503_15_gram2033_right := by decide +kernel

private def box17503_15_gram2034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2033_left.bind (run row17503Orientation.signs 8 0x904175a887a187a575a14081a25151a8918484a1))).map Grid.toRows)
private def box17503_15_gram2034_run0 : Option (Grid 11) := box17503_15_gram2034_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2034_run0_eq : (box17503_15_gram2033_left.bind (run row17503Orientation.signs 8 0x904175a887a187a575a14081a25151a8918484a1)) = box17503_15_gram2034_run0 := by decide +kernel

private def box17503_15_gram2034_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2034_run0.bind (run row17503Orientation.signs 2 0x904175a8))).map Grid.toRows)
private def box17503_15_gram2034_run8 : Option (Grid 11) := box17503_15_gram2034_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2034_run8_eq : (box17503_15_gram2034_run0.bind (run row17503Orientation.signs 2 0x904175a8)) = box17503_15_gram2034_run8 := by decide +kernel

private theorem box17503_15_gram2034_run : box17503_15_gram2033_left.bind (run row17503Orientation.signs 10 0x904175a887a187a575a14081a25151a8918484a1) = box17503_15_gram2034_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x904175a887a187a575a14081a25151a8918484a1 box17503_15_gram2034_run0_eq (box17503_15_gram2034_run8_eq)

private def box17503_15_gram2034_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2034_run8 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2034_left : Option (Grid 11) := box17503_15_gram2034_leftRows.map Grid.ofRows
private theorem box17503_15_gram2034_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2034_run8 0 0 1 8 (165292165390749) false = box17503_15_gram2034_left := by decide +kernel

private def box17503_15_gram2034_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2034_run8 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2034_right : Option (Grid 11) := box17503_15_gram2034_rightRows.map Grid.ofRows
private theorem box17503_15_gram2034_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2034_run8 0 0 1 8 (165292165390749) true = box17503_15_gram2034_right := by decide +kernel

private def box17503_15_gram2035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2034_left.bind (run row17503Orientation.signs 8 0x905292312130321021a950a89276a285728591849084954375a154a1a981978193814381408184a082a053a871a851a8a08791849183708387a184a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_15_gram2035_run0 : Option (Grid 11) := box17503_15_gram2035_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2035_run0_eq : (box17503_15_gram2034_left.bind (run row17503Orientation.signs 8 0x905292312130321021a950a89276a285728591849084954375a154a1a981978193814381408184a082a053a871a851a8a08791849183708387a184a140a1a3819381a0818031)) = box17503_15_gram2035_run0 := by decide +kernel

private def box17503_15_gram2035_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2035_run0.bind (run row17503Orientation.signs 8 0x905292312130321021a950a89276a285728591849084954375a154a1a981978193814381408184a082a053a871a851a8a08791849183))).map Grid.toRows)
private def box17503_15_gram2035_run8 : Option (Grid 11) := box17503_15_gram2035_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2035_run8_eq : (box17503_15_gram2035_run0.bind (run row17503Orientation.signs 8 0x905292312130321021a950a89276a285728591849084954375a154a1a981978193814381408184a082a053a871a851a8a08791849183)) = box17503_15_gram2035_run8 := by decide +kernel

private def box17503_15_gram2035_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2035_run8.bind (run row17503Orientation.signs 8 0x905292312130321021a950a89276a285728591849084954375a154a1a9819781938143814081))).map Grid.toRows)
private def box17503_15_gram2035_run16 : Option (Grid 11) := box17503_15_gram2035_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2035_run16_eq : (box17503_15_gram2035_run8.bind (run row17503Orientation.signs 8 0x905292312130321021a950a89276a285728591849084954375a154a1a9819781938143814081)) = box17503_15_gram2035_run16 := by decide +kernel

private def box17503_15_gram2035_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2035_run16.bind (run row17503Orientation.signs 8 0x905292312130321021a950a89276a285728591849084))).map Grid.toRows)
private def box17503_15_gram2035_run24 : Option (Grid 11) := box17503_15_gram2035_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2035_run24_eq : (box17503_15_gram2035_run16.bind (run row17503Orientation.signs 8 0x905292312130321021a950a89276a285728591849084)) = box17503_15_gram2035_run24 := by decide +kernel

private def box17503_15_gram2035_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2035_run24.bind (run row17503Orientation.signs 3 0x905292312130))).map Grid.toRows)
private def box17503_15_gram2035_run32 : Option (Grid 11) := box17503_15_gram2035_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2035_run32_eq : (box17503_15_gram2035_run24.bind (run row17503Orientation.signs 3 0x905292312130)) = box17503_15_gram2035_run32 := by decide +kernel

private theorem box17503_15_gram2035_run : box17503_15_gram2034_left.bind (run row17503Orientation.signs 35 0x905292312130321021a950a89276a285728591849084954375a154a1a981978193814381408184a082a053a871a851a8a08791849183708387a184a140a1a3819381a0818031) = box17503_15_gram2035_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x905292312130321021a950a89276a285728591849084954375a154a1a981978193814381408184a082a053a871a851a8a08791849183708387a184a140a1a3819381a0818031 box17503_15_gram2035_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x905292312130321021a950a89276a285728591849084954375a154a1a981978193814381408184a082a053a871a851a8a08791849183 box17503_15_gram2035_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x905292312130321021a950a89276a285728591849084954375a154a1a9819781938143814081 box17503_15_gram2035_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x905292312130321021a950a89276a285728591849084 box17503_15_gram2035_run24_eq (box17503_15_gram2035_run32_eq))))

def box17503_15_gram2035 : Tree 11 := .close 35 0x905292312130321021a950a89276a285728591849084954375a154a1a981978193814381408184a082a053a871a851a8a08791849183708387a184a140a1a3819381a0818031
private theorem box17503_15_gram2035_checked : box17503_15_gram2035.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2034_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2035_run (by decide +kernel)

private def box17503_15_gram2036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2034_right.bind (run row17503Orientation.signs 8 0x439242a19381923121303210a28521a491844293924382a021a0324042989276a285928572859543978193814381408184a082a042a0a28591839381408182a0a28591849183938184a082a0a087a285918375a154a19381408182a053a851a870a8a0879184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_15_gram2036_run0 : Option (Grid 11) := box17503_15_gram2036_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2036_run0_eq : (box17503_15_gram2034_right.bind (run row17503Orientation.signs 8 0x439242a19381923121303210a28521a491844293924382a021a0324042989276a285928572859543978193814381408184a082a042a0a28591839381408182a0a28591849183938184a082a0a087a285918375a154a19381408182a053a851a870a8a0879184918384a1a3819381a0818031)) = box17503_15_gram2036_run0 := by decide +kernel

private def box17503_15_gram2036_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2036_run0.bind (run row17503Orientation.signs 8 0x439242a19381923121303210a28521a491844293924382a021a0324042989276a285928572859543978193814381408184a082a042a0a28591839381408182a0a28591849183938184a082a0a087a285918375a154a19381408182a053a851a870a8))).map Grid.toRows)
private def box17503_15_gram2036_run8 : Option (Grid 11) := box17503_15_gram2036_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2036_run8_eq : (box17503_15_gram2036_run0.bind (run row17503Orientation.signs 8 0x439242a19381923121303210a28521a491844293924382a021a0324042989276a285928572859543978193814381408184a082a042a0a28591839381408182a0a28591849183938184a082a0a087a285918375a154a19381408182a053a851a870a8)) = box17503_15_gram2036_run8 := by decide +kernel

private def box17503_15_gram2036_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2036_run8.bind (run row17503Orientation.signs 8 0x439242a19381923121303210a28521a491844293924382a021a0324042989276a285928572859543978193814381408184a082a042a0a28591839381408182a0a28591849183938184a082a0a087a2859183))).map Grid.toRows)
private def box17503_15_gram2036_run16 : Option (Grid 11) := box17503_15_gram2036_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2036_run16_eq : (box17503_15_gram2036_run8.bind (run row17503Orientation.signs 8 0x439242a19381923121303210a28521a491844293924382a021a0324042989276a285928572859543978193814381408184a082a042a0a28591839381408182a0a28591849183938184a082a0a087a2859183)) = box17503_15_gram2036_run16 := by decide +kernel

private def box17503_15_gram2036_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2036_run16.bind (run row17503Orientation.signs 8 0x439242a19381923121303210a28521a491844293924382a021a0324042989276a285928572859543978193814381408184a082a042a0a28591839381408182a0a285))).map Grid.toRows)
private def box17503_15_gram2036_run24 : Option (Grid 11) := box17503_15_gram2036_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2036_run24_eq : (box17503_15_gram2036_run16.bind (run row17503Orientation.signs 8 0x439242a19381923121303210a28521a491844293924382a021a0324042989276a285928572859543978193814381408184a082a042a0a28591839381408182a0a285)) = box17503_15_gram2036_run24 := by decide +kernel

private def box17503_15_gram2036_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2036_run24.bind (run row17503Orientation.signs 8 0x439242a19381923121303210a28521a491844293924382a021a0324042989276a285928572859543978193814381408184a0))).map Grid.toRows)
private def box17503_15_gram2036_run32 : Option (Grid 11) := box17503_15_gram2036_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2036_run32_eq : (box17503_15_gram2036_run24.bind (run row17503Orientation.signs 8 0x439242a19381923121303210a28521a491844293924382a021a0324042989276a285928572859543978193814381408184a0)) = box17503_15_gram2036_run32 := by decide +kernel

private def box17503_15_gram2036_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2036_run32.bind (run row17503Orientation.signs 8 0x439242a19381923121303210a28521a491844293924382a021a0324042989276a285))).map Grid.toRows)
private def box17503_15_gram2036_run40 : Option (Grid 11) := box17503_15_gram2036_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2036_run40_eq : (box17503_15_gram2036_run32.bind (run row17503Orientation.signs 8 0x439242a19381923121303210a28521a491844293924382a021a0324042989276a285)) = box17503_15_gram2036_run40 := by decide +kernel

private def box17503_15_gram2036_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2036_run40.bind (run row17503Orientation.signs 8 0x439242a19381923121303210a28521a49184))).map Grid.toRows)
private def box17503_15_gram2036_run48 : Option (Grid 11) := box17503_15_gram2036_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2036_run48_eq : (box17503_15_gram2036_run40.bind (run row17503Orientation.signs 8 0x439242a19381923121303210a28521a49184)) = box17503_15_gram2036_run48 := by decide +kernel

private def box17503_15_gram2036_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2036_run48.bind (run row17503Orientation.signs 1 0x4392))).map Grid.toRows)
private def box17503_15_gram2036_run56 : Option (Grid 11) := box17503_15_gram2036_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2036_run56_eq : (box17503_15_gram2036_run48.bind (run row17503Orientation.signs 1 0x4392)) = box17503_15_gram2036_run56 := by decide +kernel

private theorem box17503_15_gram2036_run : box17503_15_gram2034_right.bind (run row17503Orientation.signs 57 0x439242a19381923121303210a28521a491844293924382a021a0324042989276a285928572859543978193814381408184a082a042a0a28591839381408182a0a28591849183938184a082a0a087a285918375a154a19381408182a053a851a870a8a0879184918384a1a3819381a0818031) = box17503_15_gram2036_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x439242a19381923121303210a28521a491844293924382a021a0324042989276a285928572859543978193814381408184a082a042a0a28591839381408182a0a28591849183938184a082a0a087a285918375a154a19381408182a053a851a870a8a0879184918384a1a3819381a0818031 box17503_15_gram2036_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x439242a19381923121303210a28521a491844293924382a021a0324042989276a285928572859543978193814381408184a082a042a0a28591839381408182a0a28591849183938184a082a0a087a285918375a154a19381408182a053a851a870a8 box17503_15_gram2036_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x439242a19381923121303210a28521a491844293924382a021a0324042989276a285928572859543978193814381408184a082a042a0a28591839381408182a0a28591849183938184a082a0a087a2859183 box17503_15_gram2036_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x439242a19381923121303210a28521a491844293924382a021a0324042989276a285928572859543978193814381408184a082a042a0a28591839381408182a0a285 box17503_15_gram2036_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x439242a19381923121303210a28521a491844293924382a021a0324042989276a285928572859543978193814381408184a0 box17503_15_gram2036_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x439242a19381923121303210a28521a491844293924382a021a0324042989276a285 box17503_15_gram2036_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x439242a19381923121303210a28521a49184 box17503_15_gram2036_run48_eq (box17503_15_gram2036_run56_eq)))))))

def box17503_15_gram2036 : Tree 11 := .close 57 0x439242a19381923121303210a28521a491844293924382a021a0324042989276a285928572859543978193814381408184a082a042a0a28591839381408182a0a28591849183938184a082a0a087a285918375a154a19381408182a053a851a870a8a0879184918384a1a3819381a0818031
private theorem box17503_15_gram2036_checked : box17503_15_gram2036.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2034_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2036_run (by decide +kernel)

def box17503_15_gram2034 : Tree 11 := .split 10 0x904175a887a187a575a14081a25151a8918484a1 1 8 (165292165390749) box17503_15_gram2035 box17503_15_gram2036
private theorem box17503_15_gram2034_checked : box17503_15_gram2034.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2033_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2034_run box17503_15_gram2034_left_eq box17503_15_gram2034_right_eq box17503_15_gram2035_checked box17503_15_gram2036_checked

private def box17503_15_gram2037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2033_right.bind (run row17503Orientation.signs 3 0x87a187a3a381))).map Grid.toRows)
private def box17503_15_gram2037_run0 : Option (Grid 11) := box17503_15_gram2037_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2037_run0_eq : (box17503_15_gram2033_right.bind (run row17503Orientation.signs 3 0x87a187a3a381)) = box17503_15_gram2037_run0 := by decide +kernel

private theorem box17503_15_gram2037_run : box17503_15_gram2033_right.bind (run row17503Orientation.signs 3 0x87a187a3a381) = box17503_15_gram2037_run0 :=
  box17503_15_gram2037_run0_eq

private def box17503_15_gram2037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2037_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2037_left : Option (Grid 11) := box17503_15_gram2037_leftRows.map Grid.ofRows
private theorem box17503_15_gram2037_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2037_run0 0 0 1 8 (165292165390749) false = box17503_15_gram2037_left := by decide +kernel

private def box17503_15_gram2037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2037_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2037_right : Option (Grid 11) := box17503_15_gram2037_rightRows.map Grid.ofRows
private theorem box17503_15_gram2037_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2037_run0 0 0 1 8 (165292165390749) true = box17503_15_gram2037_right := by decide +kernel

private def box17503_15_gram2038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2037_left.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728575a1a9819781938182a0a250215071a851a850a8a0879184708387a184a1a0818031))).map Grid.toRows)
private def box17503_15_gram2038_run0 : Option (Grid 11) := box17503_15_gram2038_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2038_run0_eq : (box17503_15_gram2037_left.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728575a1a9819781938182a0a250215071a851a850a8a0879184708387a184a1a0818031)) = box17503_15_gram2038_run0 := by decide +kernel

private def box17503_15_gram2038_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2038_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728575a1a9819781938182a0a250215071a851a8))).map Grid.toRows)
private def box17503_15_gram2038_run8 : Option (Grid 11) := box17503_15_gram2038_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2038_run8_eq : (box17503_15_gram2038_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728575a1a9819781938182a0a250215071a851a8)) = box17503_15_gram2038_run8 := by decide +kernel

private def box17503_15_gram2038_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2038_run8.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728575a1))).map Grid.toRows)
private def box17503_15_gram2038_run16 : Option (Grid 11) := box17503_15_gram2038_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2038_run16_eq : (box17503_15_gram2038_run8.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728575a1)) = box17503_15_gram2038_run16 := by decide +kernel

private theorem box17503_15_gram2038_run : box17503_15_gram2037_left.bind (run row17503Orientation.signs 24 0x93212130321021a99276a285728575a1a9819781938182a0a250215071a851a850a8a0879184708387a184a1a0818031) = box17503_15_gram2038_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x93212130321021a99276a285728575a1a9819781938182a0a250215071a851a850a8a0879184708387a184a1a0818031 box17503_15_gram2038_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x93212130321021a99276a285728575a1a9819781938182a0a250215071a851a8 box17503_15_gram2038_run8_eq (box17503_15_gram2038_run16_eq))

def box17503_15_gram2038 : Tree 11 := .close 24 0x93212130321021a99276a285728575a1a9819781938182a0a250215071a851a850a8a0879184708387a184a1a0818031
private theorem box17503_15_gram2038_checked : box17503_15_gram2038.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2037_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2038_run (by decide +kernel)

private def box17503_15_gram2039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2037_right.bind (run row17503Orientation.signs 8 0x4392934242a0324042989276a28572859781923182a042a021a0324042989276a2857285918397819381923182a042a02130a2853285918491839381438184a082a0a28582a0a0879184918375a140a19381a25184a053a871a851a870a8a0879184918384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_15_gram2039_run0 : Option (Grid 11) := box17503_15_gram2039_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2039_run0_eq : (box17503_15_gram2037_right.bind (run row17503Orientation.signs 8 0x4392934242a0324042989276a28572859781923182a042a021a0324042989276a2857285918397819381923182a042a02130a2853285918491839381438184a082a0a28582a0a0879184918375a140a19381a25184a053a871a851a870a8a0879184918384a140a1a3819381a0818031)) = box17503_15_gram2039_run0 := by decide +kernel

private def box17503_15_gram2039_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2039_run0.bind (run row17503Orientation.signs 8 0x4392934242a0324042989276a28572859781923182a042a021a0324042989276a2857285918397819381923182a042a02130a2853285918491839381438184a082a0a28582a0a0879184918375a140a19381a25184a053a871a851a870a8a087))).map Grid.toRows)
private def box17503_15_gram2039_run8 : Option (Grid 11) := box17503_15_gram2039_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2039_run8_eq : (box17503_15_gram2039_run0.bind (run row17503Orientation.signs 8 0x4392934242a0324042989276a28572859781923182a042a021a0324042989276a2857285918397819381923182a042a02130a2853285918491839381438184a082a0a28582a0a0879184918375a140a19381a25184a053a871a851a870a8a087)) = box17503_15_gram2039_run8 := by decide +kernel

private def box17503_15_gram2039_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2039_run8.bind (run row17503Orientation.signs 8 0x4392934242a0324042989276a28572859781923182a042a021a0324042989276a2857285918397819381923182a042a02130a2853285918491839381438184a082a0a28582a0a0879184918375a140a1))).map Grid.toRows)
private def box17503_15_gram2039_run16 : Option (Grid 11) := box17503_15_gram2039_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2039_run16_eq : (box17503_15_gram2039_run8.bind (run row17503Orientation.signs 8 0x4392934242a0324042989276a28572859781923182a042a021a0324042989276a2857285918397819381923182a042a02130a2853285918491839381438184a082a0a28582a0a0879184918375a140a1)) = box17503_15_gram2039_run16 := by decide +kernel

private def box17503_15_gram2039_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2039_run16.bind (run row17503Orientation.signs 8 0x4392934242a0324042989276a28572859781923182a042a021a0324042989276a2857285918397819381923182a042a02130a2853285918491839381438184a0))).map Grid.toRows)
private def box17503_15_gram2039_run24 : Option (Grid 11) := box17503_15_gram2039_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2039_run24_eq : (box17503_15_gram2039_run16.bind (run row17503Orientation.signs 8 0x4392934242a0324042989276a28572859781923182a042a021a0324042989276a2857285918397819381923182a042a02130a2853285918491839381438184a0)) = box17503_15_gram2039_run24 := by decide +kernel

private def box17503_15_gram2039_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2039_run24.bind (run row17503Orientation.signs 8 0x4392934242a0324042989276a28572859781923182a042a021a0324042989276a2857285918397819381923182a042a0))).map Grid.toRows)
private def box17503_15_gram2039_run32 : Option (Grid 11) := box17503_15_gram2039_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2039_run32_eq : (box17503_15_gram2039_run24.bind (run row17503Orientation.signs 8 0x4392934242a0324042989276a28572859781923182a042a021a0324042989276a2857285918397819381923182a042a0)) = box17503_15_gram2039_run32 := by decide +kernel

private def box17503_15_gram2039_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2039_run32.bind (run row17503Orientation.signs 8 0x4392934242a0324042989276a28572859781923182a042a021a0324042989276))).map Grid.toRows)
private def box17503_15_gram2039_run40 : Option (Grid 11) := box17503_15_gram2039_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2039_run40_eq : (box17503_15_gram2039_run32.bind (run row17503Orientation.signs 8 0x4392934242a0324042989276a28572859781923182a042a021a0324042989276)) = box17503_15_gram2039_run40 := by decide +kernel

private def box17503_15_gram2039_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2039_run40.bind (run row17503Orientation.signs 8 0x4392934242a0324042989276a2857285))).map Grid.toRows)
private def box17503_15_gram2039_run48 : Option (Grid 11) := box17503_15_gram2039_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2039_run48_eq : (box17503_15_gram2039_run40.bind (run row17503Orientation.signs 8 0x4392934242a0324042989276a2857285)) = box17503_15_gram2039_run48 := by decide +kernel

private theorem box17503_15_gram2039_run : box17503_15_gram2037_right.bind (run row17503Orientation.signs 56 0x4392934242a0324042989276a28572859781923182a042a021a0324042989276a2857285918397819381923182a042a02130a2853285918491839381438184a082a0a28582a0a0879184918375a140a19381a25184a053a871a851a870a8a0879184918384a140a1a3819381a0818031) = box17503_15_gram2039_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x4392934242a0324042989276a28572859781923182a042a021a0324042989276a2857285918397819381923182a042a02130a2853285918491839381438184a082a0a28582a0a0879184918375a140a19381a25184a053a871a851a870a8a0879184918384a140a1a3819381a0818031 box17503_15_gram2039_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x4392934242a0324042989276a28572859781923182a042a021a0324042989276a2857285918397819381923182a042a02130a2853285918491839381438184a082a0a28582a0a0879184918375a140a19381a25184a053a871a851a870a8a087 box17503_15_gram2039_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x4392934242a0324042989276a28572859781923182a042a021a0324042989276a2857285918397819381923182a042a02130a2853285918491839381438184a082a0a28582a0a0879184918375a140a1 box17503_15_gram2039_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x4392934242a0324042989276a28572859781923182a042a021a0324042989276a2857285918397819381923182a042a02130a2853285918491839381438184a0 box17503_15_gram2039_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x4392934242a0324042989276a28572859781923182a042a021a0324042989276a2857285918397819381923182a042a0 box17503_15_gram2039_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x4392934242a0324042989276a28572859781923182a042a021a0324042989276 box17503_15_gram2039_run40_eq (box17503_15_gram2039_run48_eq))))))

def box17503_15_gram2039 : Tree 11 := .close 56 0x4392934242a0324042989276a28572859781923182a042a021a0324042989276a2857285918397819381923182a042a02130a2853285918491839381438184a082a0a28582a0a0879184918375a140a19381a25184a053a871a851a870a8a0879184918384a140a1a3819381a0818031
private theorem box17503_15_gram2039_checked : box17503_15_gram2039.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2037_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2039_run (by decide +kernel)

def box17503_15_gram2037 : Tree 11 := .split 3 0x87a187a3a381 1 8 (165292165390749) box17503_15_gram2038 box17503_15_gram2039
private theorem box17503_15_gram2037_checked : box17503_15_gram2037.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2033_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2037_run box17503_15_gram2037_left_eq box17503_15_gram2037_right_eq box17503_15_gram2038_checked box17503_15_gram2039_checked

def box17503_15_gram2033 : Tree 11 := .split 1 0x40a1 8 10 (-41473249224938) box17503_15_gram2034 box17503_15_gram2037
private theorem box17503_15_gram2033_checked : box17503_15_gram2033.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2032_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2033_run box17503_15_gram2033_left_eq box17503_15_gram2033_right_eq box17503_15_gram2034_checked box17503_15_gram2037_checked

private def box17503_15_gram2040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2032_right.bind (run row17503Orientation.signs 2 0x51a440a1))).map Grid.toRows)
private def box17503_15_gram2040_run0 : Option (Grid 11) := box17503_15_gram2040_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2040_run0_eq : (box17503_15_gram2032_right.bind (run row17503Orientation.signs 2 0x51a440a1)) = box17503_15_gram2040_run0 := by decide +kernel

private theorem box17503_15_gram2040_run : box17503_15_gram2032_right.bind (run row17503Orientation.signs 2 0x51a440a1) = box17503_15_gram2040_run0 :=
  box17503_15_gram2040_run0_eq

private def box17503_15_gram2040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2040_run0 0 0 8 10 (-41473249224938) false).map Grid.toRows)
private def box17503_15_gram2040_left : Option (Grid 11) := box17503_15_gram2040_leftRows.map Grid.ofRows
private theorem box17503_15_gram2040_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2040_run0 0 0 8 10 (-41473249224938) false = box17503_15_gram2040_left := by decide +kernel

private def box17503_15_gram2040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2040_run0 0 0 8 10 (-41473249224938) true).map Grid.toRows)
private def box17503_15_gram2040_right : Option (Grid 11) := box17503_15_gram2040_rightRows.map Grid.ofRows
private theorem box17503_15_gram2040_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2040_run0 0 0 8 10 (-41473249224938) true = box17503_15_gram2040_right := by decide +kernel

private def box17503_15_gram2041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2040_left.bind (run row17503Orientation.signs 6 0x904154a1408195a851a884a1))).map Grid.toRows)
private def box17503_15_gram2041_run0 : Option (Grid 11) := box17503_15_gram2041_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2041_run0_eq : (box17503_15_gram2040_left.bind (run row17503Orientation.signs 6 0x904154a1408195a851a884a1)) = box17503_15_gram2041_run0 := by decide +kernel

private theorem box17503_15_gram2041_run : box17503_15_gram2040_left.bind (run row17503Orientation.signs 6 0x904154a1408195a851a884a1) = box17503_15_gram2041_run0 :=
  box17503_15_gram2041_run0_eq

private def box17503_15_gram2041_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2041_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2041_left : Option (Grid 11) := box17503_15_gram2041_leftRows.map Grid.ofRows
private theorem box17503_15_gram2041_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2041_run0 0 0 1 8 (165292165390749) false = box17503_15_gram2041_left := by decide +kernel

private def box17503_15_gram2041_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2041_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2041_right : Option (Grid 11) := box17503_15_gram2041_rightRows.map Grid.ofRows
private theorem box17503_15_gram2041_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2041_run0 0 0 1 8 (165292165390749) true = box17503_15_gram2041_right := by decide +kernel

private def box17503_15_gram2042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2041_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285607282a07296a285928597819381725182a021a0a285918491839381438184a082a0a285918491839381408184a082a0a28591849183954382a0a28593814381408184a082a0a285408182a075a870a887a154a1a25153a851a8918487a3918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_15_gram2042_run0 : Option (Grid 11) := box17503_15_gram2042_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2042_run0_eq : (box17503_15_gram2041_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285607282a07296a285928597819381725182a021a0a285918491839381438184a082a0a285918491839381408184a082a0a28591849183954382a0a28593814381408184a082a0a285408182a075a870a887a154a1a25153a851a8918487a3918384a1a3819381a0818031)) = box17503_15_gram2042_run0 := by decide +kernel

private def box17503_15_gram2042_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2042_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285607282a07296a285928597819381725182a021a0a285918491839381438184a082a0a285918491839381408184a082a0a28591849183954382a0a28593814381408184a082a0a285408182a075a870a887a154a1a25153a851a8))).map Grid.toRows)
private def box17503_15_gram2042_run8 : Option (Grid 11) := box17503_15_gram2042_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2042_run8_eq : (box17503_15_gram2042_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285607282a07296a285928597819381725182a021a0a285918491839381438184a082a0a285918491839381408184a082a0a28591849183954382a0a28593814381408184a082a0a285408182a075a870a887a154a1a25153a851a8)) = box17503_15_gram2042_run8 := by decide +kernel

private def box17503_15_gram2042_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2042_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285607282a07296a285928597819381725182a021a0a285918491839381438184a082a0a285918491839381408184a082a0a28591849183954382a0a28593814381408184a082a0a2854081))).map Grid.toRows)
private def box17503_15_gram2042_run16 : Option (Grid 11) := box17503_15_gram2042_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2042_run16_eq : (box17503_15_gram2042_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285607282a07296a285928597819381725182a021a0a285918491839381438184a082a0a285918491839381408184a082a0a28591849183954382a0a28593814381408184a082a0a2854081)) = box17503_15_gram2042_run16 := by decide +kernel

private def box17503_15_gram2042_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2042_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285607282a07296a285928597819381725182a021a0a285918491839381438184a082a0a285918491839381408184a082a0a28591849183954382a0))).map Grid.toRows)
private def box17503_15_gram2042_run24 : Option (Grid 11) := box17503_15_gram2042_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2042_run24_eq : (box17503_15_gram2042_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285607282a07296a285928597819381725182a021a0a285918491839381438184a082a0a285918491839381408184a082a0a28591849183954382a0)) = box17503_15_gram2042_run24 := by decide +kernel

private def box17503_15_gram2042_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2042_run24.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285607282a07296a285928597819381725182a021a0a285918491839381438184a082a0a285918491839381))).map Grid.toRows)
private def box17503_15_gram2042_run32 : Option (Grid 11) := box17503_15_gram2042_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2042_run32_eq : (box17503_15_gram2042_run24.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285607282a07296a285928597819381725182a021a0a285918491839381438184a082a0a285918491839381)) = box17503_15_gram2042_run32 := by decide +kernel

private def box17503_15_gram2042_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2042_run32.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285607282a07296a285928597819381725182a021a0a28591849183))).map Grid.toRows)
private def box17503_15_gram2042_run40 : Option (Grid 11) := box17503_15_gram2042_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2042_run40_eq : (box17503_15_gram2042_run32.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285607282a07296a285928597819381725182a021a0a28591849183)) = box17503_15_gram2042_run40 := by decide +kernel

private def box17503_15_gram2042_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2042_run40.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285607282a07296a2859285))).map Grid.toRows)
private def box17503_15_gram2042_run48 : Option (Grid 11) := box17503_15_gram2042_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2042_run48_eq : (box17503_15_gram2042_run40.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285607282a07296a2859285)) = box17503_15_gram2042_run48 := by decide +kernel

private def box17503_15_gram2042_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2042_run48.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram2042_run56 : Option (Grid 11) := box17503_15_gram2042_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2042_run56_eq : (box17503_15_gram2042_run48.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_15_gram2042_run56 := by decide +kernel

private theorem box17503_15_gram2042_run : box17503_15_gram2041_left.bind (run row17503Orientation.signs 60 0xa28582a0a28582a0a28582a0a285607282a07296a285928597819381725182a021a0a285918491839381438184a082a0a285918491839381408184a082a0a28591849183954382a0a28593814381408184a082a0a285408182a075a870a887a154a1a25153a851a8918487a3918384a1a3819381a0818031) = box17503_15_gram2042_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0xa28582a0a28582a0a28582a0a285607282a07296a285928597819381725182a021a0a285918491839381438184a082a0a285918491839381408184a082a0a28591849183954382a0a28593814381408184a082a0a285408182a075a870a887a154a1a25153a851a8918487a3918384a1a3819381a0818031 box17503_15_gram2042_run0_eq (run_from_eq row17503Orientation.signs 8 44 0xa28582a0a28582a0a28582a0a285607282a07296a285928597819381725182a021a0a285918491839381438184a082a0a285918491839381408184a082a0a28591849183954382a0a28593814381408184a082a0a285408182a075a870a887a154a1a25153a851a8 box17503_15_gram2042_run8_eq (run_from_eq row17503Orientation.signs 8 36 0xa28582a0a28582a0a28582a0a285607282a07296a285928597819381725182a021a0a285918491839381438184a082a0a285918491839381408184a082a0a28591849183954382a0a28593814381408184a082a0a2854081 box17503_15_gram2042_run16_eq (run_from_eq row17503Orientation.signs 8 28 0xa28582a0a28582a0a28582a0a285607282a07296a285928597819381725182a021a0a285918491839381438184a082a0a285918491839381408184a082a0a28591849183954382a0 box17503_15_gram2042_run24_eq (run_from_eq row17503Orientation.signs 8 20 0xa28582a0a28582a0a28582a0a285607282a07296a285928597819381725182a021a0a285918491839381438184a082a0a285918491839381 box17503_15_gram2042_run32_eq (run_from_eq row17503Orientation.signs 8 12 0xa28582a0a28582a0a28582a0a285607282a07296a285928597819381725182a021a0a28591849183 box17503_15_gram2042_run40_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a285607282a07296a2859285 box17503_15_gram2042_run48_eq (box17503_15_gram2042_run56_eq)))))))

private def box17503_15_gram2042_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2042_run56 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram2042_left : Option (Grid 11) := box17503_15_gram2042_leftRows.map Grid.ofRows
private theorem box17503_15_gram2042_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2042_run56 0 0 1 10 (121284412105608) false = box17503_15_gram2042_left := by decide +kernel

private def box17503_15_gram2042_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2042_run56 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram2042_right : Option (Grid 11) := box17503_15_gram2042_rightRows.map Grid.ofRows
private theorem box17503_15_gram2042_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2042_run56 0 0 1 10 (121284412105608) true = box17503_15_gram2042_right := by decide +kernel

private def box17503_15_gram2043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2042_left.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a981978193814381725184a082a021a0a92053a851a8927692857285918490849543906287a175a184a154a1a381a081))).map Grid.toRows)
private def box17503_15_gram2043_run0 : Option (Grid 11) := box17503_15_gram2043_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2043_run0_eq : (box17503_15_gram2042_left.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a981978193814381725184a082a021a0a92053a851a8927692857285918490849543906287a175a184a154a1a381a081)) = box17503_15_gram2043_run0 := by decide +kernel

private def box17503_15_gram2043_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2043_run0.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a981978193814381725184a082a021a0a92053a851a892769285728591849084))).map Grid.toRows)
private def box17503_15_gram2043_run8 : Option (Grid 11) := box17503_15_gram2043_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2043_run8_eq : (box17503_15_gram2043_run0.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a981978193814381725184a082a021a0a92053a851a892769285728591849084)) = box17503_15_gram2043_run8 := by decide +kernel

private def box17503_15_gram2043_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2043_run8.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a981978193814381725184a082a021a0))).map Grid.toRows)
private def box17503_15_gram2043_run16 : Option (Grid 11) := box17503_15_gram2043_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2043_run16_eq : (box17503_15_gram2043_run8.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a981978193814381725184a082a021a0)) = box17503_15_gram2043_run16 := by decide +kernel

private def box17503_15_gram2043_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2043_run16.bind (run row17503Orientation.signs 5 0x92769285954397a154a1))).map Grid.toRows)
private def box17503_15_gram2043_run24 : Option (Grid 11) := box17503_15_gram2043_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2043_run24_eq : (box17503_15_gram2043_run16.bind (run row17503Orientation.signs 5 0x92769285954397a154a1)) = box17503_15_gram2043_run24 := by decide +kernel

private theorem box17503_15_gram2043_run : box17503_15_gram2042_left.bind (run row17503Orientation.signs 29 0x92769285954397a154a1a981978193814381725184a082a021a0a92053a851a8927692857285918490849543906287a175a184a154a1a381a081) = box17503_15_gram2043_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x92769285954397a154a1a981978193814381725184a082a021a0a92053a851a8927692857285918490849543906287a175a184a154a1a381a081 box17503_15_gram2043_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x92769285954397a154a1a981978193814381725184a082a021a0a92053a851a892769285728591849084 box17503_15_gram2043_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x92769285954397a154a1a981978193814381725184a082a021a0 box17503_15_gram2043_run16_eq (box17503_15_gram2043_run24_eq)))

def box17503_15_gram2043 : Tree 11 := .close 29 0x92769285954397a154a1a981978193814381725184a082a021a0a92053a851a8927692857285918490849543906287a175a184a154a1a381a081
private theorem box17503_15_gram2043_checked : box17503_15_gram2043.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2042_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2043_run (by decide +kernel)

private def box17503_15_gram2044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2042_right.bind (run row17503Orientation.signs 8 0xa04140989076607297629781725121a051a8729692859184954375a184a154a1a08182a0))).map Grid.toRows)
private def box17503_15_gram2044_run0 : Option (Grid 11) := box17503_15_gram2044_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2044_run0_eq : (box17503_15_gram2042_right.bind (run row17503Orientation.signs 8 0xa04140989076607297629781725121a051a8729692859184954375a184a154a1a08182a0)) = box17503_15_gram2044_run0 := by decide +kernel

private def box17503_15_gram2044_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2044_run0.bind (run row17503Orientation.signs 8 0xa04140989076607297629781725121a051a87296))).map Grid.toRows)
private def box17503_15_gram2044_run8 : Option (Grid 11) := box17503_15_gram2044_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2044_run8_eq : (box17503_15_gram2044_run0.bind (run row17503Orientation.signs 8 0xa04140989076607297629781725121a051a87296)) = box17503_15_gram2044_run8 := by decide +kernel

private def box17503_15_gram2044_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2044_run8.bind (run row17503Orientation.signs 2 0xa0414098))).map Grid.toRows)
private def box17503_15_gram2044_run16 : Option (Grid 11) := box17503_15_gram2044_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2044_run16_eq : (box17503_15_gram2044_run8.bind (run row17503Orientation.signs 2 0xa0414098)) = box17503_15_gram2044_run16 := by decide +kernel

private theorem box17503_15_gram2044_run : box17503_15_gram2042_right.bind (run row17503Orientation.signs 18 0xa04140989076607297629781725121a051a8729692859184954375a184a154a1a08182a0) = box17503_15_gram2044_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa04140989076607297629781725121a051a8729692859184954375a184a154a1a08182a0 box17503_15_gram2044_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa04140989076607297629781725121a051a87296 box17503_15_gram2044_run8_eq (box17503_15_gram2044_run16_eq))

def box17503_15_gram2044 : Tree 11 := .close 18 0xa04140989076607297629781725121a051a8729692859184954375a184a154a1a08182a0
private theorem box17503_15_gram2044_checked : box17503_15_gram2044.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2042_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2044_run (by decide +kernel)

def box17503_15_gram2042 : Tree 11 := .split 60 0xa28582a0a28582a0a28582a0a285607282a07296a285928597819381725182a021a0a285918491839381438184a082a0a285918491839381408184a082a0a28591849183954382a0a28593814381408184a082a0a285408182a075a870a887a154a1a25153a851a8918487a3918384a1a3819381a0818031 1 10 (121284412105608) box17503_15_gram2043 box17503_15_gram2044
private theorem box17503_15_gram2042_checked : box17503_15_gram2042.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2041_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2042_run box17503_15_gram2042_left_eq box17503_15_gram2042_right_eq box17503_15_gram2043_checked box17503_15_gram2044_checked

private def box17503_15_gram2045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2041_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a07451a25175a851a8918487a3918384a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram2045_run0 : Option (Grid 11) := box17503_15_gram2045_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2045_run0_eq : (box17503_15_gram2041_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a07451a25175a851a8918487a3918384a1a381a0818031)) = box17503_15_gram2045_run0 := by decide +kernel

private def box17503_15_gram2045_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2045_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a07451a25175a8))).map Grid.toRows)
private def box17503_15_gram2045_run8 : Option (Grid 11) := box17503_15_gram2045_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2045_run8_eq : (box17503_15_gram2045_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a07451a25175a8)) = box17503_15_gram2045_run8 := by decide +kernel

private def box17503_15_gram2045_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2045_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_15_gram2045_run16 : Option (Grid 11) := box17503_15_gram2045_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2045_run16_eq : (box17503_15_gram2045_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285)) = box17503_15_gram2045_run16 := by decide +kernel

private def box17503_15_gram2045_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2045_run16.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_15_gram2045_run24 : Option (Grid 11) := box17503_15_gram2045_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2045_run24_eq : (box17503_15_gram2045_run16.bind (run row17503Orientation.signs 1 0xa285)) = box17503_15_gram2045_run24 := by decide +kernel

private theorem box17503_15_gram2045_run : box17503_15_gram2041_right.bind (run row17503Orientation.signs 25 0xa28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a07451a25175a851a8918487a3918384a1a381a0818031) = box17503_15_gram2045_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a07451a25175a851a8918487a3918384a1a381a0818031 box17503_15_gram2045_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a07451a25175a8 box17503_15_gram2045_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a28582a0a285 box17503_15_gram2045_run16_eq (box17503_15_gram2045_run24_eq)))

private def box17503_15_gram2045_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2045_run24 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram2045_left : Option (Grid 11) := box17503_15_gram2045_leftRows.map Grid.ofRows
private theorem box17503_15_gram2045_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2045_run24 0 0 1 10 (121284412105608) false = box17503_15_gram2045_left := by decide +kernel

private def box17503_15_gram2045_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2045_run24 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram2045_right : Option (Grid 11) := box17503_15_gram2045_rightRows.map Grid.ofRows
private theorem box17503_15_gram2045_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2045_run24 0 0 1 10 (121284412105608) true = box17503_15_gram2045_right := by decide +kernel

private def box17503_15_gram2046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2045_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0a980a94093a87296a2859285954390629781725182a021a0a94093a8a285928591836072976290529381725182a021a0a9407296a2859285918395439762905297819381725182a0a285928591839543938182a021a0a2859084918375a154a1a98193814381408182a053a851a870a850a8a285918487a184a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram2046_run0 : Option (Grid 11) := box17503_15_gram2046_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2046_run0_eq : (box17503_15_gram2045_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0a980a94093a87296a2859285954390629781725182a021a0a94093a8a285928591836072976290529381725182a021a0a9407296a2859285918395439762905297819381725182a0a285928591839543938182a021a0a2859084918375a154a1a98193814381408182a053a851a870a850a8a285918487a184a1a381a08182a0)) = box17503_15_gram2046_run0 := by decide +kernel

private def box17503_15_gram2046_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2046_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0a980a94093a87296a2859285954390629781725182a021a0a94093a8a285928591836072976290529381725182a021a0a9407296a2859285918395439762905297819381725182a0a285928591839543938182a021a0a2859084918375a154a1a98193814381408182a053a851a870a8))).map Grid.toRows)
private def box17503_15_gram2046_run8 : Option (Grid 11) := box17503_15_gram2046_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2046_run8_eq : (box17503_15_gram2046_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0a980a94093a87296a2859285954390629781725182a021a0a94093a8a285928591836072976290529381725182a021a0a9407296a2859285918395439762905297819381725182a0a285928591839543938182a021a0a2859084918375a154a1a98193814381408182a053a851a870a8)) = box17503_15_gram2046_run8 := by decide +kernel

private def box17503_15_gram2046_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2046_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0a980a94093a87296a2859285954390629781725182a021a0a94093a8a285928591836072976290529381725182a021a0a9407296a2859285918395439762905297819381725182a0a285928591839543938182a021a0a2859084918375a154a1))).map Grid.toRows)
private def box17503_15_gram2046_run16 : Option (Grid 11) := box17503_15_gram2046_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2046_run16_eq : (box17503_15_gram2046_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0a980a94093a87296a2859285954390629781725182a021a0a94093a8a285928591836072976290529381725182a021a0a9407296a2859285918395439762905297819381725182a0a285928591839543938182a021a0a2859084918375a154a1)) = box17503_15_gram2046_run16 := by decide +kernel

private def box17503_15_gram2046_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2046_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0a980a94093a87296a2859285954390629781725182a021a0a94093a8a285928591836072976290529381725182a021a0a9407296a2859285918395439762905297819381725182a0a285928591839543))).map Grid.toRows)
private def box17503_15_gram2046_run24 : Option (Grid 11) := box17503_15_gram2046_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2046_run24_eq : (box17503_15_gram2046_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0a980a94093a87296a2859285954390629781725182a021a0a94093a8a285928591836072976290529381725182a021a0a9407296a2859285918395439762905297819381725182a0a285928591839543)) = box17503_15_gram2046_run24 := by decide +kernel

private def box17503_15_gram2046_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2046_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0a980a94093a87296a2859285954390629781725182a021a0a94093a8a285928591836072976290529381725182a021a0a9407296a28592859183954397629052))).map Grid.toRows)
private def box17503_15_gram2046_run32 : Option (Grid 11) := box17503_15_gram2046_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2046_run32_eq : (box17503_15_gram2046_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0a980a94093a87296a2859285954390629781725182a021a0a94093a8a285928591836072976290529381725182a021a0a9407296a28592859183954397629052)) = box17503_15_gram2046_run32 := by decide +kernel

private def box17503_15_gram2046_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2046_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0a980a94093a87296a2859285954390629781725182a021a0a94093a8a285928591836072976290529381725182a021a0))).map Grid.toRows)
private def box17503_15_gram2046_run40 : Option (Grid 11) := box17503_15_gram2046_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2046_run40_eq : (box17503_15_gram2046_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0a980a94093a87296a2859285954390629781725182a021a0a94093a8a285928591836072976290529381725182a021a0)) = box17503_15_gram2046_run40 := by decide +kernel

private def box17503_15_gram2046_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2046_run40.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0a980a94093a87296a2859285954390629781725182a021a0a94093a8a2859285))).map Grid.toRows)
private def box17503_15_gram2046_run48 : Option (Grid 11) := box17503_15_gram2046_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2046_run48_eq : (box17503_15_gram2046_run40.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0a980a94093a87296a2859285954390629781725182a021a0a94093a8a2859285)) = box17503_15_gram2046_run48 := by decide +kernel

private def box17503_15_gram2046_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2046_run48.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0a980a94093a87296a285928595439062))).map Grid.toRows)
private def box17503_15_gram2046_run56 : Option (Grid 11) := box17503_15_gram2046_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2046_run56_eq : (box17503_15_gram2046_run48.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0a980a94093a87296a285928595439062)) = box17503_15_gram2046_run56 := by decide +kernel

private def box17503_15_gram2046_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2046_run56.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0))).map Grid.toRows)
private def box17503_15_gram2046_run64 : Option (Grid 11) := box17503_15_gram2046_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2046_run64_eq : (box17503_15_gram2046_run56.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0)) = box17503_15_gram2046_run64 := by decide +kernel

private def box17503_15_gram2046_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2046_run64.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a19781a980a94072969285))).map Grid.toRows)
private def box17503_15_gram2046_run72 : Option (Grid 11) := box17503_15_gram2046_run72Rows.map Grid.ofRows
private theorem box17503_15_gram2046_run72_eq : (box17503_15_gram2046_run64.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a19781a980a94072969285)) = box17503_15_gram2046_run72 := by decide +kernel

private def box17503_15_gram2046_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2046_run72.bind (run row17503Orientation.signs 3 0x21a721977296))).map Grid.toRows)
private def box17503_15_gram2046_run80 : Option (Grid 11) := box17503_15_gram2046_run80Rows.map Grid.ofRows
private theorem box17503_15_gram2046_run80_eq : (box17503_15_gram2046_run72.bind (run row17503Orientation.signs 3 0x21a721977296)) = box17503_15_gram2046_run80 := by decide +kernel

private theorem box17503_15_gram2046_run : box17503_15_gram2045_left.bind (run row17503Orientation.signs 83 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0a980a94093a87296a2859285954390629781725182a021a0a94093a8a285928591836072976290529381725182a021a0a9407296a2859285918395439762905297819381725182a0a285928591839543938182a021a0a2859084918375a154a1a98193814381408182a053a851a870a850a8a285918487a184a1a381a08182a0) = box17503_15_gram2046_run80 :=
  run_from_eq row17503Orientation.signs 8 75 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0a980a94093a87296a2859285954390629781725182a021a0a94093a8a285928591836072976290529381725182a021a0a9407296a2859285918395439762905297819381725182a0a285928591839543938182a021a0a2859084918375a154a1a98193814381408182a053a851a870a850a8a285918487a184a1a381a08182a0 box17503_15_gram2046_run0_eq (run_from_eq row17503Orientation.signs 8 67 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0a980a94093a87296a2859285954390629781725182a021a0a94093a8a285928591836072976290529381725182a021a0a9407296a2859285918395439762905297819381725182a0a285928591839543938182a021a0a2859084918375a154a1a98193814381408182a053a851a870a8 box17503_15_gram2046_run8_eq (run_from_eq row17503Orientation.signs 8 59 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0a980a94093a87296a2859285954390629781725182a021a0a94093a8a285928591836072976290529381725182a021a0a9407296a2859285918395439762905297819381725182a0a285928591839543938182a021a0a2859084918375a154a1 box17503_15_gram2046_run16_eq (run_from_eq row17503Orientation.signs 8 51 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0a980a94093a87296a2859285954390629781725182a021a0a94093a8a285928591836072976290529381725182a021a0a9407296a2859285918395439762905297819381725182a0a285928591839543 box17503_15_gram2046_run24_eq (run_from_eq row17503Orientation.signs 8 43 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0a980a94093a87296a2859285954390629781725182a021a0a94093a8a285928591836072976290529381725182a021a0a9407296a28592859183954397629052 box17503_15_gram2046_run32_eq (run_from_eq row17503Orientation.signs 8 35 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0a980a94093a87296a2859285954390629781725182a021a0a94093a8a285928591836072976290529381725182a021a0 box17503_15_gram2046_run40_eq (run_from_eq row17503Orientation.signs 8 27 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0a980a94093a87296a2859285954390629781725182a021a0a94093a8a2859285 box17503_15_gram2046_run48_eq (run_from_eq row17503Orientation.signs 8 19 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0a980a94093a87296a285928595439062 box17503_15_gram2046_run56_eq (run_from_eq row17503Orientation.signs 8 11 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0 box17503_15_gram2046_run64_eq (run_from_eq row17503Orientation.signs 8 3 0x21a7219772969276976297a19781a980a94072969285 box17503_15_gram2046_run72_eq (box17503_15_gram2046_run80_eq))))))))))

def box17503_15_gram2046 : Tree 11 := .close 83 0x21a7219772969276976297a19781a980a9407296928591839543906293a892859543607282a0a980a94093a87296a2859285954390629781725182a021a0a94093a8a285928591836072976290529381725182a021a0a9407296a2859285918395439762905297819381725182a0a285928591839543938182a021a0a2859084918375a154a1a98193814381408182a053a851a870a850a8a285918487a184a1a381a08182a0
private theorem box17503_15_gram2046_checked : box17503_15_gram2046.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2045_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2046_run (by decide +kernel)

private def box17503_15_gram2047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2045_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a182a0a9807296a285928597a491a49183954397629052725121a0a980a94095a893a8729692859543905282a0a980a94093a8a2859285a9439543905282a093a8a2859285954375a154a1a9819381438182a053a851a850a89184908484a174a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2047_run0 : Option (Grid 11) := box17503_15_gram2047_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2047_run0_eq : (box17503_15_gram2045_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a182a0a9807296a285928597a491a49183954397629052725121a0a980a94095a893a8729692859543905282a0a980a94093a8a2859285a9439543905282a093a8a2859285954375a154a1a9819381438182a053a851a850a89184908484a174a140a1a381a081)) = box17503_15_gram2047_run0 := by decide +kernel

private def box17503_15_gram2047_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2047_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a182a0a9807296a285928597a491a49183954397629052725121a0a980a94095a893a8729692859543905282a0a980a94093a8a2859285a9439543905282a093a8a2859285954375a154a1a9819381438182a053a851a8))).map Grid.toRows)
private def box17503_15_gram2047_run8 : Option (Grid 11) := box17503_15_gram2047_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2047_run8_eq : (box17503_15_gram2047_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a182a0a9807296a285928597a491a49183954397629052725121a0a980a94095a893a8729692859543905282a0a980a94093a8a2859285a9439543905282a093a8a2859285954375a154a1a9819381438182a053a851a8)) = box17503_15_gram2047_run8 := by decide +kernel

private def box17503_15_gram2047_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2047_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a182a0a9807296a285928597a491a49183954397629052725121a0a980a94095a893a8729692859543905282a0a980a94093a8a2859285a9439543905282a093a8a28592859543))).map Grid.toRows)
private def box17503_15_gram2047_run16 : Option (Grid 11) := box17503_15_gram2047_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2047_run16_eq : (box17503_15_gram2047_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a182a0a9807296a285928597a491a49183954397629052725121a0a980a94095a893a8729692859543905282a0a980a94093a8a2859285a9439543905282a093a8a28592859543)) = box17503_15_gram2047_run16 := by decide +kernel

private def box17503_15_gram2047_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2047_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a182a0a9807296a285928597a491a49183954397629052725121a0a980a94095a893a8729692859543905282a0a980a94093a8a2859285))).map Grid.toRows)
private def box17503_15_gram2047_run24 : Option (Grid 11) := box17503_15_gram2047_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2047_run24_eq : (box17503_15_gram2047_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a182a0a9807296a285928597a491a49183954397629052725121a0a980a94095a893a8729692859543905282a0a980a94093a8a2859285)) = box17503_15_gram2047_run24 := by decide +kernel

private def box17503_15_gram2047_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2047_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a182a0a9807296a285928597a491a49183954397629052725121a0a980a94095a893a872969285))).map Grid.toRows)
private def box17503_15_gram2047_run32 : Option (Grid 11) := box17503_15_gram2047_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2047_run32_eq : (box17503_15_gram2047_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a182a0a9807296a285928597a491a49183954397629052725121a0a980a94095a893a872969285)) = box17503_15_gram2047_run32 := by decide +kernel

private def box17503_15_gram2047_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2047_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a182a0a9807296a285928597a491a49183954397629052))).map Grid.toRows)
private def box17503_15_gram2047_run40 : Option (Grid 11) := box17503_15_gram2047_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2047_run40_eq : (box17503_15_gram2047_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a182a0a9807296a285928597a491a49183954397629052)) = box17503_15_gram2047_run40 := by decide +kernel

private def box17503_15_gram2047_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2047_run40.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a182a0a9807296))).map Grid.toRows)
private def box17503_15_gram2047_run48 : Option (Grid 11) := box17503_15_gram2047_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2047_run48_eq : (box17503_15_gram2047_run40.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a182a0a9807296)) = box17503_15_gram2047_run48 := by decide +kernel

private def box17503_15_gram2047_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2047_run48.bind (run row17503Orientation.signs 3 0x21a721977296))).map Grid.toRows)
private def box17503_15_gram2047_run56 : Option (Grid 11) := box17503_15_gram2047_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2047_run56_eq : (box17503_15_gram2047_run48.bind (run row17503Orientation.signs 3 0x21a721977296)) = box17503_15_gram2047_run56 := by decide +kernel

private theorem box17503_15_gram2047_run : box17503_15_gram2045_right.bind (run row17503Orientation.signs 59 0x21a7219772969276a28591a4976297a182a0a9807296a285928597a491a49183954397629052725121a0a980a94095a893a8729692859543905282a0a980a94093a8a2859285a9439543905282a093a8a2859285954375a154a1a9819381438182a053a851a850a89184908484a174a140a1a381a081) = box17503_15_gram2047_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x21a7219772969276a28591a4976297a182a0a9807296a285928597a491a49183954397629052725121a0a980a94095a893a8729692859543905282a0a980a94093a8a2859285a9439543905282a093a8a2859285954375a154a1a9819381438182a053a851a850a89184908484a174a140a1a381a081 box17503_15_gram2047_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x21a7219772969276a28591a4976297a182a0a9807296a285928597a491a49183954397629052725121a0a980a94095a893a8729692859543905282a0a980a94093a8a2859285a9439543905282a093a8a2859285954375a154a1a9819381438182a053a851a8 box17503_15_gram2047_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x21a7219772969276a28591a4976297a182a0a9807296a285928597a491a49183954397629052725121a0a980a94095a893a8729692859543905282a0a980a94093a8a2859285a9439543905282a093a8a28592859543 box17503_15_gram2047_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x21a7219772969276a28591a4976297a182a0a9807296a285928597a491a49183954397629052725121a0a980a94095a893a8729692859543905282a0a980a94093a8a2859285 box17503_15_gram2047_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x21a7219772969276a28591a4976297a182a0a9807296a285928597a491a49183954397629052725121a0a980a94095a893a872969285 box17503_15_gram2047_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x21a7219772969276a28591a4976297a182a0a9807296a285928597a491a49183954397629052 box17503_15_gram2047_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x21a7219772969276a28591a4976297a182a0a9807296 box17503_15_gram2047_run48_eq (box17503_15_gram2047_run56_eq)))))))

def box17503_15_gram2047 : Tree 11 := .close 59 0x21a7219772969276a28591a4976297a182a0a9807296a285928597a491a49183954397629052725121a0a980a94095a893a8729692859543905282a0a980a94093a8a2859285a9439543905282a093a8a2859285954375a154a1a9819381438182a053a851a850a89184908484a174a140a1a381a081
private theorem box17503_15_gram2047_checked : box17503_15_gram2047.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2045_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2047_run (by decide +kernel)

def box17503_15_gram2045 : Tree 11 := .split 25 0xa28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a07451a25175a851a8918487a3918384a1a381a0818031 1 10 (121284412105608) box17503_15_gram2046 box17503_15_gram2047
private theorem box17503_15_gram2045_checked : box17503_15_gram2045.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2041_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2045_run box17503_15_gram2045_left_eq box17503_15_gram2045_right_eq box17503_15_gram2046_checked box17503_15_gram2047_checked

def box17503_15_gram2041 : Tree 11 := .split 6 0x904154a1408195a851a884a1 1 8 (165292165390749) box17503_15_gram2042 box17503_15_gram2045
private theorem box17503_15_gram2041_checked : box17503_15_gram2041.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2040_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2041_run box17503_15_gram2041_left_eq box17503_15_gram2041_right_eq box17503_15_gram2042_checked box17503_15_gram2045_checked

private def box17503_15_gram2048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2040_right.bind (run row17503Orientation.signs 1 0x9041))).map Grid.toRows)
private def box17503_15_gram2048_run0 : Option (Grid 11) := box17503_15_gram2048_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2048_run0_eq : (box17503_15_gram2040_right.bind (run row17503Orientation.signs 1 0x9041)) = box17503_15_gram2048_run0 := by decide +kernel

private theorem box17503_15_gram2048_run : box17503_15_gram2040_right.bind (run row17503Orientation.signs 1 0x9041) = box17503_15_gram2048_run0 :=
  box17503_15_gram2048_run0_eq

private def box17503_15_gram2048_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2048_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2048_left : Option (Grid 11) := box17503_15_gram2048_leftRows.map Grid.ofRows
private theorem box17503_15_gram2048_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2048_run0 0 0 1 8 (165292165390749) false = box17503_15_gram2048_left := by decide +kernel

private def box17503_15_gram2048_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2048_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2048_right : Option (Grid 11) := box17503_15_gram2048_rightRows.map Grid.ofRows
private theorem box17503_15_gram2048_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2048_run0 0 0 1 8 (165292165390749) true = box17503_15_gram2048_right := by decide +kernel

private def box17503_15_gram2049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2048_left.bind (run row17503Orientation.signs 8 0x4098907660729762923132402130429872969276728591844081923182a03240213042989276a28572859781938184a082a042a032a0a2859285328591849183954393814381408184a082a0a087a285918491839381408184a082a075a871a870a8a08787a175a154a14081a25153a851a870a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram2049_run0 : Option (Grid 11) := box17503_15_gram2049_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2049_run0_eq : (box17503_15_gram2048_left.bind (run row17503Orientation.signs 8 0x4098907660729762923132402130429872969276728591844081923182a03240213042989276a28572859781938184a082a042a032a0a2859285328591849183954393814381408184a082a0a087a285918491839381408184a082a075a871a870a8a08787a175a154a14081a25153a851a870a8918487a384a1a381a0818031)) = box17503_15_gram2049_run0 := by decide +kernel

private def box17503_15_gram2049_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2049_run0.bind (run row17503Orientation.signs 8 0x4098907660729762923132402130429872969276728591844081923182a03240213042989276a28572859781938184a082a042a032a0a2859285328591849183954393814381408184a082a0a087a285918491839381408184a082a075a871a870a8a08787a175a154a14081a25153a8))).map Grid.toRows)
private def box17503_15_gram2049_run8 : Option (Grid 11) := box17503_15_gram2049_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2049_run8_eq : (box17503_15_gram2049_run0.bind (run row17503Orientation.signs 8 0x4098907660729762923132402130429872969276728591844081923182a03240213042989276a28572859781938184a082a042a032a0a2859285328591849183954393814381408184a082a0a087a285918491839381408184a082a075a871a870a8a08787a175a154a14081a25153a8)) = box17503_15_gram2049_run8 := by decide +kernel

private def box17503_15_gram2049_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2049_run8.bind (run row17503Orientation.signs 8 0x4098907660729762923132402130429872969276728591844081923182a03240213042989276a28572859781938184a082a042a032a0a2859285328591849183954393814381408184a082a0a087a285918491839381408184a082a075a871a8))).map Grid.toRows)
private def box17503_15_gram2049_run16 : Option (Grid 11) := box17503_15_gram2049_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2049_run16_eq : (box17503_15_gram2049_run8.bind (run row17503Orientation.signs 8 0x4098907660729762923132402130429872969276728591844081923182a03240213042989276a28572859781938184a082a042a032a0a2859285328591849183954393814381408184a082a0a087a285918491839381408184a082a075a871a8)) = box17503_15_gram2049_run16 := by decide +kernel

private def box17503_15_gram2049_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2049_run16.bind (run row17503Orientation.signs 8 0x4098907660729762923132402130429872969276728591844081923182a03240213042989276a28572859781938184a082a042a032a0a2859285328591849183954393814381408184a082a0a087a285))).map Grid.toRows)
private def box17503_15_gram2049_run24 : Option (Grid 11) := box17503_15_gram2049_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2049_run24_eq : (box17503_15_gram2049_run16.bind (run row17503Orientation.signs 8 0x4098907660729762923132402130429872969276728591844081923182a03240213042989276a28572859781938184a082a042a032a0a2859285328591849183954393814381408184a082a0a087a285)) = box17503_15_gram2049_run24 := by decide +kernel

private def box17503_15_gram2049_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2049_run24.bind (run row17503Orientation.signs 8 0x4098907660729762923132402130429872969276728591844081923182a03240213042989276a28572859781938184a082a042a032a0a2859285328591849183))).map Grid.toRows)
private def box17503_15_gram2049_run32 : Option (Grid 11) := box17503_15_gram2049_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2049_run32_eq : (box17503_15_gram2049_run24.bind (run row17503Orientation.signs 8 0x4098907660729762923132402130429872969276728591844081923182a03240213042989276a28572859781938184a082a042a032a0a2859285328591849183)) = box17503_15_gram2049_run32 := by decide +kernel

private def box17503_15_gram2049_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2049_run32.bind (run row17503Orientation.signs 8 0x4098907660729762923132402130429872969276728591844081923182a03240213042989276a28572859781938184a0))).map Grid.toRows)
private def box17503_15_gram2049_run40 : Option (Grid 11) := box17503_15_gram2049_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2049_run40_eq : (box17503_15_gram2049_run32.bind (run row17503Orientation.signs 8 0x4098907660729762923132402130429872969276728591844081923182a03240213042989276a28572859781938184a0)) = box17503_15_gram2049_run40 := by decide +kernel

private def box17503_15_gram2049_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2049_run40.bind (run row17503Orientation.signs 8 0x4098907660729762923132402130429872969276728591844081923182a03240))).map Grid.toRows)
private def box17503_15_gram2049_run48 : Option (Grid 11) := box17503_15_gram2049_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2049_run48_eq : (box17503_15_gram2049_run40.bind (run row17503Orientation.signs 8 0x4098907660729762923132402130429872969276728591844081923182a03240)) = box17503_15_gram2049_run48 := by decide +kernel

private def box17503_15_gram2049_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2049_run48.bind (run row17503Orientation.signs 8 0x40989076607297629231324021304298))).map Grid.toRows)
private def box17503_15_gram2049_run56 : Option (Grid 11) := box17503_15_gram2049_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2049_run56_eq : (box17503_15_gram2049_run48.bind (run row17503Orientation.signs 8 0x40989076607297629231324021304298)) = box17503_15_gram2049_run56 := by decide +kernel

private theorem box17503_15_gram2049_run : box17503_15_gram2048_left.bind (run row17503Orientation.signs 64 0x4098907660729762923132402130429872969276728591844081923182a03240213042989276a28572859781938184a082a042a032a0a2859285328591849183954393814381408184a082a0a087a285918491839381408184a082a075a871a870a8a08787a175a154a14081a25153a851a870a8918487a384a1a381a0818031) = box17503_15_gram2049_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0x4098907660729762923132402130429872969276728591844081923182a03240213042989276a28572859781938184a082a042a032a0a2859285328591849183954393814381408184a082a0a087a285918491839381408184a082a075a871a870a8a08787a175a154a14081a25153a851a870a8918487a384a1a381a0818031 box17503_15_gram2049_run0_eq (run_from_eq row17503Orientation.signs 8 48 0x4098907660729762923132402130429872969276728591844081923182a03240213042989276a28572859781938184a082a042a032a0a2859285328591849183954393814381408184a082a0a087a285918491839381408184a082a075a871a870a8a08787a175a154a14081a25153a8 box17503_15_gram2049_run8_eq (run_from_eq row17503Orientation.signs 8 40 0x4098907660729762923132402130429872969276728591844081923182a03240213042989276a28572859781938184a082a042a032a0a2859285328591849183954393814381408184a082a0a087a285918491839381408184a082a075a871a8 box17503_15_gram2049_run16_eq (run_from_eq row17503Orientation.signs 8 32 0x4098907660729762923132402130429872969276728591844081923182a03240213042989276a28572859781938184a082a042a032a0a2859285328591849183954393814381408184a082a0a087a285 box17503_15_gram2049_run24_eq (run_from_eq row17503Orientation.signs 8 24 0x4098907660729762923132402130429872969276728591844081923182a03240213042989276a28572859781938184a082a042a032a0a2859285328591849183 box17503_15_gram2049_run32_eq (run_from_eq row17503Orientation.signs 8 16 0x4098907660729762923132402130429872969276728591844081923182a03240213042989276a28572859781938184a0 box17503_15_gram2049_run40_eq (run_from_eq row17503Orientation.signs 8 8 0x4098907660729762923132402130429872969276728591844081923182a03240 box17503_15_gram2049_run48_eq (box17503_15_gram2049_run56_eq)))))))

def box17503_15_gram2049 : Tree 11 := .close 64 0x4098907660729762923132402130429872969276728591844081923182a03240213042989276a28572859781938184a082a042a032a0a2859285328591849183954393814381408184a082a0a087a285918491839381408184a082a075a871a870a8a08787a175a154a14081a25153a851a870a8918487a384a1a381a0818031
private theorem box17503_15_gram2049_checked : box17503_15_gram2049.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2048_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2049_run (by decide +kernel)

private def box17503_15_gram2050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2048_right.bind (run row17503Orientation.signs 5 0x51a887a3a38193818031))).map Grid.toRows)
private def box17503_15_gram2050_run0 : Option (Grid 11) := box17503_15_gram2050_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2050_run0_eq : (box17503_15_gram2048_right.bind (run row17503Orientation.signs 5 0x51a887a3a38193818031)) = box17503_15_gram2050_run0 := by decide +kernel

private theorem box17503_15_gram2050_run : box17503_15_gram2048_right.bind (run row17503Orientation.signs 5 0x51a887a3a38193818031) = box17503_15_gram2050_run0 :=
  box17503_15_gram2050_run0_eq

private def box17503_15_gram2050_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2050_run0 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram2050_left : Option (Grid 11) := box17503_15_gram2050_leftRows.map Grid.ofRows
private theorem box17503_15_gram2050_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2050_run0 0 0 1 10 (121284412105608) false = box17503_15_gram2050_left := by decide +kernel

private def box17503_15_gram2050_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2050_run0 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram2050_right : Option (Grid 11) := box17503_15_gram2050_rightRows.map Grid.ofRows
private theorem box17503_15_gram2050_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2050_run0 0 0 1 10 (121284412105608) true = box17503_15_gram2050_right := by decide +kernel

private def box17503_15_gram2051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2050_left.bind (run row17503Orientation.signs 8 0x40989276a2857285906297a182a0a9809276a2859285728560729062978182a072969276a285928572853285918395436072978182a093a87296a28592857285a94182a0a28591839543978182a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a09381a251213050a8a08790843254918375a154a140a1938143814251903153a871a851a870a8918487a184a154a1a381a081))).map Grid.toRows)
private def box17503_15_gram2051_run0 : Option (Grid 11) := box17503_15_gram2051_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2051_run0_eq : (box17503_15_gram2050_left.bind (run row17503Orientation.signs 8 0x40989276a2857285906297a182a0a9809276a2859285728560729062978182a072969276a285928572853285918395436072978182a093a87296a28592857285a94182a0a28591839543978182a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a09381a251213050a8a08790843254918375a154a140a1938143814251903153a871a851a870a8918487a184a154a1a381a081)) = box17503_15_gram2051_run0 := by decide +kernel

private def box17503_15_gram2051_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2051_run0.bind (run row17503Orientation.signs 8 0x40989276a2857285906297a182a0a9809276a2859285728560729062978182a072969276a285928572853285918395436072978182a093a87296a28592857285a94182a0a28591839543978182a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a09381a251213050a8a08790843254918375a154a140a1938143814251903153a871a8))).map Grid.toRows)
private def box17503_15_gram2051_run8 : Option (Grid 11) := box17503_15_gram2051_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2051_run8_eq : (box17503_15_gram2051_run0.bind (run row17503Orientation.signs 8 0x40989276a2857285906297a182a0a9809276a2859285728560729062978182a072969276a285928572853285918395436072978182a093a87296a28592857285a94182a0a28591839543978182a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a09381a251213050a8a08790843254918375a154a140a1938143814251903153a871a8)) = box17503_15_gram2051_run8 := by decide +kernel

private def box17503_15_gram2051_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2051_run8.bind (run row17503Orientation.signs 8 0x40989276a2857285906297a182a0a9809276a2859285728560729062978182a072969276a285928572853285918395436072978182a093a87296a28592857285a94182a0a28591839543978182a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a09381a251213050a8a08790843254918375a1))).map Grid.toRows)
private def box17503_15_gram2051_run16 : Option (Grid 11) := box17503_15_gram2051_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2051_run16_eq : (box17503_15_gram2051_run8.bind (run row17503Orientation.signs 8 0x40989276a2857285906297a182a0a9809276a2859285728560729062978182a072969276a285928572853285918395436072978182a093a87296a28592857285a94182a0a28591839543978182a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a09381a251213050a8a08790843254918375a1)) = box17503_15_gram2051_run16 := by decide +kernel

private def box17503_15_gram2051_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2051_run16.bind (run row17503Orientation.signs 8 0x40989276a2857285906297a182a0a9809276a2859285728560729062978182a072969276a285928572853285918395436072978182a093a87296a28592857285a94182a0a28591839543978182a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a09381))).map Grid.toRows)
private def box17503_15_gram2051_run24 : Option (Grid 11) := box17503_15_gram2051_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2051_run24_eq : (box17503_15_gram2051_run16.bind (run row17503Orientation.signs 8 0x40989276a2857285906297a182a0a9809276a2859285728560729062978182a072969276a285928572853285918395436072978182a093a87296a28592857285a94182a0a28591839543978182a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a09381)) = box17503_15_gram2051_run24 := by decide +kernel

private def box17503_15_gram2051_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2051_run24.bind (run row17503Orientation.signs 8 0x40989276a2857285906297a182a0a9809276a2859285728560729062978182a072969276a285928572853285918395436072978182a093a87296a28592857285a94182a0a28591839543978182a093a8a285a94182a0a285918382a0))).map Grid.toRows)
private def box17503_15_gram2051_run32 : Option (Grid 11) := box17503_15_gram2051_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2051_run32_eq : (box17503_15_gram2051_run24.bind (run row17503Orientation.signs 8 0x40989276a2857285906297a182a0a9809276a2859285728560729062978182a072969276a285928572853285918395436072978182a093a87296a28592857285a94182a0a28591839543978182a093a8a285a94182a0a285918382a0)) = box17503_15_gram2051_run32 := by decide +kernel

private def box17503_15_gram2051_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2051_run32.bind (run row17503Orientation.signs 8 0x40989276a2857285906297a182a0a9809276a2859285728560729062978182a072969276a285928572853285918395436072978182a093a87296a28592857285a94182a0a285918395439781))).map Grid.toRows)
private def box17503_15_gram2051_run40 : Option (Grid 11) := box17503_15_gram2051_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2051_run40_eq : (box17503_15_gram2051_run32.bind (run row17503Orientation.signs 8 0x40989276a2857285906297a182a0a9809276a2859285728560729062978182a072969276a285928572853285918395436072978182a093a87296a28592857285a94182a0a285918395439781)) = box17503_15_gram2051_run40 := by decide +kernel

private def box17503_15_gram2051_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2051_run40.bind (run row17503Orientation.signs 8 0x40989276a2857285906297a182a0a9809276a2859285728560729062978182a072969276a285928572853285918395436072978182a093a87296a285))).map Grid.toRows)
private def box17503_15_gram2051_run48 : Option (Grid 11) := box17503_15_gram2051_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2051_run48_eq : (box17503_15_gram2051_run40.bind (run row17503Orientation.signs 8 0x40989276a2857285906297a182a0a9809276a2859285728560729062978182a072969276a285928572853285918395436072978182a093a87296a285)) = box17503_15_gram2051_run48 := by decide +kernel

private def box17503_15_gram2051_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2051_run48.bind (run row17503Orientation.signs 8 0x40989276a2857285906297a182a0a9809276a2859285728560729062978182a072969276a285928572853285))).map Grid.toRows)
private def box17503_15_gram2051_run56 : Option (Grid 11) := box17503_15_gram2051_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2051_run56_eq : (box17503_15_gram2051_run48.bind (run row17503Orientation.signs 8 0x40989276a2857285906297a182a0a9809276a2859285728560729062978182a072969276a285928572853285)) = box17503_15_gram2051_run56 := by decide +kernel

private def box17503_15_gram2051_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2051_run56.bind (run row17503Orientation.signs 8 0x40989276a2857285906297a182a0a9809276a2859285728560729062))).map Grid.toRows)
private def box17503_15_gram2051_run64 : Option (Grid 11) := box17503_15_gram2051_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2051_run64_eq : (box17503_15_gram2051_run56.bind (run row17503Orientation.signs 8 0x40989276a2857285906297a182a0a9809276a2859285728560729062)) = box17503_15_gram2051_run64 := by decide +kernel

private def box17503_15_gram2051_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2051_run64.bind (run row17503Orientation.signs 6 0x40989276a2857285906297a1))).map Grid.toRows)
private def box17503_15_gram2051_run72 : Option (Grid 11) := box17503_15_gram2051_run72Rows.map Grid.ofRows
private theorem box17503_15_gram2051_run72_eq : (box17503_15_gram2051_run64.bind (run row17503Orientation.signs 6 0x40989276a2857285906297a1)) = box17503_15_gram2051_run72 := by decide +kernel

private theorem box17503_15_gram2051_run : box17503_15_gram2050_left.bind (run row17503Orientation.signs 78 0x40989276a2857285906297a182a0a9809276a2859285728560729062978182a072969276a285928572853285918395436072978182a093a87296a28592857285a94182a0a28591839543978182a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a09381a251213050a8a08790843254918375a154a140a1938143814251903153a871a851a870a8918487a184a154a1a381a081) = box17503_15_gram2051_run72 :=
  run_from_eq row17503Orientation.signs 8 70 0x40989276a2857285906297a182a0a9809276a2859285728560729062978182a072969276a285928572853285918395436072978182a093a87296a28592857285a94182a0a28591839543978182a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a09381a251213050a8a08790843254918375a154a140a1938143814251903153a871a851a870a8918487a184a154a1a381a081 box17503_15_gram2051_run0_eq (run_from_eq row17503Orientation.signs 8 62 0x40989276a2857285906297a182a0a9809276a2859285728560729062978182a072969276a285928572853285918395436072978182a093a87296a28592857285a94182a0a28591839543978182a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a09381a251213050a8a08790843254918375a154a140a1938143814251903153a871a8 box17503_15_gram2051_run8_eq (run_from_eq row17503Orientation.signs 8 54 0x40989276a2857285906297a182a0a9809276a2859285728560729062978182a072969276a285928572853285918395436072978182a093a87296a28592857285a94182a0a28591839543978182a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a09381a251213050a8a08790843254918375a1 box17503_15_gram2051_run16_eq (run_from_eq row17503Orientation.signs 8 46 0x40989276a2857285906297a182a0a9809276a2859285728560729062978182a072969276a285928572853285918395436072978182a093a87296a28592857285a94182a0a28591839543978182a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a09381 box17503_15_gram2051_run24_eq (run_from_eq row17503Orientation.signs 8 38 0x40989276a2857285906297a182a0a9809276a2859285728560729062978182a072969276a285928572853285918395436072978182a093a87296a28592857285a94182a0a28591839543978182a093a8a285a94182a0a285918382a0 box17503_15_gram2051_run32_eq (run_from_eq row17503Orientation.signs 8 30 0x40989276a2857285906297a182a0a9809276a2859285728560729062978182a072969276a285928572853285918395436072978182a093a87296a28592857285a94182a0a285918395439781 box17503_15_gram2051_run40_eq (run_from_eq row17503Orientation.signs 8 22 0x40989276a2857285906297a182a0a9809276a2859285728560729062978182a072969276a285928572853285918395436072978182a093a87296a285 box17503_15_gram2051_run48_eq (run_from_eq row17503Orientation.signs 8 14 0x40989276a2857285906297a182a0a9809276a2859285728560729062978182a072969276a285928572853285 box17503_15_gram2051_run56_eq (run_from_eq row17503Orientation.signs 8 6 0x40989276a2857285906297a182a0a9809276a2859285728560729062 box17503_15_gram2051_run64_eq (box17503_15_gram2051_run72_eq)))))))))

private def box17503_15_gram2051_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2051_run72 0 0 8 10 (-35333929003348) false).map Grid.toRows)
private def box17503_15_gram2051_left : Option (Grid 11) := box17503_15_gram2051_leftRows.map Grid.ofRows
private theorem box17503_15_gram2051_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2051_run72 0 0 8 10 (-35333929003348) false = box17503_15_gram2051_left := by decide +kernel

private def box17503_15_gram2051_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2051_run72 0 0 8 10 (-35333929003348) true).map Grid.toRows)
private def box17503_15_gram2051_right : Option (Grid 11) := box17503_15_gram2051_rightRows.map Grid.ofRows
private theorem box17503_15_gram2051_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2051_run72 0 0 8 10 (-35333929003348) true = box17503_15_gram2051_right := by decide +kernel

private def box17503_15_gram2052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2051_left.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a0418490a9809580a94095402130))).map Grid.toRows)
private def box17503_15_gram2052_run0 : Option (Grid 11) := box17503_15_gram2052_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2052_run0_eq : (box17503_15_gram2051_left.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a0418490a9809580a94095402130)) = box17503_15_gram2052_run0 := by decide +kernel

private def box17503_15_gram2052_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2052_run0.bind (run row17503Orientation.signs 4 0x8094905292a150a1))).map Grid.toRows)
private def box17503_15_gram2052_run8 : Option (Grid 11) := box17503_15_gram2052_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2052_run8_eq : (box17503_15_gram2052_run0.bind (run row17503Orientation.signs 4 0x8094905292a150a1)) = box17503_15_gram2052_run8 := by decide +kernel

private theorem box17503_15_gram2052_run : box17503_15_gram2051_left.bind (run row17503Orientation.signs 12 0x8094905292a150a140a1a0418490a9809580a94095402130) = box17503_15_gram2052_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x8094905292a150a140a1a0418490a9809580a94095402130 box17503_15_gram2052_run0_eq (box17503_15_gram2052_run8_eq)

def box17503_15_gram2052 : Tree 11 := .close 12 0x8094905292a150a140a1a0418490a9809580a94095402130
private theorem box17503_15_gram2052_checked : box17503_15_gram2052.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2051_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2052_run (by decide +kernel)

private def box17503_15_gram2053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2051_right.bind (run row17503Orientation.signs 8 0x8094905250a140a1a081a04192a084909580a9409540))).map Grid.toRows)
private def box17503_15_gram2053_run0 : Option (Grid 11) := box17503_15_gram2053_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2053_run0_eq : (box17503_15_gram2051_right.bind (run row17503Orientation.signs 8 0x8094905250a140a1a081a04192a084909580a9409540)) = box17503_15_gram2053_run0 := by decide +kernel

private def box17503_15_gram2053_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2053_run0.bind (run row17503Orientation.signs 3 0x8094905250a1))).map Grid.toRows)
private def box17503_15_gram2053_run8 : Option (Grid 11) := box17503_15_gram2053_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2053_run8_eq : (box17503_15_gram2053_run0.bind (run row17503Orientation.signs 3 0x8094905250a1)) = box17503_15_gram2053_run8 := by decide +kernel

private theorem box17503_15_gram2053_run : box17503_15_gram2051_right.bind (run row17503Orientation.signs 11 0x8094905250a140a1a081a04192a084909580a9409540) = box17503_15_gram2053_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x8094905250a140a1a081a04192a084909580a9409540 box17503_15_gram2053_run0_eq (box17503_15_gram2053_run8_eq)

def box17503_15_gram2053 : Tree 11 := .close 11 0x8094905250a140a1a081a04192a084909580a9409540
private theorem box17503_15_gram2053_checked : box17503_15_gram2053.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2051_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2053_run (by decide +kernel)

def box17503_15_gram2051 : Tree 11 := .split 78 0x40989276a2857285906297a182a0a9809276a2859285728560729062978182a072969276a285928572853285918395436072978182a093a87296a28592857285a94182a0a28591839543978182a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a09381a251213050a8a08790843254918375a154a140a1938143814251903153a871a851a870a8918487a184a154a1a381a081 8 10 (-35333929003348) box17503_15_gram2052 box17503_15_gram2053
private theorem box17503_15_gram2051_checked : box17503_15_gram2051.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2050_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2051_run box17503_15_gram2051_left_eq box17503_15_gram2051_right_eq box17503_15_gram2052_checked box17503_15_gram2053_checked

private def box17503_15_gram2054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2050_right.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a0a28582a09381a25151a8918484a1a381a081))).map Grid.toRows)
private def box17503_15_gram2054_run0 : Option (Grid 11) := box17503_15_gram2054_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2054_run0_eq : (box17503_15_gram2050_right.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a0a28582a09381a25151a8918484a1a381a081)) = box17503_15_gram2054_run0 := by decide +kernel

private def box17503_15_gram2054_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2054_run0.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a0a285))).map Grid.toRows)
private def box17503_15_gram2054_run8 : Option (Grid 11) := box17503_15_gram2054_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2054_run8_eq : (box17503_15_gram2054_run0.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a0a285)) = box17503_15_gram2054_run8 := by decide +kernel

private def box17503_15_gram2054_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2054_run8.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a285))).map Grid.toRows)
private def box17503_15_gram2054_run16 : Option (Grid 11) := box17503_15_gram2054_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2054_run16_eq : (box17503_15_gram2054_run8.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a285)) = box17503_15_gram2054_run16 := by decide +kernel

private def box17503_15_gram2054_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2054_run16.bind (run row17503Orientation.signs 4 0xa285918382a093a8))).map Grid.toRows)
private def box17503_15_gram2054_run24 : Option (Grid 11) := box17503_15_gram2054_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2054_run24_eq : (box17503_15_gram2054_run16.bind (run row17503Orientation.signs 4 0xa285918382a093a8)) = box17503_15_gram2054_run24 := by decide +kernel

private theorem box17503_15_gram2054_run : box17503_15_gram2050_right.bind (run row17503Orientation.signs 28 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a0a28582a09381a25151a8918484a1a381a081) = box17503_15_gram2054_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a0a28582a09381a25151a8918484a1a381a081 box17503_15_gram2054_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a0a285 box17503_15_gram2054_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa285918382a093a8a285a94182a0a285918382a093a8a285 box17503_15_gram2054_run16_eq (box17503_15_gram2054_run24_eq)))

private def box17503_15_gram2054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2054_run24 0 0 8 10 (-35333929003348) false).map Grid.toRows)
private def box17503_15_gram2054_left : Option (Grid 11) := box17503_15_gram2054_leftRows.map Grid.ofRows
private theorem box17503_15_gram2054_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2054_run24 0 0 8 10 (-35333929003348) false = box17503_15_gram2054_left := by decide +kernel

private def box17503_15_gram2054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2054_run24 0 0 8 10 (-35333929003348) true).map Grid.toRows)
private def box17503_15_gram2054_right : Option (Grid 11) := box17503_15_gram2054_rightRows.map Grid.ofRows
private theorem box17503_15_gram2054_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2054_run24 0 0 8 10 (-35333929003348) true = box17503_15_gram2054_right := by decide +kernel

private def box17503_15_gram2055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2054_left.bind (run row17503Orientation.signs 8 0x504250a140a1a041409842939052324093a842989285954354a14381a94182a042a095a893a853a851a850a8a285918484a140a1a381a081a94182a0))).map Grid.toRows)
private def box17503_15_gram2055_run0 : Option (Grid 11) := box17503_15_gram2055_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2055_run0_eq : (box17503_15_gram2054_left.bind (run row17503Orientation.signs 8 0x504250a140a1a041409842939052324093a842989285954354a14381a94182a042a095a893a853a851a850a8a285918484a140a1a381a081a94182a0)) = box17503_15_gram2055_run0 := by decide +kernel

private def box17503_15_gram2055_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2055_run0.bind (run row17503Orientation.signs 8 0x504250a140a1a041409842939052324093a842989285954354a14381a94182a042a095a893a853a851a850a8))).map Grid.toRows)
private def box17503_15_gram2055_run8 : Option (Grid 11) := box17503_15_gram2055_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2055_run8_eq : (box17503_15_gram2055_run0.bind (run row17503Orientation.signs 8 0x504250a140a1a041409842939052324093a842989285954354a14381a94182a042a095a893a853a851a850a8)) = box17503_15_gram2055_run8 := by decide +kernel

private def box17503_15_gram2055_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2055_run8.bind (run row17503Orientation.signs 8 0x504250a140a1a041409842939052324093a842989285954354a14381))).map Grid.toRows)
private def box17503_15_gram2055_run16 : Option (Grid 11) := box17503_15_gram2055_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2055_run16_eq : (box17503_15_gram2055_run8.bind (run row17503Orientation.signs 8 0x504250a140a1a041409842939052324093a842989285954354a14381)) = box17503_15_gram2055_run16 := by decide +kernel

private def box17503_15_gram2055_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2055_run16.bind (run row17503Orientation.signs 6 0x504250a140a1a04140984293))).map Grid.toRows)
private def box17503_15_gram2055_run24 : Option (Grid 11) := box17503_15_gram2055_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2055_run24_eq : (box17503_15_gram2055_run16.bind (run row17503Orientation.signs 6 0x504250a140a1a04140984293)) = box17503_15_gram2055_run24 := by decide +kernel

private theorem box17503_15_gram2055_run : box17503_15_gram2054_left.bind (run row17503Orientation.signs 30 0x504250a140a1a041409842939052324093a842989285954354a14381a94182a042a095a893a853a851a850a8a285918484a140a1a381a081a94182a0) = box17503_15_gram2055_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x504250a140a1a041409842939052324093a842989285954354a14381a94182a042a095a893a853a851a850a8a285918484a140a1a381a081a94182a0 box17503_15_gram2055_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x504250a140a1a041409842939052324093a842989285954354a14381a94182a042a095a893a853a851a850a8 box17503_15_gram2055_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x504250a140a1a041409842939052324093a842989285954354a14381 box17503_15_gram2055_run16_eq (box17503_15_gram2055_run24_eq)))

def box17503_15_gram2055 : Tree 11 := .close 30 0x504250a140a1a041409842939052324093a842989285954354a14381a94182a042a095a893a853a851a850a8a285918484a140a1a381a081a94182a0
private theorem box17503_15_gram2055_checked : box17503_15_gram2055.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2054_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2055_run (by decide +kernel)

private def box17503_15_gram2056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2054_right.bind (run row17503Orientation.signs 8 0x409890766072976272514051213097a8729692853285954375a154a197814381a94182a053a851a870a850a8a285918487a184a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram2056_run0 : Option (Grid 11) := box17503_15_gram2056_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2056_run0_eq : (box17503_15_gram2054_right.bind (run row17503Orientation.signs 8 0x409890766072976272514051213097a8729692853285954375a154a197814381a94182a053a851a870a850a8a285918487a184a1a381a08182a0)) = box17503_15_gram2056_run0 := by decide +kernel

private def box17503_15_gram2056_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2056_run0.bind (run row17503Orientation.signs 8 0x409890766072976272514051213097a8729692853285954375a154a197814381a94182a053a851a870a8))).map Grid.toRows)
private def box17503_15_gram2056_run8 : Option (Grid 11) := box17503_15_gram2056_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2056_run8_eq : (box17503_15_gram2056_run0.bind (run row17503Orientation.signs 8 0x409890766072976272514051213097a8729692853285954375a154a197814381a94182a053a851a870a8)) = box17503_15_gram2056_run8 := by decide +kernel

private def box17503_15_gram2056_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2056_run8.bind (run row17503Orientation.signs 8 0x409890766072976272514051213097a8729692853285954375a1))).map Grid.toRows)
private def box17503_15_gram2056_run16 : Option (Grid 11) := box17503_15_gram2056_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2056_run16_eq : (box17503_15_gram2056_run8.bind (run row17503Orientation.signs 8 0x409890766072976272514051213097a8729692853285954375a1)) = box17503_15_gram2056_run16 := by decide +kernel

private def box17503_15_gram2056_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2056_run16.bind (run row17503Orientation.signs 5 0x40989076607297627251))).map Grid.toRows)
private def box17503_15_gram2056_run24 : Option (Grid 11) := box17503_15_gram2056_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2056_run24_eq : (box17503_15_gram2056_run16.bind (run row17503Orientation.signs 5 0x40989076607297627251)) = box17503_15_gram2056_run24 := by decide +kernel

private theorem box17503_15_gram2056_run : box17503_15_gram2054_right.bind (run row17503Orientation.signs 29 0x409890766072976272514051213097a8729692853285954375a154a197814381a94182a053a851a870a850a8a285918487a184a1a381a08182a0) = box17503_15_gram2056_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x409890766072976272514051213097a8729692853285954375a154a197814381a94182a053a851a870a850a8a285918487a184a1a381a08182a0 box17503_15_gram2056_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x409890766072976272514051213097a8729692853285954375a154a197814381a94182a053a851a870a8 box17503_15_gram2056_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x409890766072976272514051213097a8729692853285954375a1 box17503_15_gram2056_run16_eq (box17503_15_gram2056_run24_eq)))

def box17503_15_gram2056 : Tree 11 := .close 29 0x409890766072976272514051213097a8729692853285954375a154a197814381a94182a053a851a870a850a8a285918487a184a1a381a08182a0
private theorem box17503_15_gram2056_checked : box17503_15_gram2056.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2054_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2056_run (by decide +kernel)

def box17503_15_gram2054 : Tree 11 := .split 28 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a0a28582a09381a25151a8918484a1a381a081 8 10 (-35333929003348) box17503_15_gram2055 box17503_15_gram2056
private theorem box17503_15_gram2054_checked : box17503_15_gram2054.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2050_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2054_run box17503_15_gram2054_left_eq box17503_15_gram2054_right_eq box17503_15_gram2055_checked box17503_15_gram2056_checked

def box17503_15_gram2050 : Tree 11 := .split 5 0x51a887a3a38193818031 1 10 (121284412105608) box17503_15_gram2051 box17503_15_gram2054
private theorem box17503_15_gram2050_checked : box17503_15_gram2050.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2048_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2050_run box17503_15_gram2050_left_eq box17503_15_gram2050_right_eq box17503_15_gram2051_checked box17503_15_gram2054_checked

def box17503_15_gram2048 : Tree 11 := .split 1 0x9041 1 8 (165292165390749) box17503_15_gram2049 box17503_15_gram2050
private theorem box17503_15_gram2048_checked : box17503_15_gram2048.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2040_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2048_run box17503_15_gram2048_left_eq box17503_15_gram2048_right_eq box17503_15_gram2049_checked box17503_15_gram2050_checked

def box17503_15_gram2040 : Tree 11 := .split 2 0x51a440a1 8 10 (-41473249224938) box17503_15_gram2041 box17503_15_gram2048
private theorem box17503_15_gram2040_checked : box17503_15_gram2040.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2032_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2040_run box17503_15_gram2040_left_eq box17503_15_gram2040_right_eq box17503_15_gram2041_checked box17503_15_gram2048_checked

def box17503_15_gram2032 : Tree 11 := .split 1 0x8031 1 10 (115145091884018) box17503_15_gram2033 box17503_15_gram2040
theorem box17503_15_gram2032_checked : box17503_15_gram2032.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2031_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2032_run box17503_15_gram2032_left_eq box17503_15_gram2032_right_eq box17503_15_gram2033_checked box17503_15_gram2040_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
