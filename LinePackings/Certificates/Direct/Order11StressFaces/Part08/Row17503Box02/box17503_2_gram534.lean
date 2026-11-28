module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_2_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram488_right.bind (run row17503Orientation.signs 3 0x91a451a4a371))).map Grid.toRows)
private def box17503_2_gram534_run0 : Option (Grid 11) := box17503_2_gram534_run0Rows.map Grid.ofRows
private theorem box17503_2_gram534_run0_eq : (box17503_2_gram488_right.bind (run row17503Orientation.signs 3 0x91a451a4a371)) = box17503_2_gram534_run0 := by decide +kernel

private theorem box17503_2_gram534_run : box17503_2_gram488_right.bind (run row17503Orientation.signs 3 0x91a451a4a371) = box17503_2_gram534_run0 :=
  box17503_2_gram534_run0_eq

private def box17503_2_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram534_run0 0 0 8 10 (-118038431887948) false).map Grid.toRows)
private def box17503_2_gram534_left : Option (Grid 11) := box17503_2_gram534_leftRows.map Grid.ofRows
private theorem box17503_2_gram534_left_eq : splitChild? row17503Orientation.signs box17503_2_gram534_run0 0 0 8 10 (-118038431887948) false = box17503_2_gram534_left := by decide +kernel

private def box17503_2_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram534_run0 0 0 8 10 (-118038431887948) true).map Grid.toRows)
private def box17503_2_gram534_right : Option (Grid 11) := box17503_2_gram534_rightRows.map Grid.ofRows
private theorem box17503_2_gram534_right_eq : splitChild? row17503Orientation.signs box17503_2_gram534_run0 0 0 8 10 (-118038431887948) true = box17503_2_gram534_right := by decide +kernel

private def box17503_2_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram534_left.bind (run row17503Orientation.signs 2 0x91a8a285))).map Grid.toRows)
private def box17503_2_gram535_run0 : Option (Grid 11) := box17503_2_gram535_run0Rows.map Grid.ofRows
private theorem box17503_2_gram535_run0_eq : (box17503_2_gram534_left.bind (run row17503Orientation.signs 2 0x91a8a285)) = box17503_2_gram535_run0 := by decide +kernel

private theorem box17503_2_gram535_run : box17503_2_gram534_left.bind (run row17503Orientation.signs 2 0x91a8a285) = box17503_2_gram535_run0 :=
  box17503_2_gram535_run0_eq

private def box17503_2_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram535_run0 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram535_left : Option (Grid 11) := box17503_2_gram535_leftRows.map Grid.ofRows
private theorem box17503_2_gram535_left_eq : splitChild? row17503Orientation.signs box17503_2_gram535_run0 0 0 1 8 (170531361739392) false = box17503_2_gram535_left := by decide +kernel

private def box17503_2_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram535_run0 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram535_right : Option (Grid 11) := box17503_2_gram535_rightRows.map Grid.ofRows
private theorem box17503_2_gram535_right_eq : splitChild? row17503Orientation.signs box17503_2_gram535_run0 0 0 1 8 (170531361739392) true = box17503_2_gram535_right := by decide +kernel

private def box17503_2_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram535_left.bind (run row17503Orientation.signs 4 0x75a89381a0818031))).map Grid.toRows)
private def box17503_2_gram536_run0 : Option (Grid 11) := box17503_2_gram536_run0Rows.map Grid.ofRows
private theorem box17503_2_gram536_run0_eq : (box17503_2_gram535_left.bind (run row17503Orientation.signs 4 0x75a89381a0818031)) = box17503_2_gram536_run0 := by decide +kernel

private theorem box17503_2_gram536_run : box17503_2_gram535_left.bind (run row17503Orientation.signs 4 0x75a89381a0818031) = box17503_2_gram536_run0 :=
  box17503_2_gram536_run0_eq

private def box17503_2_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram536_run0 0 0 1 10 (130949914761344) false).map Grid.toRows)
private def box17503_2_gram536_left : Option (Grid 11) := box17503_2_gram536_leftRows.map Grid.ofRows
private theorem box17503_2_gram536_left_eq : splitChild? row17503Orientation.signs box17503_2_gram536_run0 0 0 1 10 (130949914761344) false = box17503_2_gram536_left := by decide +kernel

private def box17503_2_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram536_run0 0 0 1 10 (130949914761344) true).map Grid.toRows)
private def box17503_2_gram536_right : Option (Grid 11) := box17503_2_gram536_rightRows.map Grid.ofRows
private theorem box17503_2_gram536_right_eq : splitChild? row17503Orientation.signs box17503_2_gram536_run0 0 0 1 10 (130949914761344) true = box17503_2_gram536_right := by decide +kernel

private def box17503_2_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram536_left.bind (run row17503Orientation.signs 8 0x51989543504375a154a1438153a8519884a140a1))).map Grid.toRows)
private def box17503_2_gram537_run0 : Option (Grid 11) := box17503_2_gram537_run0Rows.map Grid.ofRows
private theorem box17503_2_gram537_run0_eq : (box17503_2_gram536_left.bind (run row17503Orientation.signs 8 0x51989543504375a154a1438153a8519884a140a1)) = box17503_2_gram537_run0 := by decide +kernel

private def box17503_2_gram537_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram537_run0.bind (run row17503Orientation.signs 2 0x51989543))).map Grid.toRows)
private def box17503_2_gram537_run8 : Option (Grid 11) := box17503_2_gram537_run8Rows.map Grid.ofRows
private theorem box17503_2_gram537_run8_eq : (box17503_2_gram537_run0.bind (run row17503Orientation.signs 2 0x51989543)) = box17503_2_gram537_run8 := by decide +kernel

private theorem box17503_2_gram537_run : box17503_2_gram536_left.bind (run row17503Orientation.signs 10 0x51989543504375a154a1438153a8519884a140a1) = box17503_2_gram537_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x51989543504375a154a1438153a8519884a140a1 box17503_2_gram537_run0_eq (box17503_2_gram537_run8_eq)

private def box17503_2_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram537_run8 0 0 8 10 (-130949914761346) false).map Grid.toRows)
private def box17503_2_gram537_left : Option (Grid 11) := box17503_2_gram537_leftRows.map Grid.ofRows
private theorem box17503_2_gram537_left_eq : splitChild? row17503Orientation.signs box17503_2_gram537_run8 0 0 8 10 (-130949914761346) false = box17503_2_gram537_left := by decide +kernel

private def box17503_2_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram537_run8 0 0 8 10 (-130949914761346) true).map Grid.toRows)
private def box17503_2_gram537_right : Option (Grid 11) := box17503_2_gram537_rightRows.map Grid.ofRows
private theorem box17503_2_gram537_right_eq : splitChild? row17503Orientation.signs box17503_2_gram537_run8 0 0 8 10 (-130949914761346) true = box17503_2_gram537_right := by decide +kernel

private def box17503_2_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram537_left.bind (run row17503Orientation.signs 8 0x312032a921a992767251519871a4954397a175a174a154a193814381a3717451a94153a891a851a8a285718387a184a1))).map Grid.toRows)
private def box17503_2_gram538_run0 : Option (Grid 11) := box17503_2_gram538_run0Rows.map Grid.ofRows
private theorem box17503_2_gram538_run0_eq : (box17503_2_gram537_left.bind (run row17503Orientation.signs 8 0x312032a921a992767251519871a4954397a175a174a154a193814381a3717451a94153a891a851a8a285718387a184a1)) = box17503_2_gram538_run0 := by decide +kernel

private def box17503_2_gram538_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram538_run0.bind (run row17503Orientation.signs 8 0x312032a921a992767251519871a4954397a175a174a154a193814381a3717451))).map Grid.toRows)
private def box17503_2_gram538_run8 : Option (Grid 11) := box17503_2_gram538_run8Rows.map Grid.ofRows
private theorem box17503_2_gram538_run8_eq : (box17503_2_gram538_run0.bind (run row17503Orientation.signs 8 0x312032a921a992767251519871a4954397a175a174a154a193814381a3717451)) = box17503_2_gram538_run8 := by decide +kernel

private def box17503_2_gram538_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram538_run8.bind (run row17503Orientation.signs 8 0x312032a921a992767251519871a49543))).map Grid.toRows)
private def box17503_2_gram538_run16 : Option (Grid 11) := box17503_2_gram538_run16Rows.map Grid.ofRows
private theorem box17503_2_gram538_run16_eq : (box17503_2_gram538_run8.bind (run row17503Orientation.signs 8 0x312032a921a992767251519871a49543)) = box17503_2_gram538_run16 := by decide +kernel

private theorem box17503_2_gram538_run : box17503_2_gram537_left.bind (run row17503Orientation.signs 24 0x312032a921a992767251519871a4954397a175a174a154a193814381a3717451a94153a891a851a8a285718387a184a1) = box17503_2_gram538_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x312032a921a992767251519871a4954397a175a174a154a193814381a3717451a94153a891a851a8a285718387a184a1 box17503_2_gram538_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x312032a921a992767251519871a4954397a175a174a154a193814381a3717451 box17503_2_gram538_run8_eq (box17503_2_gram538_run16_eq))

def box17503_2_gram538 : Tree 11 := .close 24 0x312032a921a992767251519871a4954397a175a174a154a193814381a3717451a94153a891a851a8a285718387a184a1
private theorem box17503_2_gram538_checked : box17503_2_gram538.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram537_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram538_run (by decide +kernel)

private def box17503_2_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram537_right.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a9927697a491a474a1a2517251a94191a85198a985718387a175a195a891a85198a98571a4954374a154a193817451a94153a891a851a850a854a1a381))).map Grid.toRows)
private def box17503_2_gram539_run0 : Option (Grid 11) := box17503_2_gram539_run0Rows.map Grid.ofRows
private theorem box17503_2_gram539_run0_eq : (box17503_2_gram537_right.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a9927697a491a474a1a2517251a94191a85198a985718387a175a195a891a85198a98571a4954374a154a193817451a94153a891a851a850a854a1a381)) = box17503_2_gram539_run0 := by decide +kernel

private def box17503_2_gram539_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram539_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a9927697a491a474a1a2517251a94191a85198a985718387a175a195a891a85198a98571a4954374a154a19381))).map Grid.toRows)
private def box17503_2_gram539_run8 : Option (Grid 11) := box17503_2_gram539_run8Rows.map Grid.ofRows
private theorem box17503_2_gram539_run8_eq : (box17503_2_gram539_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a9927697a491a474a1a2517251a94191a85198a985718387a175a195a891a85198a98571a4954374a154a19381)) = box17503_2_gram539_run8 := by decide +kernel

private def box17503_2_gram539_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram539_run8.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a9927697a491a474a1a2517251a94191a85198a985718387a175a195a8))).map Grid.toRows)
private def box17503_2_gram539_run16 : Option (Grid 11) := box17503_2_gram539_run16Rows.map Grid.ofRows
private theorem box17503_2_gram539_run16_eq : (box17503_2_gram539_run8.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a9927697a491a474a1a2517251a94191a85198a985718387a175a195a8)) = box17503_2_gram539_run16 := by decide +kernel

private def box17503_2_gram539_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram539_run16.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a9927697a491a474a1a2517251))).map Grid.toRows)
private def box17503_2_gram539_run24 : Option (Grid 11) := box17503_2_gram539_run24Rows.map Grid.ofRows
private theorem box17503_2_gram539_run24_eq : (box17503_2_gram539_run16.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a9927697a491a474a1a2517251)) = box17503_2_gram539_run24 := by decide +kernel

private def box17503_2_gram539_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram539_run24.bind (run row17503Orientation.signs 4 0xa52121305120a210))).map Grid.toRows)
private def box17503_2_gram539_run32 : Option (Grid 11) := box17503_2_gram539_run32Rows.map Grid.ofRows
private theorem box17503_2_gram539_run32_eq : (box17503_2_gram539_run24.bind (run row17503Orientation.signs 4 0xa52121305120a210)) = box17503_2_gram539_run32 := by decide +kernel

private theorem box17503_2_gram539_run : box17503_2_gram537_right.bind (run row17503Orientation.signs 36 0xa52121305120a210321021a9927697a491a474a1a2517251a94191a85198a985718387a175a195a891a85198a98571a4954374a154a193817451a94153a891a851a850a854a1a381) = box17503_2_gram539_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa52121305120a210321021a9927697a491a474a1a2517251a94191a85198a985718387a175a195a891a85198a98571a4954374a154a193817451a94153a891a851a850a854a1a381 box17503_2_gram539_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa52121305120a210321021a9927697a491a474a1a2517251a94191a85198a985718387a175a195a891a85198a98571a4954374a154a19381 box17503_2_gram539_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa52121305120a210321021a9927697a491a474a1a2517251a94191a85198a985718387a175a195a8 box17503_2_gram539_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa52121305120a210321021a9927697a491a474a1a2517251 box17503_2_gram539_run24_eq (box17503_2_gram539_run32_eq))))

def box17503_2_gram539 : Tree 11 := .close 36 0xa52121305120a210321021a9927697a491a474a1a2517251a94191a85198a985718387a175a195a891a85198a98571a4954374a154a193817451a94153a891a851a850a854a1a381
private theorem box17503_2_gram539_checked : box17503_2_gram539.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram537_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram539_run (by decide +kernel)

def box17503_2_gram537 : Tree 11 := .split 10 0x51989543504375a154a1438153a8519884a140a1 8 10 (-130949914761346) box17503_2_gram538 box17503_2_gram539
private theorem box17503_2_gram537_checked : box17503_2_gram537.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram536_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram537_run box17503_2_gram537_left_eq box17503_2_gram537_right_eq box17503_2_gram538_checked box17503_2_gram539_checked

private def box17503_2_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram536_right.bind (run row17503Orientation.signs 8 0x321032a992762176615297a1938165717251215050986194905275a164a995a850a8519895a3504354a192a14381a371a941903153a891a8519891a451a4718387a184a140a1))).map Grid.toRows)
private def box17503_2_gram540_run0 : Option (Grid 11) := box17503_2_gram540_run0Rows.map Grid.ofRows
private theorem box17503_2_gram540_run0_eq : (box17503_2_gram536_right.bind (run row17503Orientation.signs 8 0x321032a992762176615297a1938165717251215050986194905275a164a995a850a8519895a3504354a192a14381a371a941903153a891a8519891a451a4718387a184a140a1)) = box17503_2_gram540_run0 := by decide +kernel

private def box17503_2_gram540_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram540_run0.bind (run row17503Orientation.signs 8 0x321032a992762176615297a1938165717251215050986194905275a164a995a850a8519895a3504354a192a14381a371a941903153a8))).map Grid.toRows)
private def box17503_2_gram540_run8 : Option (Grid 11) := box17503_2_gram540_run8Rows.map Grid.ofRows
private theorem box17503_2_gram540_run8_eq : (box17503_2_gram540_run0.bind (run row17503Orientation.signs 8 0x321032a992762176615297a1938165717251215050986194905275a164a995a850a8519895a3504354a192a14381a371a941903153a8)) = box17503_2_gram540_run8 := by decide +kernel

private def box17503_2_gram540_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram540_run8.bind (run row17503Orientation.signs 8 0x321032a992762176615297a1938165717251215050986194905275a164a995a850a8519895a3))).map Grid.toRows)
private def box17503_2_gram540_run16 : Option (Grid 11) := box17503_2_gram540_run16Rows.map Grid.ofRows
private theorem box17503_2_gram540_run16_eq : (box17503_2_gram540_run8.bind (run row17503Orientation.signs 8 0x321032a992762176615297a1938165717251215050986194905275a164a995a850a8519895a3)) = box17503_2_gram540_run16 := by decide +kernel

private def box17503_2_gram540_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram540_run16.bind (run row17503Orientation.signs 8 0x321032a992762176615297a193816571725121505098))).map Grid.toRows)
private def box17503_2_gram540_run24 : Option (Grid 11) := box17503_2_gram540_run24Rows.map Grid.ofRows
private theorem box17503_2_gram540_run24_eq : (box17503_2_gram540_run16.bind (run row17503Orientation.signs 8 0x321032a992762176615297a193816571725121505098)) = box17503_2_gram540_run24 := by decide +kernel

private def box17503_2_gram540_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram540_run24.bind (run row17503Orientation.signs 3 0x321032a99276))).map Grid.toRows)
private def box17503_2_gram540_run32 : Option (Grid 11) := box17503_2_gram540_run32Rows.map Grid.ofRows
private theorem box17503_2_gram540_run32_eq : (box17503_2_gram540_run24.bind (run row17503Orientation.signs 3 0x321032a99276)) = box17503_2_gram540_run32 := by decide +kernel

private theorem box17503_2_gram540_run : box17503_2_gram536_right.bind (run row17503Orientation.signs 35 0x321032a992762176615297a1938165717251215050986194905275a164a995a850a8519895a3504354a192a14381a371a941903153a891a8519891a451a4718387a184a140a1) = box17503_2_gram540_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x321032a992762176615297a1938165717251215050986194905275a164a995a850a8519895a3504354a192a14381a371a941903153a891a8519891a451a4718387a184a140a1 box17503_2_gram540_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a992762176615297a1938165717251215050986194905275a164a995a850a8519895a3504354a192a14381a371a941903153a8 box17503_2_gram540_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a992762176615297a1938165717251215050986194905275a164a995a850a8519895a3 box17503_2_gram540_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a992762176615297a193816571725121505098 box17503_2_gram540_run24_eq (box17503_2_gram540_run32_eq))))

def box17503_2_gram540 : Tree 11 := .close 35 0x321032a992762176615297a1938165717251215050986194905275a164a995a850a8519895a3504354a192a14381a371a941903153a891a8519891a451a4718387a184a140a1
private theorem box17503_2_gram540_checked : box17503_2_gram540.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram536_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram540_run (by decide +kernel)

def box17503_2_gram536 : Tree 11 := .split 4 0x75a89381a0818031 1 10 (130949914761344) box17503_2_gram537 box17503_2_gram540
private theorem box17503_2_gram536_checked : box17503_2_gram536.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram535_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram536_run box17503_2_gram536_left_eq box17503_2_gram536_right_eq box17503_2_gram537_checked box17503_2_gram540_checked

private def box17503_2_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram535_right.bind (run row17503Orientation.signs 8 0x615454a3a3726172615232816571a27172614351a251725165212130321061a953a832a8519882a5619495a354a193814381a94121a0a310a21064a975a853a891a851a887a1a981a081))).map Grid.toRows)
private def box17503_2_gram541_run0 : Option (Grid 11) := box17503_2_gram541_run0Rows.map Grid.ofRows
private theorem box17503_2_gram541_run0_eq : (box17503_2_gram535_right.bind (run row17503Orientation.signs 8 0x615454a3a3726172615232816571a27172614351a251725165212130321061a953a832a8519882a5619495a354a193814381a94121a0a310a21064a975a853a891a851a887a1a981a081)) = box17503_2_gram541_run0 := by decide +kernel

private def box17503_2_gram541_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram541_run0.bind (run row17503Orientation.signs 8 0x615454a3a3726172615232816571a27172614351a251725165212130321061a953a832a8519882a5619495a354a193814381a94121a0a310a210))).map Grid.toRows)
private def box17503_2_gram541_run8 : Option (Grid 11) := box17503_2_gram541_run8Rows.map Grid.ofRows
private theorem box17503_2_gram541_run8_eq : (box17503_2_gram541_run0.bind (run row17503Orientation.signs 8 0x615454a3a3726172615232816571a27172614351a251725165212130321061a953a832a8519882a5619495a354a193814381a94121a0a310a210)) = box17503_2_gram541_run8 := by decide +kernel

private def box17503_2_gram541_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram541_run8.bind (run row17503Orientation.signs 8 0x615454a3a3726172615232816571a27172614351a251725165212130321061a953a832a8519882a56194))).map Grid.toRows)
private def box17503_2_gram541_run16 : Option (Grid 11) := box17503_2_gram541_run16Rows.map Grid.ofRows
private theorem box17503_2_gram541_run16_eq : (box17503_2_gram541_run8.bind (run row17503Orientation.signs 8 0x615454a3a3726172615232816571a27172614351a251725165212130321061a953a832a8519882a56194)) = box17503_2_gram541_run16 := by decide +kernel

private def box17503_2_gram541_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram541_run16.bind (run row17503Orientation.signs 8 0x615454a3a3726172615232816571a27172614351a25172516521))).map Grid.toRows)
private def box17503_2_gram541_run24 : Option (Grid 11) := box17503_2_gram541_run24Rows.map Grid.ofRows
private theorem box17503_2_gram541_run24_eq : (box17503_2_gram541_run16.bind (run row17503Orientation.signs 8 0x615454a3a3726172615232816571a27172614351a25172516521)) = box17503_2_gram541_run24 := by decide +kernel

private def box17503_2_gram541_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram541_run24.bind (run row17503Orientation.signs 5 0x615454a3a37261726152))).map Grid.toRows)
private def box17503_2_gram541_run32 : Option (Grid 11) := box17503_2_gram541_run32Rows.map Grid.ofRows
private theorem box17503_2_gram541_run32_eq : (box17503_2_gram541_run24.bind (run row17503Orientation.signs 5 0x615454a3a37261726152)) = box17503_2_gram541_run32 := by decide +kernel

private theorem box17503_2_gram541_run : box17503_2_gram535_right.bind (run row17503Orientation.signs 37 0x615454a3a3726172615232816571a27172614351a251725165212130321061a953a832a8519882a5619495a354a193814381a94121a0a310a21064a975a853a891a851a887a1a981a081) = box17503_2_gram541_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x615454a3a3726172615232816571a27172614351a251725165212130321061a953a832a8519882a5619495a354a193814381a94121a0a310a21064a975a853a891a851a887a1a981a081 box17503_2_gram541_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x615454a3a3726172615232816571a27172614351a251725165212130321061a953a832a8519882a5619495a354a193814381a94121a0a310a210 box17503_2_gram541_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x615454a3a3726172615232816571a27172614351a251725165212130321061a953a832a8519882a56194 box17503_2_gram541_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x615454a3a3726172615232816571a27172614351a25172516521 box17503_2_gram541_run24_eq (box17503_2_gram541_run32_eq))))

def box17503_2_gram541 : Tree 11 := .close 37 0x615454a3a3726172615232816571a27172614351a251725165212130321061a953a832a8519882a5619495a354a193814381a94121a0a310a21064a975a853a891a851a887a1a981a081
private theorem box17503_2_gram541_checked : box17503_2_gram541.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram535_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram541_run (by decide +kernel)

def box17503_2_gram535 : Tree 11 := .split 2 0x91a8a285 1 8 (170531361739392) box17503_2_gram536 box17503_2_gram541
private theorem box17503_2_gram535_checked : box17503_2_gram535.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram534_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram535_run box17503_2_gram535_left_eq box17503_2_gram535_right_eq box17503_2_gram536_checked box17503_2_gram541_checked

private def box17503_2_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram534_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_2_gram542_run0 : Option (Grid 11) := box17503_2_gram542_run0Rows.map Grid.ofRows
private theorem box17503_2_gram542_run0_eq : (box17503_2_gram534_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_2_gram542_run0 := by decide +kernel

private theorem box17503_2_gram542_run : box17503_2_gram534_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_2_gram542_run0 :=
  box17503_2_gram542_run0_eq

private def box17503_2_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram542_run0 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram542_left : Option (Grid 11) := box17503_2_gram542_leftRows.map Grid.ofRows
private theorem box17503_2_gram542_left_eq : splitChild? row17503Orientation.signs box17503_2_gram542_run0 0 0 1 8 (170531361739392) false = box17503_2_gram542_left := by decide +kernel

private def box17503_2_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram542_run0 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram542_right : Option (Grid 11) := box17503_2_gram542_rightRows.map Grid.ofRows
private theorem box17503_2_gram542_right_eq : splitChild? row17503Orientation.signs box17503_2_gram542_run0 0 0 1 8 (170531361739392) true = box17503_2_gram542_right := by decide +kernel

private def box17503_2_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram542_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_2_gram543_run0 : Option (Grid 11) := box17503_2_gram543_run0Rows.map Grid.ofRows
private theorem box17503_2_gram543_run0_eq : (box17503_2_gram542_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_2_gram543_run0 := by decide +kernel

private theorem box17503_2_gram543_run : box17503_2_gram542_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_2_gram543_run0 :=
  box17503_2_gram543_run0_eq

private def box17503_2_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram543_run0 0 0 1 10 (130949914761344) false).map Grid.toRows)
private def box17503_2_gram543_left : Option (Grid 11) := box17503_2_gram543_leftRows.map Grid.ofRows
private theorem box17503_2_gram543_left_eq : splitChild? row17503Orientation.signs box17503_2_gram543_run0 0 0 1 10 (130949914761344) false = box17503_2_gram543_left := by decide +kernel

private def box17503_2_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram543_run0 0 0 1 10 (130949914761344) true).map Grid.toRows)
private def box17503_2_gram543_right : Option (Grid 11) := box17503_2_gram543_rightRows.map Grid.ofRows
private theorem box17503_2_gram543_right_eq : splitChild? row17503Orientation.signs box17503_2_gram543_run0 0 0 1 10 (130949914761344) true = box17503_2_gram543_right := by decide +kernel

private def box17503_2_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram543_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_2_gram544_run0 : Option (Grid 11) := box17503_2_gram544_run0Rows.map Grid.ofRows
private theorem box17503_2_gram544_run0_eq : (box17503_2_gram543_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_2_gram544_run0 := by decide +kernel

private theorem box17503_2_gram544_run : box17503_2_gram543_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_2_gram544_run0 :=
  box17503_2_gram544_run0_eq

private def box17503_2_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram544_run0 0 0 8 10 (-105126949014550) false).map Grid.toRows)
private def box17503_2_gram544_left : Option (Grid 11) := box17503_2_gram544_leftRows.map Grid.ofRows
private theorem box17503_2_gram544_left_eq : splitChild? row17503Orientation.signs box17503_2_gram544_run0 0 0 8 10 (-105126949014550) false = box17503_2_gram544_left := by decide +kernel

private def box17503_2_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram544_run0 0 0 8 10 (-105126949014550) true).map Grid.toRows)
private def box17503_2_gram544_right : Option (Grid 11) := box17503_2_gram544_rightRows.map Grid.ofRows
private theorem box17503_2_gram544_right_eq : splitChild? row17503Orientation.signs box17503_2_gram544_run0 0 0 8 10 (-105126949014550) true = box17503_2_gram544_right := by decide +kernel

private def box17503_2_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram544_left.bind (run row17503Orientation.signs 8 0x53a8a37171a474a1745175a154a1503175a853a891a851a882a5a28584a1))).map Grid.toRows)
private def box17503_2_gram545_run0 : Option (Grid 11) := box17503_2_gram545_run0Rows.map Grid.ofRows
private theorem box17503_2_gram545_run0_eq : (box17503_2_gram544_left.bind (run row17503Orientation.signs 8 0x53a8a37171a474a1745175a154a1503175a853a891a851a882a5a28584a1)) = box17503_2_gram545_run0 := by decide +kernel

private def box17503_2_gram545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram545_run0.bind (run row17503Orientation.signs 7 0x53a8a37171a474a1745175a154a1))).map Grid.toRows)
private def box17503_2_gram545_run8 : Option (Grid 11) := box17503_2_gram545_run8Rows.map Grid.ofRows
private theorem box17503_2_gram545_run8_eq : (box17503_2_gram545_run0.bind (run row17503Orientation.signs 7 0x53a8a37171a474a1745175a154a1)) = box17503_2_gram545_run8 := by decide +kernel

private theorem box17503_2_gram545_run : box17503_2_gram544_left.bind (run row17503Orientation.signs 15 0x53a8a37171a474a1745175a154a1503175a853a891a851a882a5a28584a1) = box17503_2_gram545_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x53a8a37171a474a1745175a154a1503175a853a891a851a882a5a28584a1 box17503_2_gram545_run0_eq (box17503_2_gram545_run8_eq)

private def box17503_2_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram545_run8 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram545_left : Option (Grid 11) := box17503_2_gram545_leftRows.map Grid.ofRows
private theorem box17503_2_gram545_left_eq : splitChild? row17503Orientation.signs box17503_2_gram545_run8 0 0 1 8 (158043378044919) false = box17503_2_gram545_left := by decide +kernel

private def box17503_2_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram545_run8 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram545_right : Option (Grid 11) := box17503_2_gram545_rightRows.map Grid.ofRows
private theorem box17503_2_gram545_right_eq : splitChild? row17503Orientation.signs box17503_2_gram545_run8 0 0 1 8 (158043378044919) true = box17503_2_gram545_right := by decide +kernel

private def box17503_2_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram545_left.bind (run row17503Orientation.signs 8 0x312021a932a89276a985a28597a491a4a943954392a14381a251725182a0215075a851a850a8a98587a3954387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_2_gram546_run0 : Option (Grid 11) := box17503_2_gram546_run0Rows.map Grid.ofRows
private theorem box17503_2_gram546_run0_eq : (box17503_2_gram545_left.bind (run row17503Orientation.signs 8 0x312021a932a89276a985a28597a491a4a943954392a14381a251725182a0215075a851a850a8a98587a3954387a184a1a38193814381a0818031)) = box17503_2_gram546_run0 := by decide +kernel

private def box17503_2_gram546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram546_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a985a28597a491a4a943954392a14381a251725182a0215075a851a850a8a98587a3))).map Grid.toRows)
private def box17503_2_gram546_run8 : Option (Grid 11) := box17503_2_gram546_run8Rows.map Grid.ofRows
private theorem box17503_2_gram546_run8_eq : (box17503_2_gram546_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a985a28597a491a4a943954392a14381a251725182a0215075a851a850a8a98587a3)) = box17503_2_gram546_run8 := by decide +kernel

private def box17503_2_gram546_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram546_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a985a28597a491a4a943954392a14381a251))).map Grid.toRows)
private def box17503_2_gram546_run16 : Option (Grid 11) := box17503_2_gram546_run16Rows.map Grid.ofRows
private theorem box17503_2_gram546_run16_eq : (box17503_2_gram546_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a985a28597a491a4a943954392a14381a251)) = box17503_2_gram546_run16 := by decide +kernel

private def box17503_2_gram546_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram546_run16.bind (run row17503Orientation.signs 5 0x312021a932a89276a985))).map Grid.toRows)
private def box17503_2_gram546_run24 : Option (Grid 11) := box17503_2_gram546_run24Rows.map Grid.ofRows
private theorem box17503_2_gram546_run24_eq : (box17503_2_gram546_run16.bind (run row17503Orientation.signs 5 0x312021a932a89276a985)) = box17503_2_gram546_run24 := by decide +kernel

private theorem box17503_2_gram546_run : box17503_2_gram545_left.bind (run row17503Orientation.signs 29 0x312021a932a89276a985a28597a491a4a943954392a14381a251725182a0215075a851a850a8a98587a3954387a184a1a38193814381a0818031) = box17503_2_gram546_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x312021a932a89276a985a28597a491a4a943954392a14381a251725182a0215075a851a850a8a98587a3954387a184a1a38193814381a0818031 box17503_2_gram546_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x312021a932a89276a985a28597a491a4a943954392a14381a251725182a0215075a851a850a8a98587a3 box17503_2_gram546_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x312021a932a89276a985a28597a491a4a943954392a14381a251 box17503_2_gram546_run16_eq (box17503_2_gram546_run24_eq)))

def box17503_2_gram546 : Tree 11 := .close 29 0x312021a932a89276a985a28597a491a4a943954392a14381a251725182a0215075a851a850a8a98587a3954387a184a1a38193814381a0818031
private theorem box17503_2_gram546_checked : box17503_2_gram546.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram545_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram546_run (by decide +kernel)

private def box17503_2_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram545_right.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121505198a98591a4954375a154a1938153a891a851a850a8a9857183954387a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_2_gram547_run0 : Option (Grid 11) := box17503_2_gram547_run0Rows.map Grid.ofRows
private theorem box17503_2_gram547_run0_eq : (box17503_2_gram545_right.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121505198a98591a4954375a154a1938153a891a851a850a8a9857183954387a1a38193814381a08184318031)) = box17503_2_gram547_run0 := by decide +kernel

private def box17503_2_gram547_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram547_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121505198a98591a4954375a154a1938153a891a851a850a8a9857183))).map Grid.toRows)
private def box17503_2_gram547_run8 : Option (Grid 11) := box17503_2_gram547_run8Rows.map Grid.ofRows
private theorem box17503_2_gram547_run8_eq : (box17503_2_gram547_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121505198a98591a4954375a154a1938153a891a851a850a8a9857183)) = box17503_2_gram547_run8 := by decide +kernel

private def box17503_2_gram547_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram547_run8.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121505198a98591a4954375a1))).map Grid.toRows)
private def box17503_2_gram547_run16 : Option (Grid 11) := box17503_2_gram547_run16Rows.map Grid.ofRows
private theorem box17503_2_gram547_run16_eq : (box17503_2_gram547_run8.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121505198a98591a4954375a1)) = box17503_2_gram547_run16 := by decide +kernel

private def box17503_2_gram547_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram547_run16.bind (run row17503Orientation.signs 4 0x927697a192a1a251))).map Grid.toRows)
private def box17503_2_gram547_run24 : Option (Grid 11) := box17503_2_gram547_run24Rows.map Grid.ofRows
private theorem box17503_2_gram547_run24_eq : (box17503_2_gram547_run16.bind (run row17503Orientation.signs 4 0x927697a192a1a251)) = box17503_2_gram547_run24 := by decide +kernel

private theorem box17503_2_gram547_run : box17503_2_gram545_right.bind (run row17503Orientation.signs 28 0x927697a192a1a2517251a94121505198a98591a4954375a154a1938153a891a851a850a8a9857183954387a1a38193814381a08184318031) = box17503_2_gram547_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x927697a192a1a2517251a94121505198a98591a4954375a154a1938153a891a851a850a8a9857183954387a1a38193814381a08184318031 box17503_2_gram547_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x927697a192a1a2517251a94121505198a98591a4954375a154a1938153a891a851a850a8a9857183 box17503_2_gram547_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x927697a192a1a2517251a94121505198a98591a4954375a1 box17503_2_gram547_run16_eq (box17503_2_gram547_run24_eq)))

def box17503_2_gram547 : Tree 11 := .close 28 0x927697a192a1a2517251a94121505198a98591a4954375a154a1938153a891a851a850a8a9857183954387a1a38193814381a08184318031
private theorem box17503_2_gram547_checked : box17503_2_gram547.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram545_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram547_run (by decide +kernel)

def box17503_2_gram545 : Tree 11 := .split 15 0x53a8a37171a474a1745175a154a1503175a853a891a851a882a5a28584a1 1 8 (158043378044919) box17503_2_gram546 box17503_2_gram547
private theorem box17503_2_gram545_checked : box17503_2_gram545.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram544_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram545_run box17503_2_gram545_left_eq box17503_2_gram545_right_eq box17503_2_gram546_checked box17503_2_gram547_checked

private def box17503_2_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram544_right.bind (run row17503Orientation.signs 8 0x74a1745175a154a1a25175a853a891a851a8))).map Grid.toRows)
private def box17503_2_gram548_run0 : Option (Grid 11) := box17503_2_gram548_run0Rows.map Grid.ofRows
private theorem box17503_2_gram548_run0_eq : (box17503_2_gram544_right.bind (run row17503Orientation.signs 8 0x74a1745175a154a1a25175a853a891a851a8)) = box17503_2_gram548_run0 := by decide +kernel

private def box17503_2_gram548_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram548_run0.bind (run row17503Orientation.signs 1 0x74a1))).map Grid.toRows)
private def box17503_2_gram548_run8 : Option (Grid 11) := box17503_2_gram548_run8Rows.map Grid.ofRows
private theorem box17503_2_gram548_run8_eq : (box17503_2_gram548_run0.bind (run row17503Orientation.signs 1 0x74a1)) = box17503_2_gram548_run8 := by decide +kernel

private theorem box17503_2_gram548_run : box17503_2_gram544_right.bind (run row17503Orientation.signs 9 0x74a1745175a154a1a25175a853a891a851a8) = box17503_2_gram548_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x74a1745175a154a1a25175a853a891a851a8 box17503_2_gram548_run0_eq (box17503_2_gram548_run8_eq)

private def box17503_2_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram548_run8 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram548_left : Option (Grid 11) := box17503_2_gram548_leftRows.map Grid.ofRows
private theorem box17503_2_gram548_left_eq : splitChild? row17503Orientation.signs box17503_2_gram548_run8 0 0 1 8 (158043378044919) false = box17503_2_gram548_left := by decide +kernel

private def box17503_2_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram548_run8 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram548_right : Option (Grid 11) := box17503_2_gram548_rightRows.map Grid.ofRows
private theorem box17503_2_gram548_right_eq : splitChild? row17503Orientation.signs box17503_2_gram548_run8 0 0 1 8 (158043378044919) true = box17503_2_gram548_right := by decide +kernel

private def box17503_2_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram548_left.bind (run row17503Orientation.signs 8 0x9276928597a4954354a193814381725182a0215091a851a850a8a9859184954384a193814381a0818031))).map Grid.toRows)
private def box17503_2_gram549_run0 : Option (Grid 11) := box17503_2_gram549_run0Rows.map Grid.ofRows
private theorem box17503_2_gram549_run0_eq : (box17503_2_gram548_left.bind (run row17503Orientation.signs 8 0x9276928597a4954354a193814381725182a0215091a851a850a8a9859184954384a193814381a0818031)) = box17503_2_gram549_run0 := by decide +kernel

private def box17503_2_gram549_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram549_run0.bind (run row17503Orientation.signs 8 0x9276928597a4954354a193814381725182a0215091a851a850a8))).map Grid.toRows)
private def box17503_2_gram549_run8 : Option (Grid 11) := box17503_2_gram549_run8Rows.map Grid.ofRows
private theorem box17503_2_gram549_run8_eq : (box17503_2_gram549_run0.bind (run row17503Orientation.signs 8 0x9276928597a4954354a193814381725182a0215091a851a850a8)) = box17503_2_gram549_run8 := by decide +kernel

private def box17503_2_gram549_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram549_run8.bind (run row17503Orientation.signs 5 0x9276928597a4954354a1))).map Grid.toRows)
private def box17503_2_gram549_run16 : Option (Grid 11) := box17503_2_gram549_run16Rows.map Grid.ofRows
private theorem box17503_2_gram549_run16_eq : (box17503_2_gram549_run8.bind (run row17503Orientation.signs 5 0x9276928597a4954354a1)) = box17503_2_gram549_run16 := by decide +kernel

private theorem box17503_2_gram549_run : box17503_2_gram548_left.bind (run row17503Orientation.signs 21 0x9276928597a4954354a193814381725182a0215091a851a850a8a9859184954384a193814381a0818031) = box17503_2_gram549_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x9276928597a4954354a193814381725182a0215091a851a850a8a9859184954384a193814381a0818031 box17503_2_gram549_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x9276928597a4954354a193814381725182a0215091a851a850a8 box17503_2_gram549_run8_eq (box17503_2_gram549_run16_eq))

def box17503_2_gram549 : Tree 11 := .close 21 0x9276928597a4954354a193814381725182a0215091a851a850a8a9859184954384a193814381a0818031
private theorem box17503_2_gram549_checked : box17503_2_gram549.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram548_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram549_run (by decide +kernel)

private def box17503_2_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram548_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a4a94393814381a251725191a851a8a985954384a1a381938143818431))).map Grid.toRows)
private def box17503_2_gram550_run0 : Option (Grid 11) := box17503_2_gram550_run0Rows.map Grid.ofRows
private theorem box17503_2_gram550_run0_eq : (box17503_2_gram548_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a4a94393814381a251725191a851a8a985954384a1a381938143818431)) = box17503_2_gram550_run0 := by decide +kernel

private def box17503_2_gram550_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram550_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a4a94393814381a251725191a8))).map Grid.toRows)
private def box17503_2_gram550_run8 : Option (Grid 11) := box17503_2_gram550_run8Rows.map Grid.ofRows
private theorem box17503_2_gram550_run8_eq : (box17503_2_gram550_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a4a94393814381a251725191a8)) = box17503_2_gram550_run8 := by decide +kernel

private def box17503_2_gram550_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram550_run8.bind (run row17503Orientation.signs 4 0x321032a921a99276))).map Grid.toRows)
private def box17503_2_gram550_run16 : Option (Grid 11) := box17503_2_gram550_run16Rows.map Grid.ofRows
private theorem box17503_2_gram550_run16_eq : (box17503_2_gram550_run8.bind (run row17503Orientation.signs 4 0x321032a921a99276)) = box17503_2_gram550_run16 := by decide +kernel

private theorem box17503_2_gram550_run : box17503_2_gram548_right.bind (run row17503Orientation.signs 20 0x321032a921a9927697a491a4a94393814381a251725191a851a8a985954384a1a381938143818431) = box17503_2_gram550_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321032a921a9927697a491a4a94393814381a251725191a851a8a985954384a1a381938143818431 box17503_2_gram550_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a9927697a491a4a94393814381a251725191a8 box17503_2_gram550_run8_eq (box17503_2_gram550_run16_eq))

def box17503_2_gram550 : Tree 11 := .close 20 0x321032a921a9927697a491a4a94393814381a251725191a851a8a985954384a1a381938143818431
private theorem box17503_2_gram550_checked : box17503_2_gram550.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram548_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram550_run (by decide +kernel)

def box17503_2_gram548 : Tree 11 := .split 9 0x74a1745175a154a1a25175a853a891a851a8 1 8 (158043378044919) box17503_2_gram549 box17503_2_gram550
private theorem box17503_2_gram548_checked : box17503_2_gram548.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram544_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram548_run box17503_2_gram548_left_eq box17503_2_gram548_right_eq box17503_2_gram549_checked box17503_2_gram550_checked

def box17503_2_gram544 : Tree 11 := .split 1 0x84a1 8 10 (-105126949014550) box17503_2_gram545 box17503_2_gram548
private theorem box17503_2_gram544_checked : box17503_2_gram544.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram543_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram544_run box17503_2_gram544_left_eq box17503_2_gram544_right_eq box17503_2_gram545_checked box17503_2_gram548_checked

private def box17503_2_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram543_right.bind (run row17503Orientation.signs 8 0x504354a19381438153a851a891a451a484a140a1a081a371))).map Grid.toRows)
private def box17503_2_gram551_run0 : Option (Grid 11) := box17503_2_gram551_run0Rows.map Grid.ofRows
private theorem box17503_2_gram551_run0_eq : (box17503_2_gram543_right.bind (run row17503Orientation.signs 8 0x504354a19381438153a851a891a451a484a140a1a081a371)) = box17503_2_gram551_run0 := by decide +kernel

private def box17503_2_gram551_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram551_run0.bind (run row17503Orientation.signs 4 0x504354a193814381))).map Grid.toRows)
private def box17503_2_gram551_run8 : Option (Grid 11) := box17503_2_gram551_run8Rows.map Grid.ofRows
private theorem box17503_2_gram551_run8_eq : (box17503_2_gram551_run0.bind (run row17503Orientation.signs 4 0x504354a193814381)) = box17503_2_gram551_run8 := by decide +kernel

private theorem box17503_2_gram551_run : box17503_2_gram543_right.bind (run row17503Orientation.signs 12 0x504354a19381438153a851a891a451a484a140a1a081a371) = box17503_2_gram551_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x504354a19381438153a851a891a451a484a140a1a081a371 box17503_2_gram551_run0_eq (box17503_2_gram551_run8_eq)

private def box17503_2_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram551_run8 0 0 8 10 (-105126949014550) false).map Grid.toRows)
private def box17503_2_gram551_left : Option (Grid 11) := box17503_2_gram551_leftRows.map Grid.ofRows
private theorem box17503_2_gram551_left_eq : splitChild? row17503Orientation.signs box17503_2_gram551_run8 0 0 8 10 (-105126949014550) false = box17503_2_gram551_left := by decide +kernel

private def box17503_2_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram551_run8 0 0 8 10 (-105126949014550) true).map Grid.toRows)
private def box17503_2_gram551_right : Option (Grid 11) := box17503_2_gram551_rightRows.map Grid.ofRows
private theorem box17503_2_gram551_right_eq : splitChild? row17503Orientation.signs box17503_2_gram551_run8 0 0 8 10 (-105126949014550) true = box17503_2_gram551_right := by decide +kernel

private def box17503_2_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram551_left.bind (run row17503Orientation.signs 8 0x905292a1a2519031215095a85198509891a4905292a19381a94195a891a8a985954354a193814381a941903153a891a851a850a8a28584a1a381))).map Grid.toRows)
private def box17503_2_gram552_run0 : Option (Grid 11) := box17503_2_gram552_run0Rows.map Grid.ofRows
private theorem box17503_2_gram552_run0_eq : (box17503_2_gram551_left.bind (run row17503Orientation.signs 8 0x905292a1a2519031215095a85198509891a4905292a19381a94195a891a8a985954354a193814381a941903153a891a851a850a8a28584a1a381)) = box17503_2_gram552_run0 := by decide +kernel

private def box17503_2_gram552_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram552_run0.bind (run row17503Orientation.signs 8 0x905292a1a2519031215095a85198509891a4905292a19381a94195a891a8a985954354a193814381a941))).map Grid.toRows)
private def box17503_2_gram552_run8 : Option (Grid 11) := box17503_2_gram552_run8Rows.map Grid.ofRows
private theorem box17503_2_gram552_run8_eq : (box17503_2_gram552_run0.bind (run row17503Orientation.signs 8 0x905292a1a2519031215095a85198509891a4905292a19381a94195a891a8a985954354a193814381a941)) = box17503_2_gram552_run8 := by decide +kernel

private def box17503_2_gram552_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram552_run8.bind (run row17503Orientation.signs 8 0x905292a1a2519031215095a85198509891a4905292a19381a941))).map Grid.toRows)
private def box17503_2_gram552_run16 : Option (Grid 11) := box17503_2_gram552_run16Rows.map Grid.ofRows
private theorem box17503_2_gram552_run16_eq : (box17503_2_gram552_run8.bind (run row17503Orientation.signs 8 0x905292a1a2519031215095a85198509891a4905292a19381a941)) = box17503_2_gram552_run16 := by decide +kernel

private def box17503_2_gram552_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram552_run16.bind (run row17503Orientation.signs 5 0x905292a1a25190312150))).map Grid.toRows)
private def box17503_2_gram552_run24 : Option (Grid 11) := box17503_2_gram552_run24Rows.map Grid.ofRows
private theorem box17503_2_gram552_run24_eq : (box17503_2_gram552_run16.bind (run row17503Orientation.signs 5 0x905292a1a25190312150)) = box17503_2_gram552_run24 := by decide +kernel

private theorem box17503_2_gram552_run : box17503_2_gram551_left.bind (run row17503Orientation.signs 29 0x905292a1a2519031215095a85198509891a4905292a19381a94195a891a8a985954354a193814381a941903153a891a851a850a8a28584a1a381) = box17503_2_gram552_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x905292a1a2519031215095a85198509891a4905292a19381a94195a891a8a985954354a193814381a941903153a891a851a850a8a28584a1a381 box17503_2_gram552_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x905292a1a2519031215095a85198509891a4905292a19381a94195a891a8a985954354a193814381a941 box17503_2_gram552_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x905292a1a2519031215095a85198509891a4905292a19381a941 box17503_2_gram552_run16_eq (box17503_2_gram552_run24_eq)))

def box17503_2_gram552 : Tree 11 := .close 29 0x905292a1a2519031215095a85198509891a4905292a19381a94195a891a8a985954354a193814381a941903153a891a851a850a8a28584a1a381
private theorem box17503_2_gram552_checked : box17503_2_gram552.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram551_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram552_run (by decide +kernel)

private def box17503_2_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram551_right.bind (run row17503Orientation.signs 8 0x931091a4905292a19381a251a941903195a891a85198a98591a4a94195a891a8a98591a495439381a941a98591a49543938191a8a985954354a1938153a891a851a850a8))).map Grid.toRows)
private def box17503_2_gram553_run0 : Option (Grid 11) := box17503_2_gram553_run0Rows.map Grid.ofRows
private theorem box17503_2_gram553_run0_eq : (box17503_2_gram551_right.bind (run row17503Orientation.signs 8 0x931091a4905292a19381a251a941903195a891a85198a98591a4a94195a891a8a98591a495439381a941a98591a49543938191a8a985954354a1938153a891a851a850a8)) = box17503_2_gram553_run0 := by decide +kernel

private def box17503_2_gram553_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram553_run0.bind (run row17503Orientation.signs 8 0x931091a4905292a19381a251a941903195a891a85198a98591a4a94195a891a8a98591a495439381a941a98591a49543938191a8))).map Grid.toRows)
private def box17503_2_gram553_run8 : Option (Grid 11) := box17503_2_gram553_run8Rows.map Grid.ofRows
private theorem box17503_2_gram553_run8_eq : (box17503_2_gram553_run0.bind (run row17503Orientation.signs 8 0x931091a4905292a19381a251a941903195a891a85198a98591a4a94195a891a8a98591a495439381a941a98591a49543938191a8)) = box17503_2_gram553_run8 := by decide +kernel

private def box17503_2_gram553_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram553_run8.bind (run row17503Orientation.signs 8 0x931091a4905292a19381a251a941903195a891a85198a98591a4a94195a891a8a98591a4))).map Grid.toRows)
private def box17503_2_gram553_run16 : Option (Grid 11) := box17503_2_gram553_run16Rows.map Grid.ofRows
private theorem box17503_2_gram553_run16_eq : (box17503_2_gram553_run8.bind (run row17503Orientation.signs 8 0x931091a4905292a19381a251a941903195a891a85198a98591a4a94195a891a8a98591a4)) = box17503_2_gram553_run16 := by decide +kernel

private def box17503_2_gram553_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram553_run16.bind (run row17503Orientation.signs 8 0x931091a4905292a19381a251a941903195a891a8))).map Grid.toRows)
private def box17503_2_gram553_run24 : Option (Grid 11) := box17503_2_gram553_run24Rows.map Grid.ofRows
private theorem box17503_2_gram553_run24_eq : (box17503_2_gram553_run16.bind (run row17503Orientation.signs 8 0x931091a4905292a19381a251a941903195a891a8)) = box17503_2_gram553_run24 := by decide +kernel

private def box17503_2_gram553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram553_run24.bind (run row17503Orientation.signs 2 0x931091a4))).map Grid.toRows)
private def box17503_2_gram553_run32 : Option (Grid 11) := box17503_2_gram553_run32Rows.map Grid.ofRows
private theorem box17503_2_gram553_run32_eq : (box17503_2_gram553_run24.bind (run row17503Orientation.signs 2 0x931091a4)) = box17503_2_gram553_run32 := by decide +kernel

private theorem box17503_2_gram553_run : box17503_2_gram551_right.bind (run row17503Orientation.signs 34 0x931091a4905292a19381a251a941903195a891a85198a98591a4a94195a891a8a98591a495439381a941a98591a49543938191a8a985954354a1938153a891a851a850a8) = box17503_2_gram553_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x931091a4905292a19381a251a941903195a891a85198a98591a4a94195a891a8a98591a495439381a941a98591a49543938191a8a985954354a1938153a891a851a850a8 box17503_2_gram553_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x931091a4905292a19381a251a941903195a891a85198a98591a4a94195a891a8a98591a495439381a941a98591a49543938191a8 box17503_2_gram553_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x931091a4905292a19381a251a941903195a891a85198a98591a4a94195a891a8a98591a4 box17503_2_gram553_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x931091a4905292a19381a251a941903195a891a8 box17503_2_gram553_run24_eq (box17503_2_gram553_run32_eq))))

def box17503_2_gram553 : Tree 11 := .close 34 0x931091a4905292a19381a251a941903195a891a85198a98591a4a94195a891a8a98591a495439381a941a98591a49543938191a8a985954354a1938153a891a851a850a8
private theorem box17503_2_gram553_checked : box17503_2_gram553.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram551_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram553_run (by decide +kernel)

def box17503_2_gram551 : Tree 11 := .split 12 0x504354a19381438153a851a891a451a484a140a1a081a371 8 10 (-105126949014550) box17503_2_gram552 box17503_2_gram553
private theorem box17503_2_gram551_checked : box17503_2_gram551.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram543_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram551_run box17503_2_gram551_left_eq box17503_2_gram551_right_eq box17503_2_gram552_checked box17503_2_gram553_checked

def box17503_2_gram543 : Tree 11 := .split 1 0x8031 1 10 (130949914761344) box17503_2_gram544 box17503_2_gram551
private theorem box17503_2_gram543_checked : box17503_2_gram543.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram542_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram543_run box17503_2_gram543_left_eq box17503_2_gram543_right_eq box17503_2_gram544_checked box17503_2_gram551_checked

private def box17503_2_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram542_right.bind (run row17503Orientation.signs 8 0x53a85198954354a193814381a31091a851a884a1a0818431))).map Grid.toRows)
private def box17503_2_gram554_run0 : Option (Grid 11) := box17503_2_gram554_run0Rows.map Grid.ofRows
private theorem box17503_2_gram554_run0_eq : (box17503_2_gram542_right.bind (run row17503Orientation.signs 8 0x53a85198954354a193814381a31091a851a884a1a0818431)) = box17503_2_gram554_run0 := by decide +kernel

private def box17503_2_gram554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram554_run0.bind (run row17503Orientation.signs 4 0x53a85198954354a1))).map Grid.toRows)
private def box17503_2_gram554_run8 : Option (Grid 11) := box17503_2_gram554_run8Rows.map Grid.ofRows
private theorem box17503_2_gram554_run8_eq : (box17503_2_gram554_run0.bind (run row17503Orientation.signs 4 0x53a85198954354a1)) = box17503_2_gram554_run8 := by decide +kernel

private theorem box17503_2_gram554_run : box17503_2_gram542_right.bind (run row17503Orientation.signs 12 0x53a85198954354a193814381a31091a851a884a1a0818431) = box17503_2_gram554_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x53a85198954354a193814381a31091a851a884a1a0818431 box17503_2_gram554_run0_eq (box17503_2_gram554_run8_eq)

private def box17503_2_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram554_run8 0 0 1 10 (130949914761344) false).map Grid.toRows)
private def box17503_2_gram554_left : Option (Grid 11) := box17503_2_gram554_leftRows.map Grid.ofRows
private theorem box17503_2_gram554_left_eq : splitChild? row17503Orientation.signs box17503_2_gram554_run8 0 0 1 10 (130949914761344) false = box17503_2_gram554_left := by decide +kernel

private def box17503_2_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram554_run8 0 0 1 10 (130949914761344) true).map Grid.toRows)
private def box17503_2_gram554_right : Option (Grid 11) := box17503_2_gram554_rightRows.map Grid.ofRows
private theorem box17503_2_gram554_right_eq : splitChild? row17503Orientation.signs box17503_2_gram554_run8 0 0 1 10 (130949914761344) true = box17503_2_gram554_right := by decide +kernel

private def box17503_2_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram554_left.bind (run row17503Orientation.signs 8 0x905292a1a271a251a941903121305198509872963295905297a192a19381903195a853a891a4a391a94191a8a98591a495a8a9859543504354a140a1a941))).map Grid.toRows)
private def box17503_2_gram555_run0 : Option (Grid 11) := box17503_2_gram555_run0Rows.map Grid.ofRows
private theorem box17503_2_gram555_run0_eq : (box17503_2_gram554_left.bind (run row17503Orientation.signs 8 0x905292a1a271a251a941903121305198509872963295905297a192a19381903195a853a891a4a391a94191a8a98591a495a8a9859543504354a140a1a941)) = box17503_2_gram555_run0 := by decide +kernel

private def box17503_2_gram555_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram555_run0.bind (run row17503Orientation.signs 8 0x905292a1a271a251a941903121305198509872963295905297a192a19381903195a853a891a4a391a94191a8a985))).map Grid.toRows)
private def box17503_2_gram555_run8 : Option (Grid 11) := box17503_2_gram555_run8Rows.map Grid.ofRows
private theorem box17503_2_gram555_run8_eq : (box17503_2_gram555_run0.bind (run row17503Orientation.signs 8 0x905292a1a271a251a941903121305198509872963295905297a192a19381903195a853a891a4a391a94191a8a985)) = box17503_2_gram555_run8 := by decide +kernel

private def box17503_2_gram555_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram555_run8.bind (run row17503Orientation.signs 8 0x905292a1a271a251a941903121305198509872963295905297a192a19381))).map Grid.toRows)
private def box17503_2_gram555_run16 : Option (Grid 11) := box17503_2_gram555_run16Rows.map Grid.ofRows
private theorem box17503_2_gram555_run16_eq : (box17503_2_gram555_run8.bind (run row17503Orientation.signs 8 0x905292a1a271a251a941903121305198509872963295905297a192a19381)) = box17503_2_gram555_run16 := by decide +kernel

private def box17503_2_gram555_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram555_run16.bind (run row17503Orientation.signs 7 0x905292a1a271a251a94190312130))).map Grid.toRows)
private def box17503_2_gram555_run24 : Option (Grid 11) := box17503_2_gram555_run24Rows.map Grid.ofRows
private theorem box17503_2_gram555_run24_eq : (box17503_2_gram555_run16.bind (run row17503Orientation.signs 7 0x905292a1a271a251a94190312130)) = box17503_2_gram555_run24 := by decide +kernel

private theorem box17503_2_gram555_run : box17503_2_gram554_left.bind (run row17503Orientation.signs 31 0x905292a1a271a251a941903121305198509872963295905297a192a19381903195a853a891a4a391a94191a8a98591a495a8a9859543504354a140a1a941) = box17503_2_gram555_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x905292a1a271a251a941903121305198509872963295905297a192a19381903195a853a891a4a391a94191a8a98591a495a8a9859543504354a140a1a941 box17503_2_gram555_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x905292a1a271a251a941903121305198509872963295905297a192a19381903195a853a891a4a391a94191a8a985 box17503_2_gram555_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x905292a1a271a251a941903121305198509872963295905297a192a19381 box17503_2_gram555_run16_eq (box17503_2_gram555_run24_eq)))

def box17503_2_gram555 : Tree 11 := .close 31 0x905292a1a271a251a941903121305198509872963295905297a192a19381903195a853a891a4a391a94191a8a98591a495a8a9859543504354a140a1a941
private theorem box17503_2_gram555_checked : box17503_2_gram555.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram554_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram555_run (by decide +kernel)

private def box17503_2_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram554_right.bind (run row17503Orientation.signs 8 0x905292a1a25190312130a19851985098329591a4905292a1938195a853a891a8a98591a4a251a9419031a31095a891a851a4954354a150a1a081a941))).map Grid.toRows)
private def box17503_2_gram556_run0 : Option (Grid 11) := box17503_2_gram556_run0Rows.map Grid.ofRows
private theorem box17503_2_gram556_run0_eq : (box17503_2_gram554_right.bind (run row17503Orientation.signs 8 0x905292a1a25190312130a19851985098329591a4905292a1938195a853a891a8a98591a4a251a9419031a31095a891a851a4954354a150a1a081a941)) = box17503_2_gram556_run0 := by decide +kernel

private def box17503_2_gram556_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram556_run0.bind (run row17503Orientation.signs 8 0x905292a1a25190312130a19851985098329591a4905292a1938195a853a891a8a98591a4a251a9419031a310))).map Grid.toRows)
private def box17503_2_gram556_run8 : Option (Grid 11) := box17503_2_gram556_run8Rows.map Grid.ofRows
private theorem box17503_2_gram556_run8_eq : (box17503_2_gram556_run0.bind (run row17503Orientation.signs 8 0x905292a1a25190312130a19851985098329591a4905292a1938195a853a891a8a98591a4a251a9419031a310)) = box17503_2_gram556_run8 := by decide +kernel

private def box17503_2_gram556_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram556_run8.bind (run row17503Orientation.signs 8 0x905292a1a25190312130a19851985098329591a4905292a1938195a8))).map Grid.toRows)
private def box17503_2_gram556_run16 : Option (Grid 11) := box17503_2_gram556_run16Rows.map Grid.ofRows
private theorem box17503_2_gram556_run16_eq : (box17503_2_gram556_run8.bind (run row17503Orientation.signs 8 0x905292a1a25190312130a19851985098329591a4905292a1938195a8)) = box17503_2_gram556_run16 := by decide +kernel

private def box17503_2_gram556_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram556_run16.bind (run row17503Orientation.signs 6 0x905292a1a25190312130a198))).map Grid.toRows)
private def box17503_2_gram556_run24 : Option (Grid 11) := box17503_2_gram556_run24Rows.map Grid.ofRows
private theorem box17503_2_gram556_run24_eq : (box17503_2_gram556_run16.bind (run row17503Orientation.signs 6 0x905292a1a25190312130a198)) = box17503_2_gram556_run24 := by decide +kernel

private theorem box17503_2_gram556_run : box17503_2_gram554_right.bind (run row17503Orientation.signs 30 0x905292a1a25190312130a19851985098329591a4905292a1938195a853a891a8a98591a4a251a9419031a31095a891a851a4954354a150a1a081a941) = box17503_2_gram556_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x905292a1a25190312130a19851985098329591a4905292a1938195a853a891a8a98591a4a251a9419031a31095a891a851a4954354a150a1a081a941 box17503_2_gram556_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x905292a1a25190312130a19851985098329591a4905292a1938195a853a891a8a98591a4a251a9419031a310 box17503_2_gram556_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x905292a1a25190312130a19851985098329591a4905292a1938195a8 box17503_2_gram556_run16_eq (box17503_2_gram556_run24_eq)))

def box17503_2_gram556 : Tree 11 := .close 30 0x905292a1a25190312130a19851985098329591a4905292a1938195a853a891a8a98591a4a251a9419031a31095a891a851a4954354a150a1a081a941
private theorem box17503_2_gram556_checked : box17503_2_gram556.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram554_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram556_run (by decide +kernel)

def box17503_2_gram554 : Tree 11 := .split 12 0x53a85198954354a193814381a31091a851a884a1a0818431 1 10 (130949914761344) box17503_2_gram555 box17503_2_gram556
private theorem box17503_2_gram554_checked : box17503_2_gram554.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram542_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram554_run box17503_2_gram554_left_eq box17503_2_gram554_right_eq box17503_2_gram555_checked box17503_2_gram556_checked

def box17503_2_gram542 : Tree 11 := .split 1 0x53a8 1 8 (170531361739392) box17503_2_gram543 box17503_2_gram554
private theorem box17503_2_gram542_checked : box17503_2_gram542.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram534_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram542_run box17503_2_gram542_left_eq box17503_2_gram542_right_eq box17503_2_gram543_checked box17503_2_gram554_checked

def box17503_2_gram534 : Tree 11 := .split 3 0x91a451a4a371 8 10 (-118038431887948) box17503_2_gram535 box17503_2_gram542
theorem box17503_2_gram534_checked : box17503_2_gram534.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram488_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram534_run box17503_2_gram534_left_eq box17503_2_gram534_right_eq box17503_2_gram535_checked box17503_2_gram542_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
