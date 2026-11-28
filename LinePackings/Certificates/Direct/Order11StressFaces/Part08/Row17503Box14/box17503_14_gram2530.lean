module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram2530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2438_right.bind (run row17503Orientation.signs 2 0x87a1a031))).map Grid.toRows)
private def box17503_14_gram2530_run0 : Option (Grid 11) := box17503_14_gram2530_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2530_run0_eq : (box17503_14_gram2438_right.bind (run row17503Orientation.signs 2 0x87a1a031)) = box17503_14_gram2530_run0 := by decide +kernel

private theorem box17503_14_gram2530_run : box17503_14_gram2438_right.bind (run row17503Orientation.signs 2 0x87a1a031) = box17503_14_gram2530_run0 :=
  box17503_14_gram2530_run0_eq

private def box17503_14_gram2530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2530_run0 0 0 8 10 (-28069434922940) false).map Grid.toRows)
private def box17503_14_gram2530_left : Option (Grid 11) := box17503_14_gram2530_leftRows.map Grid.ofRows
private theorem box17503_14_gram2530_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2530_run0 0 0 8 10 (-28069434922940) false = box17503_14_gram2530_left := by decide +kernel

private def box17503_14_gram2530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2530_run0 0 0 8 10 (-28069434922940) true).map Grid.toRows)
private def box17503_14_gram2530_right : Option (Grid 11) := box17503_14_gram2530_rightRows.map Grid.ofRows
private theorem box17503_14_gram2530_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2530_run0 0 0 8 10 (-28069434922940) true = box17503_14_gram2530_right := by decide +kernel

private def box17503_14_gram2531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2530_left.bind (run row17503Orientation.signs 8 0xa94151a454a1938191a451a454a1a94191a851a851a487a1))).map Grid.toRows)
private def box17503_14_gram2531_run0 : Option (Grid 11) := box17503_14_gram2531_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2531_run0_eq : (box17503_14_gram2530_left.bind (run row17503Orientation.signs 8 0xa94151a454a1938191a451a454a1a94191a851a851a487a1)) = box17503_14_gram2531_run0 := by decide +kernel

private def box17503_14_gram2531_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2531_run0.bind (run row17503Orientation.signs 4 0xa94151a454a19381))).map Grid.toRows)
private def box17503_14_gram2531_run8 : Option (Grid 11) := box17503_14_gram2531_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2531_run8_eq : (box17503_14_gram2531_run0.bind (run row17503Orientation.signs 4 0xa94151a454a19381)) = box17503_14_gram2531_run8 := by decide +kernel

private theorem box17503_14_gram2531_run : box17503_14_gram2530_left.bind (run row17503Orientation.signs 12 0xa94151a454a1938191a451a454a1a94191a851a851a487a1) = box17503_14_gram2531_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa94151a454a1938191a451a454a1a94191a851a851a487a1 box17503_14_gram2531_run0_eq (box17503_14_gram2531_run8_eq)

private def box17503_14_gram2531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2531_run8 0 0 1 8 (176708850399454) false).map Grid.toRows)
private def box17503_14_gram2531_left : Option (Grid 11) := box17503_14_gram2531_leftRows.map Grid.ofRows
private theorem box17503_14_gram2531_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2531_run8 0 0 1 8 (176708850399454) false = box17503_14_gram2531_left := by decide +kernel

private def box17503_14_gram2531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2531_run8 0 0 1 8 (176708850399454) true).map Grid.toRows)
private def box17503_14_gram2531_right : Option (Grid 11) := box17503_14_gram2531_rightRows.map Grid.ofRows
private theorem box17503_14_gram2531_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2531_run8 0 0 1 8 (176708850399454) true = box17503_14_gram2531_right := by decide +kernel

private def box17503_14_gram2532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2531_left.bind (run row17503Orientation.signs 7 0x87a34381a37184a0718340a18031))).map Grid.toRows)
private def box17503_14_gram2532_run0 : Option (Grid 11) := box17503_14_gram2532_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2532_run0_eq : (box17503_14_gram2531_left.bind (run row17503Orientation.signs 7 0x87a34381a37184a0718340a18031)) = box17503_14_gram2532_run0 := by decide +kernel

private theorem box17503_14_gram2532_run : box17503_14_gram2531_left.bind (run row17503Orientation.signs 7 0x87a34381a37184a0718340a18031) = box17503_14_gram2532_run0 :=
  box17503_14_gram2532_run0_eq

private def box17503_14_gram2532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2532_run0 0 0 8 10 (-40397740279893) false).map Grid.toRows)
private def box17503_14_gram2532_left : Option (Grid 11) := box17503_14_gram2532_leftRows.map Grid.ofRows
private theorem box17503_14_gram2532_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2532_run0 0 0 8 10 (-40397740279893) false = box17503_14_gram2532_left := by decide +kernel

private def box17503_14_gram2532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2532_run0 0 0 8 10 (-40397740279893) true).map Grid.toRows)
private def box17503_14_gram2532_right : Option (Grid 11) := box17503_14_gram2532_rightRows.map Grid.ofRows
private theorem box17503_14_gram2532_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2532_run0 0 0 8 10 (-40397740279893) true = box17503_14_gram2532_right := by decide +kernel

private def box17503_14_gram2533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2532_left.bind (run row17503Orientation.signs 8 0x84a343817251a031503175a893a895a384a3a94384a1438193a853a851a851a487a384a3a18384a154a1a371a94191a851a8a183718387a1))).map Grid.toRows)
private def box17503_14_gram2533_run0 : Option (Grid 11) := box17503_14_gram2533_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2533_run0_eq : (box17503_14_gram2532_left.bind (run row17503Orientation.signs 8 0x84a343817251a031503175a893a895a384a3a94384a1438193a853a851a851a487a384a3a18384a154a1a371a94191a851a8a183718387a1)) = box17503_14_gram2533_run0 := by decide +kernel

private def box17503_14_gram2533_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2533_run0.bind (run row17503Orientation.signs 8 0x84a343817251a031503175a893a895a384a3a94384a1438193a853a851a851a487a384a3a18384a1))).map Grid.toRows)
private def box17503_14_gram2533_run8 : Option (Grid 11) := box17503_14_gram2533_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2533_run8_eq : (box17503_14_gram2533_run0.bind (run row17503Orientation.signs 8 0x84a343817251a031503175a893a895a384a3a94384a1438193a853a851a851a487a384a3a18384a1)) = box17503_14_gram2533_run8 := by decide +kernel

private def box17503_14_gram2533_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2533_run8.bind (run row17503Orientation.signs 8 0x84a343817251a031503175a893a895a384a3a94384a14381))).map Grid.toRows)
private def box17503_14_gram2533_run16 : Option (Grid 11) := box17503_14_gram2533_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2533_run16_eq : (box17503_14_gram2533_run8.bind (run row17503Orientation.signs 8 0x84a343817251a031503175a893a895a384a3a94384a14381)) = box17503_14_gram2533_run16 := by decide +kernel

private def box17503_14_gram2533_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2533_run16.bind (run row17503Orientation.signs 4 0x84a343817251a031))).map Grid.toRows)
private def box17503_14_gram2533_run24 : Option (Grid 11) := box17503_14_gram2533_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2533_run24_eq : (box17503_14_gram2533_run16.bind (run row17503Orientation.signs 4 0x84a343817251a031)) = box17503_14_gram2533_run24 := by decide +kernel

private theorem box17503_14_gram2533_run : box17503_14_gram2532_left.bind (run row17503Orientation.signs 28 0x84a343817251a031503175a893a895a384a3a94384a1438193a853a851a851a487a384a3a18384a154a1a371a94191a851a8a183718387a1) = box17503_14_gram2533_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x84a343817251a031503175a893a895a384a3a94384a1438193a853a851a851a487a384a3a18384a154a1a371a94191a851a8a183718387a1 box17503_14_gram2533_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x84a343817251a031503175a893a895a384a3a94384a1438193a853a851a851a487a384a3a18384a1 box17503_14_gram2533_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x84a343817251a031503175a893a895a384a3a94384a14381 box17503_14_gram2533_run16_eq (box17503_14_gram2533_run24_eq)))

private def box17503_14_gram2533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2533_run24 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram2533_left : Option (Grid 11) := box17503_14_gram2533_leftRows.map Grid.ofRows
private theorem box17503_14_gram2533_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2533_run24 0 0 1 8 (164730420639040) false = box17503_14_gram2533_left := by decide +kernel

private def box17503_14_gram2533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2533_run24 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram2533_right : Option (Grid 11) := box17503_14_gram2533_rightRows.map Grid.ofRows
private theorem box17503_14_gram2533_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2533_run24 0 0 1 8 (164730420639040) true = box17503_14_gram2533_right := by decide +kernel

private def box17503_14_gram2534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2533_left.bind (run row17503Orientation.signs 8 0xa290a28090a8a09882a5a293a943905243819271503182a084902170321097a895a893a890a851a484a3a943905254a14381a3719271a25172515031217097a895a851a850a891a471837083a94384a140a14381a08170818031))).map Grid.toRows)
private def box17503_14_gram2534_run0 : Option (Grid 11) := box17503_14_gram2534_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2534_run0_eq : (box17503_14_gram2533_left.bind (run row17503Orientation.signs 8 0xa290a28090a8a09882a5a293a943905243819271503182a084902170321097a895a893a890a851a484a3a943905254a14381a3719271a25172515031217097a895a851a850a891a471837083a94384a140a14381a08170818031)) = box17503_14_gram2534_run0 := by decide +kernel

private def box17503_14_gram2534_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2534_run0.bind (run row17503Orientation.signs 8 0xa290a28090a8a09882a5a293a943905243819271503182a084902170321097a895a893a890a851a484a3a943905254a14381a3719271a25172515031217097a895a851a850a891a47183))).map Grid.toRows)
private def box17503_14_gram2534_run8 : Option (Grid 11) := box17503_14_gram2534_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2534_run8_eq : (box17503_14_gram2534_run0.bind (run row17503Orientation.signs 8 0xa290a28090a8a09882a5a293a943905243819271503182a084902170321097a895a893a890a851a484a3a943905254a14381a3719271a25172515031217097a895a851a850a891a47183)) = box17503_14_gram2534_run8 := by decide +kernel

private def box17503_14_gram2534_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2534_run8.bind (run row17503Orientation.signs 8 0xa290a28090a8a09882a5a293a943905243819271503182a084902170321097a895a893a890a851a484a3a943905254a14381a3719271a2517251))).map Grid.toRows)
private def box17503_14_gram2534_run16 : Option (Grid 11) := box17503_14_gram2534_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2534_run16_eq : (box17503_14_gram2534_run8.bind (run row17503Orientation.signs 8 0xa290a28090a8a09882a5a293a943905243819271503182a084902170321097a895a893a890a851a484a3a943905254a14381a3719271a2517251)) = box17503_14_gram2534_run16 := by decide +kernel

private def box17503_14_gram2534_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2534_run16.bind (run row17503Orientation.signs 8 0xa290a28090a8a09882a5a293a943905243819271503182a084902170321097a895a893a890a851a484a3))).map Grid.toRows)
private def box17503_14_gram2534_run24 : Option (Grid 11) := box17503_14_gram2534_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2534_run24_eq : (box17503_14_gram2534_run16.bind (run row17503Orientation.signs 8 0xa290a28090a8a09882a5a293a943905243819271503182a084902170321097a895a893a890a851a484a3)) = box17503_14_gram2534_run24 := by decide +kernel

private def box17503_14_gram2534_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2534_run24.bind (run row17503Orientation.signs 8 0xa290a28090a8a09882a5a293a943905243819271503182a08490))).map Grid.toRows)
private def box17503_14_gram2534_run32 : Option (Grid 11) := box17503_14_gram2534_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2534_run32_eq : (box17503_14_gram2534_run24.bind (run row17503Orientation.signs 8 0xa290a28090a8a09882a5a293a943905243819271503182a08490)) = box17503_14_gram2534_run32 := by decide +kernel

private def box17503_14_gram2534_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2534_run32.bind (run row17503Orientation.signs 5 0xa290a28090a8a09882a5))).map Grid.toRows)
private def box17503_14_gram2534_run40 : Option (Grid 11) := box17503_14_gram2534_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2534_run40_eq : (box17503_14_gram2534_run32.bind (run row17503Orientation.signs 5 0xa290a28090a8a09882a5)) = box17503_14_gram2534_run40 := by decide +kernel

private theorem box17503_14_gram2534_run : box17503_14_gram2533_left.bind (run row17503Orientation.signs 45 0xa290a28090a8a09882a5a293a943905243819271503182a084902170321097a895a893a890a851a484a3a943905254a14381a3719271a25172515031217097a895a851a850a891a471837083a94384a140a14381a08170818031) = box17503_14_gram2534_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0xa290a28090a8a09882a5a293a943905243819271503182a084902170321097a895a893a890a851a484a3a943905254a14381a3719271a25172515031217097a895a851a850a891a471837083a94384a140a14381a08170818031 box17503_14_gram2534_run0_eq (run_from_eq row17503Orientation.signs 8 29 0xa290a28090a8a09882a5a293a943905243819271503182a084902170321097a895a893a890a851a484a3a943905254a14381a3719271a25172515031217097a895a851a850a891a47183 box17503_14_gram2534_run8_eq (run_from_eq row17503Orientation.signs 8 21 0xa290a28090a8a09882a5a293a943905243819271503182a084902170321097a895a893a890a851a484a3a943905254a14381a3719271a2517251 box17503_14_gram2534_run16_eq (run_from_eq row17503Orientation.signs 8 13 0xa290a28090a8a09882a5a293a943905243819271503182a084902170321097a895a893a890a851a484a3 box17503_14_gram2534_run24_eq (run_from_eq row17503Orientation.signs 8 5 0xa290a28090a8a09882a5a293a943905243819271503182a08490 box17503_14_gram2534_run32_eq (box17503_14_gram2534_run40_eq)))))

def box17503_14_gram2534 : Tree 11 := .close 45 0xa290a28090a8a09882a5a293a943905243819271503182a084902170321097a895a893a890a851a484a3a943905254a14381a3719271a25172515031217097a895a851a850a891a471837083a94384a140a14381a08170818031
private theorem box17503_14_gram2534_checked : box17503_14_gram2534.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2533_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2534_run (by decide +kernel)

private def box17503_14_gram2535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2533_right.bind (run row17503Orientation.signs 8 0x108551a4809484a340935092905254a140a1438192717251a031903150312170a31097a895a875a893a891a851a850a891a451a484a354a3a18371837083a94387a184a1a3814381a08170818031))).map Grid.toRows)
private def box17503_14_gram2535_run0 : Option (Grid 11) := box17503_14_gram2535_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2535_run0_eq : (box17503_14_gram2533_right.bind (run row17503Orientation.signs 8 0x108551a4809484a340935092905254a140a1438192717251a031903150312170a31097a895a875a893a891a851a850a891a451a484a354a3a18371837083a94387a184a1a3814381a08170818031)) = box17503_14_gram2535_run0 := by decide +kernel

private def box17503_14_gram2535_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2535_run0.bind (run row17503Orientation.signs 8 0x108551a4809484a340935092905254a140a1438192717251a031903150312170a31097a895a875a893a891a851a850a891a451a484a354a3a18371837083))).map Grid.toRows)
private def box17503_14_gram2535_run8 : Option (Grid 11) := box17503_14_gram2535_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2535_run8_eq : (box17503_14_gram2535_run0.bind (run row17503Orientation.signs 8 0x108551a4809484a340935092905254a140a1438192717251a031903150312170a31097a895a875a893a891a851a850a891a451a484a354a3a18371837083)) = box17503_14_gram2535_run8 := by decide +kernel

private def box17503_14_gram2535_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2535_run8.bind (run row17503Orientation.signs 8 0x108551a4809484a340935092905254a140a1438192717251a031903150312170a31097a895a875a893a891a851a8))).map Grid.toRows)
private def box17503_14_gram2535_run16 : Option (Grid 11) := box17503_14_gram2535_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2535_run16_eq : (box17503_14_gram2535_run8.bind (run row17503Orientation.signs 8 0x108551a4809484a340935092905254a140a1438192717251a031903150312170a31097a895a875a893a891a851a8)) = box17503_14_gram2535_run16 := by decide +kernel

private def box17503_14_gram2535_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2535_run16.bind (run row17503Orientation.signs 8 0x108551a4809484a340935092905254a140a1438192717251a03190315031))).map Grid.toRows)
private def box17503_14_gram2535_run24 : Option (Grid 11) := box17503_14_gram2535_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2535_run24_eq : (box17503_14_gram2535_run16.bind (run row17503Orientation.signs 8 0x108551a4809484a340935092905254a140a1438192717251a03190315031)) = box17503_14_gram2535_run24 := by decide +kernel

private def box17503_14_gram2535_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2535_run24.bind (run row17503Orientation.signs 7 0x108551a4809484a3409350929052))).map Grid.toRows)
private def box17503_14_gram2535_run32 : Option (Grid 11) := box17503_14_gram2535_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2535_run32_eq : (box17503_14_gram2535_run24.bind (run row17503Orientation.signs 7 0x108551a4809484a3409350929052)) = box17503_14_gram2535_run32 := by decide +kernel

private theorem box17503_14_gram2535_run : box17503_14_gram2533_right.bind (run row17503Orientation.signs 39 0x108551a4809484a340935092905254a140a1438192717251a031903150312170a31097a895a875a893a891a851a850a891a451a484a354a3a18371837083a94387a184a1a3814381a08170818031) = box17503_14_gram2535_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x108551a4809484a340935092905254a140a1438192717251a031903150312170a31097a895a875a893a891a851a850a891a451a484a354a3a18371837083a94387a184a1a3814381a08170818031 box17503_14_gram2535_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x108551a4809484a340935092905254a140a1438192717251a031903150312170a31097a895a875a893a891a851a850a891a451a484a354a3a18371837083 box17503_14_gram2535_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x108551a4809484a340935092905254a140a1438192717251a031903150312170a31097a895a875a893a891a851a8 box17503_14_gram2535_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x108551a4809484a340935092905254a140a1438192717251a03190315031 box17503_14_gram2535_run24_eq (box17503_14_gram2535_run32_eq))))

def box17503_14_gram2535 : Tree 11 := .close 39 0x108551a4809484a340935092905254a140a1438192717251a031903150312170a31097a895a875a893a891a851a850a891a451a484a354a3a18371837083a94387a184a1a3814381a08170818031
private theorem box17503_14_gram2535_checked : box17503_14_gram2535.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2533_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2535_run (by decide +kernel)

def box17503_14_gram2533 : Tree 11 := .split 28 0x84a343817251a031503175a893a895a384a3a94384a1438193a853a851a851a487a384a3a18384a154a1a371a94191a851a8a183718387a1 1 8 (164730420639040) box17503_14_gram2534 box17503_14_gram2535
private theorem box17503_14_gram2533_checked : box17503_14_gram2533.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2532_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2533_run box17503_14_gram2533_left_eq box17503_14_gram2533_right_eq box17503_14_gram2534_checked box17503_14_gram2535_checked

private def box17503_14_gram2536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2532_right.bind (run row17503Orientation.signs 8 0x725175a893a853a851a487a384a354a151a851a4a183a94354a1a37151a4718354a195a893a851a887a3))).map Grid.toRows)
private def box17503_14_gram2536_run0 : Option (Grid 11) := box17503_14_gram2536_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2536_run0_eq : (box17503_14_gram2532_right.bind (run row17503Orientation.signs 8 0x725175a893a853a851a487a384a354a151a851a4a183a94354a1a37151a4718354a195a893a851a887a3)) = box17503_14_gram2536_run0 := by decide +kernel

private def box17503_14_gram2536_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2536_run0.bind (run row17503Orientation.signs 8 0x725175a893a853a851a487a384a354a151a851a4a183a94354a1))).map Grid.toRows)
private def box17503_14_gram2536_run8 : Option (Grid 11) := box17503_14_gram2536_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2536_run8_eq : (box17503_14_gram2536_run0.bind (run row17503Orientation.signs 8 0x725175a893a853a851a487a384a354a151a851a4a183a94354a1)) = box17503_14_gram2536_run8 := by decide +kernel

private def box17503_14_gram2536_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2536_run8.bind (run row17503Orientation.signs 5 0x725175a893a853a851a4))).map Grid.toRows)
private def box17503_14_gram2536_run16 : Option (Grid 11) := box17503_14_gram2536_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2536_run16_eq : (box17503_14_gram2536_run8.bind (run row17503Orientation.signs 5 0x725175a893a853a851a4)) = box17503_14_gram2536_run16 := by decide +kernel

private theorem box17503_14_gram2536_run : box17503_14_gram2532_right.bind (run row17503Orientation.signs 21 0x725175a893a853a851a487a384a354a151a851a4a183a94354a1a37151a4718354a195a893a851a887a3) = box17503_14_gram2536_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x725175a893a853a851a487a384a354a151a851a4a183a94354a1a37151a4718354a195a893a851a887a3 box17503_14_gram2536_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x725175a893a853a851a487a384a354a151a851a4a183a94354a1 box17503_14_gram2536_run8_eq (box17503_14_gram2536_run16_eq))

private def box17503_14_gram2536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2536_run16 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram2536_left : Option (Grid 11) := box17503_14_gram2536_leftRows.map Grid.ofRows
private theorem box17503_14_gram2536_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2536_run16 0 0 1 8 (164730420639040) false = box17503_14_gram2536_left := by decide +kernel

private def box17503_14_gram2536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2536_run16 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram2536_right : Option (Grid 11) := box17503_14_gram2536_rightRows.map Grid.ofRows
private theorem box17503_14_gram2536_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2536_run16 0 0 1 8 (164730420639040) true = box17503_14_gram2536_right := by decide +kernel

private def box17503_14_gram2537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2536_left.bind (run row17503Orientation.signs 8 0x7183908350a8a0834381a08150818031))).map Grid.toRows)
private def box17503_14_gram2537_run0 : Option (Grid 11) := box17503_14_gram2537_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2537_run0_eq : (box17503_14_gram2536_left.bind (run row17503Orientation.signs 8 0x7183908350a8a0834381a08150818031)) = box17503_14_gram2537_run0 := by decide +kernel

private theorem box17503_14_gram2537_run : box17503_14_gram2536_left.bind (run row17503Orientation.signs 8 0x7183908350a8a0834381a08150818031) = box17503_14_gram2537_run0 :=
  box17503_14_gram2537_run0_eq

private def box17503_14_gram2537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2537_run0 0 0 1 10 (186300948684368) false).map Grid.toRows)
private def box17503_14_gram2537_left : Option (Grid 11) := box17503_14_gram2537_leftRows.map Grid.ofRows
private theorem box17503_14_gram2537_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2537_run0 0 0 1 10 (186300948684368) false = box17503_14_gram2537_left := by decide +kernel

private def box17503_14_gram2537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2537_run0 0 0 1 10 (186300948684368) true).map Grid.toRows)
private def box17503_14_gram2537_right : Option (Grid 11) := box17503_14_gram2537_rightRows.map Grid.ofRows
private theorem box17503_14_gram2537_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2537_run0 0 0 1 10 (186300948684368) true = box17503_14_gram2537_right := by decide +kernel

private def box17503_14_gram2538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2537_left.bind (run row17503Orientation.signs 8 0x90844093905250a140a1a04184909520431093a890a8509840989285905292717251503182a0215097a895a851a495a3a94354a14381a25193a851a891a451a4a94384a154a140a1a371))).map Grid.toRows)
private def box17503_14_gram2538_run0 : Option (Grid 11) := box17503_14_gram2538_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2538_run0_eq : (box17503_14_gram2537_left.bind (run row17503Orientation.signs 8 0x90844093905250a140a1a04184909520431093a890a8509840989285905292717251503182a0215097a895a851a495a3a94354a14381a25193a851a891a451a4a94384a154a140a1a371)) = box17503_14_gram2538_run0 := by decide +kernel

private def box17503_14_gram2538_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2538_run0.bind (run row17503Orientation.signs 8 0x90844093905250a140a1a04184909520431093a890a8509840989285905292717251503182a0215097a895a851a495a3a94354a14381a25193a8))).map Grid.toRows)
private def box17503_14_gram2538_run8 : Option (Grid 11) := box17503_14_gram2538_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2538_run8_eq : (box17503_14_gram2538_run0.bind (run row17503Orientation.signs 8 0x90844093905250a140a1a04184909520431093a890a8509840989285905292717251503182a0215097a895a851a495a3a94354a14381a25193a8)) = box17503_14_gram2538_run8 := by decide +kernel

private def box17503_14_gram2538_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2538_run8.bind (run row17503Orientation.signs 8 0x90844093905250a140a1a04184909520431093a890a8509840989285905292717251503182a0215097a8))).map Grid.toRows)
private def box17503_14_gram2538_run16 : Option (Grid 11) := box17503_14_gram2538_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2538_run16_eq : (box17503_14_gram2538_run8.bind (run row17503Orientation.signs 8 0x90844093905250a140a1a04184909520431093a890a8509840989285905292717251503182a0215097a8)) = box17503_14_gram2538_run16 := by decide +kernel

private def box17503_14_gram2538_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2538_run16.bind (run row17503Orientation.signs 8 0x90844093905250a140a1a04184909520431093a890a850984098))).map Grid.toRows)
private def box17503_14_gram2538_run24 : Option (Grid 11) := box17503_14_gram2538_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2538_run24_eq : (box17503_14_gram2538_run16.bind (run row17503Orientation.signs 8 0x90844093905250a140a1a04184909520431093a890a850984098)) = box17503_14_gram2538_run24 := by decide +kernel

private def box17503_14_gram2538_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2538_run24.bind (run row17503Orientation.signs 5 0x90844093905250a140a1))).map Grid.toRows)
private def box17503_14_gram2538_run32 : Option (Grid 11) := box17503_14_gram2538_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2538_run32_eq : (box17503_14_gram2538_run24.bind (run row17503Orientation.signs 5 0x90844093905250a140a1)) = box17503_14_gram2538_run32 := by decide +kernel

private theorem box17503_14_gram2538_run : box17503_14_gram2537_left.bind (run row17503Orientation.signs 37 0x90844093905250a140a1a04184909520431093a890a8509840989285905292717251503182a0215097a895a851a495a3a94354a14381a25193a851a891a451a4a94384a154a140a1a371) = box17503_14_gram2538_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x90844093905250a140a1a04184909520431093a890a8509840989285905292717251503182a0215097a895a851a495a3a94354a14381a25193a851a891a451a4a94384a154a140a1a371 box17503_14_gram2538_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x90844093905250a140a1a04184909520431093a890a8509840989285905292717251503182a0215097a895a851a495a3a94354a14381a25193a8 box17503_14_gram2538_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x90844093905250a140a1a04184909520431093a890a8509840989285905292717251503182a0215097a8 box17503_14_gram2538_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x90844093905250a140a1a04184909520431093a890a850984098 box17503_14_gram2538_run24_eq (box17503_14_gram2538_run32_eq))))

def box17503_14_gram2538 : Tree 11 := .close 37 0x90844093905250a140a1a04184909520431093a890a8509840989285905292717251503182a0215097a895a851a495a3a94354a14381a25193a851a891a451a4a94384a154a140a1a371
private theorem box17503_14_gram2538_checked : box17503_14_gram2538.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2537_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2538_run (by decide +kernel)

private def box17503_14_gram2539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2537_right.bind (run row17503Orientation.signs 8 0x9052927172515031215097a875a851a890a850a891a451a495a3a1837183a94387a154a1a381a081a031))).map Grid.toRows)
private def box17503_14_gram2539_run0 : Option (Grid 11) := box17503_14_gram2539_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2539_run0_eq : (box17503_14_gram2537_right.bind (run row17503Orientation.signs 8 0x9052927172515031215097a875a851a890a850a891a451a495a3a1837183a94387a154a1a381a081a031)) = box17503_14_gram2539_run0 := by decide +kernel

private def box17503_14_gram2539_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2539_run0.bind (run row17503Orientation.signs 8 0x9052927172515031215097a875a851a890a850a891a451a495a3))).map Grid.toRows)
private def box17503_14_gram2539_run8 : Option (Grid 11) := box17503_14_gram2539_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2539_run8_eq : (box17503_14_gram2539_run0.bind (run row17503Orientation.signs 8 0x9052927172515031215097a875a851a890a850a891a451a495a3)) = box17503_14_gram2539_run8 := by decide +kernel

private def box17503_14_gram2539_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2539_run8.bind (run row17503Orientation.signs 5 0x90529271725150312150))).map Grid.toRows)
private def box17503_14_gram2539_run16 : Option (Grid 11) := box17503_14_gram2539_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2539_run16_eq : (box17503_14_gram2539_run8.bind (run row17503Orientation.signs 5 0x90529271725150312150)) = box17503_14_gram2539_run16 := by decide +kernel

private theorem box17503_14_gram2539_run : box17503_14_gram2537_right.bind (run row17503Orientation.signs 21 0x9052927172515031215097a875a851a890a850a891a451a495a3a1837183a94387a154a1a381a081a031) = box17503_14_gram2539_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x9052927172515031215097a875a851a890a850a891a451a495a3a1837183a94387a154a1a381a081a031 box17503_14_gram2539_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x9052927172515031215097a875a851a890a850a891a451a495a3 box17503_14_gram2539_run8_eq (box17503_14_gram2539_run16_eq))

def box17503_14_gram2539 : Tree 11 := .close 21 0x9052927172515031215097a875a851a890a850a891a451a495a3a1837183a94387a154a1a381a081a031
private theorem box17503_14_gram2539_checked : box17503_14_gram2539.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2537_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2539_run (by decide +kernel)

def box17503_14_gram2537 : Tree 11 := .split 8 0x7183908350a8a0834381a08150818031 1 10 (186300948684368) box17503_14_gram2538 box17503_14_gram2539
private theorem box17503_14_gram2537_checked : box17503_14_gram2537.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2536_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2537_run box17503_14_gram2537_left_eq box17503_14_gram2537_right_eq box17503_14_gram2538_checked box17503_14_gram2539_checked

private def box17503_14_gram2540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2536_right.bind (run row17503Orientation.signs 8 0x4098809484a34093905240a1a3914381508192717251a941a0315031849091802170913097a893a851a890a891a451a4a15495a384a371837083a943905254a140a14381a371927172515031217097a875a893a851a850a891a487a395a384a3a1837183a0837083a94387a184a1a3814381a081708150818031))).map Grid.toRows)
private def box17503_14_gram2540_run0 : Option (Grid 11) := box17503_14_gram2540_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2540_run0_eq : (box17503_14_gram2536_right.bind (run row17503Orientation.signs 8 0x4098809484a34093905240a1a3914381508192717251a941a0315031849091802170913097a893a851a890a891a451a4a15495a384a371837083a943905254a140a14381a371927172515031217097a875a893a851a850a891a487a395a384a3a1837183a0837083a94387a184a1a3814381a081708150818031)) = box17503_14_gram2540_run0 := by decide +kernel

private def box17503_14_gram2540_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2540_run0.bind (run row17503Orientation.signs 8 0x4098809484a34093905240a1a3914381508192717251a941a0315031849091802170913097a893a851a890a891a451a4a15495a384a371837083a943905254a140a14381a371927172515031217097a875a893a851a850a891a487a395a384a3a1837183a0837083a943))).map Grid.toRows)
private def box17503_14_gram2540_run8 : Option (Grid 11) := box17503_14_gram2540_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2540_run8_eq : (box17503_14_gram2540_run0.bind (run row17503Orientation.signs 8 0x4098809484a34093905240a1a3914381508192717251a941a0315031849091802170913097a893a851a890a891a451a4a15495a384a371837083a943905254a140a14381a371927172515031217097a875a893a851a850a891a487a395a384a3a1837183a0837083a943)) = box17503_14_gram2540_run8 := by decide +kernel

private def box17503_14_gram2540_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2540_run8.bind (run row17503Orientation.signs 8 0x4098809484a34093905240a1a3914381508192717251a941a0315031849091802170913097a893a851a890a891a451a4a15495a384a371837083a943905254a140a14381a371927172515031217097a875a893a851a850a891a4))).map Grid.toRows)
private def box17503_14_gram2540_run16 : Option (Grid 11) := box17503_14_gram2540_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2540_run16_eq : (box17503_14_gram2540_run8.bind (run row17503Orientation.signs 8 0x4098809484a34093905240a1a3914381508192717251a941a0315031849091802170913097a893a851a890a891a451a4a15495a384a371837083a943905254a140a14381a371927172515031217097a875a893a851a850a891a4)) = box17503_14_gram2540_run16 := by decide +kernel

private def box17503_14_gram2540_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2540_run16.bind (run row17503Orientation.signs 8 0x4098809484a34093905240a1a3914381508192717251a941a0315031849091802170913097a893a851a890a891a451a4a15495a384a371837083a943905254a140a14381a37192717251))).map Grid.toRows)
private def box17503_14_gram2540_run24 : Option (Grid 11) := box17503_14_gram2540_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2540_run24_eq : (box17503_14_gram2540_run16.bind (run row17503Orientation.signs 8 0x4098809484a34093905240a1a3914381508192717251a941a0315031849091802170913097a893a851a890a891a451a4a15495a384a371837083a943905254a140a14381a37192717251)) = box17503_14_gram2540_run24 := by decide +kernel

private def box17503_14_gram2540_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2540_run24.bind (run row17503Orientation.signs 8 0x4098809484a34093905240a1a3914381508192717251a941a0315031849091802170913097a893a851a890a891a451a4a15495a384a371837083))).map Grid.toRows)
private def box17503_14_gram2540_run32 : Option (Grid 11) := box17503_14_gram2540_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2540_run32_eq : (box17503_14_gram2540_run24.bind (run row17503Orientation.signs 8 0x4098809484a34093905240a1a3914381508192717251a941a0315031849091802170913097a893a851a890a891a451a4a15495a384a371837083)) = box17503_14_gram2540_run32 := by decide +kernel

private def box17503_14_gram2540_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2540_run32.bind (run row17503Orientation.signs 8 0x4098809484a34093905240a1a3914381508192717251a941a0315031849091802170913097a893a851a8))).map Grid.toRows)
private def box17503_14_gram2540_run40 : Option (Grid 11) := box17503_14_gram2540_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2540_run40_eq : (box17503_14_gram2540_run32.bind (run row17503Orientation.signs 8 0x4098809484a34093905240a1a3914381508192717251a941a0315031849091802170913097a893a851a8)) = box17503_14_gram2540_run40 := by decide +kernel

private def box17503_14_gram2540_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2540_run40.bind (run row17503Orientation.signs 8 0x4098809484a34093905240a1a3914381508192717251a941a031))).map Grid.toRows)
private def box17503_14_gram2540_run48 : Option (Grid 11) := box17503_14_gram2540_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2540_run48_eq : (box17503_14_gram2540_run40.bind (run row17503Orientation.signs 8 0x4098809484a34093905240a1a3914381508192717251a941a031)) = box17503_14_gram2540_run48 := by decide +kernel

private def box17503_14_gram2540_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2540_run48.bind (run row17503Orientation.signs 5 0x4098809484a340939052))).map Grid.toRows)
private def box17503_14_gram2540_run56 : Option (Grid 11) := box17503_14_gram2540_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2540_run56_eq : (box17503_14_gram2540_run48.bind (run row17503Orientation.signs 5 0x4098809484a340939052)) = box17503_14_gram2540_run56 := by decide +kernel

private theorem box17503_14_gram2540_run : box17503_14_gram2536_right.bind (run row17503Orientation.signs 61 0x4098809484a34093905240a1a3914381508192717251a941a0315031849091802170913097a893a851a890a891a451a4a15495a384a371837083a943905254a140a14381a371927172515031217097a875a893a851a850a891a487a395a384a3a1837183a0837083a94387a184a1a3814381a081708150818031) = box17503_14_gram2540_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x4098809484a34093905240a1a3914381508192717251a941a0315031849091802170913097a893a851a890a891a451a4a15495a384a371837083a943905254a140a14381a371927172515031217097a875a893a851a850a891a487a395a384a3a1837183a0837083a94387a184a1a3814381a081708150818031 box17503_14_gram2540_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x4098809484a34093905240a1a3914381508192717251a941a0315031849091802170913097a893a851a890a891a451a4a15495a384a371837083a943905254a140a14381a371927172515031217097a875a893a851a850a891a487a395a384a3a1837183a0837083a943 box17503_14_gram2540_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x4098809484a34093905240a1a3914381508192717251a941a0315031849091802170913097a893a851a890a891a451a4a15495a384a371837083a943905254a140a14381a371927172515031217097a875a893a851a850a891a4 box17503_14_gram2540_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x4098809484a34093905240a1a3914381508192717251a941a0315031849091802170913097a893a851a890a891a451a4a15495a384a371837083a943905254a140a14381a37192717251 box17503_14_gram2540_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x4098809484a34093905240a1a3914381508192717251a941a0315031849091802170913097a893a851a890a891a451a4a15495a384a371837083 box17503_14_gram2540_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x4098809484a34093905240a1a3914381508192717251a941a0315031849091802170913097a893a851a8 box17503_14_gram2540_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x4098809484a34093905240a1a3914381508192717251a941a031 box17503_14_gram2540_run48_eq (box17503_14_gram2540_run56_eq)))))))

def box17503_14_gram2540 : Tree 11 := .close 61 0x4098809484a34093905240a1a3914381508192717251a941a0315031849091802170913097a893a851a890a891a451a4a15495a384a371837083a943905254a140a14381a371927172515031217097a875a893a851a850a891a487a395a384a3a1837183a0837083a94387a184a1a3814381a081708150818031
private theorem box17503_14_gram2540_checked : box17503_14_gram2540.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2536_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2540_run (by decide +kernel)

def box17503_14_gram2536 : Tree 11 := .split 21 0x725175a893a853a851a487a384a354a151a851a4a183a94354a1a37151a4718354a195a893a851a887a3 1 8 (164730420639040) box17503_14_gram2537 box17503_14_gram2540
private theorem box17503_14_gram2536_checked : box17503_14_gram2536.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2532_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2536_run box17503_14_gram2536_left_eq box17503_14_gram2536_right_eq box17503_14_gram2537_checked box17503_14_gram2540_checked

def box17503_14_gram2532 : Tree 11 := .split 7 0x87a34381a37184a0718340a18031 8 10 (-40397740279893) box17503_14_gram2533 box17503_14_gram2536
private theorem box17503_14_gram2532_checked : box17503_14_gram2532.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2531_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2532_run box17503_14_gram2532_left_eq box17503_14_gram2532_right_eq box17503_14_gram2533_checked box17503_14_gram2536_checked

private def box17503_14_gram2541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2531_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_14_gram2541_run0 : Option (Grid 11) := box17503_14_gram2541_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2541_run0_eq : (box17503_14_gram2531_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_14_gram2541_run0 := by decide +kernel

private theorem box17503_14_gram2541_run : box17503_14_gram2531_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_14_gram2541_run0 :=
  box17503_14_gram2541_run0_eq

def box17503_14_gram2541 : Tree 11 := .close 1 0x8051
private theorem box17503_14_gram2541_checked : box17503_14_gram2541.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2531_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2541_run (by decide +kernel)

def box17503_14_gram2531 : Tree 11 := .split 12 0xa94151a454a1938191a451a454a1a94191a851a851a487a1 1 8 (176708850399454) box17503_14_gram2532 box17503_14_gram2541
private theorem box17503_14_gram2531_checked : box17503_14_gram2531.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2530_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2531_run box17503_14_gram2531_left_eq box17503_14_gram2531_right_eq box17503_14_gram2532_checked box17503_14_gram2541_checked

private def box17503_14_gram2542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2530_right.bind (run row17503Orientation.signs 5 0x51a454a153a851a851a4))).map Grid.toRows)
private def box17503_14_gram2542_run0 : Option (Grid 11) := box17503_14_gram2542_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2542_run0_eq : (box17503_14_gram2530_right.bind (run row17503Orientation.signs 5 0x51a454a153a851a851a4)) = box17503_14_gram2542_run0 := by decide +kernel

private theorem box17503_14_gram2542_run : box17503_14_gram2530_right.bind (run row17503Orientation.signs 5 0x51a454a153a851a851a4) = box17503_14_gram2542_run0 :=
  box17503_14_gram2542_run0_eq

private def box17503_14_gram2542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2542_run0 0 0 1 8 (176708850399454) false).map Grid.toRows)
private def box17503_14_gram2542_left : Option (Grid 11) := box17503_14_gram2542_leftRows.map Grid.ofRows
private theorem box17503_14_gram2542_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2542_run0 0 0 1 8 (176708850399454) false = box17503_14_gram2542_left := by decide +kernel

private def box17503_14_gram2542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2542_run0 0 0 1 8 (176708850399454) true).map Grid.toRows)
private def box17503_14_gram2542_right : Option (Grid 11) := box17503_14_gram2542_rightRows.map Grid.ofRows
private theorem box17503_14_gram2542_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2542_run0 0 0 1 8 (176708850399454) true = box17503_14_gram2542_right := by decide +kernel

private def box17503_14_gram2543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2542_left.bind (run row17503Orientation.signs 2 0x51838031))).map Grid.toRows)
private def box17503_14_gram2543_run0 : Option (Grid 11) := box17503_14_gram2543_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2543_run0_eq : (box17503_14_gram2542_left.bind (run row17503Orientation.signs 2 0x51838031)) = box17503_14_gram2543_run0 := by decide +kernel

private theorem box17503_14_gram2543_run : box17503_14_gram2542_left.bind (run row17503Orientation.signs 2 0x51838031) = box17503_14_gram2543_run0 :=
  box17503_14_gram2543_run0_eq

private def box17503_14_gram2543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2543_run0 0 0 1 10 (188337404563329) false).map Grid.toRows)
private def box17503_14_gram2543_left : Option (Grid 11) := box17503_14_gram2543_leftRows.map Grid.ofRows
private theorem box17503_14_gram2543_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2543_run0 0 0 1 10 (188337404563329) false = box17503_14_gram2543_left := by decide +kernel

private def box17503_14_gram2543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2543_run0 0 0 1 10 (188337404563329) true).map Grid.toRows)
private def box17503_14_gram2543_right : Option (Grid 11) := box17503_14_gram2543_rightRows.map Grid.ofRows
private theorem box17503_14_gram2543_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2543_run0 0 0 1 10 (188337404563329) true = box17503_14_gram2543_right := by decide +kernel

private def box17503_14_gram2544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2543_left.bind (run row17503Orientation.signs 7 0x51a454a1508151a454a151a454a1))).map Grid.toRows)
private def box17503_14_gram2544_run0 : Option (Grid 11) := box17503_14_gram2544_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2544_run0_eq : (box17503_14_gram2543_left.bind (run row17503Orientation.signs 7 0x51a454a1508151a454a151a454a1)) = box17503_14_gram2544_run0 := by decide +kernel

private theorem box17503_14_gram2544_run : box17503_14_gram2543_left.bind (run row17503Orientation.signs 7 0x51a454a1508151a454a151a454a1) = box17503_14_gram2544_run0 :=
  box17503_14_gram2544_run0_eq

private def box17503_14_gram2544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2544_run0 0 0 8 10 (-15741129565987) false).map Grid.toRows)
private def box17503_14_gram2544_left : Option (Grid 11) := box17503_14_gram2544_leftRows.map Grid.ofRows
private theorem box17503_14_gram2544_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2544_run0 0 0 8 10 (-15741129565987) false = box17503_14_gram2544_left := by decide +kernel

private def box17503_14_gram2544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2544_run0 0 0 8 10 (-15741129565987) true).map Grid.toRows)
private def box17503_14_gram2544_right : Option (Grid 11) := box17503_14_gram2544_rightRows.map Grid.ofRows
private theorem box17503_14_gram2544_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2544_run0 0 0 8 10 (-15741129565987) true = box17503_14_gram2544_right := by decide +kernel

private def box17503_14_gram2545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2544_left.bind (run row17503Orientation.signs 8 0x93a8a9419031503191a451a487a354a19381a371a94195a891a851a891a4))).map Grid.toRows)
private def box17503_14_gram2545_run0 : Option (Grid 11) := box17503_14_gram2545_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2545_run0_eq : (box17503_14_gram2544_left.bind (run row17503Orientation.signs 8 0x93a8a9419031503191a451a487a354a19381a371a94195a891a851a891a4)) = box17503_14_gram2545_run0 := by decide +kernel

private def box17503_14_gram2545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2545_run0.bind (run row17503Orientation.signs 7 0x93a8a9419031503191a451a487a3))).map Grid.toRows)
private def box17503_14_gram2545_run8 : Option (Grid 11) := box17503_14_gram2545_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2545_run8_eq : (box17503_14_gram2545_run0.bind (run row17503Orientation.signs 7 0x93a8a9419031503191a451a487a3)) = box17503_14_gram2545_run8 := by decide +kernel

private theorem box17503_14_gram2545_run : box17503_14_gram2544_left.bind (run row17503Orientation.signs 15 0x93a8a9419031503191a451a487a354a19381a371a94195a891a851a891a4) = box17503_14_gram2545_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x93a8a9419031503191a451a487a354a19381a371a94195a891a851a891a4 box17503_14_gram2545_run0_eq (box17503_14_gram2545_run8_eq)

private def box17503_14_gram2545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2545_run8 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram2545_left : Option (Grid 11) := box17503_14_gram2545_leftRows.map Grid.ofRows
private theorem box17503_14_gram2545_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2545_run8 0 0 1 8 (164730420639040) false = box17503_14_gram2545_left := by decide +kernel

private def box17503_14_gram2545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2545_run8 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram2545_right : Option (Grid 11) := box17503_14_gram2545_rightRows.map Grid.ofRows
private theorem box17503_14_gram2545_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2545_run8 0 0 1 8 (164730420639040) true = box17503_14_gram2545_right := by decide +kernel

private def box17503_14_gram2546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2545_left.bind (run row17503Orientation.signs 8 0x21505081503193a851a4a94354a1438153a851a884a1a3818031))).map Grid.toRows)
private def box17503_14_gram2546_run0 : Option (Grid 11) := box17503_14_gram2546_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2546_run0_eq : (box17503_14_gram2545_left.bind (run row17503Orientation.signs 8 0x21505081503193a851a4a94354a1438153a851a884a1a3818031)) = box17503_14_gram2546_run0 := by decide +kernel

private def box17503_14_gram2546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2546_run0.bind (run row17503Orientation.signs 5 0x21505081503193a851a4))).map Grid.toRows)
private def box17503_14_gram2546_run8 : Option (Grid 11) := box17503_14_gram2546_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2546_run8_eq : (box17503_14_gram2546_run0.bind (run row17503Orientation.signs 5 0x21505081503193a851a4)) = box17503_14_gram2546_run8 := by decide +kernel

private theorem box17503_14_gram2546_run : box17503_14_gram2545_left.bind (run row17503Orientation.signs 13 0x21505081503193a851a4a94354a1438153a851a884a1a3818031) = box17503_14_gram2546_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x21505081503193a851a4a94354a1438153a851a884a1a3818031 box17503_14_gram2546_run0_eq (box17503_14_gram2546_run8_eq)

private def box17503_14_gram2546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2546_run8 0 0 1 10 (182173251884852) false).map Grid.toRows)
private def box17503_14_gram2546_left : Option (Grid 11) := box17503_14_gram2546_leftRows.map Grid.ofRows
private theorem box17503_14_gram2546_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2546_run8 0 0 1 10 (182173251884852) false = box17503_14_gram2546_left := by decide +kernel

private def box17503_14_gram2546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2546_run8 0 0 1 10 (182173251884852) true).map Grid.toRows)
private def box17503_14_gram2546_right : Option (Grid 11) := box17503_14_gram2546_rightRows.map Grid.ofRows
private theorem box17503_14_gram2546_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2546_run8 0 0 1 10 (182173251884852) true = box17503_14_gram2546_right := by decide +kernel

private def box17503_14_gram2547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2546_left.bind (run row17503Orientation.signs 8 0x409880944093905250814051503193a890a8928551a4a943954354a1438182a051a851a484a154a1a081a251))).map Grid.toRows)
private def box17503_14_gram2547_run0 : Option (Grid 11) := box17503_14_gram2547_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2547_run0_eq : (box17503_14_gram2546_left.bind (run row17503Orientation.signs 8 0x409880944093905250814051503193a890a8928551a4a943954354a1438182a051a851a484a154a1a081a251)) = box17503_14_gram2547_run0 := by decide +kernel

private def box17503_14_gram2547_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2547_run0.bind (run row17503Orientation.signs 8 0x409880944093905250814051503193a890a8928551a4a943954354a1))).map Grid.toRows)
private def box17503_14_gram2547_run8 : Option (Grid 11) := box17503_14_gram2547_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2547_run8_eq : (box17503_14_gram2547_run0.bind (run row17503Orientation.signs 8 0x409880944093905250814051503193a890a8928551a4a943954354a1)) = box17503_14_gram2547_run8 := by decide +kernel

private def box17503_14_gram2547_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2547_run8.bind (run row17503Orientation.signs 6 0x409880944093905250814051))).map Grid.toRows)
private def box17503_14_gram2547_run16 : Option (Grid 11) := box17503_14_gram2547_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2547_run16_eq : (box17503_14_gram2547_run8.bind (run row17503Orientation.signs 6 0x409880944093905250814051)) = box17503_14_gram2547_run16 := by decide +kernel

private theorem box17503_14_gram2547_run : box17503_14_gram2546_left.bind (run row17503Orientation.signs 22 0x409880944093905250814051503193a890a8928551a4a943954354a1438182a051a851a484a154a1a081a251) = box17503_14_gram2547_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x409880944093905250814051503193a890a8928551a4a943954354a1438182a051a851a484a154a1a081a251 box17503_14_gram2547_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x409880944093905250814051503193a890a8928551a4a943954354a1 box17503_14_gram2547_run8_eq (box17503_14_gram2547_run16_eq))

def box17503_14_gram2547 : Tree 11 := .close 22 0x409880944093905250814051503193a890a8928551a4a943954354a1438182a051a851a484a154a1a081a251
private theorem box17503_14_gram2547_checked : box17503_14_gram2547.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2546_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2547_run (by decide +kernel)

private def box17503_14_gram2548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2546_right.bind (run row17503Orientation.signs 8 0x5410409884a5905254a195815081927172515031215097a875a851a891a451a47183a94387a184a154a1a381))).map Grid.toRows)
private def box17503_14_gram2548_run0 : Option (Grid 11) := box17503_14_gram2548_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2548_run0_eq : (box17503_14_gram2546_right.bind (run row17503Orientation.signs 8 0x5410409884a5905254a195815081927172515031215097a875a851a891a451a47183a94387a184a154a1a381)) = box17503_14_gram2548_run0 := by decide +kernel

private def box17503_14_gram2548_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2548_run0.bind (run row17503Orientation.signs 8 0x5410409884a5905254a195815081927172515031215097a875a851a8))).map Grid.toRows)
private def box17503_14_gram2548_run8 : Option (Grid 11) := box17503_14_gram2548_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2548_run8_eq : (box17503_14_gram2548_run0.bind (run row17503Orientation.signs 8 0x5410409884a5905254a195815081927172515031215097a875a851a8)) = box17503_14_gram2548_run8 := by decide +kernel

private def box17503_14_gram2548_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2548_run8.bind (run row17503Orientation.signs 6 0x5410409884a5905254a19581))).map Grid.toRows)
private def box17503_14_gram2548_run16 : Option (Grid 11) := box17503_14_gram2548_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2548_run16_eq : (box17503_14_gram2548_run8.bind (run row17503Orientation.signs 6 0x5410409884a5905254a19581)) = box17503_14_gram2548_run16 := by decide +kernel

private theorem box17503_14_gram2548_run : box17503_14_gram2546_right.bind (run row17503Orientation.signs 22 0x5410409884a5905254a195815081927172515031215097a875a851a891a451a47183a94387a184a154a1a381) = box17503_14_gram2548_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x5410409884a5905254a195815081927172515031215097a875a851a891a451a47183a94387a184a154a1a381 box17503_14_gram2548_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x5410409884a5905254a195815081927172515031215097a875a851a8 box17503_14_gram2548_run8_eq (box17503_14_gram2548_run16_eq))

def box17503_14_gram2548 : Tree 11 := .close 22 0x5410409884a5905254a195815081927172515031215097a875a851a891a451a47183a94387a184a154a1a381
private theorem box17503_14_gram2548_checked : box17503_14_gram2548.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2546_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2548_run (by decide +kernel)

def box17503_14_gram2546 : Tree 11 := .split 13 0x21505081503193a851a4a94354a1438153a851a884a1a3818031 1 10 (182173251884852) box17503_14_gram2547 box17503_14_gram2548
private theorem box17503_14_gram2546_checked : box17503_14_gram2546.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2545_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2546_run box17503_14_gram2546_left_eq box17503_14_gram2546_right_eq box17503_14_gram2547_checked box17503_14_gram2548_checked

private def box17503_14_gram2549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2545_right.bind (run row17503Orientation.signs 8 0x90529581927172515031215097a875a890a891a471835183a083a94387a1a38153814381508184518031))).map Grid.toRows)
private def box17503_14_gram2549_run0 : Option (Grid 11) := box17503_14_gram2549_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2549_run0_eq : (box17503_14_gram2545_right.bind (run row17503Orientation.signs 8 0x90529581927172515031215097a875a890a891a471835183a083a94387a1a38153814381508184518031)) = box17503_14_gram2549_run0 := by decide +kernel

private def box17503_14_gram2549_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2549_run0.bind (run row17503Orientation.signs 8 0x90529581927172515031215097a875a890a891a471835183a083))).map Grid.toRows)
private def box17503_14_gram2549_run8 : Option (Grid 11) := box17503_14_gram2549_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2549_run8_eq : (box17503_14_gram2549_run0.bind (run row17503Orientation.signs 8 0x90529581927172515031215097a875a890a891a471835183a083)) = box17503_14_gram2549_run8 := by decide +kernel

private def box17503_14_gram2549_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2549_run8.bind (run row17503Orientation.signs 5 0x90529581927172515031))).map Grid.toRows)
private def box17503_14_gram2549_run16 : Option (Grid 11) := box17503_14_gram2549_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2549_run16_eq : (box17503_14_gram2549_run8.bind (run row17503Orientation.signs 5 0x90529581927172515031)) = box17503_14_gram2549_run16 := by decide +kernel

private theorem box17503_14_gram2549_run : box17503_14_gram2545_right.bind (run row17503Orientation.signs 21 0x90529581927172515031215097a875a890a891a471835183a083a94387a1a38153814381508184518031) = box17503_14_gram2549_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x90529581927172515031215097a875a890a891a471835183a083a94387a1a38153814381508184518031 box17503_14_gram2549_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x90529581927172515031215097a875a890a891a471835183a083 box17503_14_gram2549_run8_eq (box17503_14_gram2549_run16_eq))

def box17503_14_gram2549 : Tree 11 := .close 21 0x90529581927172515031215097a875a890a891a471835183a083a94387a1a38153814381508184518031
private theorem box17503_14_gram2549_checked : box17503_14_gram2549.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2545_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2549_run (by decide +kernel)

def box17503_14_gram2545 : Tree 11 := .split 15 0x93a8a9419031503191a451a487a354a19381a371a94195a891a851a891a4 1 8 (164730420639040) box17503_14_gram2546 box17503_14_gram2549
private theorem box17503_14_gram2545_checked : box17503_14_gram2545.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2544_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2545_run box17503_14_gram2545_left_eq box17503_14_gram2545_right_eq box17503_14_gram2546_checked box17503_14_gram2549_checked

private def box17503_14_gram2550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2544_right.bind (run row17503Orientation.signs 8 0x409884a58094906254a14051923121503240431093a851a8429684a5928551a49184a1546054918354a195819381508165714351425132514051a941a341503164502150612051a884a582a551a49184a1546054918354a19381508165714351a251405190415031215051a884a591a451a4a15454a14051503175a853a851a887a5))).map Grid.toRows)
private def box17503_14_gram2550_run0 : Option (Grid 11) := box17503_14_gram2550_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2550_run0_eq : (box17503_14_gram2544_right.bind (run row17503Orientation.signs 8 0x409884a58094906254a14051923121503240431093a851a8429684a5928551a49184a1546054918354a195819381508165714351425132514051a941a341503164502150612051a884a582a551a49184a1546054918354a19381508165714351a251405190415031215051a884a591a451a4a15454a14051503175a853a851a887a5)) = box17503_14_gram2550_run0 := by decide +kernel

private def box17503_14_gram2550_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2550_run0.bind (run row17503Orientation.signs 8 0x409884a58094906254a14051923121503240431093a851a8429684a5928551a49184a1546054918354a195819381508165714351425132514051a941a341503164502150612051a884a582a551a49184a1546054918354a19381508165714351a251405190415031215051a884a591a451a4))).map Grid.toRows)
private def box17503_14_gram2550_run8 : Option (Grid 11) := box17503_14_gram2550_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2550_run8_eq : (box17503_14_gram2550_run0.bind (run row17503Orientation.signs 8 0x409884a58094906254a14051923121503240431093a851a8429684a5928551a49184a1546054918354a195819381508165714351425132514051a941a341503164502150612051a884a582a551a49184a1546054918354a19381508165714351a251405190415031215051a884a591a451a4)) = box17503_14_gram2550_run8 := by decide +kernel

private def box17503_14_gram2550_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2550_run8.bind (run row17503Orientation.signs 8 0x409884a58094906254a14051923121503240431093a851a8429684a5928551a49184a1546054918354a195819381508165714351425132514051a941a341503164502150612051a884a582a551a49184a1546054918354a19381508165714351a251))).map Grid.toRows)
private def box17503_14_gram2550_run16 : Option (Grid 11) := box17503_14_gram2550_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2550_run16_eq : (box17503_14_gram2550_run8.bind (run row17503Orientation.signs 8 0x409884a58094906254a14051923121503240431093a851a8429684a5928551a49184a1546054918354a195819381508165714351425132514051a941a341503164502150612051a884a582a551a49184a1546054918354a19381508165714351a251)) = box17503_14_gram2550_run16 := by decide +kernel

private def box17503_14_gram2550_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2550_run16.bind (run row17503Orientation.signs 8 0x409884a58094906254a14051923121503240431093a851a8429684a5928551a49184a1546054918354a195819381508165714351425132514051a941a341503164502150612051a884a582a551a49184a154))).map Grid.toRows)
private def box17503_14_gram2550_run24 : Option (Grid 11) := box17503_14_gram2550_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2550_run24_eq : (box17503_14_gram2550_run16.bind (run row17503Orientation.signs 8 0x409884a58094906254a14051923121503240431093a851a8429684a5928551a49184a1546054918354a195819381508165714351425132514051a941a341503164502150612051a884a582a551a49184a154)) = box17503_14_gram2550_run24 := by decide +kernel

private def box17503_14_gram2550_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2550_run24.bind (run row17503Orientation.signs 8 0x409884a58094906254a14051923121503240431093a851a8429684a5928551a49184a1546054918354a195819381508165714351425132514051a941a34150316450))).map Grid.toRows)
private def box17503_14_gram2550_run32 : Option (Grid 11) := box17503_14_gram2550_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2550_run32_eq : (box17503_14_gram2550_run24.bind (run row17503Orientation.signs 8 0x409884a58094906254a14051923121503240431093a851a8429684a5928551a49184a1546054918354a195819381508165714351425132514051a941a34150316450)) = box17503_14_gram2550_run32 := by decide +kernel

private def box17503_14_gram2550_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2550_run32.bind (run row17503Orientation.signs 8 0x409884a58094906254a14051923121503240431093a851a8429684a5928551a49184a1546054918354a19581938150816571))).map Grid.toRows)
private def box17503_14_gram2550_run40 : Option (Grid 11) := box17503_14_gram2550_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2550_run40_eq : (box17503_14_gram2550_run32.bind (run row17503Orientation.signs 8 0x409884a58094906254a14051923121503240431093a851a8429684a5928551a49184a1546054918354a19581938150816571)) = box17503_14_gram2550_run40 := by decide +kernel

private def box17503_14_gram2550_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2550_run40.bind (run row17503Orientation.signs 8 0x409884a58094906254a14051923121503240431093a851a8429684a5928551a49184))).map Grid.toRows)
private def box17503_14_gram2550_run48 : Option (Grid 11) := box17503_14_gram2550_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2550_run48_eq : (box17503_14_gram2550_run40.bind (run row17503Orientation.signs 8 0x409884a58094906254a14051923121503240431093a851a8429684a5928551a49184)) = box17503_14_gram2550_run48 := by decide +kernel

private def box17503_14_gram2550_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2550_run48.bind (run row17503Orientation.signs 8 0x409884a58094906254a14051923121503240))).map Grid.toRows)
private def box17503_14_gram2550_run56 : Option (Grid 11) := box17503_14_gram2550_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2550_run56_eq : (box17503_14_gram2550_run48.bind (run row17503Orientation.signs 8 0x409884a58094906254a14051923121503240)) = box17503_14_gram2550_run56 := by decide +kernel

private def box17503_14_gram2550_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2550_run56.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_14_gram2550_run64 : Option (Grid 11) := box17503_14_gram2550_run64Rows.map Grid.ofRows
private theorem box17503_14_gram2550_run64_eq : (box17503_14_gram2550_run56.bind (run row17503Orientation.signs 1 0x4098)) = box17503_14_gram2550_run64 := by decide +kernel

private theorem box17503_14_gram2550_run : box17503_14_gram2544_right.bind (run row17503Orientation.signs 65 0x409884a58094906254a14051923121503240431093a851a8429684a5928551a49184a1546054918354a195819381508165714351425132514051a941a341503164502150612051a884a582a551a49184a1546054918354a19381508165714351a251405190415031215051a884a591a451a4a15454a14051503175a853a851a887a5) = box17503_14_gram2550_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x409884a58094906254a14051923121503240431093a851a8429684a5928551a49184a1546054918354a195819381508165714351425132514051a941a341503164502150612051a884a582a551a49184a1546054918354a19381508165714351a251405190415031215051a884a591a451a4a15454a14051503175a853a851a887a5 box17503_14_gram2550_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x409884a58094906254a14051923121503240431093a851a8429684a5928551a49184a1546054918354a195819381508165714351425132514051a941a341503164502150612051a884a582a551a49184a1546054918354a19381508165714351a251405190415031215051a884a591a451a4 box17503_14_gram2550_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x409884a58094906254a14051923121503240431093a851a8429684a5928551a49184a1546054918354a195819381508165714351425132514051a941a341503164502150612051a884a582a551a49184a1546054918354a19381508165714351a251 box17503_14_gram2550_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x409884a58094906254a14051923121503240431093a851a8429684a5928551a49184a1546054918354a195819381508165714351425132514051a941a341503164502150612051a884a582a551a49184a154 box17503_14_gram2550_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x409884a58094906254a14051923121503240431093a851a8429684a5928551a49184a1546054918354a195819381508165714351425132514051a941a34150316450 box17503_14_gram2550_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x409884a58094906254a14051923121503240431093a851a8429684a5928551a49184a1546054918354a19581938150816571 box17503_14_gram2550_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x409884a58094906254a14051923121503240431093a851a8429684a5928551a49184 box17503_14_gram2550_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x409884a58094906254a14051923121503240 box17503_14_gram2550_run56_eq (box17503_14_gram2550_run64_eq))))))))

def box17503_14_gram2550 : Tree 11 := .close 65 0x409884a58094906254a14051923121503240431093a851a8429684a5928551a49184a1546054918354a195819381508165714351425132514051a941a341503164502150612051a884a582a551a49184a1546054918354a19381508165714351a251405190415031215051a884a591a451a4a15454a14051503175a853a851a887a5
private theorem box17503_14_gram2550_checked : box17503_14_gram2550.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2544_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2550_run (by decide +kernel)

def box17503_14_gram2544 : Tree 11 := .split 7 0x51a454a1508151a454a151a454a1 8 10 (-15741129565987) box17503_14_gram2545 box17503_14_gram2550
private theorem box17503_14_gram2544_checked : box17503_14_gram2544.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2543_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2544_run box17503_14_gram2544_left_eq box17503_14_gram2544_right_eq box17503_14_gram2545_checked box17503_14_gram2550_checked

private def box17503_14_gram2551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2543_right.bind (run row17503Orientation.signs 8 0x108551a454a151a4a154518354a1538151a454a1))).map Grid.toRows)
private def box17503_14_gram2551_run0 : Option (Grid 11) := box17503_14_gram2551_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2551_run0_eq : (box17503_14_gram2543_right.bind (run row17503Orientation.signs 8 0x108551a454a151a4a154518354a1538151a454a1)) = box17503_14_gram2551_run0 := by decide +kernel

private def box17503_14_gram2551_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2551_run0.bind (run row17503Orientation.signs 2 0x108551a4))).map Grid.toRows)
private def box17503_14_gram2551_run8 : Option (Grid 11) := box17503_14_gram2551_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2551_run8_eq : (box17503_14_gram2551_run0.bind (run row17503Orientation.signs 2 0x108551a4)) = box17503_14_gram2551_run8 := by decide +kernel

private theorem box17503_14_gram2551_run : box17503_14_gram2543_right.bind (run row17503Orientation.signs 10 0x108551a454a151a4a154518354a1538151a454a1) = box17503_14_gram2551_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x108551a454a151a4a154518354a1538151a454a1 box17503_14_gram2551_run0_eq (box17503_14_gram2551_run8_eq)

def box17503_14_gram2551 : Tree 11 := .close 10 0x108551a454a151a4a154518354a1538151a454a1
private theorem box17503_14_gram2551_checked : box17503_14_gram2551.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2543_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2551_run (by decide +kernel)

def box17503_14_gram2543 : Tree 11 := .split 2 0x51838031 1 10 (188337404563329) box17503_14_gram2544 box17503_14_gram2551
private theorem box17503_14_gram2543_checked : box17503_14_gram2543.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2542_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2543_run box17503_14_gram2543_left_eq box17503_14_gram2543_right_eq box17503_14_gram2544_checked box17503_14_gram2551_checked

private def box17503_14_gram2552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2542_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_14_gram2552_run0 : Option (Grid 11) := box17503_14_gram2552_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2552_run0_eq : (box17503_14_gram2542_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_14_gram2552_run0 := by decide +kernel

private theorem box17503_14_gram2552_run : box17503_14_gram2542_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_14_gram2552_run0 :=
  box17503_14_gram2552_run0_eq

def box17503_14_gram2552 : Tree 11 := .close 1 0x8051
private theorem box17503_14_gram2552_checked : box17503_14_gram2552.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2542_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2552_run (by decide +kernel)

def box17503_14_gram2542 : Tree 11 := .split 5 0x51a454a153a851a851a4 1 8 (176708850399454) box17503_14_gram2543 box17503_14_gram2552
private theorem box17503_14_gram2542_checked : box17503_14_gram2542.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2530_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2542_run box17503_14_gram2542_left_eq box17503_14_gram2542_right_eq box17503_14_gram2543_checked box17503_14_gram2552_checked

def box17503_14_gram2530 : Tree 11 := .split 2 0x87a1a031 8 10 (-28069434922940) box17503_14_gram2531 box17503_14_gram2542
theorem box17503_14_gram2530_checked : box17503_14_gram2530.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2438_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2530_run box17503_14_gram2530_left_eq box17503_14_gram2530_right_eq box17503_14_gram2531_checked box17503_14_gram2542_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
