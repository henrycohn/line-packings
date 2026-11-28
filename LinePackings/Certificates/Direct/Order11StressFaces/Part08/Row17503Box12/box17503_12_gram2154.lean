module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram2154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2074_right.bind (run row17503Orientation.signs 2 0x87a1a371))).map Grid.toRows)
private def box17503_12_gram2154_run0 : Option (Grid 11) := box17503_12_gram2154_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2154_run0_eq : (box17503_12_gram2074_right.bind (run row17503Orientation.signs 2 0x87a1a371)) = box17503_12_gram2154_run0 := by decide +kernel

private theorem box17503_12_gram2154_run : box17503_12_gram2074_right.bind (run row17503Orientation.signs 2 0x87a1a371) = box17503_12_gram2154_run0 :=
  box17503_12_gram2154_run0_eq

private def box17503_12_gram2154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2154_run0 0 0 8 10 (-25825980293136) false).map Grid.toRows)
private def box17503_12_gram2154_left : Option (Grid 11) := box17503_12_gram2154_leftRows.map Grid.ofRows
private theorem box17503_12_gram2154_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2154_run0 0 0 8 10 (-25825980293136) false = box17503_12_gram2154_left := by decide +kernel

private def box17503_12_gram2154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2154_run0 0 0 8 10 (-25825980293136) true).map Grid.toRows)
private def box17503_12_gram2154_right : Option (Grid 11) := box17503_12_gram2154_rightRows.map Grid.ofRows
private theorem box17503_12_gram2154_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2154_run0 0 0 8 10 (-25825980293136) true = box17503_12_gram2154_right := by decide +kernel

private def box17503_12_gram2155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2154_left.bind (run row17503Orientation.signs 6 0x51a454a151a4518391a887a1))).map Grid.toRows)
private def box17503_12_gram2155_run0 : Option (Grid 11) := box17503_12_gram2155_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2155_run0_eq : (box17503_12_gram2154_left.bind (run row17503Orientation.signs 6 0x51a454a151a4518391a887a1)) = box17503_12_gram2155_run0 := by decide +kernel

private theorem box17503_12_gram2155_run : box17503_12_gram2154_left.bind (run row17503Orientation.signs 6 0x51a454a151a4518391a887a1) = box17503_12_gram2155_run0 :=
  box17503_12_gram2155_run0_eq

private def box17503_12_gram2155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2155_run0 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram2155_left : Option (Grid 11) := box17503_12_gram2155_leftRows.map Grid.ofRows
private theorem box17503_12_gram2155_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2155_run0 0 0 1 8 (175674654394200) false = box17503_12_gram2155_left := by decide +kernel

private def box17503_12_gram2155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2155_run0 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram2155_right : Option (Grid 11) := box17503_12_gram2155_rightRows.map Grid.ofRows
private theorem box17503_12_gram2155_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2155_run0 0 0 1 8 (175674654394200) true = box17503_12_gram2155_right := by decide +kernel

private def box17503_12_gram2156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2155_left.bind (run row17503Orientation.signs 6 0x87a3a371718387a393818031))).map Grid.toRows)
private def box17503_12_gram2156_run0 : Option (Grid 11) := box17503_12_gram2156_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2156_run0_eq : (box17503_12_gram2155_left.bind (run row17503Orientation.signs 6 0x87a3a371718387a393818031)) = box17503_12_gram2156_run0 := by decide +kernel

private theorem box17503_12_gram2156_run : box17503_12_gram2155_left.bind (run row17503Orientation.signs 6 0x87a3a371718387a393818031) = box17503_12_gram2156_run0 :=
  box17503_12_gram2156_run0_eq

private def box17503_12_gram2156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2156_run0 0 0 1 10 (187378836967208) false).map Grid.toRows)
private def box17503_12_gram2156_left : Option (Grid 11) := box17503_12_gram2156_leftRows.map Grid.ofRows
private theorem box17503_12_gram2156_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2156_run0 0 0 1 10 (187378836967208) false = box17503_12_gram2156_left := by decide +kernel

private def box17503_12_gram2156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2156_run0 0 0 1 10 (187378836967208) true).map Grid.toRows)
private def box17503_12_gram2156_right : Option (Grid 11) := box17503_12_gram2156_rightRows.map Grid.ofRows
private theorem box17503_12_gram2156_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2156_run0 0 0 1 10 (187378836967208) true = box17503_12_gram2156_right := by decide +kernel

private def box17503_12_gram2157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2156_left.bind (run row17503Orientation.signs 8 0x508184a551a454a1a94151a891a4a031))).map Grid.toRows)
private def box17503_12_gram2157_run0 : Option (Grid 11) := box17503_12_gram2157_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2157_run0_eq : (box17503_12_gram2156_left.bind (run row17503Orientation.signs 8 0x508184a551a454a1a94151a891a4a031)) = box17503_12_gram2157_run0 := by decide +kernel

private theorem box17503_12_gram2157_run : box17503_12_gram2156_left.bind (run row17503Orientation.signs 8 0x508184a551a454a1a94151a891a4a031) = box17503_12_gram2157_run0 :=
  box17503_12_gram2157_run0_eq

private def box17503_12_gram2157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2157_run0 0 0 8 10 (-38253123114219) false).map Grid.toRows)
private def box17503_12_gram2157_left : Option (Grid 11) := box17503_12_gram2157_leftRows.map Grid.ofRows
private theorem box17503_12_gram2157_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2157_run0 0 0 8 10 (-38253123114219) false = box17503_12_gram2157_left := by decide +kernel

private def box17503_12_gram2157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2157_run0 0 0 8 10 (-38253123114219) true).map Grid.toRows)
private def box17503_12_gram2157_right : Option (Grid 11) := box17503_12_gram2157_rightRows.map Grid.ofRows
private theorem box17503_12_gram2157_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2157_run0 0 0 8 10 (-38253123114219) true = box17503_12_gram2157_right := by decide +kernel

private def box17503_12_gram2158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2157_left.bind (run row17503Orientation.signs 8 0x84a5a25151a454a1725193a851a4a94354a151a47183954354a175a893a853a851a487a354a14381a371a94191a851a8718387a184a1))).map Grid.toRows)
private def box17503_12_gram2158_run0 : Option (Grid 11) := box17503_12_gram2158_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2158_run0_eq : (box17503_12_gram2157_left.bind (run row17503Orientation.signs 8 0x84a5a25151a454a1725193a851a4a94354a151a47183954354a175a893a853a851a487a354a14381a371a94191a851a8718387a184a1)) = box17503_12_gram2158_run0 := by decide +kernel

private def box17503_12_gram2158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2158_run0.bind (run row17503Orientation.signs 8 0x84a5a25151a454a1725193a851a4a94354a151a47183954354a175a893a853a851a487a354a1))).map Grid.toRows)
private def box17503_12_gram2158_run8 : Option (Grid 11) := box17503_12_gram2158_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2158_run8_eq : (box17503_12_gram2158_run0.bind (run row17503Orientation.signs 8 0x84a5a25151a454a1725193a851a4a94354a151a47183954354a175a893a853a851a487a354a1)) = box17503_12_gram2158_run8 := by decide +kernel

private def box17503_12_gram2158_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2158_run8.bind (run row17503Orientation.signs 8 0x84a5a25151a454a1725193a851a4a94354a151a47183))).map Grid.toRows)
private def box17503_12_gram2158_run16 : Option (Grid 11) := box17503_12_gram2158_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2158_run16_eq : (box17503_12_gram2158_run8.bind (run row17503Orientation.signs 8 0x84a5a25151a454a1725193a851a4a94354a151a47183)) = box17503_12_gram2158_run16 := by decide +kernel

private def box17503_12_gram2158_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2158_run16.bind (run row17503Orientation.signs 3 0x84a5a25151a4))).map Grid.toRows)
private def box17503_12_gram2158_run24 : Option (Grid 11) := box17503_12_gram2158_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2158_run24_eq : (box17503_12_gram2158_run16.bind (run row17503Orientation.signs 3 0x84a5a25151a4)) = box17503_12_gram2158_run24 := by decide +kernel

private theorem box17503_12_gram2158_run : box17503_12_gram2157_left.bind (run row17503Orientation.signs 27 0x84a5a25151a454a1725193a851a4a94354a151a47183954354a175a893a853a851a487a354a14381a371a94191a851a8718387a184a1) = box17503_12_gram2158_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x84a5a25151a454a1725193a851a4a94354a151a47183954354a175a893a853a851a487a354a14381a371a94191a851a8718387a184a1 box17503_12_gram2158_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x84a5a25151a454a1725193a851a4a94354a151a47183954354a175a893a853a851a487a354a1 box17503_12_gram2158_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x84a5a25151a454a1725193a851a4a94354a151a47183 box17503_12_gram2158_run16_eq (box17503_12_gram2158_run24_eq)))

private def box17503_12_gram2158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2158_run24 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram2158_left : Option (Grid 11) := box17503_12_gram2158_leftRows.map Grid.ofRows
private theorem box17503_12_gram2158_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2158_run24 0 0 1 8 (163608991697155) false = box17503_12_gram2158_left := by decide +kernel

private def box17503_12_gram2158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2158_run24 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram2158_right : Option (Grid 11) := box17503_12_gram2158_rightRows.map Grid.ofRows
private theorem box17503_12_gram2158_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2158_run24 0 0 1 8 (163608991697155) true = box17503_12_gram2158_right := by decide +kernel

private def box17503_12_gram2159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2158_left.bind (run row17503Orientation.signs 8 0x312032a993a821988295a285928591a4a9434381a37182a08490918095a890a8a285a29371839083a943905240a14381a3719271725182a0215097a895a893a851a850a891a487a37183a083a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_12_gram2159_run0 : Option (Grid 11) := box17503_12_gram2159_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2159_run0_eq : (box17503_12_gram2158_left.bind (run row17503Orientation.signs 8 0x312032a993a821988295a285928591a4a9434381a37182a08490918095a890a8a285a29371839083a943905240a14381a3719271725182a0215097a895a893a851a850a891a487a37183a083a94384a1a3814381a0818031)) = box17503_12_gram2159_run0 := by decide +kernel

private def box17503_12_gram2159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2159_run0.bind (run row17503Orientation.signs 8 0x312032a993a821988295a285928591a4a9434381a37182a08490918095a890a8a285a29371839083a943905240a14381a3719271725182a0215097a895a893a851a850a891a487a3))).map Grid.toRows)
private def box17503_12_gram2159_run8 : Option (Grid 11) := box17503_12_gram2159_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2159_run8_eq : (box17503_12_gram2159_run0.bind (run row17503Orientation.signs 8 0x312032a993a821988295a285928591a4a9434381a37182a08490918095a890a8a285a29371839083a943905240a14381a3719271725182a0215097a895a893a851a850a891a487a3)) = box17503_12_gram2159_run8 := by decide +kernel

private def box17503_12_gram2159_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2159_run8.bind (run row17503Orientation.signs 8 0x312032a993a821988295a285928591a4a9434381a37182a08490918095a890a8a285a29371839083a943905240a14381a3719271725182a0))).map Grid.toRows)
private def box17503_12_gram2159_run16 : Option (Grid 11) := box17503_12_gram2159_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2159_run16_eq : (box17503_12_gram2159_run8.bind (run row17503Orientation.signs 8 0x312032a993a821988295a285928591a4a9434381a37182a08490918095a890a8a285a29371839083a943905240a14381a3719271725182a0)) = box17503_12_gram2159_run16 := by decide +kernel

private def box17503_12_gram2159_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2159_run16.bind (run row17503Orientation.signs 8 0x312032a993a821988295a285928591a4a9434381a37182a08490918095a890a8a285a29371839083))).map Grid.toRows)
private def box17503_12_gram2159_run24 : Option (Grid 11) := box17503_12_gram2159_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2159_run24_eq : (box17503_12_gram2159_run16.bind (run row17503Orientation.signs 8 0x312032a993a821988295a285928591a4a9434381a37182a08490918095a890a8a285a29371839083)) = box17503_12_gram2159_run24 := by decide +kernel

private def box17503_12_gram2159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2159_run24.bind (run row17503Orientation.signs 8 0x312032a993a821988295a285928591a4a9434381a37182a0))).map Grid.toRows)
private def box17503_12_gram2159_run32 : Option (Grid 11) := box17503_12_gram2159_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2159_run32_eq : (box17503_12_gram2159_run24.bind (run row17503Orientation.signs 8 0x312032a993a821988295a285928591a4a9434381a37182a0)) = box17503_12_gram2159_run32 := by decide +kernel

private def box17503_12_gram2159_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2159_run32.bind (run row17503Orientation.signs 4 0x312032a993a82198))).map Grid.toRows)
private def box17503_12_gram2159_run40 : Option (Grid 11) := box17503_12_gram2159_run40Rows.map Grid.ofRows
private theorem box17503_12_gram2159_run40_eq : (box17503_12_gram2159_run32.bind (run row17503Orientation.signs 4 0x312032a993a82198)) = box17503_12_gram2159_run40 := by decide +kernel

private theorem box17503_12_gram2159_run : box17503_12_gram2158_left.bind (run row17503Orientation.signs 44 0x312032a993a821988295a285928591a4a9434381a37182a08490918095a890a8a285a29371839083a943905240a14381a3719271725182a0215097a895a893a851a850a891a487a37183a083a94384a1a3814381a0818031) = box17503_12_gram2159_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x312032a993a821988295a285928591a4a9434381a37182a08490918095a890a8a285a29371839083a943905240a14381a3719271725182a0215097a895a893a851a850a891a487a37183a083a94384a1a3814381a0818031 box17503_12_gram2159_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x312032a993a821988295a285928591a4a9434381a37182a08490918095a890a8a285a29371839083a943905240a14381a3719271725182a0215097a895a893a851a850a891a487a3 box17503_12_gram2159_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x312032a993a821988295a285928591a4a9434381a37182a08490918095a890a8a285a29371839083a943905240a14381a3719271725182a0 box17503_12_gram2159_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x312032a993a821988295a285928591a4a9434381a37182a08490918095a890a8a285a29371839083 box17503_12_gram2159_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a993a821988295a285928591a4a9434381a37182a0 box17503_12_gram2159_run32_eq (box17503_12_gram2159_run40_eq)))))

def box17503_12_gram2159 : Tree 11 := .close 44 0x312032a993a821988295a285928591a4a9434381a37182a08490918095a890a8a285a29371839083a943905240a14381a3719271725182a0215097a895a893a851a850a891a487a37183a083a94384a1a3814381a0818031
private theorem box17503_12_gram2159_checked : box17503_12_gram2159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2158_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2159_run (by decide +kernel)

private def box17503_12_gram2160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2158_right.bind (run row17503Orientation.signs 8 0x9320321032a993a890a892a3a943905243819271a25172515031217097a895a875a893a851a850a891a484a371837083a94387a184a170a1a3814381a0818031))).map Grid.toRows)
private def box17503_12_gram2160_run0 : Option (Grid 11) := box17503_12_gram2160_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2160_run0_eq : (box17503_12_gram2158_right.bind (run row17503Orientation.signs 8 0x9320321032a993a890a892a3a943905243819271a25172515031217097a895a875a893a851a850a891a484a371837083a94387a184a170a1a3814381a0818031)) = box17503_12_gram2160_run0 := by decide +kernel

private def box17503_12_gram2160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2160_run0.bind (run row17503Orientation.signs 8 0x9320321032a993a890a892a3a943905243819271a25172515031217097a895a875a893a851a850a891a484a371837083))).map Grid.toRows)
private def box17503_12_gram2160_run8 : Option (Grid 11) := box17503_12_gram2160_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2160_run8_eq : (box17503_12_gram2160_run0.bind (run row17503Orientation.signs 8 0x9320321032a993a890a892a3a943905243819271a25172515031217097a895a875a893a851a850a891a484a371837083)) = box17503_12_gram2160_run8 := by decide +kernel

private def box17503_12_gram2160_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2160_run8.bind (run row17503Orientation.signs 8 0x9320321032a993a890a892a3a943905243819271a25172515031217097a895a8))).map Grid.toRows)
private def box17503_12_gram2160_run16 : Option (Grid 11) := box17503_12_gram2160_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2160_run16_eq : (box17503_12_gram2160_run8.bind (run row17503Orientation.signs 8 0x9320321032a993a890a892a3a943905243819271a25172515031217097a895a8)) = box17503_12_gram2160_run16 := by decide +kernel

private def box17503_12_gram2160_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2160_run16.bind (run row17503Orientation.signs 8 0x9320321032a993a890a892a3a9439052))).map Grid.toRows)
private def box17503_12_gram2160_run24 : Option (Grid 11) := box17503_12_gram2160_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2160_run24_eq : (box17503_12_gram2160_run16.bind (run row17503Orientation.signs 8 0x9320321032a993a890a892a3a9439052)) = box17503_12_gram2160_run24 := by decide +kernel

private theorem box17503_12_gram2160_run : box17503_12_gram2158_right.bind (run row17503Orientation.signs 32 0x9320321032a993a890a892a3a943905243819271a25172515031217097a895a875a893a851a850a891a484a371837083a94387a184a170a1a3814381a0818031) = box17503_12_gram2160_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x9320321032a993a890a892a3a943905243819271a25172515031217097a895a875a893a851a850a891a484a371837083a94387a184a170a1a3814381a0818031 box17503_12_gram2160_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x9320321032a993a890a892a3a943905243819271a25172515031217097a895a875a893a851a850a891a484a371837083 box17503_12_gram2160_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x9320321032a993a890a892a3a943905243819271a25172515031217097a895a8 box17503_12_gram2160_run16_eq (box17503_12_gram2160_run24_eq)))

def box17503_12_gram2160 : Tree 11 := .close 32 0x9320321032a993a890a892a3a943905243819271a25172515031217097a895a875a893a851a850a891a484a371837083a94387a184a170a1a3814381a0818031
private theorem box17503_12_gram2160_checked : box17503_12_gram2160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2158_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2160_run (by decide +kernel)

def box17503_12_gram2158 : Tree 11 := .split 27 0x84a5a25151a454a1725193a851a4a94354a151a47183954354a175a893a853a851a487a354a14381a371a94191a851a8718387a184a1 1 8 (163608991697155) box17503_12_gram2159 box17503_12_gram2160
private theorem box17503_12_gram2158_checked : box17503_12_gram2158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2157_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2158_run box17503_12_gram2158_left_eq box17503_12_gram2158_right_eq box17503_12_gram2159_checked box17503_12_gram2160_checked

private def box17503_12_gram2161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2157_right.bind (run row17503Orientation.signs 6 0x93a884a551a454a1903151a8))).map Grid.toRows)
private def box17503_12_gram2161_run0 : Option (Grid 11) := box17503_12_gram2161_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2161_run0_eq : (box17503_12_gram2157_right.bind (run row17503Orientation.signs 6 0x93a884a551a454a1903151a8)) = box17503_12_gram2161_run0 := by decide +kernel

private theorem box17503_12_gram2161_run : box17503_12_gram2157_right.bind (run row17503Orientation.signs 6 0x93a884a551a454a1903151a8) = box17503_12_gram2161_run0 :=
  box17503_12_gram2161_run0_eq

private def box17503_12_gram2161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2161_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram2161_left : Option (Grid 11) := box17503_12_gram2161_leftRows.map Grid.ofRows
private theorem box17503_12_gram2161_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2161_run0 0 0 1 8 (163608991697155) false = box17503_12_gram2161_left := by decide +kernel

private def box17503_12_gram2161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2161_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram2161_right : Option (Grid 11) := box17503_12_gram2161_rightRows.map Grid.ofRows
private theorem box17503_12_gram2161_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2161_run0 0 0 1 8 (163608991697155) true = box17503_12_gram2161_right := by decide +kernel

private def box17503_12_gram2162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2161_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093a84381a25153a851a8a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_12_gram2162_run0 : Option (Grid 11) := box17503_12_gram2162_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2162_run0_eq : (box17503_12_gram2161_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093a84381a25153a851a8a94384a1a3814381a08150818031)) = box17503_12_gram2162_run0 := by decide +kernel

private def box17503_12_gram2162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2162_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093a84381a25153a8))).map Grid.toRows)
private def box17503_12_gram2162_run8 : Option (Grid 11) := box17503_12_gram2162_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2162_run8_eq : (box17503_12_gram2162_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093a84381a25153a8)) = box17503_12_gram2162_run8 := by decide +kernel

private def box17503_12_gram2162_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2162_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_12_gram2162_run16 : Option (Grid 11) := box17503_12_gram2162_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2162_run16_eq : (box17503_12_gram2162_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_12_gram2162_run16 := by decide +kernel

private theorem box17503_12_gram2162_run : box17503_12_gram2161_left.bind (run row17503Orientation.signs 20 0xa28582a0a28582a0a28582a0a28582a093a84381a25153a851a8a94384a1a3814381a08150818031) = box17503_12_gram2162_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa28582a0a28582a0a28582a0a28582a093a84381a25153a851a8a94384a1a3814381a08150818031 box17503_12_gram2162_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a093a84381a25153a8 box17503_12_gram2162_run8_eq (box17503_12_gram2162_run16_eq))

private def box17503_12_gram2162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2162_run16 0 0 1 10 (181165265556666) false).map Grid.toRows)
private def box17503_12_gram2162_left : Option (Grid 11) := box17503_12_gram2162_leftRows.map Grid.ofRows
private theorem box17503_12_gram2162_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2162_run16 0 0 1 10 (181165265556666) false = box17503_12_gram2162_left := by decide +kernel

private def box17503_12_gram2162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2162_run16 0 0 1 10 (181165265556666) true).map Grid.toRows)
private def box17503_12_gram2162_right : Option (Grid 11) := box17503_12_gram2162_rightRows.map Grid.ofRows
private theorem box17503_12_gram2162_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2162_run16 0 0 1 10 (181165265556666) true = box17503_12_gram2162_right := by decide +kernel

private def box17503_12_gram2163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2162_left.bind (run row17503Orientation.signs 8 0x84104098905295a850a89285a943954384a154a140a1a081))).map Grid.toRows)
private def box17503_12_gram2163_run0 : Option (Grid 11) := box17503_12_gram2163_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2163_run0_eq : (box17503_12_gram2162_left.bind (run row17503Orientation.signs 8 0x84104098905295a850a89285a943954384a154a140a1a081)) = box17503_12_gram2163_run0 := by decide +kernel

private def box17503_12_gram2163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2163_run0.bind (run row17503Orientation.signs 4 0x84104098905295a8))).map Grid.toRows)
private def box17503_12_gram2163_run8 : Option (Grid 11) := box17503_12_gram2163_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2163_run8_eq : (box17503_12_gram2163_run0.bind (run row17503Orientation.signs 4 0x84104098905295a8)) = box17503_12_gram2163_run8 := by decide +kernel

private theorem box17503_12_gram2163_run : box17503_12_gram2162_left.bind (run row17503Orientation.signs 12 0x84104098905295a850a89285a943954384a154a140a1a081) = box17503_12_gram2163_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x84104098905295a850a89285a943954384a154a140a1a081 box17503_12_gram2163_run0_eq (box17503_12_gram2163_run8_eq)

def box17503_12_gram2163 : Tree 11 := .close 12 0x84104098905295a850a89285a943954384a154a140a1a081
private theorem box17503_12_gram2163_checked : box17503_12_gram2163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2162_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2163_run (by decide +kernel)

private def box17503_12_gram2164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2162_right.bind (run row17503Orientation.signs 8 0x8094409390524381503195a893a851a890a850a851a495a392a3a94384a154a140a1a381a081a031))).map Grid.toRows)
private def box17503_12_gram2164_run0 : Option (Grid 11) := box17503_12_gram2164_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2164_run0_eq : (box17503_12_gram2162_right.bind (run row17503Orientation.signs 8 0x8094409390524381503195a893a851a890a850a851a495a392a3a94384a154a140a1a381a081a031)) = box17503_12_gram2164_run0 := by decide +kernel

private def box17503_12_gram2164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2164_run0.bind (run row17503Orientation.signs 8 0x8094409390524381503195a893a851a890a850a851a495a3))).map Grid.toRows)
private def box17503_12_gram2164_run8 : Option (Grid 11) := box17503_12_gram2164_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2164_run8_eq : (box17503_12_gram2164_run0.bind (run row17503Orientation.signs 8 0x8094409390524381503195a893a851a890a850a851a495a3)) = box17503_12_gram2164_run8 := by decide +kernel

private def box17503_12_gram2164_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2164_run8.bind (run row17503Orientation.signs 4 0x8094409390524381))).map Grid.toRows)
private def box17503_12_gram2164_run16 : Option (Grid 11) := box17503_12_gram2164_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2164_run16_eq : (box17503_12_gram2164_run8.bind (run row17503Orientation.signs 4 0x8094409390524381)) = box17503_12_gram2164_run16 := by decide +kernel

private theorem box17503_12_gram2164_run : box17503_12_gram2162_right.bind (run row17503Orientation.signs 20 0x8094409390524381503195a893a851a890a850a851a495a392a3a94384a154a140a1a381a081a031) = box17503_12_gram2164_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8094409390524381503195a893a851a890a850a851a495a392a3a94384a154a140a1a381a081a031 box17503_12_gram2164_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8094409390524381503195a893a851a890a850a851a495a3 box17503_12_gram2164_run8_eq (box17503_12_gram2164_run16_eq))

def box17503_12_gram2164 : Tree 11 := .close 20 0x8094409390524381503195a893a851a890a850a851a495a392a3a94384a154a140a1a381a081a031
private theorem box17503_12_gram2164_checked : box17503_12_gram2164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2162_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2164_run (by decide +kernel)

def box17503_12_gram2162 : Tree 11 := .split 20 0xa28582a0a28582a0a28582a0a28582a093a84381a25153a851a8a94384a1a3814381a08150818031 1 10 (181165265556666) box17503_12_gram2163 box17503_12_gram2164
private theorem box17503_12_gram2162_checked : box17503_12_gram2162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2161_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2162_run box17503_12_gram2162_left_eq box17503_12_gram2162_right_eq box17503_12_gram2163_checked box17503_12_gram2164_checked

private def box17503_12_gram2165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2161_right.bind (run row17503Orientation.signs 8 0x8410409884a580944093905254a15081927172515031215097a895a893a890a884a591a451a4a943954354a140a14381503175a893a853a851a87183a94387a184a1a3814381a08150818031))).map Grid.toRows)
private def box17503_12_gram2165_run0 : Option (Grid 11) := box17503_12_gram2165_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2165_run0_eq : (box17503_12_gram2161_right.bind (run row17503Orientation.signs 8 0x8410409884a580944093905254a15081927172515031215097a895a893a890a884a591a451a4a943954354a140a14381503175a893a853a851a87183a94387a184a1a3814381a08150818031)) = box17503_12_gram2165_run0 := by decide +kernel

private def box17503_12_gram2165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2165_run0.bind (run row17503Orientation.signs 8 0x8410409884a580944093905254a15081927172515031215097a895a893a890a884a591a451a4a943954354a140a14381503175a893a853a851a87183))).map Grid.toRows)
private def box17503_12_gram2165_run8 : Option (Grid 11) := box17503_12_gram2165_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2165_run8_eq : (box17503_12_gram2165_run0.bind (run row17503Orientation.signs 8 0x8410409884a580944093905254a15081927172515031215097a895a893a890a884a591a451a4a943954354a140a14381503175a893a853a851a87183)) = box17503_12_gram2165_run8 := by decide +kernel

private def box17503_12_gram2165_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2165_run8.bind (run row17503Orientation.signs 8 0x8410409884a580944093905254a15081927172515031215097a895a893a890a884a591a451a4a943954354a1))).map Grid.toRows)
private def box17503_12_gram2165_run16 : Option (Grid 11) := box17503_12_gram2165_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2165_run16_eq : (box17503_12_gram2165_run8.bind (run row17503Orientation.signs 8 0x8410409884a580944093905254a15081927172515031215097a895a893a890a884a591a451a4a943954354a1)) = box17503_12_gram2165_run16 := by decide +kernel

private def box17503_12_gram2165_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2165_run16.bind (run row17503Orientation.signs 8 0x8410409884a580944093905254a15081927172515031215097a895a8))).map Grid.toRows)
private def box17503_12_gram2165_run24 : Option (Grid 11) := box17503_12_gram2165_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2165_run24_eq : (box17503_12_gram2165_run16.bind (run row17503Orientation.signs 8 0x8410409884a580944093905254a15081927172515031215097a895a8)) = box17503_12_gram2165_run24 := by decide +kernel

private def box17503_12_gram2165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2165_run24.bind (run row17503Orientation.signs 6 0x8410409884a5809440939052))).map Grid.toRows)
private def box17503_12_gram2165_run32 : Option (Grid 11) := box17503_12_gram2165_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2165_run32_eq : (box17503_12_gram2165_run24.bind (run row17503Orientation.signs 6 0x8410409884a5809440939052)) = box17503_12_gram2165_run32 := by decide +kernel

private theorem box17503_12_gram2165_run : box17503_12_gram2161_right.bind (run row17503Orientation.signs 38 0x8410409884a580944093905254a15081927172515031215097a895a893a890a884a591a451a4a943954354a140a14381503175a893a853a851a87183a94387a184a1a3814381a08150818031) = box17503_12_gram2165_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x8410409884a580944093905254a15081927172515031215097a895a893a890a884a591a451a4a943954354a140a14381503175a893a853a851a87183a94387a184a1a3814381a08150818031 box17503_12_gram2165_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x8410409884a580944093905254a15081927172515031215097a895a893a890a884a591a451a4a943954354a140a14381503175a893a853a851a87183 box17503_12_gram2165_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x8410409884a580944093905254a15081927172515031215097a895a893a890a884a591a451a4a943954354a1 box17503_12_gram2165_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x8410409884a580944093905254a15081927172515031215097a895a8 box17503_12_gram2165_run24_eq (box17503_12_gram2165_run32_eq))))

def box17503_12_gram2165 : Tree 11 := .close 38 0x8410409884a580944093905254a15081927172515031215097a895a893a890a884a591a451a4a943954354a140a14381503175a893a853a851a87183a94387a184a1a3814381a08150818031
private theorem box17503_12_gram2165_checked : box17503_12_gram2165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2161_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2165_run (by decide +kernel)

def box17503_12_gram2161 : Tree 11 := .split 6 0x93a884a551a454a1903151a8 1 8 (163608991697155) box17503_12_gram2162 box17503_12_gram2165
private theorem box17503_12_gram2161_checked : box17503_12_gram2161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2157_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2161_run box17503_12_gram2161_left_eq box17503_12_gram2161_right_eq box17503_12_gram2162_checked box17503_12_gram2165_checked

def box17503_12_gram2157 : Tree 11 := .split 8 0x508184a551a454a1a94151a891a4a031 8 10 (-38253123114219) box17503_12_gram2158 box17503_12_gram2161
private theorem box17503_12_gram2157_checked : box17503_12_gram2157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2156_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2157_run box17503_12_gram2157_left_eq box17503_12_gram2157_right_eq box17503_12_gram2158_checked box17503_12_gram2161_checked

private def box17503_12_gram2166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2156_right.bind (run row17503Orientation.signs 8 0x312032a993a821a5a285a293a943438182a032a0849093a8a28551a4a293a943905254a140a143815081a031903182a095a893a884a5a285928591a451a4a293a183a94384a154a14381a37182a095a893a851a8a28551a495a3a1837183a94384a154a1a371a03182a093a853a851a487a3a1837183a94354a14381a371a271a94184a091a851a851a487a3718387a184a154a1a081a371a031))).map Grid.toRows)
private def box17503_12_gram2166_run0 : Option (Grid 11) := box17503_12_gram2166_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2166_run0_eq : (box17503_12_gram2156_right.bind (run row17503Orientation.signs 8 0x312032a993a821a5a285a293a943438182a032a0849093a8a28551a4a293a943905254a140a143815081a031903182a095a893a884a5a285928591a451a4a293a183a94384a154a14381a37182a095a893a851a8a28551a495a3a1837183a94384a154a1a371a03182a093a853a851a487a3a1837183a94354a14381a371a271a94184a091a851a851a487a3718387a184a154a1a081a371a031)) = box17503_12_gram2166_run0 := by decide +kernel

private def box17503_12_gram2166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2166_run0.bind (run row17503Orientation.signs 8 0x312032a993a821a5a285a293a943438182a032a0849093a8a28551a4a293a943905254a140a143815081a031903182a095a893a884a5a285928591a451a4a293a183a94384a154a14381a37182a095a893a851a8a28551a495a3a1837183a94384a154a1a371a03182a093a853a851a487a3a1837183a94354a14381a371a271a94184a091a851a851a4))).map Grid.toRows)
private def box17503_12_gram2166_run8 : Option (Grid 11) := box17503_12_gram2166_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2166_run8_eq : (box17503_12_gram2166_run0.bind (run row17503Orientation.signs 8 0x312032a993a821a5a285a293a943438182a032a0849093a8a28551a4a293a943905254a140a143815081a031903182a095a893a884a5a285928591a451a4a293a183a94384a154a14381a37182a095a893a851a8a28551a495a3a1837183a94384a154a1a371a03182a093a853a851a487a3a1837183a94354a14381a371a271a94184a091a851a851a4)) = box17503_12_gram2166_run8 := by decide +kernel

private def box17503_12_gram2166_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2166_run8.bind (run row17503Orientation.signs 8 0x312032a993a821a5a285a293a943438182a032a0849093a8a28551a4a293a943905254a140a143815081a031903182a095a893a884a5a285928591a451a4a293a183a94384a154a14381a37182a095a893a851a8a28551a495a3a1837183a94384a154a1a371a03182a093a853a851a487a3a1837183a94354a1))).map Grid.toRows)
private def box17503_12_gram2166_run16 : Option (Grid 11) := box17503_12_gram2166_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2166_run16_eq : (box17503_12_gram2166_run8.bind (run row17503Orientation.signs 8 0x312032a993a821a5a285a293a943438182a032a0849093a8a28551a4a293a943905254a140a143815081a031903182a095a893a884a5a285928591a451a4a293a183a94384a154a14381a37182a095a893a851a8a28551a495a3a1837183a94384a154a1a371a03182a093a853a851a487a3a1837183a94354a1)) = box17503_12_gram2166_run16 := by decide +kernel

private def box17503_12_gram2166_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2166_run16.bind (run row17503Orientation.signs 8 0x312032a993a821a5a285a293a943438182a032a0849093a8a28551a4a293a943905254a140a143815081a031903182a095a893a884a5a285928591a451a4a293a183a94384a154a14381a37182a095a893a851a8a28551a495a3a1837183a94384a154a1a371a03182a0))).map Grid.toRows)
private def box17503_12_gram2166_run24 : Option (Grid 11) := box17503_12_gram2166_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2166_run24_eq : (box17503_12_gram2166_run16.bind (run row17503Orientation.signs 8 0x312032a993a821a5a285a293a943438182a032a0849093a8a28551a4a293a943905254a140a143815081a031903182a095a893a884a5a285928591a451a4a293a183a94384a154a14381a37182a095a893a851a8a28551a495a3a1837183a94384a154a1a371a03182a0)) = box17503_12_gram2166_run24 := by decide +kernel

private def box17503_12_gram2166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2166_run24.bind (run row17503Orientation.signs 8 0x312032a993a821a5a285a293a943438182a032a0849093a8a28551a4a293a943905254a140a143815081a031903182a095a893a884a5a285928591a451a4a293a183a94384a154a14381a37182a095a893a851a8a28551a495a3))).map Grid.toRows)
private def box17503_12_gram2166_run32 : Option (Grid 11) := box17503_12_gram2166_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2166_run32_eq : (box17503_12_gram2166_run24.bind (run row17503Orientation.signs 8 0x312032a993a821a5a285a293a943438182a032a0849093a8a28551a4a293a943905254a140a143815081a031903182a095a893a884a5a285928591a451a4a293a183a94384a154a14381a37182a095a893a851a8a28551a495a3)) = box17503_12_gram2166_run32 := by decide +kernel

private def box17503_12_gram2166_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2166_run32.bind (run row17503Orientation.signs 8 0x312032a993a821a5a285a293a943438182a032a0849093a8a28551a4a293a943905254a140a143815081a031903182a095a893a884a5a285928591a451a4a293a183a94384a154a14381))).map Grid.toRows)
private def box17503_12_gram2166_run40 : Option (Grid 11) := box17503_12_gram2166_run40Rows.map Grid.ofRows
private theorem box17503_12_gram2166_run40_eq : (box17503_12_gram2166_run32.bind (run row17503Orientation.signs 8 0x312032a993a821a5a285a293a943438182a032a0849093a8a28551a4a293a943905254a140a143815081a031903182a095a893a884a5a285928591a451a4a293a183a94384a154a14381)) = box17503_12_gram2166_run40 := by decide +kernel

private def box17503_12_gram2166_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2166_run40.bind (run row17503Orientation.signs 8 0x312032a993a821a5a285a293a943438182a032a0849093a8a28551a4a293a943905254a140a143815081a031903182a095a893a884a5a2859285))).map Grid.toRows)
private def box17503_12_gram2166_run48 : Option (Grid 11) := box17503_12_gram2166_run48Rows.map Grid.ofRows
private theorem box17503_12_gram2166_run48_eq : (box17503_12_gram2166_run40.bind (run row17503Orientation.signs 8 0x312032a993a821a5a285a293a943438182a032a0849093a8a28551a4a293a943905254a140a143815081a031903182a095a893a884a5a2859285)) = box17503_12_gram2166_run48 := by decide +kernel

private def box17503_12_gram2166_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2166_run48.bind (run row17503Orientation.signs 8 0x312032a993a821a5a285a293a943438182a032a0849093a8a28551a4a293a943905254a140a143815081))).map Grid.toRows)
private def box17503_12_gram2166_run56 : Option (Grid 11) := box17503_12_gram2166_run56Rows.map Grid.ofRows
private theorem box17503_12_gram2166_run56_eq : (box17503_12_gram2166_run48.bind (run row17503Orientation.signs 8 0x312032a993a821a5a285a293a943438182a032a0849093a8a28551a4a293a943905254a140a143815081)) = box17503_12_gram2166_run56 := by decide +kernel

private def box17503_12_gram2166_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2166_run56.bind (run row17503Orientation.signs 8 0x312032a993a821a5a285a293a943438182a032a0849093a8a285))).map Grid.toRows)
private def box17503_12_gram2166_run64 : Option (Grid 11) := box17503_12_gram2166_run64Rows.map Grid.ofRows
private theorem box17503_12_gram2166_run64_eq : (box17503_12_gram2166_run56.bind (run row17503Orientation.signs 8 0x312032a993a821a5a285a293a943438182a032a0849093a8a285)) = box17503_12_gram2166_run64 := by decide +kernel

private def box17503_12_gram2166_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2166_run64.bind (run row17503Orientation.signs 5 0x312032a993a821a5a285))).map Grid.toRows)
private def box17503_12_gram2166_run72 : Option (Grid 11) := box17503_12_gram2166_run72Rows.map Grid.ofRows
private theorem box17503_12_gram2166_run72_eq : (box17503_12_gram2166_run64.bind (run row17503Orientation.signs 5 0x312032a993a821a5a285)) = box17503_12_gram2166_run72 := by decide +kernel

private theorem box17503_12_gram2166_run : box17503_12_gram2156_right.bind (run row17503Orientation.signs 77 0x312032a993a821a5a285a293a943438182a032a0849093a8a28551a4a293a943905254a140a143815081a031903182a095a893a884a5a285928591a451a4a293a183a94384a154a14381a37182a095a893a851a8a28551a495a3a1837183a94384a154a1a371a03182a093a853a851a487a3a1837183a94354a14381a371a271a94184a091a851a851a487a3718387a184a154a1a081a371a031) = box17503_12_gram2166_run72 :=
  run_from_eq row17503Orientation.signs 8 69 0x312032a993a821a5a285a293a943438182a032a0849093a8a28551a4a293a943905254a140a143815081a031903182a095a893a884a5a285928591a451a4a293a183a94384a154a14381a37182a095a893a851a8a28551a495a3a1837183a94384a154a1a371a03182a093a853a851a487a3a1837183a94354a14381a371a271a94184a091a851a851a487a3718387a184a154a1a081a371a031 box17503_12_gram2166_run0_eq (run_from_eq row17503Orientation.signs 8 61 0x312032a993a821a5a285a293a943438182a032a0849093a8a28551a4a293a943905254a140a143815081a031903182a095a893a884a5a285928591a451a4a293a183a94384a154a14381a37182a095a893a851a8a28551a495a3a1837183a94384a154a1a371a03182a093a853a851a487a3a1837183a94354a14381a371a271a94184a091a851a851a4 box17503_12_gram2166_run8_eq (run_from_eq row17503Orientation.signs 8 53 0x312032a993a821a5a285a293a943438182a032a0849093a8a28551a4a293a943905254a140a143815081a031903182a095a893a884a5a285928591a451a4a293a183a94384a154a14381a37182a095a893a851a8a28551a495a3a1837183a94384a154a1a371a03182a093a853a851a487a3a1837183a94354a1 box17503_12_gram2166_run16_eq (run_from_eq row17503Orientation.signs 8 45 0x312032a993a821a5a285a293a943438182a032a0849093a8a28551a4a293a943905254a140a143815081a031903182a095a893a884a5a285928591a451a4a293a183a94384a154a14381a37182a095a893a851a8a28551a495a3a1837183a94384a154a1a371a03182a0 box17503_12_gram2166_run24_eq (run_from_eq row17503Orientation.signs 8 37 0x312032a993a821a5a285a293a943438182a032a0849093a8a28551a4a293a943905254a140a143815081a031903182a095a893a884a5a285928591a451a4a293a183a94384a154a14381a37182a095a893a851a8a28551a495a3 box17503_12_gram2166_run32_eq (run_from_eq row17503Orientation.signs 8 29 0x312032a993a821a5a285a293a943438182a032a0849093a8a28551a4a293a943905254a140a143815081a031903182a095a893a884a5a285928591a451a4a293a183a94384a154a14381 box17503_12_gram2166_run40_eq (run_from_eq row17503Orientation.signs 8 21 0x312032a993a821a5a285a293a943438182a032a0849093a8a28551a4a293a943905254a140a143815081a031903182a095a893a884a5a2859285 box17503_12_gram2166_run48_eq (run_from_eq row17503Orientation.signs 8 13 0x312032a993a821a5a285a293a943438182a032a0849093a8a28551a4a293a943905254a140a143815081 box17503_12_gram2166_run56_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a993a821a5a285a293a943438182a032a0849093a8a285 box17503_12_gram2166_run64_eq (box17503_12_gram2166_run72_eq)))))))))

def box17503_12_gram2166 : Tree 11 := .close 77 0x312032a993a821a5a285a293a943438182a032a0849093a8a28551a4a293a943905254a140a143815081a031903182a095a893a884a5a285928591a451a4a293a183a94384a154a14381a37182a095a893a851a8a28551a495a3a1837183a94384a154a1a371a03182a093a853a851a487a3a1837183a94354a14381a371a271a94184a091a851a851a487a3718387a184a154a1a081a371a031
private theorem box17503_12_gram2166_checked : box17503_12_gram2166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2156_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2166_run (by decide +kernel)

def box17503_12_gram2156 : Tree 11 := .split 6 0x87a3a371718387a393818031 1 10 (187378836967208) box17503_12_gram2157 box17503_12_gram2166
private theorem box17503_12_gram2156_checked : box17503_12_gram2156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2155_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2156_run box17503_12_gram2156_left_eq box17503_12_gram2156_right_eq box17503_12_gram2157_checked box17503_12_gram2166_checked

private def box17503_12_gram2167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2155_right.bind (run row17503Orientation.signs 4 0x108551a454a151a8))).map Grid.toRows)
private def box17503_12_gram2167_run0 : Option (Grid 11) := box17503_12_gram2167_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2167_run0_eq : (box17503_12_gram2155_right.bind (run row17503Orientation.signs 4 0x108551a454a151a8)) = box17503_12_gram2167_run0 := by decide +kernel

private theorem box17503_12_gram2167_run : box17503_12_gram2155_right.bind (run row17503Orientation.signs 4 0x108551a454a151a8) = box17503_12_gram2167_run0 :=
  box17503_12_gram2167_run0_eq

def box17503_12_gram2167 : Tree 11 := .close 4 0x108551a454a151a8
private theorem box17503_12_gram2167_checked : box17503_12_gram2167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2155_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2167_run (by decide +kernel)

def box17503_12_gram2155 : Tree 11 := .split 6 0x51a454a151a4518391a887a1 1 8 (175674654394200) box17503_12_gram2156 box17503_12_gram2167
private theorem box17503_12_gram2155_checked : box17503_12_gram2155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2154_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2155_run box17503_12_gram2155_left_eq box17503_12_gram2155_right_eq box17503_12_gram2156_checked box17503_12_gram2167_checked

private def box17503_12_gram2168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2154_right.bind (run row17503Orientation.signs 8 0x84a551a454a151a454a151a453a851a8))).map Grid.toRows)
private def box17503_12_gram2168_run0 : Option (Grid 11) := box17503_12_gram2168_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2168_run0_eq : (box17503_12_gram2154_right.bind (run row17503Orientation.signs 8 0x84a551a454a151a454a151a453a851a8)) = box17503_12_gram2168_run0 := by decide +kernel

private theorem box17503_12_gram2168_run : box17503_12_gram2154_right.bind (run row17503Orientation.signs 8 0x84a551a454a151a454a151a453a851a8) = box17503_12_gram2168_run0 :=
  box17503_12_gram2168_run0_eq

private def box17503_12_gram2168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2168_run0 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram2168_left : Option (Grid 11) := box17503_12_gram2168_leftRows.map Grid.ofRows
private theorem box17503_12_gram2168_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2168_run0 0 0 1 8 (175674654394200) false = box17503_12_gram2168_left := by decide +kernel

private def box17503_12_gram2168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2168_run0 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram2168_right : Option (Grid 11) := box17503_12_gram2168_rightRows.map Grid.ofRows
private theorem box17503_12_gram2168_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2168_run0 0 0 1 8 (175674654394200) true = box17503_12_gram2168_right := by decide +kernel

private def box17503_12_gram2169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2168_left.bind (run row17503Orientation.signs 8 0x91a451a4918354a19381a94191a491835183938143818031))).map Grid.toRows)
private def box17503_12_gram2169_run0 : Option (Grid 11) := box17503_12_gram2169_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2169_run0_eq : (box17503_12_gram2168_left.bind (run row17503Orientation.signs 8 0x91a451a4918354a19381a94191a491835183938143818031)) = box17503_12_gram2169_run0 := by decide +kernel

private def box17503_12_gram2169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2169_run0.bind (run row17503Orientation.signs 4 0x91a451a4918354a1))).map Grid.toRows)
private def box17503_12_gram2169_run8 : Option (Grid 11) := box17503_12_gram2169_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2169_run8_eq : (box17503_12_gram2169_run0.bind (run row17503Orientation.signs 4 0x91a451a4918354a1)) = box17503_12_gram2169_run8 := by decide +kernel

private theorem box17503_12_gram2169_run : box17503_12_gram2168_left.bind (run row17503Orientation.signs 12 0x91a451a4918354a19381a94191a491835183938143818031) = box17503_12_gram2169_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x91a451a4918354a19381a94191a491835183938143818031 box17503_12_gram2169_run0_eq (box17503_12_gram2169_run8_eq)

private def box17503_12_gram2169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2169_run8 0 0 1 10 (187378836967208) false).map Grid.toRows)
private def box17503_12_gram2169_left : Option (Grid 11) := box17503_12_gram2169_leftRows.map Grid.ofRows
private theorem box17503_12_gram2169_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2169_run8 0 0 1 10 (187378836967208) false = box17503_12_gram2169_left := by decide +kernel

private def box17503_12_gram2169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2169_run8 0 0 1 10 (187378836967208) true).map Grid.toRows)
private def box17503_12_gram2169_right : Option (Grid 11) := box17503_12_gram2169_rightRows.map Grid.ofRows
private theorem box17503_12_gram2169_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2169_run8 0 0 1 10 (187378836967208) true = box17503_12_gram2169_right := by decide +kernel

private def box17503_12_gram2170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2169_left.bind (run row17503Orientation.signs 5 0x91a491839381a94191a4))).map Grid.toRows)
private def box17503_12_gram2170_run0 : Option (Grid 11) := box17503_12_gram2170_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2170_run0_eq : (box17503_12_gram2169_left.bind (run row17503Orientation.signs 5 0x91a491839381a94191a4)) = box17503_12_gram2170_run0 := by decide +kernel

private theorem box17503_12_gram2170_run : box17503_12_gram2169_left.bind (run row17503Orientation.signs 5 0x91a491839381a94191a4) = box17503_12_gram2170_run0 :=
  box17503_12_gram2170_run0_eq

private def box17503_12_gram2170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2170_run0 0 0 8 10 (-13398837472053) false).map Grid.toRows)
private def box17503_12_gram2170_left : Option (Grid 11) := box17503_12_gram2170_leftRows.map Grid.ofRows
private theorem box17503_12_gram2170_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2170_run0 0 0 8 10 (-13398837472053) false = box17503_12_gram2170_left := by decide +kernel

private def box17503_12_gram2170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2170_run0 0 0 8 10 (-13398837472053) true).map Grid.toRows)
private def box17503_12_gram2170_right : Option (Grid 11) := box17503_12_gram2170_rightRows.map Grid.ofRows
private theorem box17503_12_gram2170_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2170_run0 0 0 8 10 (-13398837472053) true = box17503_12_gram2170_right := by decide +kernel

private def box17503_12_gram2171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2170_left.bind (run row17503Orientation.signs 7 0x503151a454a1904195a853a851a8))).map Grid.toRows)
private def box17503_12_gram2171_run0 : Option (Grid 11) := box17503_12_gram2171_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2171_run0_eq : (box17503_12_gram2170_left.bind (run row17503Orientation.signs 7 0x503151a454a1904195a853a851a8)) = box17503_12_gram2171_run0 := by decide +kernel

private theorem box17503_12_gram2171_run : box17503_12_gram2170_left.bind (run row17503Orientation.signs 7 0x503151a454a1904195a853a851a8) = box17503_12_gram2171_run0 :=
  box17503_12_gram2171_run0_eq

private def box17503_12_gram2171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2171_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram2171_left : Option (Grid 11) := box17503_12_gram2171_leftRows.map Grid.ofRows
private theorem box17503_12_gram2171_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2171_run0 0 0 1 8 (163608991697155) false = box17503_12_gram2171_left := by decide +kernel

private def box17503_12_gram2171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2171_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram2171_right : Option (Grid 11) := box17503_12_gram2171_rightRows.map Grid.ofRows
private theorem box17503_12_gram2171_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2171_run0 0 0 1 8 (163608991697155) true = box17503_12_gram2171_right := by decide +kernel

private def box17503_12_gram2172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2171_left.bind (run row17503Orientation.signs 8 0x93a851a4a94354a193814381a94151a89184918384a1a38193818031))).map Grid.toRows)
private def box17503_12_gram2172_run0 : Option (Grid 11) := box17503_12_gram2172_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2172_run0_eq : (box17503_12_gram2171_left.bind (run row17503Orientation.signs 8 0x93a851a4a94354a193814381a94151a89184918384a1a38193818031)) = box17503_12_gram2172_run0 := by decide +kernel

private def box17503_12_gram2172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2172_run0.bind (run row17503Orientation.signs 6 0x93a851a4a94354a193814381))).map Grid.toRows)
private def box17503_12_gram2172_run8 : Option (Grid 11) := box17503_12_gram2172_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2172_run8_eq : (box17503_12_gram2172_run0.bind (run row17503Orientation.signs 6 0x93a851a4a94354a193814381)) = box17503_12_gram2172_run8 := by decide +kernel

private theorem box17503_12_gram2172_run : box17503_12_gram2171_left.bind (run row17503Orientation.signs 14 0x93a851a4a94354a193814381a94151a89184918384a1a38193818031) = box17503_12_gram2172_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x93a851a4a94354a193814381a94151a89184918384a1a38193818031 box17503_12_gram2172_run0_eq (box17503_12_gram2172_run8_eq)

private def box17503_12_gram2172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2172_run8 0 0 1 10 (181165265556666) false).map Grid.toRows)
private def box17503_12_gram2172_left : Option (Grid 11) := box17503_12_gram2172_leftRows.map Grid.ofRows
private theorem box17503_12_gram2172_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2172_run8 0 0 1 10 (181165265556666) false = box17503_12_gram2172_left := by decide +kernel

private def box17503_12_gram2172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2172_run8 0 0 1 10 (181165265556666) true).map Grid.toRows)
private def box17503_12_gram2172_right : Option (Grid 11) := box17503_12_gram2172_rightRows.map Grid.ofRows
private theorem box17503_12_gram2172_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2172_run8 0 0 1 10 (181165265556666) true = box17503_12_gram2172_right := by decide +kernel

private def box17503_12_gram2173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2172_left.bind (run row17503Orientation.signs 8 0x8410409890525081928551a4954354a1438182a053a851a884a140a1a081a251))).map Grid.toRows)
private def box17503_12_gram2173_run0 : Option (Grid 11) := box17503_12_gram2173_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2173_run0_eq : (box17503_12_gram2172_left.bind (run row17503Orientation.signs 8 0x8410409890525081928551a4954354a1438182a053a851a884a140a1a081a251)) = box17503_12_gram2173_run0 := by decide +kernel

private def box17503_12_gram2173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2173_run0.bind (run row17503Orientation.signs 8 0x8410409890525081928551a4954354a1))).map Grid.toRows)
private def box17503_12_gram2173_run8 : Option (Grid 11) := box17503_12_gram2173_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2173_run8_eq : (box17503_12_gram2173_run0.bind (run row17503Orientation.signs 8 0x8410409890525081928551a4954354a1)) = box17503_12_gram2173_run8 := by decide +kernel

private theorem box17503_12_gram2173_run : box17503_12_gram2172_left.bind (run row17503Orientation.signs 16 0x8410409890525081928551a4954354a1438182a053a851a884a140a1a081a251) = box17503_12_gram2173_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x8410409890525081928551a4954354a1438182a053a851a884a140a1a081a251 box17503_12_gram2173_run0_eq (box17503_12_gram2173_run8_eq)

def box17503_12_gram2173 : Tree 11 := .close 16 0x8410409890525081928551a4954354a1438182a053a851a884a140a1a081a251
private theorem box17503_12_gram2173_checked : box17503_12_gram2173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2172_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2173_run (by decide +kernel)

private def box17503_12_gram2174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2172_right.bind (run row17503Orientation.signs 8 0x1054409350929052508143514051503193a890a8928551a4a943954354a15381438182a051a851a4a293a94384a154a1a381a081a251))).map Grid.toRows)
private def box17503_12_gram2174_run0 : Option (Grid 11) := box17503_12_gram2174_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2174_run0_eq : (box17503_12_gram2172_right.bind (run row17503Orientation.signs 8 0x1054409350929052508143514051503193a890a8928551a4a943954354a15381438182a051a851a4a293a94384a154a1a381a081a251)) = box17503_12_gram2174_run0 := by decide +kernel

private def box17503_12_gram2174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2174_run0.bind (run row17503Orientation.signs 8 0x1054409350929052508143514051503193a890a8928551a4a943954354a15381438182a051a8))).map Grid.toRows)
private def box17503_12_gram2174_run8 : Option (Grid 11) := box17503_12_gram2174_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2174_run8_eq : (box17503_12_gram2174_run0.bind (run row17503Orientation.signs 8 0x1054409350929052508143514051503193a890a8928551a4a943954354a15381438182a051a8)) = box17503_12_gram2174_run8 := by decide +kernel

private def box17503_12_gram2174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2174_run8.bind (run row17503Orientation.signs 8 0x1054409350929052508143514051503193a890a89285))).map Grid.toRows)
private def box17503_12_gram2174_run16 : Option (Grid 11) := box17503_12_gram2174_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2174_run16_eq : (box17503_12_gram2174_run8.bind (run row17503Orientation.signs 8 0x1054409350929052508143514051503193a890a89285)) = box17503_12_gram2174_run16 := by decide +kernel

private def box17503_12_gram2174_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2174_run16.bind (run row17503Orientation.signs 3 0x105440935092))).map Grid.toRows)
private def box17503_12_gram2174_run24 : Option (Grid 11) := box17503_12_gram2174_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2174_run24_eq : (box17503_12_gram2174_run16.bind (run row17503Orientation.signs 3 0x105440935092)) = box17503_12_gram2174_run24 := by decide +kernel

private theorem box17503_12_gram2174_run : box17503_12_gram2172_right.bind (run row17503Orientation.signs 27 0x1054409350929052508143514051503193a890a8928551a4a943954354a15381438182a051a851a4a293a94384a154a1a381a081a251) = box17503_12_gram2174_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x1054409350929052508143514051503193a890a8928551a4a943954354a15381438182a051a851a4a293a94384a154a1a381a081a251 box17503_12_gram2174_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x1054409350929052508143514051503193a890a8928551a4a943954354a15381438182a051a8 box17503_12_gram2174_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x1054409350929052508143514051503193a890a89285 box17503_12_gram2174_run16_eq (box17503_12_gram2174_run24_eq)))

def box17503_12_gram2174 : Tree 11 := .close 27 0x1054409350929052508143514051503193a890a8928551a4a943954354a15381438182a051a851a4a293a94384a154a1a381a081a251
private theorem box17503_12_gram2174_checked : box17503_12_gram2174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2172_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2174_run (by decide +kernel)

def box17503_12_gram2172 : Tree 11 := .split 14 0x93a851a4a94354a193814381a94151a89184918384a1a38193818031 1 10 (181165265556666) box17503_12_gram2173 box17503_12_gram2174
private theorem box17503_12_gram2172_checked : box17503_12_gram2172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2171_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2172_run box17503_12_gram2172_left_eq box17503_12_gram2172_right_eq box17503_12_gram2173_checked box17503_12_gram2174_checked

private def box17503_12_gram2175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2171_right.bind (run row17503Orientation.signs 8 0x80944093905295814381508184514051503193a892a890a884a582a591a451a492a3a94354a143818451a2513251215093a851a8a981a381a08150818031))).map Grid.toRows)
private def box17503_12_gram2175_run0 : Option (Grid 11) := box17503_12_gram2175_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2175_run0_eq : (box17503_12_gram2171_right.bind (run row17503Orientation.signs 8 0x80944093905295814381508184514051503193a892a890a884a582a591a451a492a3a94354a143818451a2513251215093a851a8a981a381a08150818031)) = box17503_12_gram2175_run0 := by decide +kernel

private def box17503_12_gram2175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2175_run0.bind (run row17503Orientation.signs 8 0x80944093905295814381508184514051503193a892a890a884a582a591a451a492a3a94354a143818451a2513251))).map Grid.toRows)
private def box17503_12_gram2175_run8 : Option (Grid 11) := box17503_12_gram2175_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2175_run8_eq : (box17503_12_gram2175_run0.bind (run row17503Orientation.signs 8 0x80944093905295814381508184514051503193a892a890a884a582a591a451a492a3a94354a143818451a2513251)) = box17503_12_gram2175_run8 := by decide +kernel

private def box17503_12_gram2175_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2175_run8.bind (run row17503Orientation.signs 8 0x80944093905295814381508184514051503193a892a890a884a582a591a4))).map Grid.toRows)
private def box17503_12_gram2175_run16 : Option (Grid 11) := box17503_12_gram2175_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2175_run16_eq : (box17503_12_gram2175_run8.bind (run row17503Orientation.signs 8 0x80944093905295814381508184514051503193a892a890a884a582a591a4)) = box17503_12_gram2175_run16 := by decide +kernel

private def box17503_12_gram2175_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2175_run16.bind (run row17503Orientation.signs 7 0x8094409390529581438150818451))).map Grid.toRows)
private def box17503_12_gram2175_run24 : Option (Grid 11) := box17503_12_gram2175_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2175_run24_eq : (box17503_12_gram2175_run16.bind (run row17503Orientation.signs 7 0x8094409390529581438150818451)) = box17503_12_gram2175_run24 := by decide +kernel

private theorem box17503_12_gram2175_run : box17503_12_gram2171_right.bind (run row17503Orientation.signs 31 0x80944093905295814381508184514051503193a892a890a884a582a591a451a492a3a94354a143818451a2513251215093a851a8a981a381a08150818031) = box17503_12_gram2175_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x80944093905295814381508184514051503193a892a890a884a582a591a451a492a3a94354a143818451a2513251215093a851a8a981a381a08150818031 box17503_12_gram2175_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x80944093905295814381508184514051503193a892a890a884a582a591a451a492a3a94354a143818451a2513251 box17503_12_gram2175_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x80944093905295814381508184514051503193a892a890a884a582a591a4 box17503_12_gram2175_run16_eq (box17503_12_gram2175_run24_eq)))

def box17503_12_gram2175 : Tree 11 := .close 31 0x80944093905295814381508184514051503193a892a890a884a582a591a451a492a3a94354a143818451a2513251215093a851a8a981a381a08150818031
private theorem box17503_12_gram2175_checked : box17503_12_gram2175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2171_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2175_run (by decide +kernel)

def box17503_12_gram2171 : Tree 11 := .split 7 0x503151a454a1904195a853a851a8 1 8 (163608991697155) box17503_12_gram2172 box17503_12_gram2175
private theorem box17503_12_gram2171_checked : box17503_12_gram2171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2170_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2171_run box17503_12_gram2171_left_eq box17503_12_gram2171_right_eq box17503_12_gram2172_checked box17503_12_gram2175_checked

private def box17503_12_gram2176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2170_right.bind (run row17503Orientation.signs 8 0x645093a8a9436571a251a3412130612093a832544351425140515031213051a4325454a151a454a15381508143514251a94151a4918354a193a851a454a1a941903195a875a853a851a887a59184918384a19381))).map Grid.toRows)
private def box17503_12_gram2176_run0 : Option (Grid 11) := box17503_12_gram2176_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2176_run0_eq : (box17503_12_gram2170_right.bind (run row17503Orientation.signs 8 0x645093a8a9436571a251a3412130612093a832544351425140515031213051a4325454a151a454a15381508143514251a94151a4918354a193a851a454a1a941903195a875a853a851a887a59184918384a19381)) = box17503_12_gram2176_run0 := by decide +kernel

private def box17503_12_gram2176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2176_run0.bind (run row17503Orientation.signs 8 0x645093a8a9436571a251a3412130612093a832544351425140515031213051a4325454a151a454a15381508143514251a94151a4918354a193a851a454a1a941903195a8))).map Grid.toRows)
private def box17503_12_gram2176_run8 : Option (Grid 11) := box17503_12_gram2176_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2176_run8_eq : (box17503_12_gram2176_run0.bind (run row17503Orientation.signs 8 0x645093a8a9436571a251a3412130612093a832544351425140515031213051a4325454a151a454a15381508143514251a94151a4918354a193a851a454a1a941903195a8)) = box17503_12_gram2176_run8 := by decide +kernel

private def box17503_12_gram2176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2176_run8.bind (run row17503Orientation.signs 8 0x645093a8a9436571a251a3412130612093a832544351425140515031213051a4325454a151a454a15381508143514251a94151a4))).map Grid.toRows)
private def box17503_12_gram2176_run16 : Option (Grid 11) := box17503_12_gram2176_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2176_run16_eq : (box17503_12_gram2176_run8.bind (run row17503Orientation.signs 8 0x645093a8a9436571a251a3412130612093a832544351425140515031213051a4325454a151a454a15381508143514251a94151a4)) = box17503_12_gram2176_run16 := by decide +kernel

private def box17503_12_gram2176_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2176_run16.bind (run row17503Orientation.signs 8 0x645093a8a9436571a251a3412130612093a832544351425140515031213051a4325454a1))).map Grid.toRows)
private def box17503_12_gram2176_run24 : Option (Grid 11) := box17503_12_gram2176_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2176_run24_eq : (box17503_12_gram2176_run16.bind (run row17503Orientation.signs 8 0x645093a8a9436571a251a3412130612093a832544351425140515031213051a4325454a1)) = box17503_12_gram2176_run24 := by decide +kernel

private def box17503_12_gram2176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2176_run24.bind (run row17503Orientation.signs 8 0x645093a8a9436571a251a3412130612093a83254))).map Grid.toRows)
private def box17503_12_gram2176_run32 : Option (Grid 11) := box17503_12_gram2176_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2176_run32_eq : (box17503_12_gram2176_run24.bind (run row17503Orientation.signs 8 0x645093a8a9436571a251a3412130612093a83254)) = box17503_12_gram2176_run32 := by decide +kernel

private def box17503_12_gram2176_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2176_run32.bind (run row17503Orientation.signs 2 0x645093a8))).map Grid.toRows)
private def box17503_12_gram2176_run40 : Option (Grid 11) := box17503_12_gram2176_run40Rows.map Grid.ofRows
private theorem box17503_12_gram2176_run40_eq : (box17503_12_gram2176_run32.bind (run row17503Orientation.signs 2 0x645093a8)) = box17503_12_gram2176_run40 := by decide +kernel

private theorem box17503_12_gram2176_run : box17503_12_gram2170_right.bind (run row17503Orientation.signs 42 0x645093a8a9436571a251a3412130612093a832544351425140515031213051a4325454a151a454a15381508143514251a94151a4918354a193a851a454a1a941903195a875a853a851a887a59184918384a19381) = box17503_12_gram2176_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x645093a8a9436571a251a3412130612093a832544351425140515031213051a4325454a151a454a15381508143514251a94151a4918354a193a851a454a1a941903195a875a853a851a887a59184918384a19381 box17503_12_gram2176_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x645093a8a9436571a251a3412130612093a832544351425140515031213051a4325454a151a454a15381508143514251a94151a4918354a193a851a454a1a941903195a8 box17503_12_gram2176_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x645093a8a9436571a251a3412130612093a832544351425140515031213051a4325454a151a454a15381508143514251a94151a4 box17503_12_gram2176_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x645093a8a9436571a251a3412130612093a832544351425140515031213051a4325454a1 box17503_12_gram2176_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x645093a8a9436571a251a3412130612093a83254 box17503_12_gram2176_run32_eq (box17503_12_gram2176_run40_eq)))))

private def box17503_12_gram2176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2176_run40 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram2176_left : Option (Grid 11) := box17503_12_gram2176_leftRows.map Grid.ofRows
private theorem box17503_12_gram2176_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2176_run40 0 0 1 8 (163608991697155) false = box17503_12_gram2176_left := by decide +kernel

private def box17503_12_gram2176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2176_run40 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram2176_right : Option (Grid 11) := box17503_12_gram2176_rightRows.map Grid.ofRows
private theorem box17503_12_gram2176_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2176_run40 0 0 1 8 (163608991697155) true = box17503_12_gram2176_right := by decide +kernel

private def box17503_12_gram2177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2176_left.bind (run row17503Orientation.signs 8 0x205442935092905254a142514051923150312150324093a891a851a890a8429692a3a9439543a38153814381a08150818031))).map Grid.toRows)
private def box17503_12_gram2177_run0 : Option (Grid 11) := box17503_12_gram2177_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2177_run0_eq : (box17503_12_gram2176_left.bind (run row17503Orientation.signs 8 0x205442935092905254a142514051923150312150324093a891a851a890a8429692a3a9439543a38153814381a08150818031)) = box17503_12_gram2177_run0 := by decide +kernel

private def box17503_12_gram2177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2177_run0.bind (run row17503Orientation.signs 8 0x205442935092905254a142514051923150312150324093a891a851a890a8429692a3))).map Grid.toRows)
private def box17503_12_gram2177_run8 : Option (Grid 11) := box17503_12_gram2177_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2177_run8_eq : (box17503_12_gram2177_run0.bind (run row17503Orientation.signs 8 0x205442935092905254a142514051923150312150324093a891a851a890a8429692a3)) = box17503_12_gram2177_run8 := by decide +kernel

private def box17503_12_gram2177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2177_run8.bind (run row17503Orientation.signs 8 0x205442935092905254a14251405192315031))).map Grid.toRows)
private def box17503_12_gram2177_run16 : Option (Grid 11) := box17503_12_gram2177_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2177_run16_eq : (box17503_12_gram2177_run8.bind (run row17503Orientation.signs 8 0x205442935092905254a14251405192315031)) = box17503_12_gram2177_run16 := by decide +kernel

private def box17503_12_gram2177_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2177_run16.bind (run row17503Orientation.signs 1 0x2054))).map Grid.toRows)
private def box17503_12_gram2177_run24 : Option (Grid 11) := box17503_12_gram2177_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2177_run24_eq : (box17503_12_gram2177_run16.bind (run row17503Orientation.signs 1 0x2054)) = box17503_12_gram2177_run24 := by decide +kernel

private theorem box17503_12_gram2177_run : box17503_12_gram2176_left.bind (run row17503Orientation.signs 25 0x205442935092905254a142514051923150312150324093a891a851a890a8429692a3a9439543a38153814381a08150818031) = box17503_12_gram2177_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x205442935092905254a142514051923150312150324093a891a851a890a8429692a3a9439543a38153814381a08150818031 box17503_12_gram2177_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x205442935092905254a142514051923150312150324093a891a851a890a8429692a3 box17503_12_gram2177_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x205442935092905254a14251405192315031 box17503_12_gram2177_run16_eq (box17503_12_gram2177_run24_eq)))

def box17503_12_gram2177 : Tree 11 := .close 25 0x205442935092905254a142514051923150312150324093a891a851a890a8429692a3a9439543a38153814381a08150818031
private theorem box17503_12_gram2177_checked : box17503_12_gram2177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2176_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2177_run (by decide +kernel)

private def box17503_12_gram2178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2176_right.bind (run row17503Orientation.signs 1 0xa185))).map Grid.toRows)
private def box17503_12_gram2178_run0 : Option (Grid 11) := box17503_12_gram2178_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2178_run0_eq : (box17503_12_gram2176_right.bind (run row17503Orientation.signs 1 0xa185)) = box17503_12_gram2178_run0 := by decide +kernel

private theorem box17503_12_gram2178_run : box17503_12_gram2176_right.bind (run row17503Orientation.signs 1 0xa185) = box17503_12_gram2178_run0 :=
  box17503_12_gram2178_run0_eq

def box17503_12_gram2178 : Tree 11 := .close 1 0xa185
private theorem box17503_12_gram2178_checked : box17503_12_gram2178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2176_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2178_run (by decide +kernel)

def box17503_12_gram2176 : Tree 11 := .split 42 0x645093a8a9436571a251a3412130612093a832544351425140515031213051a4325454a151a454a15381508143514251a94151a4918354a193a851a454a1a941903195a875a853a851a887a59184918384a19381 1 8 (163608991697155) box17503_12_gram2177 box17503_12_gram2178
private theorem box17503_12_gram2176_checked : box17503_12_gram2176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2170_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2176_run box17503_12_gram2176_left_eq box17503_12_gram2176_right_eq box17503_12_gram2177_checked box17503_12_gram2178_checked

def box17503_12_gram2170 : Tree 11 := .split 5 0x91a491839381a94191a4 8 10 (-13398837472053) box17503_12_gram2171 box17503_12_gram2176
private theorem box17503_12_gram2170_checked : box17503_12_gram2170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2169_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2170_run box17503_12_gram2170_left_eq box17503_12_gram2170_right_eq box17503_12_gram2171_checked box17503_12_gram2176_checked

private def box17503_12_gram2179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2169_right.bind (run row17503Orientation.signs 8 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4619492a391835183a9436452615254a1538150816571a371a251425132515031215093a891a451a471835183a943615254a15381508165714351a94190315031215075a893a891a451a487a3518354a153815081a371a941503191a451a491837183518354a193815381a94191a451a487a3918387a154a19381a941a341a031))).map Grid.toRows)
private def box17503_12_gram2179_run0 : Option (Grid 11) := box17503_12_gram2179_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2179_run0_eq : (box17503_12_gram2169_right.bind (run row17503Orientation.signs 8 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4619492a391835183a9436452615254a1538150816571a371a251425132515031215093a891a451a471835183a943615254a15381508165714351a94190315031215075a893a891a451a487a3518354a153815081a371a941503191a451a491837183518354a193815381a94191a451a487a3918387a154a19381a941a341a031)) = box17503_12_gram2179_run0 := by decide +kernel

private def box17503_12_gram2179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2179_run0.bind (run row17503Orientation.signs 8 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4619492a391835183a9436452615254a1538150816571a371a251425132515031215093a891a451a471835183a943615254a15381508165714351a94190315031215075a893a891a451a487a3518354a153815081a371a941503191a451a491837183518354a193815381a94191a451a4))).map Grid.toRows)
private def box17503_12_gram2179_run8 : Option (Grid 11) := box17503_12_gram2179_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2179_run8_eq : (box17503_12_gram2179_run0.bind (run row17503Orientation.signs 8 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4619492a391835183a9436452615254a1538150816571a371a251425132515031215093a891a451a471835183a943615254a15381508165714351a94190315031215075a893a891a451a487a3518354a153815081a371a941503191a451a491837183518354a193815381a94191a451a4)) = box17503_12_gram2179_run8 := by decide +kernel

private def box17503_12_gram2179_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2179_run8.bind (run row17503Orientation.signs 8 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4619492a391835183a9436452615254a1538150816571a371a251425132515031215093a891a451a471835183a943615254a15381508165714351a94190315031215075a893a891a451a487a3518354a153815081a371a941503191a451a49183))).map Grid.toRows)
private def box17503_12_gram2179_run16 : Option (Grid 11) := box17503_12_gram2179_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2179_run16_eq : (box17503_12_gram2179_run8.bind (run row17503Orientation.signs 8 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4619492a391835183a9436452615254a1538150816571a371a251425132515031215093a891a451a471835183a943615254a15381508165714351a94190315031215075a893a891a451a487a3518354a153815081a371a941503191a451a49183)) = box17503_12_gram2179_run16 := by decide +kernel

private def box17503_12_gram2179_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2179_run16.bind (run row17503Orientation.signs 8 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4619492a391835183a9436452615254a1538150816571a371a251425132515031215093a891a451a471835183a943615254a15381508165714351a94190315031215075a893a891a451a487a3518354a1))).map Grid.toRows)
private def box17503_12_gram2179_run24 : Option (Grid 11) := box17503_12_gram2179_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2179_run24_eq : (box17503_12_gram2179_run16.bind (run row17503Orientation.signs 8 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4619492a391835183a9436452615254a1538150816571a371a251425132515031215093a891a451a471835183a943615254a15381508165714351a94190315031215075a893a891a451a487a3518354a1)) = box17503_12_gram2179_run24 := by decide +kernel

private def box17503_12_gram2179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2179_run24.bind (run row17503Orientation.signs 8 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4619492a391835183a9436452615254a1538150816571a371a251425132515031215093a891a451a471835183a943615254a15381508165714351a94190315031))).map Grid.toRows)
private def box17503_12_gram2179_run32 : Option (Grid 11) := box17503_12_gram2179_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2179_run32_eq : (box17503_12_gram2179_run24.bind (run row17503Orientation.signs 8 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4619492a391835183a9436452615254a1538150816571a371a251425132515031215093a891a451a471835183a943615254a15381508165714351a94190315031)) = box17503_12_gram2179_run32 := by decide +kernel

private def box17503_12_gram2179_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2179_run32.bind (run row17503Orientation.signs 8 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4619492a391835183a9436452615254a1538150816571a371a251425132515031215093a891a451a471835183a9436152))).map Grid.toRows)
private def box17503_12_gram2179_run40 : Option (Grid 11) := box17503_12_gram2179_run40Rows.map Grid.ofRows
private theorem box17503_12_gram2179_run40_eq : (box17503_12_gram2179_run32.bind (run row17503Orientation.signs 8 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4619492a391835183a9436452615254a1538150816571a371a251425132515031215093a891a451a471835183a9436152)) = box17503_12_gram2179_run40 := by decide +kernel

private def box17503_12_gram2179_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2179_run40.bind (run row17503Orientation.signs 8 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4619492a391835183a9436452615254a1538150816571a371a251425132515031))).map Grid.toRows)
private def box17503_12_gram2179_run48 : Option (Grid 11) := box17503_12_gram2179_run48Rows.map Grid.ofRows
private theorem box17503_12_gram2179_run48_eq : (box17503_12_gram2179_run40.bind (run row17503Orientation.signs 8 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4619492a391835183a9436452615254a1538150816571a371a251425132515031)) = box17503_12_gram2179_run48 := by decide +kernel

private def box17503_12_gram2179_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2179_run48.bind (run row17503Orientation.signs 8 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4619492a391835183a9436452615254a1))).map Grid.toRows)
private def box17503_12_gram2179_run56 : Option (Grid 11) := box17503_12_gram2179_run56Rows.map Grid.ofRows
private theorem box17503_12_gram2179_run56_eq : (box17503_12_gram2179_run48.bind (run row17503Orientation.signs 8 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4619492a391835183a9436452615254a1)) = box17503_12_gram2179_run56 := by decide +kernel

private def box17503_12_gram2179_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2179_run56.bind (run row17503Orientation.signs 8 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4))).map Grid.toRows)
private def box17503_12_gram2179_run64 : Option (Grid 11) := box17503_12_gram2179_run64Rows.map Grid.ofRows
private theorem box17503_12_gram2179_run64_eq : (box17503_12_gram2179_run56.bind (run row17503Orientation.signs 8 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4)) = box17503_12_gram2179_run64 := by decide +kernel

private def box17503_12_gram2179_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2179_run64.bind (run row17503Orientation.signs 8 0x90323291923190319321934032409130213043104098429684a532949052958150816451435142513251))).map Grid.toRows)
private def box17503_12_gram2179_run72 : Option (Grid 11) := box17503_12_gram2179_run72Rows.map Grid.ofRows
private theorem box17503_12_gram2179_run72_eq : (box17503_12_gram2179_run64.bind (run row17503Orientation.signs 8 0x90323291923190319321934032409130213043104098429684a532949052958150816451435142513251)) = box17503_12_gram2179_run72 := by decide +kernel

private def box17503_12_gram2179_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2179_run72.bind (run row17503Orientation.signs 8 0x90323291923190319321934032409130213043104098429684a5))).map Grid.toRows)
private def box17503_12_gram2179_run80 : Option (Grid 11) := box17503_12_gram2179_run80Rows.map Grid.ofRows
private theorem box17503_12_gram2179_run80_eq : (box17503_12_gram2179_run72.bind (run row17503Orientation.signs 8 0x90323291923190319321934032409130213043104098429684a5)) = box17503_12_gram2179_run80 := by decide +kernel

private def box17503_12_gram2179_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2179_run80.bind (run row17503Orientation.signs 5 0x90323291923190319321))).map Grid.toRows)
private def box17503_12_gram2179_run88 : Option (Grid 11) := box17503_12_gram2179_run88Rows.map Grid.ofRows
private theorem box17503_12_gram2179_run88_eq : (box17503_12_gram2179_run80.bind (run row17503Orientation.signs 5 0x90323291923190319321)) = box17503_12_gram2179_run88 := by decide +kernel

private theorem box17503_12_gram2179_run : box17503_12_gram2169_right.bind (run row17503Orientation.signs 93 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4619492a391835183a9436452615254a1538150816571a371a251425132515031215093a891a451a471835183a943615254a15381508165714351a94190315031215075a893a891a451a487a3518354a153815081a371a941503191a451a491837183518354a193815381a94191a451a487a3918387a154a19381a941a341a031) = box17503_12_gram2179_run88 :=
  run_from_eq row17503Orientation.signs 8 85 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4619492a391835183a9436452615254a1538150816571a371a251425132515031215093a891a451a471835183a943615254a15381508165714351a94190315031215075a893a891a451a487a3518354a153815081a371a941503191a451a491837183518354a193815381a94191a451a487a3918387a154a19381a941a341a031 box17503_12_gram2179_run0_eq (run_from_eq row17503Orientation.signs 8 77 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4619492a391835183a9436452615254a1538150816571a371a251425132515031215093a891a451a471835183a943615254a15381508165714351a94190315031215075a893a891a451a487a3518354a153815081a371a941503191a451a491837183518354a193815381a94191a451a4 box17503_12_gram2179_run8_eq (run_from_eq row17503Orientation.signs 8 69 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4619492a391835183a9436452615254a1538150816571a371a251425132515031215093a891a451a471835183a943615254a15381508165714351a94190315031215075a893a891a451a487a3518354a153815081a371a941503191a451a49183 box17503_12_gram2179_run16_eq (run_from_eq row17503Orientation.signs 8 61 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4619492a391835183a9436452615254a1538150816571a371a251425132515031215093a891a451a471835183a943615254a15381508165714351a94190315031215075a893a891a451a487a3518354a1 box17503_12_gram2179_run24_eq (run_from_eq row17503Orientation.signs 8 53 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4619492a391835183a9436452615254a1538150816571a371a251425132515031215093a891a451a471835183a943615254a15381508165714351a94190315031 box17503_12_gram2179_run32_eq (run_from_eq row17503Orientation.signs 8 45 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4619492a391835183a9436452615254a1538150816571a371a251425132515031215093a891a451a471835183a9436152 box17503_12_gram2179_run40_eq (run_from_eq row17503Orientation.signs 8 37 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4619492a391835183a9436452615254a1538150816571a371a251425132515031 box17503_12_gram2179_run48_eq (run_from_eq row17503Orientation.signs 8 29 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4619492a391835183a9436452615254a1 box17503_12_gram2179_run56_eq (run_from_eq row17503Orientation.signs 8 21 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4 box17503_12_gram2179_run64_eq (run_from_eq row17503Orientation.signs 8 13 0x90323291923190319321934032409130213043104098429684a532949052958150816451435142513251 box17503_12_gram2179_run72_eq (run_from_eq row17503Orientation.signs 8 5 0x90323291923190319321934032409130213043104098429684a5 box17503_12_gram2179_run80_eq (box17503_12_gram2179_run88_eq)))))))))))

def box17503_12_gram2179 : Tree 11 := .close 93 0x90323291923190319321934032409130213043104098429684a53294905295815081645143514251325140515031215093a890a8429691a451a4619492a391835183a9436452615254a1538150816571a371a251425132515031215093a891a451a471835183a943615254a15381508165714351a94190315031215075a893a891a451a487a3518354a153815081a371a941503191a451a491837183518354a193815381a94191a451a487a3918387a154a19381a941a341a031
private theorem box17503_12_gram2179_checked : box17503_12_gram2179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2169_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2179_run (by decide +kernel)

def box17503_12_gram2169 : Tree 11 := .split 12 0x91a451a4918354a19381a94191a491835183938143818031 1 10 (187378836967208) box17503_12_gram2170 box17503_12_gram2179
private theorem box17503_12_gram2169_checked : box17503_12_gram2169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2168_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2169_run box17503_12_gram2169_left_eq box17503_12_gram2169_right_eq box17503_12_gram2170_checked box17503_12_gram2179_checked

private def box17503_12_gram2180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2168_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_12_gram2180_run0 : Option (Grid 11) := box17503_12_gram2180_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2180_run0_eq : (box17503_12_gram2168_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_12_gram2180_run0 := by decide +kernel

private theorem box17503_12_gram2180_run : box17503_12_gram2168_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_12_gram2180_run0 :=
  box17503_12_gram2180_run0_eq

def box17503_12_gram2180 : Tree 11 := .close 1 0x8051
private theorem box17503_12_gram2180_checked : box17503_12_gram2180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2168_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2180_run (by decide +kernel)

def box17503_12_gram2168 : Tree 11 := .split 8 0x84a551a454a151a454a151a453a851a8 1 8 (175674654394200) box17503_12_gram2169 box17503_12_gram2180
private theorem box17503_12_gram2168_checked : box17503_12_gram2168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2154_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2168_run box17503_12_gram2168_left_eq box17503_12_gram2168_right_eq box17503_12_gram2169_checked box17503_12_gram2180_checked

def box17503_12_gram2154 : Tree 11 := .split 2 0x87a1a371 8 10 (-25825980293136) box17503_12_gram2155 box17503_12_gram2168
theorem box17503_12_gram2154_checked : box17503_12_gram2154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2074_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2154_run box17503_12_gram2154_left_eq box17503_12_gram2154_right_eq box17503_12_gram2155_checked box17503_12_gram2168_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
