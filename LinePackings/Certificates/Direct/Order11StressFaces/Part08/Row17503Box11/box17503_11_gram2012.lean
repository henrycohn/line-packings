module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram2012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1938_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_11_gram2012_run0 : Option (Grid 11) := box17503_11_gram2012_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2012_run0_eq : (box17503_11_gram1938_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_11_gram2012_run0 := by decide +kernel

private theorem box17503_11_gram2012_run : box17503_11_gram1938_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_11_gram2012_run0 :=
  box17503_11_gram2012_run0_eq

private def box17503_11_gram2012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2012_run0 0 0 8 10 (-24707699522149) false).map Grid.toRows)
private def box17503_11_gram2012_left : Option (Grid 11) := box17503_11_gram2012_leftRows.map Grid.ofRows
private theorem box17503_11_gram2012_left_eq : splitChild? row17503Orientation.signs box17503_11_gram2012_run0 0 0 8 10 (-24707699522149) false = box17503_11_gram2012_left := by decide +kernel

private def box17503_11_gram2012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2012_run0 0 0 8 10 (-24707699522149) true).map Grid.toRows)
private def box17503_11_gram2012_right : Option (Grid 11) := box17503_11_gram2012_rightRows.map Grid.ofRows
private theorem box17503_11_gram2012_right_eq : splitChild? row17503Orientation.signs box17503_11_gram2012_run0 0 0 8 10 (-24707699522149) true = box17503_11_gram2012_right := by decide +kernel

private def box17503_11_gram2013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2012_left.bind (run row17503Orientation.signs 7 0x51a454a151a454a151a491a851a8))).map Grid.toRows)
private def box17503_11_gram2013_run0 : Option (Grid 11) := box17503_11_gram2013_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2013_run0_eq : (box17503_11_gram2012_left.bind (run row17503Orientation.signs 7 0x51a454a151a454a151a491a851a8)) = box17503_11_gram2013_run0 := by decide +kernel

private theorem box17503_11_gram2013_run : box17503_11_gram2012_left.bind (run row17503Orientation.signs 7 0x51a454a151a454a151a491a851a8) = box17503_11_gram2013_run0 :=
  box17503_11_gram2013_run0_eq

private def box17503_11_gram2013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2013_run0 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram2013_left : Option (Grid 11) := box17503_11_gram2013_leftRows.map Grid.ofRows
private theorem box17503_11_gram2013_left_eq : splitChild? row17503Orientation.signs box17503_11_gram2013_run0 0 0 1 8 (175158244879040) false = box17503_11_gram2013_left := by decide +kernel

private def box17503_11_gram2013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2013_run0 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram2013_right : Option (Grid 11) := box17503_11_gram2013_rightRows.map Grid.ofRows
private theorem box17503_11_gram2013_right_eq : splitChild? row17503Orientation.signs box17503_11_gram2013_run0 0 0 1 8 (175158244879040) true = box17503_11_gram2013_right := by decide +kernel

private def box17503_11_gram2014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2013_left.bind (run row17503Orientation.signs 4 0x87a3a37193818031))).map Grid.toRows)
private def box17503_11_gram2014_run0 : Option (Grid 11) := box17503_11_gram2014_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2014_run0_eq : (box17503_11_gram2013_left.bind (run row17503Orientation.signs 4 0x87a3a37193818031)) = box17503_11_gram2014_run0 := by decide +kernel

private theorem box17503_11_gram2014_run : box17503_11_gram2013_left.bind (run row17503Orientation.signs 4 0x87a3a37193818031) = box17503_11_gram2014_run0 :=
  box17503_11_gram2014_run0_eq

private def box17503_11_gram2014_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2014_run0 0 0 1 10 (186899799350856) false).map Grid.toRows)
private def box17503_11_gram2014_left : Option (Grid 11) := box17503_11_gram2014_leftRows.map Grid.ofRows
private theorem box17503_11_gram2014_left_eq : splitChild? row17503Orientation.signs box17503_11_gram2014_run0 0 0 1 10 (186899799350856) false = box17503_11_gram2014_left := by decide +kernel

private def box17503_11_gram2014_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2014_run0 0 0 1 10 (186899799350856) true).map Grid.toRows)
private def box17503_11_gram2014_right : Option (Grid 11) := box17503_11_gram2014_rightRows.map Grid.ofRows
private theorem box17503_11_gram2014_right_eq : splitChild? row17503Orientation.signs box17503_11_gram2014_run0 0 0 1 10 (186899799350856) true = box17503_11_gram2014_right := by decide +kernel

private def box17503_11_gram2015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2014_left.bind (run row17503Orientation.signs 4 0x84a591a454a1a031))).map Grid.toRows)
private def box17503_11_gram2015_run0 : Option (Grid 11) := box17503_11_gram2015_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2015_run0_eq : (box17503_11_gram2014_left.bind (run row17503Orientation.signs 4 0x84a591a454a1a031)) = box17503_11_gram2015_run0 := by decide +kernel

private theorem box17503_11_gram2015_run : box17503_11_gram2014_left.bind (run row17503Orientation.signs 4 0x84a591a454a1a031) = box17503_11_gram2015_run0 :=
  box17503_11_gram2015_run0_eq

private def box17503_11_gram2015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2015_run0 0 0 8 10 (-37184014893588) false).map Grid.toRows)
private def box17503_11_gram2015_left : Option (Grid 11) := box17503_11_gram2015_leftRows.map Grid.ofRows
private theorem box17503_11_gram2015_left_eq : splitChild? row17503Orientation.signs box17503_11_gram2015_run0 0 0 8 10 (-37184014893588) false = box17503_11_gram2015_left := by decide +kernel

private def box17503_11_gram2015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2015_run0 0 0 8 10 (-37184014893588) true).map Grid.toRows)
private def box17503_11_gram2015_right : Option (Grid 11) := box17503_11_gram2015_rightRows.map Grid.ofRows
private theorem box17503_11_gram2015_right_eq : splitChild? row17503Orientation.signs box17503_11_gram2015_run0 0 0 8 10 (-37184014893588) true = box17503_11_gram2015_right := by decide +kernel

private def box17503_11_gram2016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2015_left.bind (run row17503Orientation.signs 8 0x51a454a1a25193a851a487a3a94354a184a551a49543504354a193a853a851a454a14381a371a94191a851a891a4718387a184a140a1a981))).map Grid.toRows)
private def box17503_11_gram2016_run0 : Option (Grid 11) := box17503_11_gram2016_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2016_run0_eq : (box17503_11_gram2015_left.bind (run row17503Orientation.signs 8 0x51a454a1a25193a851a487a3a94354a184a551a49543504354a193a853a851a454a14381a371a94191a851a891a4718387a184a140a1a981)) = box17503_11_gram2016_run0 := by decide +kernel

private def box17503_11_gram2016_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2016_run0.bind (run row17503Orientation.signs 8 0x51a454a1a25193a851a487a3a94354a184a551a49543504354a193a853a851a454a14381a371a941))).map Grid.toRows)
private def box17503_11_gram2016_run8 : Option (Grid 11) := box17503_11_gram2016_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2016_run8_eq : (box17503_11_gram2016_run0.bind (run row17503Orientation.signs 8 0x51a454a1a25193a851a487a3a94354a184a551a49543504354a193a853a851a454a14381a371a941)) = box17503_11_gram2016_run8 := by decide +kernel

private def box17503_11_gram2016_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2016_run8.bind (run row17503Orientation.signs 8 0x51a454a1a25193a851a487a3a94354a184a551a495435043))).map Grid.toRows)
private def box17503_11_gram2016_run16 : Option (Grid 11) := box17503_11_gram2016_run16Rows.map Grid.ofRows
private theorem box17503_11_gram2016_run16_eq : (box17503_11_gram2016_run8.bind (run row17503Orientation.signs 8 0x51a454a1a25193a851a487a3a94354a184a551a495435043)) = box17503_11_gram2016_run16 := by decide +kernel

private def box17503_11_gram2016_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2016_run16.bind (run row17503Orientation.signs 4 0x51a454a1a25193a8))).map Grid.toRows)
private def box17503_11_gram2016_run24 : Option (Grid 11) := box17503_11_gram2016_run24Rows.map Grid.ofRows
private theorem box17503_11_gram2016_run24_eq : (box17503_11_gram2016_run16.bind (run row17503Orientation.signs 4 0x51a454a1a25193a8)) = box17503_11_gram2016_run24 := by decide +kernel

private theorem box17503_11_gram2016_run : box17503_11_gram2015_left.bind (run row17503Orientation.signs 28 0x51a454a1a25193a851a487a3a94354a184a551a49543504354a193a853a851a454a14381a371a94191a851a891a4718387a184a140a1a981) = box17503_11_gram2016_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x51a454a1a25193a851a487a3a94354a184a551a49543504354a193a853a851a454a14381a371a94191a851a891a4718387a184a140a1a981 box17503_11_gram2016_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x51a454a1a25193a851a487a3a94354a184a551a49543504354a193a853a851a454a14381a371a941 box17503_11_gram2016_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x51a454a1a25193a851a487a3a94354a184a551a495435043 box17503_11_gram2016_run16_eq (box17503_11_gram2016_run24_eq)))

private def box17503_11_gram2016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2016_run24 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram2016_left : Option (Grid 11) := box17503_11_gram2016_leftRows.map Grid.ofRows
private theorem box17503_11_gram2016_left_eq : splitChild? row17503Orientation.signs box17503_11_gram2016_run24 0 0 1 8 (163049309957412) false = box17503_11_gram2016_left := by decide +kernel

private def box17503_11_gram2016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2016_run24 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram2016_right : Option (Grid 11) := box17503_11_gram2016_rightRows.map Grid.ofRows
private theorem box17503_11_gram2016_right_eq : splitChild? row17503Orientation.signs box17503_11_gram2016_run24 0 0 1 8 (163049309957412) true = box17503_11_gram2016_right := by decide +kernel

private def box17503_11_gram2017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2016_left.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a921988295a285928591a4a293a943438182a084909180321095a893a8a285a2939083a943905240a143819271725182a0215097a895a875a893a850a891a47183a083a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_11_gram2017_run0 : Option (Grid 11) := box17503_11_gram2017_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2017_run0_eq : (box17503_11_gram2016_left.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a921988295a285928591a4a293a943438182a084909180321095a893a8a285a2939083a943905240a143819271725182a0215097a895a875a893a850a891a47183a083a94384a1a3814381a0818031)) = box17503_11_gram2017_run0 := by decide +kernel

private def box17503_11_gram2017_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2017_run0.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a921988295a285928591a4a293a943438182a084909180321095a893a8a285a2939083a943905240a143819271725182a0215097a895a875a893a850a891a4))).map Grid.toRows)
private def box17503_11_gram2017_run8 : Option (Grid 11) := box17503_11_gram2017_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2017_run8_eq : (box17503_11_gram2017_run0.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a921988295a285928591a4a293a943438182a084909180321095a893a8a285a2939083a943905240a143819271725182a0215097a895a875a893a850a891a4)) = box17503_11_gram2017_run8 := by decide +kernel

private def box17503_11_gram2017_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2017_run8.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a921988295a285928591a4a293a943438182a084909180321095a893a8a285a2939083a943905240a1438192717251))).map Grid.toRows)
private def box17503_11_gram2017_run16 : Option (Grid 11) := box17503_11_gram2017_run16Rows.map Grid.ofRows
private theorem box17503_11_gram2017_run16_eq : (box17503_11_gram2017_run8.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a921988295a285928591a4a293a943438182a084909180321095a893a8a285a2939083a943905240a1438192717251)) = box17503_11_gram2017_run16 := by decide +kernel

private def box17503_11_gram2017_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2017_run16.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a921988295a285928591a4a293a943438182a084909180321095a893a8a285))).map Grid.toRows)
private def box17503_11_gram2017_run24 : Option (Grid 11) := box17503_11_gram2017_run24Rows.map Grid.ofRows
private theorem box17503_11_gram2017_run24_eq : (box17503_11_gram2017_run16.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a921988295a285928591a4a293a943438182a084909180321095a893a8a285)) = box17503_11_gram2017_run24 := by decide +kernel

private def box17503_11_gram2017_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2017_run24.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a921988295a285928591a4a293a943))).map Grid.toRows)
private def box17503_11_gram2017_run32 : Option (Grid 11) := box17503_11_gram2017_run32Rows.map Grid.ofRows
private theorem box17503_11_gram2017_run32_eq : (box17503_11_gram2017_run24.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a921988295a285928591a4a293a943)) = box17503_11_gram2017_run32 := by decide +kernel

private def box17503_11_gram2017_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2017_run32.bind (run row17503Orientation.signs 5 0xa921a2802130321082a9))).map Grid.toRows)
private def box17503_11_gram2017_run40 : Option (Grid 11) := box17503_11_gram2017_run40Rows.map Grid.ofRows
private theorem box17503_11_gram2017_run40_eq : (box17503_11_gram2017_run32.bind (run row17503Orientation.signs 5 0xa921a2802130321082a9)) = box17503_11_gram2017_run40 := by decide +kernel

private theorem box17503_11_gram2017_run : box17503_11_gram2016_left.bind (run row17503Orientation.signs 45 0xa921a2802130321082a932a921988295a285928591a4a293a943438182a084909180321095a893a8a285a2939083a943905240a143819271725182a0215097a895a875a893a850a891a47183a083a94384a1a3814381a0818031) = box17503_11_gram2017_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0xa921a2802130321082a932a921988295a285928591a4a293a943438182a084909180321095a893a8a285a2939083a943905240a143819271725182a0215097a895a875a893a850a891a47183a083a94384a1a3814381a0818031 box17503_11_gram2017_run0_eq (run_from_eq row17503Orientation.signs 8 29 0xa921a2802130321082a932a921988295a285928591a4a293a943438182a084909180321095a893a8a285a2939083a943905240a143819271725182a0215097a895a875a893a850a891a4 box17503_11_gram2017_run8_eq (run_from_eq row17503Orientation.signs 8 21 0xa921a2802130321082a932a921988295a285928591a4a293a943438182a084909180321095a893a8a285a2939083a943905240a1438192717251 box17503_11_gram2017_run16_eq (run_from_eq row17503Orientation.signs 8 13 0xa921a2802130321082a932a921988295a285928591a4a293a943438182a084909180321095a893a8a285 box17503_11_gram2017_run24_eq (run_from_eq row17503Orientation.signs 8 5 0xa921a2802130321082a932a921988295a285928591a4a293a943 box17503_11_gram2017_run32_eq (box17503_11_gram2017_run40_eq)))))

def box17503_11_gram2017 : Tree 11 := .close 45 0xa921a2802130321082a932a921988295a285928591a4a293a943438182a084909180321095a893a8a285a2939083a943905240a143819271725182a0215097a895a875a893a850a891a47183a083a94384a1a3814381a0818031
private theorem box17503_11_gram2017_checked : box17503_11_gram2017.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2016_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram2017_run (by decide +kernel)

private def box17503_11_gram2018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2016_right.bind (run row17503Orientation.signs 8 0xa290a980a2809230321032a993a890a8a09882a5a293a943905243819271a251725190315031215097a895a875a893a851a850a891a484a37183a94387a184a1a3814381a0818031))).map Grid.toRows)
private def box17503_11_gram2018_run0 : Option (Grid 11) := box17503_11_gram2018_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2018_run0_eq : (box17503_11_gram2016_right.bind (run row17503Orientation.signs 8 0xa290a980a2809230321032a993a890a8a09882a5a293a943905243819271a251725190315031215097a895a875a893a851a850a891a484a37183a94387a184a1a3814381a0818031)) = box17503_11_gram2018_run0 := by decide +kernel

private def box17503_11_gram2018_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2018_run0.bind (run row17503Orientation.signs 8 0xa290a980a2809230321032a993a890a8a09882a5a293a943905243819271a251725190315031215097a895a875a893a851a850a891a484a3))).map Grid.toRows)
private def box17503_11_gram2018_run8 : Option (Grid 11) := box17503_11_gram2018_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2018_run8_eq : (box17503_11_gram2018_run0.bind (run row17503Orientation.signs 8 0xa290a980a2809230321032a993a890a8a09882a5a293a943905243819271a251725190315031215097a895a875a893a851a850a891a484a3)) = box17503_11_gram2018_run8 := by decide +kernel

private def box17503_11_gram2018_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2018_run8.bind (run row17503Orientation.signs 8 0xa290a980a2809230321032a993a890a8a09882a5a293a943905243819271a2517251903150312150))).map Grid.toRows)
private def box17503_11_gram2018_run16 : Option (Grid 11) := box17503_11_gram2018_run16Rows.map Grid.ofRows
private theorem box17503_11_gram2018_run16_eq : (box17503_11_gram2018_run8.bind (run row17503Orientation.signs 8 0xa290a980a2809230321032a993a890a8a09882a5a293a943905243819271a2517251903150312150)) = box17503_11_gram2018_run16 := by decide +kernel

private def box17503_11_gram2018_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2018_run16.bind (run row17503Orientation.signs 8 0xa290a980a2809230321032a993a890a8a09882a5a293a943))).map Grid.toRows)
private def box17503_11_gram2018_run24 : Option (Grid 11) := box17503_11_gram2018_run24Rows.map Grid.ofRows
private theorem box17503_11_gram2018_run24_eq : (box17503_11_gram2018_run16.bind (run row17503Orientation.signs 8 0xa290a980a2809230321032a993a890a8a09882a5a293a943)) = box17503_11_gram2018_run24 := by decide +kernel

private def box17503_11_gram2018_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2018_run24.bind (run row17503Orientation.signs 4 0xa290a980a2809230))).map Grid.toRows)
private def box17503_11_gram2018_run32 : Option (Grid 11) := box17503_11_gram2018_run32Rows.map Grid.ofRows
private theorem box17503_11_gram2018_run32_eq : (box17503_11_gram2018_run24.bind (run row17503Orientation.signs 4 0xa290a980a2809230)) = box17503_11_gram2018_run32 := by decide +kernel

private theorem box17503_11_gram2018_run : box17503_11_gram2016_right.bind (run row17503Orientation.signs 36 0xa290a980a2809230321032a993a890a8a09882a5a293a943905243819271a251725190315031215097a895a875a893a851a850a891a484a37183a94387a184a1a3814381a0818031) = box17503_11_gram2018_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa290a980a2809230321032a993a890a8a09882a5a293a943905243819271a251725190315031215097a895a875a893a851a850a891a484a37183a94387a184a1a3814381a0818031 box17503_11_gram2018_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa290a980a2809230321032a993a890a8a09882a5a293a943905243819271a251725190315031215097a895a875a893a851a850a891a484a3 box17503_11_gram2018_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa290a980a2809230321032a993a890a8a09882a5a293a943905243819271a2517251903150312150 box17503_11_gram2018_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa290a980a2809230321032a993a890a8a09882a5a293a943 box17503_11_gram2018_run24_eq (box17503_11_gram2018_run32_eq))))

def box17503_11_gram2018 : Tree 11 := .close 36 0xa290a980a2809230321032a993a890a8a09882a5a293a943905243819271a251725190315031215097a895a875a893a851a850a891a484a37183a94387a184a1a3814381a0818031
private theorem box17503_11_gram2018_checked : box17503_11_gram2018.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2016_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram2018_run (by decide +kernel)

def box17503_11_gram2016 : Tree 11 := .split 28 0x51a454a1a25193a851a487a3a94354a184a551a49543504354a193a853a851a454a14381a371a94191a851a891a4718387a184a140a1a981 1 8 (163049309957412) box17503_11_gram2017 box17503_11_gram2018
private theorem box17503_11_gram2016_checked : box17503_11_gram2016.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2015_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram2016_run box17503_11_gram2016_left_eq box17503_11_gram2016_right_eq box17503_11_gram2017_checked box17503_11_gram2018_checked

private def box17503_11_gram2019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2015_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a193a851a4a371a941903191a851a8))).map Grid.toRows)
private def box17503_11_gram2019_run0 : Option (Grid 11) := box17503_11_gram2019_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2019_run0_eq : (box17503_11_gram2015_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a193a851a4a371a941903191a851a8)) = box17503_11_gram2019_run0 := by decide +kernel

private def box17503_11_gram2019_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2019_run0.bind (run row17503Orientation.signs 3 0x51a454a151a4))).map Grid.toRows)
private def box17503_11_gram2019_run8 : Option (Grid 11) := box17503_11_gram2019_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2019_run8_eq : (box17503_11_gram2019_run0.bind (run row17503Orientation.signs 3 0x51a454a151a4)) = box17503_11_gram2019_run8 := by decide +kernel

private theorem box17503_11_gram2019_run : box17503_11_gram2015_right.bind (run row17503Orientation.signs 11 0x51a454a151a454a193a851a4a371a941903191a851a8) = box17503_11_gram2019_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x51a454a151a454a193a851a4a371a941903191a851a8 box17503_11_gram2019_run0_eq (box17503_11_gram2019_run8_eq)

private def box17503_11_gram2019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2019_run8 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram2019_left : Option (Grid 11) := box17503_11_gram2019_leftRows.map Grid.ofRows
private theorem box17503_11_gram2019_left_eq : splitChild? row17503Orientation.signs box17503_11_gram2019_run8 0 0 1 8 (163049309957412) false = box17503_11_gram2019_left := by decide +kernel

private def box17503_11_gram2019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2019_run8 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram2019_right : Option (Grid 11) := box17503_11_gram2019_rightRows.map Grid.ofRows
private theorem box17503_11_gram2019_right_eq : splitChild? row17503Orientation.signs box17503_11_gram2019_run8 0 0 1 8 (163049309957412) true = box17503_11_gram2019_right := by decide +kernel

private def box17503_11_gram2020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2019_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a093a84381a25153a8a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_11_gram2020_run0 : Option (Grid 11) := box17503_11_gram2020_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2020_run0_eq : (box17503_11_gram2019_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a093a84381a25153a8a94384a1a3814381a08150818031)) = box17503_11_gram2020_run0 := by decide +kernel

private def box17503_11_gram2020_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2020_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a093a84381a251))).map Grid.toRows)
private def box17503_11_gram2020_run8 : Option (Grid 11) := box17503_11_gram2020_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2020_run8_eq : (box17503_11_gram2020_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a093a84381a251)) = box17503_11_gram2020_run8 := by decide +kernel

private theorem box17503_11_gram2020_run : box17503_11_gram2019_left.bind (run row17503Orientation.signs 15 0xa28582a0a28582a093a84381a25153a8a94384a1a3814381a08150818031) = box17503_11_gram2020_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a093a84381a25153a8a94384a1a3814381a08150818031 box17503_11_gram2020_run0_eq (box17503_11_gram2020_run8_eq)

private def box17503_11_gram2020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2020_run8 0 0 1 10 (180661641665136) false).map Grid.toRows)
private def box17503_11_gram2020_left : Option (Grid 11) := box17503_11_gram2020_leftRows.map Grid.ofRows
private theorem box17503_11_gram2020_left_eq : splitChild? row17503Orientation.signs box17503_11_gram2020_run8 0 0 1 10 (180661641665136) false = box17503_11_gram2020_left := by decide +kernel

private def box17503_11_gram2020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2020_run8 0 0 1 10 (180661641665136) true).map Grid.toRows)
private def box17503_11_gram2020_right : Option (Grid 11) := box17503_11_gram2020_rightRows.map Grid.ofRows
private theorem box17503_11_gram2020_right_eq : splitChild? row17503Orientation.signs box17503_11_gram2020_run8 0 0 1 10 (180661641665136) true = box17503_11_gram2020_right := by decide +kernel

private def box17503_11_gram2021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2020_left.bind (run row17503Orientation.signs 8 0x40988094905295a850a89285a943954384a154a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram2021_run0 : Option (Grid 11) := box17503_11_gram2021_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2021_run0_eq : (box17503_11_gram2020_left.bind (run row17503Orientation.signs 8 0x40988094905295a850a89285a943954384a154a140a1a381a081)) = box17503_11_gram2021_run0 := by decide +kernel

private def box17503_11_gram2021_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2021_run0.bind (run row17503Orientation.signs 5 0x40988094905295a850a8))).map Grid.toRows)
private def box17503_11_gram2021_run8 : Option (Grid 11) := box17503_11_gram2021_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2021_run8_eq : (box17503_11_gram2021_run0.bind (run row17503Orientation.signs 5 0x40988094905295a850a8)) = box17503_11_gram2021_run8 := by decide +kernel

private theorem box17503_11_gram2021_run : box17503_11_gram2020_left.bind (run row17503Orientation.signs 13 0x40988094905295a850a89285a943954384a154a140a1a381a081) = box17503_11_gram2021_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x40988094905295a850a89285a943954384a154a140a1a381a081 box17503_11_gram2021_run0_eq (box17503_11_gram2021_run8_eq)

def box17503_11_gram2021 : Tree 11 := .close 13 0x40988094905295a850a89285a943954384a154a140a1a381a081
private theorem box17503_11_gram2021_checked : box17503_11_gram2021.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2020_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram2021_run (by decide +kernel)

private def box17503_11_gram2022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2020_right.bind (run row17503Orientation.signs 8 0x8094409390524381503195a893a851a890a850a851a495a392a3a94384a154a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram2022_run0 : Option (Grid 11) := box17503_11_gram2022_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2022_run0_eq : (box17503_11_gram2020_right.bind (run row17503Orientation.signs 8 0x8094409390524381503195a893a851a890a850a851a495a392a3a94384a154a140a1a381a081)) = box17503_11_gram2022_run0 := by decide +kernel

private def box17503_11_gram2022_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2022_run0.bind (run row17503Orientation.signs 8 0x8094409390524381503195a893a851a890a850a851a4))).map Grid.toRows)
private def box17503_11_gram2022_run8 : Option (Grid 11) := box17503_11_gram2022_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2022_run8_eq : (box17503_11_gram2022_run0.bind (run row17503Orientation.signs 8 0x8094409390524381503195a893a851a890a850a851a4)) = box17503_11_gram2022_run8 := by decide +kernel

private def box17503_11_gram2022_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2022_run8.bind (run row17503Orientation.signs 3 0x809440939052))).map Grid.toRows)
private def box17503_11_gram2022_run16 : Option (Grid 11) := box17503_11_gram2022_run16Rows.map Grid.ofRows
private theorem box17503_11_gram2022_run16_eq : (box17503_11_gram2022_run8.bind (run row17503Orientation.signs 3 0x809440939052)) = box17503_11_gram2022_run16 := by decide +kernel

private theorem box17503_11_gram2022_run : box17503_11_gram2020_right.bind (run row17503Orientation.signs 19 0x8094409390524381503195a893a851a890a850a851a495a392a3a94384a154a140a1a381a081) = box17503_11_gram2022_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8094409390524381503195a893a851a890a850a851a495a392a3a94384a154a140a1a381a081 box17503_11_gram2022_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8094409390524381503195a893a851a890a850a851a4 box17503_11_gram2022_run8_eq (box17503_11_gram2022_run16_eq))

def box17503_11_gram2022 : Tree 11 := .close 19 0x8094409390524381503195a893a851a890a850a851a495a392a3a94384a154a140a1a381a081
private theorem box17503_11_gram2022_checked : box17503_11_gram2022.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2020_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram2022_run (by decide +kernel)

def box17503_11_gram2020 : Tree 11 := .split 15 0xa28582a0a28582a093a84381a25153a8a94384a1a3814381a08150818031 1 10 (180661641665136) box17503_11_gram2021 box17503_11_gram2022
private theorem box17503_11_gram2020_checked : box17503_11_gram2020.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2019_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram2020_run box17503_11_gram2020_left_eq box17503_11_gram2020_right_eq box17503_11_gram2021_checked box17503_11_gram2022_checked

private def box17503_11_gram2023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2019_right.bind (run row17503Orientation.signs 8 0xa92121a0a290a980a280a940a14091409130a298a098409884a582959285905254a150819271a2517251503182a0215097a895a890a891a451a4a2937183a943954354a140a14381a251503175a893a853a851a887a3a083a94387a184a1a3814381a08150818031))).map Grid.toRows)
private def box17503_11_gram2023_run0 : Option (Grid 11) := box17503_11_gram2023_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2023_run0_eq : (box17503_11_gram2019_right.bind (run row17503Orientation.signs 8 0xa92121a0a290a980a280a940a14091409130a298a098409884a582959285905254a150819271a2517251503182a0215097a895a890a891a451a4a2937183a943954354a140a14381a251503175a893a853a851a887a3a083a94387a184a1a3814381a08150818031)) = box17503_11_gram2023_run0 := by decide +kernel

private def box17503_11_gram2023_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2023_run0.bind (run row17503Orientation.signs 8 0xa92121a0a290a980a280a940a14091409130a298a098409884a582959285905254a150819271a2517251503182a0215097a895a890a891a451a4a2937183a943954354a140a14381a251503175a893a853a851a887a3a083))).map Grid.toRows)
private def box17503_11_gram2023_run8 : Option (Grid 11) := box17503_11_gram2023_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2023_run8_eq : (box17503_11_gram2023_run0.bind (run row17503Orientation.signs 8 0xa92121a0a290a980a280a940a14091409130a298a098409884a582959285905254a150819271a2517251503182a0215097a895a890a891a451a4a2937183a943954354a140a14381a251503175a893a853a851a887a3a083)) = box17503_11_gram2023_run8 := by decide +kernel

private def box17503_11_gram2023_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2023_run8.bind (run row17503Orientation.signs 8 0xa92121a0a290a980a280a940a14091409130a298a098409884a582959285905254a150819271a2517251503182a0215097a895a890a891a451a4a2937183a943954354a140a14381))).map Grid.toRows)
private def box17503_11_gram2023_run16 : Option (Grid 11) := box17503_11_gram2023_run16Rows.map Grid.ofRows
private theorem box17503_11_gram2023_run16_eq : (box17503_11_gram2023_run8.bind (run row17503Orientation.signs 8 0xa92121a0a290a980a280a940a14091409130a298a098409884a582959285905254a150819271a2517251503182a0215097a895a890a891a451a4a2937183a943954354a140a14381)) = box17503_11_gram2023_run16 := by decide +kernel

private def box17503_11_gram2023_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2023_run16.bind (run row17503Orientation.signs 8 0xa92121a0a290a980a280a940a14091409130a298a098409884a582959285905254a150819271a2517251503182a0215097a895a890a891a4))).map Grid.toRows)
private def box17503_11_gram2023_run24 : Option (Grid 11) := box17503_11_gram2023_run24Rows.map Grid.ofRows
private theorem box17503_11_gram2023_run24_eq : (box17503_11_gram2023_run16.bind (run row17503Orientation.signs 8 0xa92121a0a290a980a280a940a14091409130a298a098409884a582959285905254a150819271a2517251503182a0215097a895a890a891a4)) = box17503_11_gram2023_run24 := by decide +kernel

private def box17503_11_gram2023_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2023_run24.bind (run row17503Orientation.signs 8 0xa92121a0a290a980a280a940a14091409130a298a098409884a582959285905254a150819271a251))).map Grid.toRows)
private def box17503_11_gram2023_run32 : Option (Grid 11) := box17503_11_gram2023_run32Rows.map Grid.ofRows
private theorem box17503_11_gram2023_run32_eq : (box17503_11_gram2023_run24.bind (run row17503Orientation.signs 8 0xa92121a0a290a980a280a940a14091409130a298a098409884a582959285905254a150819271a251)) = box17503_11_gram2023_run32 := by decide +kernel

private def box17503_11_gram2023_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2023_run32.bind (run row17503Orientation.signs 8 0xa92121a0a290a980a280a940a14091409130a298a0984098))).map Grid.toRows)
private def box17503_11_gram2023_run40 : Option (Grid 11) := box17503_11_gram2023_run40Rows.map Grid.ofRows
private theorem box17503_11_gram2023_run40_eq : (box17503_11_gram2023_run32.bind (run row17503Orientation.signs 8 0xa92121a0a290a980a280a940a14091409130a298a0984098)) = box17503_11_gram2023_run40 := by decide +kernel

private def box17503_11_gram2023_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2023_run40.bind (run row17503Orientation.signs 4 0xa92121a0a290a980))).map Grid.toRows)
private def box17503_11_gram2023_run48 : Option (Grid 11) := box17503_11_gram2023_run48Rows.map Grid.ofRows
private theorem box17503_11_gram2023_run48_eq : (box17503_11_gram2023_run40.bind (run row17503Orientation.signs 4 0xa92121a0a290a980)) = box17503_11_gram2023_run48 := by decide +kernel

private theorem box17503_11_gram2023_run : box17503_11_gram2019_right.bind (run row17503Orientation.signs 52 0xa92121a0a290a980a280a940a14091409130a298a098409884a582959285905254a150819271a2517251503182a0215097a895a890a891a451a4a2937183a943954354a140a14381a251503175a893a853a851a887a3a083a94387a184a1a3814381a08150818031) = box17503_11_gram2023_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0xa92121a0a290a980a280a940a14091409130a298a098409884a582959285905254a150819271a2517251503182a0215097a895a890a891a451a4a2937183a943954354a140a14381a251503175a893a853a851a887a3a083a94387a184a1a3814381a08150818031 box17503_11_gram2023_run0_eq (run_from_eq row17503Orientation.signs 8 36 0xa92121a0a290a980a280a940a14091409130a298a098409884a582959285905254a150819271a2517251503182a0215097a895a890a891a451a4a2937183a943954354a140a14381a251503175a893a853a851a887a3a083 box17503_11_gram2023_run8_eq (run_from_eq row17503Orientation.signs 8 28 0xa92121a0a290a980a280a940a14091409130a298a098409884a582959285905254a150819271a2517251503182a0215097a895a890a891a451a4a2937183a943954354a140a14381 box17503_11_gram2023_run16_eq (run_from_eq row17503Orientation.signs 8 20 0xa92121a0a290a980a280a940a14091409130a298a098409884a582959285905254a150819271a2517251503182a0215097a895a890a891a4 box17503_11_gram2023_run24_eq (run_from_eq row17503Orientation.signs 8 12 0xa92121a0a290a980a280a940a14091409130a298a098409884a582959285905254a150819271a251 box17503_11_gram2023_run32_eq (run_from_eq row17503Orientation.signs 8 4 0xa92121a0a290a980a280a940a14091409130a298a0984098 box17503_11_gram2023_run40_eq (box17503_11_gram2023_run48_eq))))))

def box17503_11_gram2023 : Tree 11 := .close 52 0xa92121a0a290a980a280a940a14091409130a298a098409884a582959285905254a150819271a2517251503182a0215097a895a890a891a451a4a2937183a943954354a140a14381a251503175a893a853a851a887a3a083a94387a184a1a3814381a08150818031
private theorem box17503_11_gram2023_checked : box17503_11_gram2023.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2019_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram2023_run (by decide +kernel)

def box17503_11_gram2019 : Tree 11 := .split 11 0x51a454a151a454a193a851a4a371a941903191a851a8 1 8 (163049309957412) box17503_11_gram2020 box17503_11_gram2023
private theorem box17503_11_gram2019_checked : box17503_11_gram2019.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2015_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram2019_run box17503_11_gram2019_left_eq box17503_11_gram2019_right_eq box17503_11_gram2020_checked box17503_11_gram2023_checked

def box17503_11_gram2015 : Tree 11 := .split 4 0x84a591a454a1a031 8 10 (-37184014893588) box17503_11_gram2016 box17503_11_gram2019
private theorem box17503_11_gram2015_checked : box17503_11_gram2015.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2014_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram2015_run box17503_11_gram2015_left_eq box17503_11_gram2015_right_eq box17503_11_gram2016_checked box17503_11_gram2019_checked

private def box17503_11_gram2024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2014_right.bind (run row17503Orientation.signs 8 0xa28582a0a28551a454a182a0a28551a454a182a0a28551a4903182a095a8a28582a0a28582a0a28582a0a285a293718382a093a8a293a94354a1a371a27193a851a487a395a37183a94354a1a37193a853a887a37183a94343815081a371a94184a091a851a891a451a487a3718387a184a154a140a1a081a371a031))).map Grid.toRows)
private def box17503_11_gram2024_run0 : Option (Grid 11) := box17503_11_gram2024_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2024_run0_eq : (box17503_11_gram2014_right.bind (run row17503Orientation.signs 8 0xa28582a0a28551a454a182a0a28551a454a182a0a28551a4903182a095a8a28582a0a28582a0a28582a0a285a293718382a093a8a293a94354a1a371a27193a851a487a395a37183a94354a1a37193a853a887a37183a94343815081a371a94184a091a851a891a451a487a3718387a184a154a140a1a081a371a031)) = box17503_11_gram2024_run0 := by decide +kernel

private def box17503_11_gram2024_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2024_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28551a454a182a0a28551a454a182a0a28551a4903182a095a8a28582a0a28582a0a28582a0a285a293718382a093a8a293a94354a1a371a27193a851a487a395a37183a94354a1a37193a853a887a37183a94343815081a371a94184a091a851a891a451a487a3))).map Grid.toRows)
private def box17503_11_gram2024_run8 : Option (Grid 11) := box17503_11_gram2024_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2024_run8_eq : (box17503_11_gram2024_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28551a454a182a0a28551a454a182a0a28551a4903182a095a8a28582a0a28582a0a28582a0a285a293718382a093a8a293a94354a1a371a27193a851a487a395a37183a94354a1a37193a853a887a37183a94343815081a371a94184a091a851a891a451a487a3)) = box17503_11_gram2024_run8 := by decide +kernel

private def box17503_11_gram2024_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2024_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28551a454a182a0a28551a454a182a0a28551a4903182a095a8a28582a0a28582a0a28582a0a285a293718382a093a8a293a94354a1a371a27193a851a487a395a37183a94354a1a37193a853a887a37183a94343815081))).map Grid.toRows)
private def box17503_11_gram2024_run16 : Option (Grid 11) := box17503_11_gram2024_run16Rows.map Grid.ofRows
private theorem box17503_11_gram2024_run16_eq : (box17503_11_gram2024_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28551a454a182a0a28551a454a182a0a28551a4903182a095a8a28582a0a28582a0a28582a0a285a293718382a093a8a293a94354a1a371a27193a851a487a395a37183a94354a1a37193a853a887a37183a94343815081)) = box17503_11_gram2024_run16 := by decide +kernel

private def box17503_11_gram2024_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2024_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28551a454a182a0a28551a454a182a0a28551a4903182a095a8a28582a0a28582a0a28582a0a285a293718382a093a8a293a94354a1a371a27193a851a487a395a37183a94354a1))).map Grid.toRows)
private def box17503_11_gram2024_run24 : Option (Grid 11) := box17503_11_gram2024_run24Rows.map Grid.ofRows
private theorem box17503_11_gram2024_run24_eq : (box17503_11_gram2024_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28551a454a182a0a28551a454a182a0a28551a4903182a095a8a28582a0a28582a0a28582a0a285a293718382a093a8a293a94354a1a371a27193a851a487a395a37183a94354a1)) = box17503_11_gram2024_run24 := by decide +kernel

private def box17503_11_gram2024_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2024_run24.bind (run row17503Orientation.signs 8 0xa28582a0a28551a454a182a0a28551a454a182a0a28551a4903182a095a8a28582a0a28582a0a28582a0a285a293718382a093a8a293a94354a1a371))).map Grid.toRows)
private def box17503_11_gram2024_run32 : Option (Grid 11) := box17503_11_gram2024_run32Rows.map Grid.ofRows
private theorem box17503_11_gram2024_run32_eq : (box17503_11_gram2024_run24.bind (run row17503Orientation.signs 8 0xa28582a0a28551a454a182a0a28551a454a182a0a28551a4903182a095a8a28582a0a28582a0a28582a0a285a293718382a093a8a293a94354a1a371)) = box17503_11_gram2024_run32 := by decide +kernel

private def box17503_11_gram2024_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2024_run32.bind (run row17503Orientation.signs 8 0xa28582a0a28551a454a182a0a28551a454a182a0a28551a4903182a095a8a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_11_gram2024_run40 : Option (Grid 11) := box17503_11_gram2024_run40Rows.map Grid.ofRows
private theorem box17503_11_gram2024_run40_eq : (box17503_11_gram2024_run32.bind (run row17503Orientation.signs 8 0xa28582a0a28551a454a182a0a28551a454a182a0a28551a4903182a095a8a28582a0a28582a0a28582a0a285)) = box17503_11_gram2024_run40 := by decide +kernel

private def box17503_11_gram2024_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2024_run40.bind (run row17503Orientation.signs 8 0xa28582a0a28551a454a182a0a28551a454a182a0a28551a4903182a0))).map Grid.toRows)
private def box17503_11_gram2024_run48 : Option (Grid 11) := box17503_11_gram2024_run48Rows.map Grid.ofRows
private theorem box17503_11_gram2024_run48_eq : (box17503_11_gram2024_run40.bind (run row17503Orientation.signs 8 0xa28582a0a28551a454a182a0a28551a454a182a0a28551a4903182a0)) = box17503_11_gram2024_run48 := by decide +kernel

private def box17503_11_gram2024_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2024_run48.bind (run row17503Orientation.signs 6 0xa28582a0a28551a454a182a0))).map Grid.toRows)
private def box17503_11_gram2024_run56 : Option (Grid 11) := box17503_11_gram2024_run56Rows.map Grid.ofRows
private theorem box17503_11_gram2024_run56_eq : (box17503_11_gram2024_run48.bind (run row17503Orientation.signs 6 0xa28582a0a28551a454a182a0)) = box17503_11_gram2024_run56 := by decide +kernel

private theorem box17503_11_gram2024_run : box17503_11_gram2014_right.bind (run row17503Orientation.signs 62 0xa28582a0a28551a454a182a0a28551a454a182a0a28551a4903182a095a8a28582a0a28582a0a28582a0a285a293718382a093a8a293a94354a1a371a27193a851a487a395a37183a94354a1a37193a853a887a37183a94343815081a371a94184a091a851a891a451a487a3718387a184a154a140a1a081a371a031) = box17503_11_gram2024_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0xa28582a0a28551a454a182a0a28551a454a182a0a28551a4903182a095a8a28582a0a28582a0a28582a0a285a293718382a093a8a293a94354a1a371a27193a851a487a395a37183a94354a1a37193a853a887a37183a94343815081a371a94184a091a851a891a451a487a3718387a184a154a140a1a081a371a031 box17503_11_gram2024_run0_eq (run_from_eq row17503Orientation.signs 8 46 0xa28582a0a28551a454a182a0a28551a454a182a0a28551a4903182a095a8a28582a0a28582a0a28582a0a285a293718382a093a8a293a94354a1a371a27193a851a487a395a37183a94354a1a37193a853a887a37183a94343815081a371a94184a091a851a891a451a487a3 box17503_11_gram2024_run8_eq (run_from_eq row17503Orientation.signs 8 38 0xa28582a0a28551a454a182a0a28551a454a182a0a28551a4903182a095a8a28582a0a28582a0a28582a0a285a293718382a093a8a293a94354a1a371a27193a851a487a395a37183a94354a1a37193a853a887a37183a94343815081 box17503_11_gram2024_run16_eq (run_from_eq row17503Orientation.signs 8 30 0xa28582a0a28551a454a182a0a28551a454a182a0a28551a4903182a095a8a28582a0a28582a0a28582a0a285a293718382a093a8a293a94354a1a371a27193a851a487a395a37183a94354a1 box17503_11_gram2024_run24_eq (run_from_eq row17503Orientation.signs 8 22 0xa28582a0a28551a454a182a0a28551a454a182a0a28551a4903182a095a8a28582a0a28582a0a28582a0a285a293718382a093a8a293a94354a1a371 box17503_11_gram2024_run32_eq (run_from_eq row17503Orientation.signs 8 14 0xa28582a0a28551a454a182a0a28551a454a182a0a28551a4903182a095a8a28582a0a28582a0a28582a0a285 box17503_11_gram2024_run40_eq (run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28551a454a182a0a28551a454a182a0a28551a4903182a0 box17503_11_gram2024_run48_eq (box17503_11_gram2024_run56_eq)))))))

private def box17503_11_gram2024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2024_run56 0 0 8 10 (-37184014893588) false).map Grid.toRows)
private def box17503_11_gram2024_left : Option (Grid 11) := box17503_11_gram2024_leftRows.map Grid.ofRows
private theorem box17503_11_gram2024_left_eq : splitChild? row17503Orientation.signs box17503_11_gram2024_run56 0 0 8 10 (-37184014893588) false = box17503_11_gram2024_left := by decide +kernel

private def box17503_11_gram2024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2024_run56 0 0 8 10 (-37184014893588) true).map Grid.toRows)
private def box17503_11_gram2024_right : Option (Grid 11) := box17503_11_gram2024_rightRows.map Grid.ofRows
private theorem box17503_11_gram2024_right_eq : splitChild? row17503Orientation.signs box17503_11_gram2024_run56 0 0 8 10 (-37184014893588) true = box17503_11_gram2024_right := by decide +kernel

private def box17503_11_gram2025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2024_left.bind (run row17503Orientation.signs 8 0x312032a993a82197a28591a4a9434381725182a097a875a887a184a1a081))).map Grid.toRows)
private def box17503_11_gram2025_run0 : Option (Grid 11) := box17503_11_gram2025_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2025_run0_eq : (box17503_11_gram2024_left.bind (run row17503Orientation.signs 8 0x312032a993a82197a28591a4a9434381725182a097a875a887a184a1a081)) = box17503_11_gram2025_run0 := by decide +kernel

private def box17503_11_gram2025_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2025_run0.bind (run row17503Orientation.signs 7 0x312032a993a82197a28591a4a943))).map Grid.toRows)
private def box17503_11_gram2025_run8 : Option (Grid 11) := box17503_11_gram2025_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2025_run8_eq : (box17503_11_gram2025_run0.bind (run row17503Orientation.signs 7 0x312032a993a82197a28591a4a943)) = box17503_11_gram2025_run8 := by decide +kernel

private theorem box17503_11_gram2025_run : box17503_11_gram2024_left.bind (run row17503Orientation.signs 15 0x312032a993a82197a28591a4a9434381725182a097a875a887a184a1a081) = box17503_11_gram2025_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x312032a993a82197a28591a4a9434381725182a097a875a887a184a1a081 box17503_11_gram2025_run0_eq (box17503_11_gram2025_run8_eq)

def box17503_11_gram2025 : Tree 11 := .close 15 0x312032a993a82197a28591a4a9434381725182a097a875a887a184a1a081
private theorem box17503_11_gram2025_checked : box17503_11_gram2025.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2024_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram2025_run (by decide +kernel)

private def box17503_11_gram2026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2024_right.bind (run row17503Orientation.signs 8 0xa293a253a9434381a37184903290321090a8219791a47183a94390527251503197a895a875a893a853a851a850a884a5928587a382a0))).map Grid.toRows)
private def box17503_11_gram2026_run0 : Option (Grid 11) := box17503_11_gram2026_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2026_run0_eq : (box17503_11_gram2024_right.bind (run row17503Orientation.signs 8 0xa293a253a9434381a37184903290321090a8219791a47183a94390527251503197a895a875a893a853a851a850a884a5928587a382a0)) = box17503_11_gram2026_run0 := by decide +kernel

private def box17503_11_gram2026_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2026_run0.bind (run row17503Orientation.signs 8 0xa293a253a9434381a37184903290321090a8219791a47183a94390527251503197a895a875a8))).map Grid.toRows)
private def box17503_11_gram2026_run8 : Option (Grid 11) := box17503_11_gram2026_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2026_run8_eq : (box17503_11_gram2026_run0.bind (run row17503Orientation.signs 8 0xa293a253a9434381a37184903290321090a8219791a47183a94390527251503197a895a875a8)) = box17503_11_gram2026_run8 := by decide +kernel

private def box17503_11_gram2026_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2026_run8.bind (run row17503Orientation.signs 8 0xa293a253a9434381a37184903290321090a8219791a4))).map Grid.toRows)
private def box17503_11_gram2026_run16 : Option (Grid 11) := box17503_11_gram2026_run16Rows.map Grid.ofRows
private theorem box17503_11_gram2026_run16_eq : (box17503_11_gram2026_run8.bind (run row17503Orientation.signs 8 0xa293a253a9434381a37184903290321090a8219791a4)) = box17503_11_gram2026_run16 := by decide +kernel

private def box17503_11_gram2026_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2026_run16.bind (run row17503Orientation.signs 3 0xa293a253a943))).map Grid.toRows)
private def box17503_11_gram2026_run24 : Option (Grid 11) := box17503_11_gram2026_run24Rows.map Grid.ofRows
private theorem box17503_11_gram2026_run24_eq : (box17503_11_gram2026_run16.bind (run row17503Orientation.signs 3 0xa293a253a943)) = box17503_11_gram2026_run24 := by decide +kernel

private theorem box17503_11_gram2026_run : box17503_11_gram2024_right.bind (run row17503Orientation.signs 27 0xa293a253a9434381a37184903290321090a8219791a47183a94390527251503197a895a875a893a853a851a850a884a5928587a382a0) = box17503_11_gram2026_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa293a253a9434381a37184903290321090a8219791a47183a94390527251503197a895a875a893a853a851a850a884a5928587a382a0 box17503_11_gram2026_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa293a253a9434381a37184903290321090a8219791a47183a94390527251503197a895a875a8 box17503_11_gram2026_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa293a253a9434381a37184903290321090a8219791a4 box17503_11_gram2026_run16_eq (box17503_11_gram2026_run24_eq)))

def box17503_11_gram2026 : Tree 11 := .close 27 0xa293a253a9434381a37184903290321090a8219791a47183a94390527251503197a895a875a893a853a851a850a884a5928587a382a0
private theorem box17503_11_gram2026_checked : box17503_11_gram2026.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2024_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram2026_run (by decide +kernel)

def box17503_11_gram2024 : Tree 11 := .split 62 0xa28582a0a28551a454a182a0a28551a454a182a0a28551a4903182a095a8a28582a0a28582a0a28582a0a285a293718382a093a8a293a94354a1a371a27193a851a487a395a37183a94354a1a37193a853a887a37183a94343815081a371a94184a091a851a891a451a487a3718387a184a154a140a1a081a371a031 8 10 (-37184014893588) box17503_11_gram2025 box17503_11_gram2026
private theorem box17503_11_gram2024_checked : box17503_11_gram2024.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2014_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram2024_run box17503_11_gram2024_left_eq box17503_11_gram2024_right_eq box17503_11_gram2025_checked box17503_11_gram2026_checked

def box17503_11_gram2014 : Tree 11 := .split 4 0x87a3a37193818031 1 10 (186899799350856) box17503_11_gram2015 box17503_11_gram2024
private theorem box17503_11_gram2014_checked : box17503_11_gram2014.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2013_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram2014_run box17503_11_gram2014_left_eq box17503_11_gram2014_right_eq box17503_11_gram2015_checked box17503_11_gram2024_checked

private def box17503_11_gram2027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2013_right.bind (run row17503Orientation.signs 4 0x108551a454a151a8))).map Grid.toRows)
private def box17503_11_gram2027_run0 : Option (Grid 11) := box17503_11_gram2027_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2027_run0_eq : (box17503_11_gram2013_right.bind (run row17503Orientation.signs 4 0x108551a454a151a8)) = box17503_11_gram2027_run0 := by decide +kernel

private theorem box17503_11_gram2027_run : box17503_11_gram2013_right.bind (run row17503Orientation.signs 4 0x108551a454a151a8) = box17503_11_gram2027_run0 :=
  box17503_11_gram2027_run0_eq

def box17503_11_gram2027 : Tree 11 := .close 4 0x108551a454a151a8
private theorem box17503_11_gram2027_checked : box17503_11_gram2027.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2013_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram2027_run (by decide +kernel)

def box17503_11_gram2013 : Tree 11 := .split 7 0x51a454a151a454a151a491a851a8 1 8 (175158244879040) box17503_11_gram2014 box17503_11_gram2027
private theorem box17503_11_gram2013_checked : box17503_11_gram2013.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2012_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram2013_run box17503_11_gram2013_left_eq box17503_11_gram2013_right_eq box17503_11_gram2014_checked box17503_11_gram2027_checked

private def box17503_11_gram2028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2012_right.bind (run row17503Orientation.signs 8 0x84a551a454a151a454a151a454a151a4518353a8))).map Grid.toRows)
private def box17503_11_gram2028_run0 : Option (Grid 11) := box17503_11_gram2028_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2028_run0_eq : (box17503_11_gram2012_right.bind (run row17503Orientation.signs 8 0x84a551a454a151a454a151a454a151a4518353a8)) = box17503_11_gram2028_run0 := by decide +kernel

private def box17503_11_gram2028_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2028_run0.bind (run row17503Orientation.signs 2 0x84a551a4))).map Grid.toRows)
private def box17503_11_gram2028_run8 : Option (Grid 11) := box17503_11_gram2028_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2028_run8_eq : (box17503_11_gram2028_run0.bind (run row17503Orientation.signs 2 0x84a551a4)) = box17503_11_gram2028_run8 := by decide +kernel

private theorem box17503_11_gram2028_run : box17503_11_gram2012_right.bind (run row17503Orientation.signs 10 0x84a551a454a151a454a151a454a151a4518353a8) = box17503_11_gram2028_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x84a551a454a151a454a151a454a151a4518353a8 box17503_11_gram2028_run0_eq (box17503_11_gram2028_run8_eq)

private def box17503_11_gram2028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2028_run8 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram2028_left : Option (Grid 11) := box17503_11_gram2028_leftRows.map Grid.ofRows
private theorem box17503_11_gram2028_left_eq : splitChild? row17503Orientation.signs box17503_11_gram2028_run8 0 0 1 8 (175158244879040) false = box17503_11_gram2028_left := by decide +kernel

private def box17503_11_gram2028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2028_run8 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram2028_right : Option (Grid 11) := box17503_11_gram2028_rightRows.map Grid.ofRows
private theorem box17503_11_gram2028_right_eq : splitChild? row17503Orientation.signs box17503_11_gram2028_run8 0 0 1 8 (175158244879040) true = box17503_11_gram2028_right := by decide +kernel

private def box17503_11_gram2029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2028_left.bind (run row17503Orientation.signs 6 0x91a4a3109183a08343818031))).map Grid.toRows)
private def box17503_11_gram2029_run0 : Option (Grid 11) := box17503_11_gram2029_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2029_run0_eq : (box17503_11_gram2028_left.bind (run row17503Orientation.signs 6 0x91a4a3109183a08343818031)) = box17503_11_gram2029_run0 := by decide +kernel

private theorem box17503_11_gram2029_run : box17503_11_gram2028_left.bind (run row17503Orientation.signs 6 0x91a4a3109183a08343818031) = box17503_11_gram2029_run0 :=
  box17503_11_gram2029_run0_eq

private def box17503_11_gram2029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2029_run0 0 0 1 10 (186899799350856) false).map Grid.toRows)
private def box17503_11_gram2029_left : Option (Grid 11) := box17503_11_gram2029_leftRows.map Grid.ofRows
private theorem box17503_11_gram2029_left_eq : splitChild? row17503Orientation.signs box17503_11_gram2029_run0 0 0 1 10 (186899799350856) false = box17503_11_gram2029_left := by decide +kernel

private def box17503_11_gram2029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2029_run0 0 0 1 10 (186899799350856) true).map Grid.toRows)
private def box17503_11_gram2029_right : Option (Grid 11) := box17503_11_gram2029_rightRows.map Grid.ofRows
private theorem box17503_11_gram2029_right_eq : splitChild? row17503Orientation.signs box17503_11_gram2029_run0 0 0 1 10 (186899799350856) true = box17503_11_gram2029_right := by decide +kernel

private def box17503_11_gram2030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2029_left.bind (run row17503Orientation.signs 8 0x91a491839381a94191a4a94191a491839381))).map Grid.toRows)
private def box17503_11_gram2030_run0 : Option (Grid 11) := box17503_11_gram2030_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2030_run0_eq : (box17503_11_gram2029_left.bind (run row17503Orientation.signs 8 0x91a491839381a94191a4a94191a491839381)) = box17503_11_gram2030_run0 := by decide +kernel

private def box17503_11_gram2030_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2030_run0.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_11_gram2030_run8 : Option (Grid 11) := box17503_11_gram2030_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2030_run8_eq : (box17503_11_gram2030_run0.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_11_gram2030_run8 := by decide +kernel

private theorem box17503_11_gram2030_run : box17503_11_gram2029_left.bind (run row17503Orientation.signs 9 0x91a491839381a94191a4a94191a491839381) = box17503_11_gram2030_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91a491839381a94191a4a94191a491839381 box17503_11_gram2030_run0_eq (box17503_11_gram2030_run8_eq)

private def box17503_11_gram2030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2030_run8 0 0 8 10 (-12231384150710) false).map Grid.toRows)
private def box17503_11_gram2030_left : Option (Grid 11) := box17503_11_gram2030_leftRows.map Grid.ofRows
private theorem box17503_11_gram2030_left_eq : splitChild? row17503Orientation.signs box17503_11_gram2030_run8 0 0 8 10 (-12231384150710) false = box17503_11_gram2030_left := by decide +kernel

private def box17503_11_gram2030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2030_run8 0 0 8 10 (-12231384150710) true).map Grid.toRows)
private def box17503_11_gram2030_right : Option (Grid 11) := box17503_11_gram2030_rightRows.map Grid.ofRows
private theorem box17503_11_gram2030_right_eq : splitChild? row17503Orientation.signs box17503_11_gram2030_run8 0 0 8 10 (-12231384150710) true = box17503_11_gram2030_right := by decide +kernel

private def box17503_11_gram2031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2030_left.bind (run row17503Orientation.signs 8 0x904154a1a251503151a454a151a454a151a454a151a454a191a451a454a1a94195a853a851a8a28591a491839381a941))).map Grid.toRows)
private def box17503_11_gram2031_run0 : Option (Grid 11) := box17503_11_gram2031_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2031_run0_eq : (box17503_11_gram2030_left.bind (run row17503Orientation.signs 8 0x904154a1a251503151a454a151a454a151a454a151a454a191a451a454a1a94195a853a851a8a28591a491839381a941)) = box17503_11_gram2031_run0 := by decide +kernel

private def box17503_11_gram2031_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2031_run0.bind (run row17503Orientation.signs 8 0x904154a1a251503151a454a151a454a151a454a151a454a191a451a454a1a941))).map Grid.toRows)
private def box17503_11_gram2031_run8 : Option (Grid 11) := box17503_11_gram2031_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2031_run8_eq : (box17503_11_gram2031_run0.bind (run row17503Orientation.signs 8 0x904154a1a251503151a454a151a454a151a454a151a454a191a451a454a1a941)) = box17503_11_gram2031_run8 := by decide +kernel

private def box17503_11_gram2031_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2031_run8.bind (run row17503Orientation.signs 8 0x904154a1a251503151a454a151a454a1))).map Grid.toRows)
private def box17503_11_gram2031_run16 : Option (Grid 11) := box17503_11_gram2031_run16Rows.map Grid.ofRows
private theorem box17503_11_gram2031_run16_eq : (box17503_11_gram2031_run8.bind (run row17503Orientation.signs 8 0x904154a1a251503151a454a151a454a1)) = box17503_11_gram2031_run16 := by decide +kernel

private theorem box17503_11_gram2031_run : box17503_11_gram2030_left.bind (run row17503Orientation.signs 24 0x904154a1a251503151a454a151a454a151a454a151a454a191a451a454a1a94195a853a851a8a28591a491839381a941) = box17503_11_gram2031_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x904154a1a251503151a454a151a454a151a454a151a454a191a451a454a1a94195a853a851a8a28591a491839381a941 box17503_11_gram2031_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x904154a1a251503151a454a151a454a151a454a151a454a191a451a454a1a941 box17503_11_gram2031_run8_eq (box17503_11_gram2031_run16_eq))

private def box17503_11_gram2031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2031_run16 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram2031_left : Option (Grid 11) := box17503_11_gram2031_leftRows.map Grid.ofRows
private theorem box17503_11_gram2031_left_eq : splitChild? row17503Orientation.signs box17503_11_gram2031_run16 0 0 1 8 (163049309957412) false = box17503_11_gram2031_left := by decide +kernel

private def box17503_11_gram2031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2031_run16 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram2031_right : Option (Grid 11) := box17503_11_gram2031_rightRows.map Grid.ofRows
private theorem box17503_11_gram2031_right_eq : splitChild? row17503Orientation.signs box17503_11_gram2031_run16 0 0 1 8 (163049309957412) true = box17503_11_gram2031_right := by decide +kernel

private def box17503_11_gram2032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2031_left.bind (run row17503Orientation.signs 8 0x90529541504190314098928591a490529541a9809180913092a8a285905282a092a8a28582a0a285928582a0a285954354a182a090a8a285a94382a093a891a8a285a943438182a093a853a851a850a884a1a381a08150818031))).map Grid.toRows)
private def box17503_11_gram2032_run0 : Option (Grid 11) := box17503_11_gram2032_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2032_run0_eq : (box17503_11_gram2031_left.bind (run row17503Orientation.signs 8 0x90529541504190314098928591a490529541a9809180913092a8a285905282a092a8a28582a0a285928582a0a285954354a182a090a8a285a94382a093a891a8a285a943438182a093a853a851a850a884a1a381a08150818031)) = box17503_11_gram2032_run0 := by decide +kernel

private def box17503_11_gram2032_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2032_run0.bind (run row17503Orientation.signs 8 0x90529541504190314098928591a490529541a9809180913092a8a285905282a092a8a28582a0a285928582a0a285954354a182a090a8a285a94382a093a891a8a285a943438182a093a8))).map Grid.toRows)
private def box17503_11_gram2032_run8 : Option (Grid 11) := box17503_11_gram2032_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2032_run8_eq : (box17503_11_gram2032_run0.bind (run row17503Orientation.signs 8 0x90529541504190314098928591a490529541a9809180913092a8a285905282a092a8a28582a0a285928582a0a285954354a182a090a8a285a94382a093a891a8a285a943438182a093a8)) = box17503_11_gram2032_run8 := by decide +kernel

private def box17503_11_gram2032_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2032_run8.bind (run row17503Orientation.signs 8 0x90529541504190314098928591a490529541a9809180913092a8a285905282a092a8a28582a0a285928582a0a285954354a182a090a8a285a943))).map Grid.toRows)
private def box17503_11_gram2032_run16 : Option (Grid 11) := box17503_11_gram2032_run16Rows.map Grid.ofRows
private theorem box17503_11_gram2032_run16_eq : (box17503_11_gram2032_run8.bind (run row17503Orientation.signs 8 0x90529541504190314098928591a490529541a9809180913092a8a285905282a092a8a28582a0a285928582a0a285954354a182a090a8a285a943)) = box17503_11_gram2032_run16 := by decide +kernel

private def box17503_11_gram2032_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2032_run16.bind (run row17503Orientation.signs 8 0x90529541504190314098928591a490529541a9809180913092a8a285905282a092a8a28582a0a2859285))).map Grid.toRows)
private def box17503_11_gram2032_run24 : Option (Grid 11) := box17503_11_gram2032_run24Rows.map Grid.ofRows
private theorem box17503_11_gram2032_run24_eq : (box17503_11_gram2032_run16.bind (run row17503Orientation.signs 8 0x90529541504190314098928591a490529541a9809180913092a8a285905282a092a8a28582a0a2859285)) = box17503_11_gram2032_run24 := by decide +kernel

private def box17503_11_gram2032_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2032_run24.bind (run row17503Orientation.signs 8 0x90529541504190314098928591a490529541a9809180913092a8))).map Grid.toRows)
private def box17503_11_gram2032_run32 : Option (Grid 11) := box17503_11_gram2032_run32Rows.map Grid.ofRows
private theorem box17503_11_gram2032_run32_eq : (box17503_11_gram2032_run24.bind (run row17503Orientation.signs 8 0x90529541504190314098928591a490529541a9809180913092a8)) = box17503_11_gram2032_run32 := by decide +kernel

private def box17503_11_gram2032_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2032_run32.bind (run row17503Orientation.signs 5 0x90529541504190314098))).map Grid.toRows)
private def box17503_11_gram2032_run40 : Option (Grid 11) := box17503_11_gram2032_run40Rows.map Grid.ofRows
private theorem box17503_11_gram2032_run40_eq : (box17503_11_gram2032_run32.bind (run row17503Orientation.signs 5 0x90529541504190314098)) = box17503_11_gram2032_run40 := by decide +kernel

private theorem box17503_11_gram2032_run : box17503_11_gram2031_left.bind (run row17503Orientation.signs 45 0x90529541504190314098928591a490529541a9809180913092a8a285905282a092a8a28582a0a285928582a0a285954354a182a090a8a285a94382a093a891a8a285a943438182a093a853a851a850a884a1a381a08150818031) = box17503_11_gram2032_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x90529541504190314098928591a490529541a9809180913092a8a285905282a092a8a28582a0a285928582a0a285954354a182a090a8a285a94382a093a891a8a285a943438182a093a853a851a850a884a1a381a08150818031 box17503_11_gram2032_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x90529541504190314098928591a490529541a9809180913092a8a285905282a092a8a28582a0a285928582a0a285954354a182a090a8a285a94382a093a891a8a285a943438182a093a8 box17503_11_gram2032_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x90529541504190314098928591a490529541a9809180913092a8a285905282a092a8a28582a0a285928582a0a285954354a182a090a8a285a943 box17503_11_gram2032_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x90529541504190314098928591a490529541a9809180913092a8a285905282a092a8a28582a0a2859285 box17503_11_gram2032_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x90529541504190314098928591a490529541a9809180913092a8 box17503_11_gram2032_run32_eq (box17503_11_gram2032_run40_eq)))))

def box17503_11_gram2032 : Tree 11 := .close 45 0x90529541504190314098928591a490529541a9809180913092a8a285905282a092a8a28582a0a285928582a0a285954354a182a090a8a285a94382a093a891a8a285a943438182a093a853a851a850a884a1a381a08150818031
private theorem box17503_11_gram2032_checked : box17503_11_gram2032.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2031_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram2032_run (by decide +kernel)

private def box17503_11_gram2033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2031_right.bind (run row17503Orientation.signs 8 0x849090a884a5905250814051503192a882a5928551a4a943954354a153814351a25182a0215093a851a8a083a981a38153814381a08150818031))).map Grid.toRows)
private def box17503_11_gram2033_run0 : Option (Grid 11) := box17503_11_gram2033_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2033_run0_eq : (box17503_11_gram2031_right.bind (run row17503Orientation.signs 8 0x849090a884a5905250814051503192a882a5928551a4a943954354a153814351a25182a0215093a851a8a083a981a38153814381a08150818031)) = box17503_11_gram2033_run0 := by decide +kernel

private def box17503_11_gram2033_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2033_run0.bind (run row17503Orientation.signs 8 0x849090a884a5905250814051503192a882a5928551a4a943954354a153814351a25182a0215093a851a8))).map Grid.toRows)
private def box17503_11_gram2033_run8 : Option (Grid 11) := box17503_11_gram2033_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2033_run8_eq : (box17503_11_gram2033_run0.bind (run row17503Orientation.signs 8 0x849090a884a5905250814051503192a882a5928551a4a943954354a153814351a25182a0215093a851a8)) = box17503_11_gram2033_run8 := by decide +kernel

private def box17503_11_gram2033_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2033_run8.bind (run row17503Orientation.signs 8 0x849090a884a5905250814051503192a882a5928551a4a9439543))).map Grid.toRows)
private def box17503_11_gram2033_run16 : Option (Grid 11) := box17503_11_gram2033_run16Rows.map Grid.ofRows
private theorem box17503_11_gram2033_run16_eq : (box17503_11_gram2033_run8.bind (run row17503Orientation.signs 8 0x849090a884a5905250814051503192a882a5928551a4a9439543)) = box17503_11_gram2033_run16 := by decide +kernel

private def box17503_11_gram2033_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2033_run16.bind (run row17503Orientation.signs 5 0x849090a884a590525081))).map Grid.toRows)
private def box17503_11_gram2033_run24 : Option (Grid 11) := box17503_11_gram2033_run24Rows.map Grid.ofRows
private theorem box17503_11_gram2033_run24_eq : (box17503_11_gram2033_run16.bind (run row17503Orientation.signs 5 0x849090a884a590525081)) = box17503_11_gram2033_run24 := by decide +kernel

private theorem box17503_11_gram2033_run : box17503_11_gram2031_right.bind (run row17503Orientation.signs 29 0x849090a884a5905250814051503192a882a5928551a4a943954354a153814351a25182a0215093a851a8a083a981a38153814381a08150818031) = box17503_11_gram2033_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x849090a884a5905250814051503192a882a5928551a4a943954354a153814351a25182a0215093a851a8a083a981a38153814381a08150818031 box17503_11_gram2033_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x849090a884a5905250814051503192a882a5928551a4a943954354a153814351a25182a0215093a851a8 box17503_11_gram2033_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x849090a884a5905250814051503192a882a5928551a4a9439543 box17503_11_gram2033_run16_eq (box17503_11_gram2033_run24_eq)))

def box17503_11_gram2033 : Tree 11 := .close 29 0x849090a884a5905250814051503192a882a5928551a4a943954354a153814351a25182a0215093a851a8a083a981a38153814381a08150818031
private theorem box17503_11_gram2033_checked : box17503_11_gram2033.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2031_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram2033_run (by decide +kernel)

def box17503_11_gram2031 : Tree 11 := .split 24 0x904154a1a251503151a454a151a454a151a454a151a454a191a451a454a1a94195a853a851a8a28591a491839381a941 1 8 (163049309957412) box17503_11_gram2032 box17503_11_gram2033
private theorem box17503_11_gram2031_checked : box17503_11_gram2031.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2030_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram2031_run box17503_11_gram2031_left_eq box17503_11_gram2031_right_eq box17503_11_gram2032_checked box17503_11_gram2033_checked

private def box17503_11_gram2034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2030_right.bind (run row17503Orientation.signs 8 0x93a851a4a94354a1a251213093a851a4325454a14251a941a31051a4918354a195a893a853a851a89184a08384a1a9419041))).map Grid.toRows)
private def box17503_11_gram2034_run0 : Option (Grid 11) := box17503_11_gram2034_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2034_run0_eq : (box17503_11_gram2030_right.bind (run row17503Orientation.signs 8 0x93a851a4a94354a1a251213093a851a4325454a14251a941a31051a4918354a195a893a853a851a89184a08384a1a9419041)) = box17503_11_gram2034_run0 := by decide +kernel

private def box17503_11_gram2034_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2034_run0.bind (run row17503Orientation.signs 8 0x93a851a4a94354a1a251213093a851a4325454a14251a941a31051a4918354a195a8))).map Grid.toRows)
private def box17503_11_gram2034_run8 : Option (Grid 11) := box17503_11_gram2034_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2034_run8_eq : (box17503_11_gram2034_run0.bind (run row17503Orientation.signs 8 0x93a851a4a94354a1a251213093a851a4325454a14251a941a31051a4918354a195a8)) = box17503_11_gram2034_run8 := by decide +kernel

private def box17503_11_gram2034_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2034_run8.bind (run row17503Orientation.signs 8 0x93a851a4a94354a1a251213093a851a43254))).map Grid.toRows)
private def box17503_11_gram2034_run16 : Option (Grid 11) := box17503_11_gram2034_run16Rows.map Grid.ofRows
private theorem box17503_11_gram2034_run16_eq : (box17503_11_gram2034_run8.bind (run row17503Orientation.signs 8 0x93a851a4a94354a1a251213093a851a43254)) = box17503_11_gram2034_run16 := by decide +kernel

private def box17503_11_gram2034_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2034_run16.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_11_gram2034_run24 : Option (Grid 11) := box17503_11_gram2034_run24Rows.map Grid.ofRows
private theorem box17503_11_gram2034_run24_eq : (box17503_11_gram2034_run16.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_11_gram2034_run24 := by decide +kernel

private theorem box17503_11_gram2034_run : box17503_11_gram2030_right.bind (run row17503Orientation.signs 25 0x93a851a4a94354a1a251213093a851a4325454a14251a941a31051a4918354a195a893a853a851a89184a08384a1a9419041) = box17503_11_gram2034_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x93a851a4a94354a1a251213093a851a4325454a14251a941a31051a4918354a195a893a853a851a89184a08384a1a9419041 box17503_11_gram2034_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x93a851a4a94354a1a251213093a851a4325454a14251a941a31051a4918354a195a8 box17503_11_gram2034_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x93a851a4a94354a1a251213093a851a43254 box17503_11_gram2034_run16_eq (box17503_11_gram2034_run24_eq)))

private def box17503_11_gram2034_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2034_run24 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram2034_left : Option (Grid 11) := box17503_11_gram2034_leftRows.map Grid.ofRows
private theorem box17503_11_gram2034_left_eq : splitChild? row17503Orientation.signs box17503_11_gram2034_run24 0 0 1 8 (163049309957412) false = box17503_11_gram2034_left := by decide +kernel

private def box17503_11_gram2034_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2034_run24 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram2034_right : Option (Grid 11) := box17503_11_gram2034_rightRows.map Grid.ofRows
private theorem box17503_11_gram2034_right_eq : splitChild? row17503Orientation.signs box17503_11_gram2034_run24 0 0 1 8 (163049309957412) true = box17503_11_gram2034_right := by decide +kernel

private def box17503_11_gram2035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2034_left.bind (run row17503Orientation.signs 8 0xa84084104098905292514051215091a850a892a3a943954384a1a38153814381a08150818031))).map Grid.toRows)
private def box17503_11_gram2035_run0 : Option (Grid 11) := box17503_11_gram2035_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2035_run0_eq : (box17503_11_gram2034_left.bind (run row17503Orientation.signs 8 0xa84084104098905292514051215091a850a892a3a943954384a1a38153814381a08150818031)) = box17503_11_gram2035_run0 := by decide +kernel

private def box17503_11_gram2035_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2035_run0.bind (run row17503Orientation.signs 8 0xa84084104098905292514051215091a850a892a3a943))).map Grid.toRows)
private def box17503_11_gram2035_run8 : Option (Grid 11) := box17503_11_gram2035_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2035_run8_eq : (box17503_11_gram2035_run0.bind (run row17503Orientation.signs 8 0xa84084104098905292514051215091a850a892a3a943)) = box17503_11_gram2035_run8 := by decide +kernel

private def box17503_11_gram2035_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2035_run8.bind (run row17503Orientation.signs 3 0xa84084104098))).map Grid.toRows)
private def box17503_11_gram2035_run16 : Option (Grid 11) := box17503_11_gram2035_run16Rows.map Grid.ofRows
private theorem box17503_11_gram2035_run16_eq : (box17503_11_gram2035_run8.bind (run row17503Orientation.signs 3 0xa84084104098)) = box17503_11_gram2035_run16 := by decide +kernel

private theorem box17503_11_gram2035_run : box17503_11_gram2034_left.bind (run row17503Orientation.signs 19 0xa84084104098905292514051215091a850a892a3a943954384a1a38153814381a08150818031) = box17503_11_gram2035_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa84084104098905292514051215091a850a892a3a943954384a1a38153814381a08150818031 box17503_11_gram2035_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa84084104098905292514051215091a850a892a3a943 box17503_11_gram2035_run8_eq (box17503_11_gram2035_run16_eq))

def box17503_11_gram2035 : Tree 11 := .close 19 0xa84084104098905292514051215091a850a892a3a943954384a1a38153814381a08150818031
private theorem box17503_11_gram2035_checked : box17503_11_gram2035.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2034_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram2035_run (by decide +kernel)

private def box17503_11_gram2036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2034_right.bind (run row17503Orientation.signs 4 0xa185a15451835381))).map Grid.toRows)
private def box17503_11_gram2036_run0 : Option (Grid 11) := box17503_11_gram2036_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2036_run0_eq : (box17503_11_gram2034_right.bind (run row17503Orientation.signs 4 0xa185a15451835381)) = box17503_11_gram2036_run0 := by decide +kernel

private theorem box17503_11_gram2036_run : box17503_11_gram2034_right.bind (run row17503Orientation.signs 4 0xa185a15451835381) = box17503_11_gram2036_run0 :=
  box17503_11_gram2036_run0_eq

def box17503_11_gram2036 : Tree 11 := .close 4 0xa185a15451835381
private theorem box17503_11_gram2036_checked : box17503_11_gram2036.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2034_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram2036_run (by decide +kernel)

def box17503_11_gram2034 : Tree 11 := .split 25 0x93a851a4a94354a1a251213093a851a4325454a14251a941a31051a4918354a195a893a853a851a89184a08384a1a9419041 1 8 (163049309957412) box17503_11_gram2035 box17503_11_gram2036
private theorem box17503_11_gram2034_checked : box17503_11_gram2034.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2030_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram2034_run box17503_11_gram2034_left_eq box17503_11_gram2034_right_eq box17503_11_gram2035_checked box17503_11_gram2036_checked

def box17503_11_gram2030 : Tree 11 := .split 9 0x91a491839381a94191a4a94191a491839381 8 10 (-12231384150710) box17503_11_gram2031 box17503_11_gram2034
private theorem box17503_11_gram2030_checked : box17503_11_gram2030.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2029_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram2030_run box17503_11_gram2030_left_eq box17503_11_gram2030_right_eq box17503_11_gram2031_checked box17503_11_gram2034_checked

private def box17503_11_gram2037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2029_right.bind (run row17503Orientation.signs 8 0x429692a35183a9436452615254a1538150816571a371a25142515031215091a451a471835183a943615254a1538150816571a3715031215075a893a851a487a371835183a94354a153815081a371435193a851a487a37183518354a15381a371a941503191a451a4518354a15381a94191a451a487a391837183518354a193815381a941904191a451a4918387a154a140a19381a941))).map Grid.toRows)
private def box17503_11_gram2037_run0 : Option (Grid 11) := box17503_11_gram2037_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2037_run0_eq : (box17503_11_gram2029_right.bind (run row17503Orientation.signs 8 0x429692a35183a9436452615254a1538150816571a371a25142515031215091a451a471835183a943615254a1538150816571a3715031215075a893a851a487a371835183a94354a153815081a371435193a851a487a37183518354a15381a371a941503191a451a4518354a15381a94191a451a487a391837183518354a193815381a941904191a451a4918387a154a140a19381a941)) = box17503_11_gram2037_run0 := by decide +kernel

private def box17503_11_gram2037_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2037_run0.bind (run row17503Orientation.signs 8 0x429692a35183a9436452615254a1538150816571a371a25142515031215091a451a471835183a943615254a1538150816571a3715031215075a893a851a487a371835183a94354a153815081a371435193a851a487a37183518354a15381a371a941503191a451a4518354a15381a94191a451a487a391837183518354a193815381a9419041))).map Grid.toRows)
private def box17503_11_gram2037_run8 : Option (Grid 11) := box17503_11_gram2037_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2037_run8_eq : (box17503_11_gram2037_run0.bind (run row17503Orientation.signs 8 0x429692a35183a9436452615254a1538150816571a371a25142515031215091a451a471835183a943615254a1538150816571a3715031215075a893a851a487a371835183a94354a153815081a371435193a851a487a37183518354a15381a371a941503191a451a4518354a15381a94191a451a487a391837183518354a193815381a9419041)) = box17503_11_gram2037_run8 := by decide +kernel

private def box17503_11_gram2037_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2037_run8.bind (run row17503Orientation.signs 8 0x429692a35183a9436452615254a1538150816571a371a25142515031215091a451a471835183a943615254a1538150816571a3715031215075a893a851a487a371835183a94354a153815081a371435193a851a487a37183518354a15381a371a941503191a451a4518354a15381a94191a451a487a3))).map Grid.toRows)
private def box17503_11_gram2037_run16 : Option (Grid 11) := box17503_11_gram2037_run16Rows.map Grid.ofRows
private theorem box17503_11_gram2037_run16_eq : (box17503_11_gram2037_run8.bind (run row17503Orientation.signs 8 0x429692a35183a9436452615254a1538150816571a371a25142515031215091a451a471835183a943615254a1538150816571a3715031215075a893a851a487a371835183a94354a153815081a371435193a851a487a37183518354a15381a371a941503191a451a4518354a15381a94191a451a487a3)) = box17503_11_gram2037_run16 := by decide +kernel

private def box17503_11_gram2037_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2037_run16.bind (run row17503Orientation.signs 8 0x429692a35183a9436452615254a1538150816571a371a25142515031215091a451a471835183a943615254a1538150816571a3715031215075a893a851a487a371835183a94354a153815081a371435193a851a487a37183518354a15381a371a941503191a4))).map Grid.toRows)
private def box17503_11_gram2037_run24 : Option (Grid 11) := box17503_11_gram2037_run24Rows.map Grid.ofRows
private theorem box17503_11_gram2037_run24_eq : (box17503_11_gram2037_run16.bind (run row17503Orientation.signs 8 0x429692a35183a9436452615254a1538150816571a371a25142515031215091a451a471835183a943615254a1538150816571a3715031215075a893a851a487a371835183a94354a153815081a371435193a851a487a37183518354a15381a371a941503191a4)) = box17503_11_gram2037_run24 := by decide +kernel

private def box17503_11_gram2037_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2037_run24.bind (run row17503Orientation.signs 8 0x429692a35183a9436452615254a1538150816571a371a25142515031215091a451a471835183a943615254a1538150816571a3715031215075a893a851a487a371835183a94354a153815081a371435193a851a487a3))).map Grid.toRows)
private def box17503_11_gram2037_run32 : Option (Grid 11) := box17503_11_gram2037_run32Rows.map Grid.ofRows
private theorem box17503_11_gram2037_run32_eq : (box17503_11_gram2037_run24.bind (run row17503Orientation.signs 8 0x429692a35183a9436452615254a1538150816571a371a25142515031215091a451a471835183a943615254a1538150816571a3715031215075a893a851a487a371835183a94354a153815081a371435193a851a487a3)) = box17503_11_gram2037_run32 := by decide +kernel

private def box17503_11_gram2037_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2037_run32.bind (run row17503Orientation.signs 8 0x429692a35183a9436452615254a1538150816571a371a25142515031215091a451a471835183a943615254a1538150816571a3715031215075a893a851a487a371835183a943))).map Grid.toRows)
private def box17503_11_gram2037_run40 : Option (Grid 11) := box17503_11_gram2037_run40Rows.map Grid.ofRows
private theorem box17503_11_gram2037_run40_eq : (box17503_11_gram2037_run32.bind (run row17503Orientation.signs 8 0x429692a35183a9436452615254a1538150816571a371a25142515031215091a451a471835183a943615254a1538150816571a3715031215075a893a851a487a371835183a943)) = box17503_11_gram2037_run40 := by decide +kernel

private def box17503_11_gram2037_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2037_run40.bind (run row17503Orientation.signs 8 0x429692a35183a9436452615254a1538150816571a371a25142515031215091a451a471835183a943615254a1538150816571a3715031))).map Grid.toRows)
private def box17503_11_gram2037_run48 : Option (Grid 11) := box17503_11_gram2037_run48Rows.map Grid.ofRows
private theorem box17503_11_gram2037_run48_eq : (box17503_11_gram2037_run40.bind (run row17503Orientation.signs 8 0x429692a35183a9436452615254a1538150816571a371a25142515031215091a451a471835183a943615254a1538150816571a3715031)) = box17503_11_gram2037_run48 := by decide +kernel

private def box17503_11_gram2037_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2037_run48.bind (run row17503Orientation.signs 8 0x429692a35183a9436452615254a1538150816571a371a25142515031215091a451a471835183))).map Grid.toRows)
private def box17503_11_gram2037_run56 : Option (Grid 11) := box17503_11_gram2037_run56Rows.map Grid.ofRows
private theorem box17503_11_gram2037_run56_eq : (box17503_11_gram2037_run48.bind (run row17503Orientation.signs 8 0x429692a35183a9436452615254a1538150816571a371a25142515031215091a451a471835183)) = box17503_11_gram2037_run56 := by decide +kernel

private def box17503_11_gram2037_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2037_run56.bind (run row17503Orientation.signs 8 0x429692a35183a9436452615254a1538150816571a371))).map Grid.toRows)
private def box17503_11_gram2037_run64 : Option (Grid 11) := box17503_11_gram2037_run64Rows.map Grid.ofRows
private theorem box17503_11_gram2037_run64_eq : (box17503_11_gram2037_run56.bind (run row17503Orientation.signs 8 0x429692a35183a9436452615254a1538150816571a371)) = box17503_11_gram2037_run64 := by decide +kernel

private def box17503_11_gram2037_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2037_run64.bind (run row17503Orientation.signs 3 0x429692a35183))).map Grid.toRows)
private def box17503_11_gram2037_run72 : Option (Grid 11) := box17503_11_gram2037_run72Rows.map Grid.ofRows
private theorem box17503_11_gram2037_run72_eq : (box17503_11_gram2037_run64.bind (run row17503Orientation.signs 3 0x429692a35183)) = box17503_11_gram2037_run72 := by decide +kernel

private theorem box17503_11_gram2037_run : box17503_11_gram2029_right.bind (run row17503Orientation.signs 75 0x429692a35183a9436452615254a1538150816571a371a25142515031215091a451a471835183a943615254a1538150816571a3715031215075a893a851a487a371835183a94354a153815081a371435193a851a487a37183518354a15381a371a941503191a451a4518354a15381a94191a451a487a391837183518354a193815381a941904191a451a4918387a154a140a19381a941) = box17503_11_gram2037_run72 :=
  run_from_eq row17503Orientation.signs 8 67 0x429692a35183a9436452615254a1538150816571a371a25142515031215091a451a471835183a943615254a1538150816571a3715031215075a893a851a487a371835183a94354a153815081a371435193a851a487a37183518354a15381a371a941503191a451a4518354a15381a94191a451a487a391837183518354a193815381a941904191a451a4918387a154a140a19381a941 box17503_11_gram2037_run0_eq (run_from_eq row17503Orientation.signs 8 59 0x429692a35183a9436452615254a1538150816571a371a25142515031215091a451a471835183a943615254a1538150816571a3715031215075a893a851a487a371835183a94354a153815081a371435193a851a487a37183518354a15381a371a941503191a451a4518354a15381a94191a451a487a391837183518354a193815381a9419041 box17503_11_gram2037_run8_eq (run_from_eq row17503Orientation.signs 8 51 0x429692a35183a9436452615254a1538150816571a371a25142515031215091a451a471835183a943615254a1538150816571a3715031215075a893a851a487a371835183a94354a153815081a371435193a851a487a37183518354a15381a371a941503191a451a4518354a15381a94191a451a487a3 box17503_11_gram2037_run16_eq (run_from_eq row17503Orientation.signs 8 43 0x429692a35183a9436452615254a1538150816571a371a25142515031215091a451a471835183a943615254a1538150816571a3715031215075a893a851a487a371835183a94354a153815081a371435193a851a487a37183518354a15381a371a941503191a4 box17503_11_gram2037_run24_eq (run_from_eq row17503Orientation.signs 8 35 0x429692a35183a9436452615254a1538150816571a371a25142515031215091a451a471835183a943615254a1538150816571a3715031215075a893a851a487a371835183a94354a153815081a371435193a851a487a3 box17503_11_gram2037_run32_eq (run_from_eq row17503Orientation.signs 8 27 0x429692a35183a9436452615254a1538150816571a371a25142515031215091a451a471835183a943615254a1538150816571a3715031215075a893a851a487a371835183a943 box17503_11_gram2037_run40_eq (run_from_eq row17503Orientation.signs 8 19 0x429692a35183a9436452615254a1538150816571a371a25142515031215091a451a471835183a943615254a1538150816571a3715031 box17503_11_gram2037_run48_eq (run_from_eq row17503Orientation.signs 8 11 0x429692a35183a9436452615254a1538150816571a371a25142515031215091a451a471835183 box17503_11_gram2037_run56_eq (run_from_eq row17503Orientation.signs 8 3 0x429692a35183a9436452615254a1538150816571a371 box17503_11_gram2037_run64_eq (box17503_11_gram2037_run72_eq)))))))))

private def box17503_11_gram2037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2037_run72 0 0 8 10 (-12231384150710) false).map Grid.toRows)
private def box17503_11_gram2037_left : Option (Grid 11) := box17503_11_gram2037_leftRows.map Grid.ofRows
private theorem box17503_11_gram2037_left_eq : splitChild? row17503Orientation.signs box17503_11_gram2037_run72 0 0 8 10 (-12231384150710) false = box17503_11_gram2037_left := by decide +kernel

private def box17503_11_gram2037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2037_run72 0 0 8 10 (-12231384150710) true).map Grid.toRows)
private def box17503_11_gram2037_right : Option (Grid 11) := box17503_11_gram2037_rightRows.map Grid.ofRows
private theorem box17503_11_gram2037_right_eq : splitChild? row17503Orientation.signs box17503_11_gram2037_run72 0 0 8 10 (-12231384150710) true = box17503_11_gram2037_right := by decide +kernel

private def box17503_11_gram2038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2037_left.bind (run row17503Orientation.signs 8 0x9043905243815081927143517251405195415031849091302130321097a893a853a884a591a451a43294a9439043905254a195815081a371927143517251425140515031215097a895a875a893a853a851a890a8429651a492a37183645287a154a165714251503121503210))).map Grid.toRows)
private def box17503_11_gram2038_run0 : Option (Grid 11) := box17503_11_gram2038_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2038_run0_eq : (box17503_11_gram2037_left.bind (run row17503Orientation.signs 8 0x9043905243815081927143517251405195415031849091302130321097a893a853a884a591a451a43294a9439043905254a195815081a371927143517251425140515031215097a895a875a893a853a851a890a8429651a492a37183645287a154a165714251503121503210)) = box17503_11_gram2038_run0 := by decide +kernel

private def box17503_11_gram2038_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2038_run0.bind (run row17503Orientation.signs 8 0x9043905243815081927143517251405195415031849091302130321097a893a853a884a591a451a43294a9439043905254a195815081a371927143517251425140515031215097a895a875a893a853a851a890a8429651a492a37183))).map Grid.toRows)
private def box17503_11_gram2038_run8 : Option (Grid 11) := box17503_11_gram2038_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2038_run8_eq : (box17503_11_gram2038_run0.bind (run row17503Orientation.signs 8 0x9043905243815081927143517251405195415031849091302130321097a893a853a884a591a451a43294a9439043905254a195815081a371927143517251425140515031215097a895a875a893a853a851a890a8429651a492a37183)) = box17503_11_gram2038_run8 := by decide +kernel

private def box17503_11_gram2038_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2038_run8.bind (run row17503Orientation.signs 8 0x9043905243815081927143517251405195415031849091302130321097a893a853a884a591a451a43294a9439043905254a195815081a371927143517251425140515031215097a895a875a8))).map Grid.toRows)
private def box17503_11_gram2038_run16 : Option (Grid 11) := box17503_11_gram2038_run16Rows.map Grid.ofRows
private theorem box17503_11_gram2038_run16_eq : (box17503_11_gram2038_run8.bind (run row17503Orientation.signs 8 0x9043905243815081927143517251405195415031849091302130321097a893a853a884a591a451a43294a9439043905254a195815081a371927143517251425140515031215097a895a875a8)) = box17503_11_gram2038_run16 := by decide +kernel

private def box17503_11_gram2038_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2038_run16.bind (run row17503Orientation.signs 8 0x9043905243815081927143517251405195415031849091302130321097a893a853a884a591a451a43294a9439043905254a195815081a37192714351))).map Grid.toRows)
private def box17503_11_gram2038_run24 : Option (Grid 11) := box17503_11_gram2038_run24Rows.map Grid.ofRows
private theorem box17503_11_gram2038_run24_eq : (box17503_11_gram2038_run16.bind (run row17503Orientation.signs 8 0x9043905243815081927143517251405195415031849091302130321097a893a853a884a591a451a43294a9439043905254a195815081a37192714351)) = box17503_11_gram2038_run24 := by decide +kernel

private def box17503_11_gram2038_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2038_run24.bind (run row17503Orientation.signs 8 0x9043905243815081927143517251405195415031849091302130321097a893a853a884a591a451a43294a943))).map Grid.toRows)
private def box17503_11_gram2038_run32 : Option (Grid 11) := box17503_11_gram2038_run32Rows.map Grid.ofRows
private theorem box17503_11_gram2038_run32_eq : (box17503_11_gram2038_run24.bind (run row17503Orientation.signs 8 0x9043905243815081927143517251405195415031849091302130321097a893a853a884a591a451a43294a943)) = box17503_11_gram2038_run32 := by decide +kernel

private def box17503_11_gram2038_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2038_run32.bind (run row17503Orientation.signs 8 0x90439052438150819271435172514051954150318490913021303210))).map Grid.toRows)
private def box17503_11_gram2038_run40 : Option (Grid 11) := box17503_11_gram2038_run40Rows.map Grid.ofRows
private theorem box17503_11_gram2038_run40_eq : (box17503_11_gram2038_run32.bind (run row17503Orientation.signs 8 0x90439052438150819271435172514051954150318490913021303210)) = box17503_11_gram2038_run40 := by decide +kernel

private def box17503_11_gram2038_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2038_run40.bind (run row17503Orientation.signs 6 0x904390524381508192714351))).map Grid.toRows)
private def box17503_11_gram2038_run48 : Option (Grid 11) := box17503_11_gram2038_run48Rows.map Grid.ofRows
private theorem box17503_11_gram2038_run48_eq : (box17503_11_gram2038_run40.bind (run row17503Orientation.signs 6 0x904390524381508192714351)) = box17503_11_gram2038_run48 := by decide +kernel

private theorem box17503_11_gram2038_run : box17503_11_gram2037_left.bind (run row17503Orientation.signs 54 0x9043905243815081927143517251405195415031849091302130321097a893a853a884a591a451a43294a9439043905254a195815081a371927143517251425140515031215097a895a875a893a853a851a890a8429651a492a37183645287a154a165714251503121503210) = box17503_11_gram2038_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x9043905243815081927143517251405195415031849091302130321097a893a853a884a591a451a43294a9439043905254a195815081a371927143517251425140515031215097a895a875a893a853a851a890a8429651a492a37183645287a154a165714251503121503210 box17503_11_gram2038_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x9043905243815081927143517251405195415031849091302130321097a893a853a884a591a451a43294a9439043905254a195815081a371927143517251425140515031215097a895a875a893a853a851a890a8429651a492a37183 box17503_11_gram2038_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x9043905243815081927143517251405195415031849091302130321097a893a853a884a591a451a43294a9439043905254a195815081a371927143517251425140515031215097a895a875a8 box17503_11_gram2038_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x9043905243815081927143517251405195415031849091302130321097a893a853a884a591a451a43294a9439043905254a195815081a37192714351 box17503_11_gram2038_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x9043905243815081927143517251405195415031849091302130321097a893a853a884a591a451a43294a943 box17503_11_gram2038_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x90439052438150819271435172514051954150318490913021303210 box17503_11_gram2038_run40_eq (box17503_11_gram2038_run48_eq))))))

def box17503_11_gram2038 : Tree 11 := .close 54 0x9043905243815081927143517251405195415031849091302130321097a893a853a884a591a451a43294a9439043905254a195815081a371927143517251425140515031215097a895a875a893a853a851a890a8429651a492a37183645287a154a165714251503121503210
private theorem box17503_11_gram2038_checked : box17503_11_gram2038.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2037_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram2038_run (by decide +kernel)

private def box17503_11_gram2039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2037_right.bind (run row17503Orientation.signs 6 0xa154518354a153a851a8a185))).map Grid.toRows)
private def box17503_11_gram2039_run0 : Option (Grid 11) := box17503_11_gram2039_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2039_run0_eq : (box17503_11_gram2037_right.bind (run row17503Orientation.signs 6 0xa154518354a153a851a8a185)) = box17503_11_gram2039_run0 := by decide +kernel

private theorem box17503_11_gram2039_run : box17503_11_gram2037_right.bind (run row17503Orientation.signs 6 0xa154518354a153a851a8a185) = box17503_11_gram2039_run0 :=
  box17503_11_gram2039_run0_eq

def box17503_11_gram2039 : Tree 11 := .close 6 0xa154518354a153a851a8a185
private theorem box17503_11_gram2039_checked : box17503_11_gram2039.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2037_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram2039_run (by decide +kernel)

def box17503_11_gram2037 : Tree 11 := .split 75 0x429692a35183a9436452615254a1538150816571a371a25142515031215091a451a471835183a943615254a1538150816571a3715031215075a893a851a487a371835183a94354a153815081a371435193a851a487a37183518354a15381a371a941503191a451a4518354a15381a94191a451a487a391837183518354a193815381a941904191a451a4918387a154a140a19381a941 8 10 (-12231384150710) box17503_11_gram2038 box17503_11_gram2039
private theorem box17503_11_gram2037_checked : box17503_11_gram2037.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2029_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram2037_run box17503_11_gram2037_left_eq box17503_11_gram2037_right_eq box17503_11_gram2038_checked box17503_11_gram2039_checked

def box17503_11_gram2029 : Tree 11 := .split 6 0x91a4a3109183a08343818031 1 10 (186899799350856) box17503_11_gram2030 box17503_11_gram2037
private theorem box17503_11_gram2029_checked : box17503_11_gram2029.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2028_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram2029_run box17503_11_gram2029_left_eq box17503_11_gram2029_right_eq box17503_11_gram2030_checked box17503_11_gram2037_checked

private def box17503_11_gram2040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2028_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_11_gram2040_run0 : Option (Grid 11) := box17503_11_gram2040_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2040_run0_eq : (box17503_11_gram2028_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_11_gram2040_run0 := by decide +kernel

private theorem box17503_11_gram2040_run : box17503_11_gram2028_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_11_gram2040_run0 :=
  box17503_11_gram2040_run0_eq

def box17503_11_gram2040 : Tree 11 := .close 1 0x8051
private theorem box17503_11_gram2040_checked : box17503_11_gram2040.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2028_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram2040_run (by decide +kernel)

def box17503_11_gram2028 : Tree 11 := .split 10 0x84a551a454a151a454a151a454a151a4518353a8 1 8 (175158244879040) box17503_11_gram2029 box17503_11_gram2040
private theorem box17503_11_gram2028_checked : box17503_11_gram2028.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2012_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram2028_run box17503_11_gram2028_left_eq box17503_11_gram2028_right_eq box17503_11_gram2029_checked box17503_11_gram2040_checked

def box17503_11_gram2012 : Tree 11 := .split 1 0xa041 8 10 (-24707699522149) box17503_11_gram2013 box17503_11_gram2028
theorem box17503_11_gram2012_checked : box17503_11_gram2012.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1938_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram2012_run box17503_11_gram2012_left_eq box17503_11_gram2012_right_eq box17503_11_gram2013_checked box17503_11_gram2028_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
