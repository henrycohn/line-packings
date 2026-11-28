module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram1874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1804_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_10_gram1874_run0 : Option (Grid 11) := box17503_10_gram1874_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1874_run0_eq : (box17503_10_gram1804_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_10_gram1874_run0 := by decide +kernel

private theorem box17503_10_gram1874_run : box17503_10_gram1804_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_10_gram1874_run0 :=
  box17503_10_gram1874_run0_eq

private def box17503_10_gram1874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1874_run0 0 0 8 10 (-23591716447108) false).map Grid.toRows)
private def box17503_10_gram1874_left : Option (Grid 11) := box17503_10_gram1874_leftRows.map Grid.ofRows
private theorem box17503_10_gram1874_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1874_run0 0 0 8 10 (-23591716447108) false = box17503_10_gram1874_left := by decide +kernel

private def box17503_10_gram1874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1874_run0 0 0 8 10 (-23591716447108) true).map Grid.toRows)
private def box17503_10_gram1874_right : Option (Grid 11) := box17503_10_gram1874_rightRows.map Grid.ofRows
private theorem box17503_10_gram1874_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1874_run0 0 0 8 10 (-23591716447108) true = box17503_10_gram1874_right := by decide +kernel

private def box17503_10_gram1875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1874_left.bind (run row17503Orientation.signs 4 0x51a454a151a451a8))).map Grid.toRows)
private def box17503_10_gram1875_run0 : Option (Grid 11) := box17503_10_gram1875_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1875_run0_eq : (box17503_10_gram1874_left.bind (run row17503Orientation.signs 4 0x51a454a151a451a8)) = box17503_10_gram1875_run0 := by decide +kernel

private theorem box17503_10_gram1875_run : box17503_10_gram1874_left.bind (run row17503Orientation.signs 4 0x51a454a151a451a8) = box17503_10_gram1875_run0 :=
  box17503_10_gram1875_run0_eq

private def box17503_10_gram1875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1875_run0 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram1875_left : Option (Grid 11) := box17503_10_gram1875_leftRows.map Grid.ofRows
private theorem box17503_10_gram1875_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1875_run0 0 0 1 8 (174642295447019) false = box17503_10_gram1875_left := by decide +kernel

private def box17503_10_gram1875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1875_run0 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram1875_right : Option (Grid 11) := box17503_10_gram1875_rightRows.map Grid.ofRows
private theorem box17503_10_gram1875_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1875_run0 0 0 1 8 (174642295447019) true = box17503_10_gram1875_right := by decide +kernel

private def box17503_10_gram1876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1875_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_10_gram1876_run0 : Option (Grid 11) := box17503_10_gram1876_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1876_run0_eq : (box17503_10_gram1875_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_10_gram1876_run0 := by decide +kernel

private theorem box17503_10_gram1876_run : box17503_10_gram1875_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_10_gram1876_run0 :=
  box17503_10_gram1876_run0_eq

private def box17503_10_gram1876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1876_run0 0 0 1 10 (186420925855643) false).map Grid.toRows)
private def box17503_10_gram1876_left : Option (Grid 11) := box17503_10_gram1876_leftRows.map Grid.ofRows
private theorem box17503_10_gram1876_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1876_run0 0 0 1 10 (186420925855643) false = box17503_10_gram1876_left := by decide +kernel

private def box17503_10_gram1876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1876_run0 0 0 1 10 (186420925855643) true).map Grid.toRows)
private def box17503_10_gram1876_right : Option (Grid 11) := box17503_10_gram1876_rightRows.map Grid.ofRows
private theorem box17503_10_gram1876_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1876_run0 0 0 1 10 (186420925855643) true = box17503_10_gram1876_right := by decide +kernel

private def box17503_10_gram1877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1876_left.bind (run row17503Orientation.signs 5 0x938184a591a454a1a031))).map Grid.toRows)
private def box17503_10_gram1877_run0 : Option (Grid 11) := box17503_10_gram1877_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1877_run0_eq : (box17503_10_gram1876_left.bind (run row17503Orientation.signs 5 0x938184a591a454a1a031)) = box17503_10_gram1877_run0 := by decide +kernel

private theorem box17503_10_gram1877_run : box17503_10_gram1876_left.bind (run row17503Orientation.signs 5 0x938184a591a454a1a031) = box17503_10_gram1877_run0 :=
  box17503_10_gram1877_run0_eq

private def box17503_10_gram1877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1877_run0 0 0 8 10 (-36117040247765) false).map Grid.toRows)
private def box17503_10_gram1877_left : Option (Grid 11) := box17503_10_gram1877_leftRows.map Grid.ofRows
private theorem box17503_10_gram1877_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1877_run0 0 0 8 10 (-36117040247765) false = box17503_10_gram1877_left := by decide +kernel

private def box17503_10_gram1877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1877_run0 0 0 8 10 (-36117040247765) true).map Grid.toRows)
private def box17503_10_gram1877_right : Option (Grid 11) := box17503_10_gram1877_rightRows.map Grid.ofRows
private theorem box17503_10_gram1877_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1877_run0 0 0 8 10 (-36117040247765) true = box17503_10_gram1877_right := by decide +kernel

private def box17503_10_gram1878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1877_left.bind (run row17503Orientation.signs 8 0x93a8a943a25184a551a454a151a454a193a851a487a3a94354a1a37193a851a4718354a151a487a354a1a37151a4718354a151a487a3504354a1a37153a851a471834381a371a94191a851a887a3718387a184a140a1a381))).map Grid.toRows)
private def box17503_10_gram1878_run0 : Option (Grid 11) := box17503_10_gram1878_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1878_run0_eq : (box17503_10_gram1877_left.bind (run row17503Orientation.signs 8 0x93a8a943a25184a551a454a151a454a193a851a487a3a94354a1a37193a851a4718354a151a487a354a1a37151a4718354a151a487a3504354a1a37153a851a471834381a371a94191a851a887a3718387a184a140a1a381)) = box17503_10_gram1878_run0 := by decide +kernel

private def box17503_10_gram1878_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1878_run0.bind (run row17503Orientation.signs 8 0x93a8a943a25184a551a454a151a454a193a851a487a3a94354a1a37193a851a4718354a151a487a354a1a37151a4718354a151a487a3504354a1a37153a851a471834381a371a941))).map Grid.toRows)
private def box17503_10_gram1878_run8 : Option (Grid 11) := box17503_10_gram1878_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1878_run8_eq : (box17503_10_gram1878_run0.bind (run row17503Orientation.signs 8 0x93a8a943a25184a551a454a151a454a193a851a487a3a94354a1a37193a851a4718354a151a487a354a1a37151a4718354a151a487a3504354a1a37153a851a471834381a371a941)) = box17503_10_gram1878_run8 := by decide +kernel

private def box17503_10_gram1878_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1878_run8.bind (run row17503Orientation.signs 8 0x93a8a943a25184a551a454a151a454a193a851a487a3a94354a1a37193a851a4718354a151a487a354a1a37151a4718354a151a487a35043))).map Grid.toRows)
private def box17503_10_gram1878_run16 : Option (Grid 11) := box17503_10_gram1878_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1878_run16_eq : (box17503_10_gram1878_run8.bind (run row17503Orientation.signs 8 0x93a8a943a25184a551a454a151a454a193a851a487a3a94354a1a37193a851a4718354a151a487a354a1a37151a4718354a151a487a35043)) = box17503_10_gram1878_run16 := by decide +kernel

private def box17503_10_gram1878_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1878_run16.bind (run row17503Orientation.signs 8 0x93a8a943a25184a551a454a151a454a193a851a487a3a94354a1a37193a851a4718354a151a487a3))).map Grid.toRows)
private def box17503_10_gram1878_run24 : Option (Grid 11) := box17503_10_gram1878_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1878_run24_eq : (box17503_10_gram1878_run16.bind (run row17503Orientation.signs 8 0x93a8a943a25184a551a454a151a454a193a851a487a3a94354a1a37193a851a4718354a151a487a3)) = box17503_10_gram1878_run24 := by decide +kernel

private def box17503_10_gram1878_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1878_run24.bind (run row17503Orientation.signs 8 0x93a8a943a25184a551a454a151a454a193a851a487a3a943))).map Grid.toRows)
private def box17503_10_gram1878_run32 : Option (Grid 11) := box17503_10_gram1878_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1878_run32_eq : (box17503_10_gram1878_run24.bind (run row17503Orientation.signs 8 0x93a8a943a25184a551a454a151a454a193a851a487a3a943)) = box17503_10_gram1878_run32 := by decide +kernel

private def box17503_10_gram1878_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1878_run32.bind (run row17503Orientation.signs 4 0x93a8a943a25184a5))).map Grid.toRows)
private def box17503_10_gram1878_run40 : Option (Grid 11) := box17503_10_gram1878_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1878_run40_eq : (box17503_10_gram1878_run32.bind (run row17503Orientation.signs 4 0x93a8a943a25184a5)) = box17503_10_gram1878_run40 := by decide +kernel

private theorem box17503_10_gram1878_run : box17503_10_gram1877_left.bind (run row17503Orientation.signs 44 0x93a8a943a25184a551a454a151a454a193a851a487a3a94354a1a37193a851a4718354a151a487a354a1a37151a4718354a151a487a3504354a1a37153a851a471834381a371a94191a851a887a3718387a184a140a1a381) = box17503_10_gram1878_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x93a8a943a25184a551a454a151a454a193a851a487a3a94354a1a37193a851a4718354a151a487a354a1a37151a4718354a151a487a3504354a1a37153a851a471834381a371a94191a851a887a3718387a184a140a1a381 box17503_10_gram1878_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x93a8a943a25184a551a454a151a454a193a851a487a3a94354a1a37193a851a4718354a151a487a354a1a37151a4718354a151a487a3504354a1a37153a851a471834381a371a941 box17503_10_gram1878_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x93a8a943a25184a551a454a151a454a193a851a487a3a94354a1a37193a851a4718354a151a487a354a1a37151a4718354a151a487a35043 box17503_10_gram1878_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x93a8a943a25184a551a454a151a454a193a851a487a3a94354a1a37193a851a4718354a151a487a3 box17503_10_gram1878_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x93a8a943a25184a551a454a151a454a193a851a487a3a943 box17503_10_gram1878_run32_eq (box17503_10_gram1878_run40_eq)))))

private def box17503_10_gram1878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1878_run40 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1878_left : Option (Grid 11) := box17503_10_gram1878_leftRows.map Grid.ofRows
private theorem box17503_10_gram1878_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1878_run40 0 0 1 8 (162490318342379) false = box17503_10_gram1878_left := by decide +kernel

private def box17503_10_gram1878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1878_run40 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1878_right : Option (Grid 11) := box17503_10_gram1878_rightRows.map Grid.ofRows
private theorem box17503_10_gram1878_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1878_run40 0 0 1 8 (162490318342379) true = box17503_10_gram1878_right := by decide +kernel

private def box17503_10_gram1879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1878_left.bind (run row17503Orientation.signs 8 0xa921a980a2802130321032a993a8a2982198a0988295a28591a4a9439052438182a084909180215095a890a8a285928551a4a2939083a943905254a140a143819271725182a0215097a895a875a893a851a850a891a487a395a392a37183a083a94387a184a1a3814381a0818031))).map Grid.toRows)
private def box17503_10_gram1879_run0 : Option (Grid 11) := box17503_10_gram1879_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1879_run0_eq : (box17503_10_gram1878_left.bind (run row17503Orientation.signs 8 0xa921a980a2802130321032a993a8a2982198a0988295a28591a4a9439052438182a084909180215095a890a8a285928551a4a2939083a943905254a140a143819271725182a0215097a895a875a893a851a850a891a487a395a392a37183a083a94387a184a1a3814381a0818031)) = box17503_10_gram1879_run0 := by decide +kernel

private def box17503_10_gram1879_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1879_run0.bind (run row17503Orientation.signs 8 0xa921a980a2802130321032a993a8a2982198a0988295a28591a4a9439052438182a084909180215095a890a8a285928551a4a2939083a943905254a140a143819271725182a0215097a895a875a893a851a850a891a487a395a392a37183))).map Grid.toRows)
private def box17503_10_gram1879_run8 : Option (Grid 11) := box17503_10_gram1879_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1879_run8_eq : (box17503_10_gram1879_run0.bind (run row17503Orientation.signs 8 0xa921a980a2802130321032a993a8a2982198a0988295a28591a4a9439052438182a084909180215095a890a8a285928551a4a2939083a943905254a140a143819271725182a0215097a895a875a893a851a850a891a487a395a392a37183)) = box17503_10_gram1879_run8 := by decide +kernel

private def box17503_10_gram1879_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1879_run8.bind (run row17503Orientation.signs 8 0xa921a980a2802130321032a993a8a2982198a0988295a28591a4a9439052438182a084909180215095a890a8a285928551a4a2939083a943905254a140a143819271725182a0215097a895a875a8))).map Grid.toRows)
private def box17503_10_gram1879_run16 : Option (Grid 11) := box17503_10_gram1879_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1879_run16_eq : (box17503_10_gram1879_run8.bind (run row17503Orientation.signs 8 0xa921a980a2802130321032a993a8a2982198a0988295a28591a4a9439052438182a084909180215095a890a8a285928551a4a2939083a943905254a140a143819271725182a0215097a895a875a8)) = box17503_10_gram1879_run16 := by decide +kernel

private def box17503_10_gram1879_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1879_run16.bind (run row17503Orientation.signs 8 0xa921a980a2802130321032a993a8a2982198a0988295a28591a4a9439052438182a084909180215095a890a8a285928551a4a2939083a943905254a140a1))).map Grid.toRows)
private def box17503_10_gram1879_run24 : Option (Grid 11) := box17503_10_gram1879_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1879_run24_eq : (box17503_10_gram1879_run16.bind (run row17503Orientation.signs 8 0xa921a980a2802130321032a993a8a2982198a0988295a28591a4a9439052438182a084909180215095a890a8a285928551a4a2939083a943905254a140a1)) = box17503_10_gram1879_run24 := by decide +kernel

private def box17503_10_gram1879_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1879_run24.bind (run row17503Orientation.signs 8 0xa921a980a2802130321032a993a8a2982198a0988295a28591a4a9439052438182a084909180215095a890a8a285))).map Grid.toRows)
private def box17503_10_gram1879_run32 : Option (Grid 11) := box17503_10_gram1879_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1879_run32_eq : (box17503_10_gram1879_run24.bind (run row17503Orientation.signs 8 0xa921a980a2802130321032a993a8a2982198a0988295a28591a4a9439052438182a084909180215095a890a8a285)) = box17503_10_gram1879_run32 := by decide +kernel

private def box17503_10_gram1879_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1879_run32.bind (run row17503Orientation.signs 8 0xa921a980a2802130321032a993a8a2982198a0988295a28591a4a9439052))).map Grid.toRows)
private def box17503_10_gram1879_run40 : Option (Grid 11) := box17503_10_gram1879_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1879_run40_eq : (box17503_10_gram1879_run32.bind (run row17503Orientation.signs 8 0xa921a980a2802130321032a993a8a2982198a0988295a28591a4a9439052)) = box17503_10_gram1879_run40 := by decide +kernel

private def box17503_10_gram1879_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1879_run40.bind (run row17503Orientation.signs 7 0xa921a980a2802130321032a993a8))).map Grid.toRows)
private def box17503_10_gram1879_run48 : Option (Grid 11) := box17503_10_gram1879_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1879_run48_eq : (box17503_10_gram1879_run40.bind (run row17503Orientation.signs 7 0xa921a980a2802130321032a993a8)) = box17503_10_gram1879_run48 := by decide +kernel

private theorem box17503_10_gram1879_run : box17503_10_gram1878_left.bind (run row17503Orientation.signs 55 0xa921a980a2802130321032a993a8a2982198a0988295a28591a4a9439052438182a084909180215095a890a8a285928551a4a2939083a943905254a140a143819271725182a0215097a895a875a893a851a850a891a487a395a392a37183a083a94387a184a1a3814381a0818031) = box17503_10_gram1879_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0xa921a980a2802130321032a993a8a2982198a0988295a28591a4a9439052438182a084909180215095a890a8a285928551a4a2939083a943905254a140a143819271725182a0215097a895a875a893a851a850a891a487a395a392a37183a083a94387a184a1a3814381a0818031 box17503_10_gram1879_run0_eq (run_from_eq row17503Orientation.signs 8 39 0xa921a980a2802130321032a993a8a2982198a0988295a28591a4a9439052438182a084909180215095a890a8a285928551a4a2939083a943905254a140a143819271725182a0215097a895a875a893a851a850a891a487a395a392a37183 box17503_10_gram1879_run8_eq (run_from_eq row17503Orientation.signs 8 31 0xa921a980a2802130321032a993a8a2982198a0988295a28591a4a9439052438182a084909180215095a890a8a285928551a4a2939083a943905254a140a143819271725182a0215097a895a875a8 box17503_10_gram1879_run16_eq (run_from_eq row17503Orientation.signs 8 23 0xa921a980a2802130321032a993a8a2982198a0988295a28591a4a9439052438182a084909180215095a890a8a285928551a4a2939083a943905254a140a1 box17503_10_gram1879_run24_eq (run_from_eq row17503Orientation.signs 8 15 0xa921a980a2802130321032a993a8a2982198a0988295a28591a4a9439052438182a084909180215095a890a8a285 box17503_10_gram1879_run32_eq (run_from_eq row17503Orientation.signs 8 7 0xa921a980a2802130321032a993a8a2982198a0988295a28591a4a9439052 box17503_10_gram1879_run40_eq (box17503_10_gram1879_run48_eq))))))

def box17503_10_gram1879 : Tree 11 := .close 55 0xa921a980a2802130321032a993a8a2982198a0988295a28591a4a9439052438182a084909180215095a890a8a285928551a4a2939083a943905254a140a143819271725182a0215097a895a875a893a851a850a891a487a395a392a37183a083a94387a184a1a3814381a0818031
private theorem box17503_10_gram1879_checked : box17503_10_gram1879.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1878_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1879_run (by decide +kernel)

private def box17503_10_gram1880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1878_right.bind (run row17503Orientation.signs 8 0xa2919231a921a28091302130321032a993a890a8a098829591a4a293a94390524381a2519031503182a0215095a893a851a850a892a3a943954384a150a1a3814381a0818031))).map Grid.toRows)
private def box17503_10_gram1880_run0 : Option (Grid 11) := box17503_10_gram1880_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1880_run0_eq : (box17503_10_gram1878_right.bind (run row17503Orientation.signs 8 0xa2919231a921a28091302130321032a993a890a8a098829591a4a293a94390524381a2519031503182a0215095a893a851a850a892a3a943954384a150a1a3814381a0818031)) = box17503_10_gram1880_run0 := by decide +kernel

private def box17503_10_gram1880_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1880_run0.bind (run row17503Orientation.signs 8 0xa2919231a921a28091302130321032a993a890a8a098829591a4a293a94390524381a2519031503182a0215095a893a851a850a892a3))).map Grid.toRows)
private def box17503_10_gram1880_run8 : Option (Grid 11) := box17503_10_gram1880_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1880_run8_eq : (box17503_10_gram1880_run0.bind (run row17503Orientation.signs 8 0xa2919231a921a28091302130321032a993a890a8a098829591a4a293a94390524381a2519031503182a0215095a893a851a850a892a3)) = box17503_10_gram1880_run8 := by decide +kernel

private def box17503_10_gram1880_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1880_run8.bind (run row17503Orientation.signs 8 0xa2919231a921a28091302130321032a993a890a8a098829591a4a293a94390524381a2519031))).map Grid.toRows)
private def box17503_10_gram1880_run16 : Option (Grid 11) := box17503_10_gram1880_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1880_run16_eq : (box17503_10_gram1880_run8.bind (run row17503Orientation.signs 8 0xa2919231a921a28091302130321032a993a890a8a098829591a4a293a94390524381a2519031)) = box17503_10_gram1880_run16 := by decide +kernel

private def box17503_10_gram1880_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1880_run16.bind (run row17503Orientation.signs 8 0xa2919231a921a28091302130321032a993a890a8a098))).map Grid.toRows)
private def box17503_10_gram1880_run24 : Option (Grid 11) := box17503_10_gram1880_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1880_run24_eq : (box17503_10_gram1880_run16.bind (run row17503Orientation.signs 8 0xa2919231a921a28091302130321032a993a890a8a098)) = box17503_10_gram1880_run24 := by decide +kernel

private def box17503_10_gram1880_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1880_run24.bind (run row17503Orientation.signs 3 0xa2919231a921))).map Grid.toRows)
private def box17503_10_gram1880_run32 : Option (Grid 11) := box17503_10_gram1880_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1880_run32_eq : (box17503_10_gram1880_run24.bind (run row17503Orientation.signs 3 0xa2919231a921)) = box17503_10_gram1880_run32 := by decide +kernel

private theorem box17503_10_gram1880_run : box17503_10_gram1878_right.bind (run row17503Orientation.signs 35 0xa2919231a921a28091302130321032a993a890a8a098829591a4a293a94390524381a2519031503182a0215095a893a851a850a892a3a943954384a150a1a3814381a0818031) = box17503_10_gram1880_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa2919231a921a28091302130321032a993a890a8a098829591a4a293a94390524381a2519031503182a0215095a893a851a850a892a3a943954384a150a1a3814381a0818031 box17503_10_gram1880_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa2919231a921a28091302130321032a993a890a8a098829591a4a293a94390524381a2519031503182a0215095a893a851a850a892a3 box17503_10_gram1880_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa2919231a921a28091302130321032a993a890a8a098829591a4a293a94390524381a2519031 box17503_10_gram1880_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa2919231a921a28091302130321032a993a890a8a098 box17503_10_gram1880_run24_eq (box17503_10_gram1880_run32_eq))))

def box17503_10_gram1880 : Tree 11 := .close 35 0xa2919231a921a28091302130321032a993a890a8a098829591a4a293a94390524381a2519031503182a0215095a893a851a850a892a3a943954384a150a1a3814381a0818031
private theorem box17503_10_gram1880_checked : box17503_10_gram1880.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1878_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1880_run (by decide +kernel)

def box17503_10_gram1878 : Tree 11 := .split 44 0x93a8a943a25184a551a454a151a454a193a851a487a3a94354a1a37193a851a4718354a151a487a354a1a37151a4718354a151a487a3504354a1a37153a851a471834381a371a94191a851a887a3718387a184a140a1a381 1 8 (162490318342379) box17503_10_gram1879 box17503_10_gram1880
private theorem box17503_10_gram1878_checked : box17503_10_gram1878.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1877_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1878_run box17503_10_gram1878_left_eq box17503_10_gram1878_right_eq box17503_10_gram1879_checked box17503_10_gram1880_checked

private def box17503_10_gram1881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1877_right.bind (run row17503Orientation.signs 8 0x93a8a371a251a941903191a451a454a1a94191a851a8))).map Grid.toRows)
private def box17503_10_gram1881_run0 : Option (Grid 11) := box17503_10_gram1881_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1881_run0_eq : (box17503_10_gram1877_right.bind (run row17503Orientation.signs 8 0x93a8a371a251a941903191a451a454a1a94191a851a8)) = box17503_10_gram1881_run0 := by decide +kernel

private def box17503_10_gram1881_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1881_run0.bind (run row17503Orientation.signs 3 0x93a8a371a251))).map Grid.toRows)
private def box17503_10_gram1881_run8 : Option (Grid 11) := box17503_10_gram1881_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1881_run8_eq : (box17503_10_gram1881_run0.bind (run row17503Orientation.signs 3 0x93a8a371a251)) = box17503_10_gram1881_run8 := by decide +kernel

private theorem box17503_10_gram1881_run : box17503_10_gram1877_right.bind (run row17503Orientation.signs 11 0x93a8a371a251a941903191a451a454a1a94191a851a8) = box17503_10_gram1881_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x93a8a371a251a941903191a451a454a1a94191a851a8 box17503_10_gram1881_run0_eq (box17503_10_gram1881_run8_eq)

private def box17503_10_gram1881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1881_run8 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1881_left : Option (Grid 11) := box17503_10_gram1881_leftRows.map Grid.ofRows
private theorem box17503_10_gram1881_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1881_run8 0 0 1 8 (162490318342379) false = box17503_10_gram1881_left := by decide +kernel

private def box17503_10_gram1881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1881_run8 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1881_right : Option (Grid 11) := box17503_10_gram1881_rightRows.map Grid.ofRows
private theorem box17503_10_gram1881_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1881_run8 0 0 1 8 (162490318342379) true = box17503_10_gram1881_right := by decide +kernel

private def box17503_10_gram1882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1881_left.bind (run row17503Orientation.signs 8 0x8094409390524081952095a893a890a8928595a38491a94191809130905292a8a285928582a0a28582a093a890a8a28591a4a9439543438182a093a853a850a8a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_10_gram1882_run0 : Option (Grid 11) := box17503_10_gram1882_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1882_run0_eq : (box17503_10_gram1881_left.bind (run row17503Orientation.signs 8 0x8094409390524081952095a893a890a8928595a38491a94191809130905292a8a285928582a0a28582a093a890a8a28591a4a9439543438182a093a853a850a8a94384a1a3814381a08150818031)) = box17503_10_gram1882_run0 := by decide +kernel

private def box17503_10_gram1882_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1882_run0.bind (run row17503Orientation.signs 8 0x8094409390524081952095a893a890a8928595a38491a94191809130905292a8a285928582a0a28582a093a890a8a28591a4a9439543438182a093a853a8))).map Grid.toRows)
private def box17503_10_gram1882_run8 : Option (Grid 11) := box17503_10_gram1882_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1882_run8_eq : (box17503_10_gram1882_run0.bind (run row17503Orientation.signs 8 0x8094409390524081952095a893a890a8928595a38491a94191809130905292a8a285928582a0a28582a093a890a8a28591a4a9439543438182a093a853a8)) = box17503_10_gram1882_run8 := by decide +kernel

private def box17503_10_gram1882_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1882_run8.bind (run row17503Orientation.signs 8 0x8094409390524081952095a893a890a8928595a38491a94191809130905292a8a285928582a0a28582a093a890a8))).map Grid.toRows)
private def box17503_10_gram1882_run16 : Option (Grid 11) := box17503_10_gram1882_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1882_run16_eq : (box17503_10_gram1882_run8.bind (run row17503Orientation.signs 8 0x8094409390524081952095a893a890a8928595a38491a94191809130905292a8a285928582a0a28582a093a890a8)) = box17503_10_gram1882_run16 := by decide +kernel

private def box17503_10_gram1882_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1882_run16.bind (run row17503Orientation.signs 8 0x8094409390524081952095a893a890a8928595a38491a941918091309052))).map Grid.toRows)
private def box17503_10_gram1882_run24 : Option (Grid 11) := box17503_10_gram1882_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1882_run24_eq : (box17503_10_gram1882_run16.bind (run row17503Orientation.signs 8 0x8094409390524081952095a893a890a8928595a38491a941918091309052)) = box17503_10_gram1882_run24 := by decide +kernel

private def box17503_10_gram1882_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1882_run24.bind (run row17503Orientation.signs 7 0x8094409390524081952095a893a8))).map Grid.toRows)
private def box17503_10_gram1882_run32 : Option (Grid 11) := box17503_10_gram1882_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1882_run32_eq : (box17503_10_gram1882_run24.bind (run row17503Orientation.signs 7 0x8094409390524081952095a893a8)) = box17503_10_gram1882_run32 := by decide +kernel

private theorem box17503_10_gram1882_run : box17503_10_gram1881_left.bind (run row17503Orientation.signs 39 0x8094409390524081952095a893a890a8928595a38491a94191809130905292a8a285928582a0a28582a093a890a8a28591a4a9439543438182a093a853a850a8a94384a1a3814381a08150818031) = box17503_10_gram1882_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x8094409390524081952095a893a890a8928595a38491a94191809130905292a8a285928582a0a28582a093a890a8a28591a4a9439543438182a093a853a850a8a94384a1a3814381a08150818031 box17503_10_gram1882_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x8094409390524081952095a893a890a8928595a38491a94191809130905292a8a285928582a0a28582a093a890a8a28591a4a9439543438182a093a853a8 box17503_10_gram1882_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x8094409390524081952095a893a890a8928595a38491a94191809130905292a8a285928582a0a28582a093a890a8 box17503_10_gram1882_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x8094409390524081952095a893a890a8928595a38491a941918091309052 box17503_10_gram1882_run24_eq (box17503_10_gram1882_run32_eq))))

def box17503_10_gram1882 : Tree 11 := .close 39 0x8094409390524081952095a893a890a8928595a38491a94191809130905292a8a285928582a0a28582a093a890a8a28591a4a9439543438182a093a853a850a8a94384a1a3814381a08150818031
private theorem box17503_10_gram1882_checked : box17503_10_gram1882.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1881_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1882_run (by decide +kernel)

private def box17503_10_gram1883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1881_right.bind (run row17503Orientation.signs 8 0xa932a251a941329091802150a3103210a098509892859052503182a0215095a893a890a891a451a492a3a293a943954354a14381a251503193a853a891a851a850a8a083a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_10_gram1883_run0 : Option (Grid 11) := box17503_10_gram1883_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1883_run0_eq : (box17503_10_gram1881_right.bind (run row17503Orientation.signs 8 0xa932a251a941329091802150a3103210a098509892859052503182a0215095a893a890a891a451a492a3a293a943954354a14381a251503193a853a891a851a850a8a083a94384a1a3814381a08150818031)) = box17503_10_gram1883_run0 := by decide +kernel

private def box17503_10_gram1883_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1883_run0.bind (run row17503Orientation.signs 8 0xa932a251a941329091802150a3103210a098509892859052503182a0215095a893a890a891a451a492a3a293a943954354a14381a251503193a853a891a851a850a8))).map Grid.toRows)
private def box17503_10_gram1883_run8 : Option (Grid 11) := box17503_10_gram1883_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1883_run8_eq : (box17503_10_gram1883_run0.bind (run row17503Orientation.signs 8 0xa932a251a941329091802150a3103210a098509892859052503182a0215095a893a890a891a451a492a3a293a943954354a14381a251503193a853a891a851a850a8)) = box17503_10_gram1883_run8 := by decide +kernel

private def box17503_10_gram1883_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1883_run8.bind (run row17503Orientation.signs 8 0xa932a251a941329091802150a3103210a098509892859052503182a0215095a893a890a891a451a492a3a293a943954354a1))).map Grid.toRows)
private def box17503_10_gram1883_run16 : Option (Grid 11) := box17503_10_gram1883_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1883_run16_eq : (box17503_10_gram1883_run8.bind (run row17503Orientation.signs 8 0xa932a251a941329091802150a3103210a098509892859052503182a0215095a893a890a891a451a492a3a293a943954354a1)) = box17503_10_gram1883_run16 := by decide +kernel

private def box17503_10_gram1883_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1883_run16.bind (run row17503Orientation.signs 8 0xa932a251a941329091802150a3103210a098509892859052503182a0215095a893a8))).map Grid.toRows)
private def box17503_10_gram1883_run24 : Option (Grid 11) := box17503_10_gram1883_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1883_run24_eq : (box17503_10_gram1883_run16.bind (run row17503Orientation.signs 8 0xa932a251a941329091802150a3103210a098509892859052503182a0215095a893a8)) = box17503_10_gram1883_run24 := by decide +kernel

private def box17503_10_gram1883_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1883_run24.bind (run row17503Orientation.signs 8 0xa932a251a941329091802150a3103210a098))).map Grid.toRows)
private def box17503_10_gram1883_run32 : Option (Grid 11) := box17503_10_gram1883_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1883_run32_eq : (box17503_10_gram1883_run24.bind (run row17503Orientation.signs 8 0xa932a251a941329091802150a3103210a098)) = box17503_10_gram1883_run32 := by decide +kernel

private def box17503_10_gram1883_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1883_run32.bind (run row17503Orientation.signs 1 0xa932))).map Grid.toRows)
private def box17503_10_gram1883_run40 : Option (Grid 11) := box17503_10_gram1883_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1883_run40_eq : (box17503_10_gram1883_run32.bind (run row17503Orientation.signs 1 0xa932)) = box17503_10_gram1883_run40 := by decide +kernel

private theorem box17503_10_gram1883_run : box17503_10_gram1881_right.bind (run row17503Orientation.signs 41 0xa932a251a941329091802150a3103210a098509892859052503182a0215095a893a890a891a451a492a3a293a943954354a14381a251503193a853a891a851a850a8a083a94384a1a3814381a08150818031) = box17503_10_gram1883_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa932a251a941329091802150a3103210a098509892859052503182a0215095a893a890a891a451a492a3a293a943954354a14381a251503193a853a891a851a850a8a083a94384a1a3814381a08150818031 box17503_10_gram1883_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa932a251a941329091802150a3103210a098509892859052503182a0215095a893a890a891a451a492a3a293a943954354a14381a251503193a853a891a851a850a8 box17503_10_gram1883_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa932a251a941329091802150a3103210a098509892859052503182a0215095a893a890a891a451a492a3a293a943954354a1 box17503_10_gram1883_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa932a251a941329091802150a3103210a098509892859052503182a0215095a893a8 box17503_10_gram1883_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa932a251a941329091802150a3103210a098 box17503_10_gram1883_run32_eq (box17503_10_gram1883_run40_eq)))))

def box17503_10_gram1883 : Tree 11 := .close 41 0xa932a251a941329091802150a3103210a098509892859052503182a0215095a893a890a891a451a492a3a293a943954354a14381a251503193a853a891a851a850a8a083a94384a1a3814381a08150818031
private theorem box17503_10_gram1883_checked : box17503_10_gram1883.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1881_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1883_run (by decide +kernel)

def box17503_10_gram1881 : Tree 11 := .split 11 0x93a8a371a251a941903191a451a454a1a94191a851a8 1 8 (162490318342379) box17503_10_gram1882 box17503_10_gram1883
private theorem box17503_10_gram1881_checked : box17503_10_gram1881.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1877_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1881_run box17503_10_gram1881_left_eq box17503_10_gram1881_right_eq box17503_10_gram1882_checked box17503_10_gram1883_checked

def box17503_10_gram1877 : Tree 11 := .split 5 0x938184a591a454a1a031 8 10 (-36117040247765) box17503_10_gram1878 box17503_10_gram1881
private theorem box17503_10_gram1877_checked : box17503_10_gram1877.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1876_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1877_run box17503_10_gram1877_left_eq box17503_10_gram1877_right_eq box17503_10_gram1878_checked box17503_10_gram1881_checked

private def box17503_10_gram1884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1876_right.bind (run row17503Orientation.signs 8 0x51a495a3a94354a1a371a25193a853a891a451a47183a94354a1a37151a487a3718354a1938143815081a371a94184a091a851a891a451a490a487a3718387a154a140a1a081a031a310))).map Grid.toRows)
private def box17503_10_gram1884_run0 : Option (Grid 11) := box17503_10_gram1884_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1884_run0_eq : (box17503_10_gram1876_right.bind (run row17503Orientation.signs 8 0x51a495a3a94354a1a371a25193a853a891a451a47183a94354a1a37151a487a3718354a1938143815081a371a94184a091a851a891a451a490a487a3718387a154a140a1a081a031a310)) = box17503_10_gram1884_run0 := by decide +kernel

private def box17503_10_gram1884_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1884_run0.bind (run row17503Orientation.signs 8 0x51a495a3a94354a1a371a25193a853a891a451a47183a94354a1a37151a487a3718354a1938143815081a371a94184a091a851a891a451a490a4))).map Grid.toRows)
private def box17503_10_gram1884_run8 : Option (Grid 11) := box17503_10_gram1884_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1884_run8_eq : (box17503_10_gram1884_run0.bind (run row17503Orientation.signs 8 0x51a495a3a94354a1a371a25193a853a891a451a47183a94354a1a37151a487a3718354a1938143815081a371a94184a091a851a891a451a490a4)) = box17503_10_gram1884_run8 := by decide +kernel

private def box17503_10_gram1884_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1884_run8.bind (run row17503Orientation.signs 8 0x51a495a3a94354a1a371a25193a853a891a451a47183a94354a1a37151a487a3718354a1938143815081))).map Grid.toRows)
private def box17503_10_gram1884_run16 : Option (Grid 11) := box17503_10_gram1884_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1884_run16_eq : (box17503_10_gram1884_run8.bind (run row17503Orientation.signs 8 0x51a495a3a94354a1a371a25193a853a891a451a47183a94354a1a37151a487a3718354a1938143815081)) = box17503_10_gram1884_run16 := by decide +kernel

private def box17503_10_gram1884_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1884_run16.bind (run row17503Orientation.signs 8 0x51a495a3a94354a1a371a25193a853a891a451a47183a94354a1))).map Grid.toRows)
private def box17503_10_gram1884_run24 : Option (Grid 11) := box17503_10_gram1884_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1884_run24_eq : (box17503_10_gram1884_run16.bind (run row17503Orientation.signs 8 0x51a495a3a94354a1a371a25193a853a891a451a47183a94354a1)) = box17503_10_gram1884_run24 := by decide +kernel

private def box17503_10_gram1884_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1884_run24.bind (run row17503Orientation.signs 5 0x51a495a3a94354a1a371))).map Grid.toRows)
private def box17503_10_gram1884_run32 : Option (Grid 11) := box17503_10_gram1884_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1884_run32_eq : (box17503_10_gram1884_run24.bind (run row17503Orientation.signs 5 0x51a495a3a94354a1a371)) = box17503_10_gram1884_run32 := by decide +kernel

private theorem box17503_10_gram1884_run : box17503_10_gram1876_right.bind (run row17503Orientation.signs 37 0x51a495a3a94354a1a371a25193a853a891a451a47183a94354a1a37151a487a3718354a1938143815081a371a94184a091a851a891a451a490a487a3718387a154a140a1a081a031a310) = box17503_10_gram1884_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x51a495a3a94354a1a371a25193a853a891a451a47183a94354a1a37151a487a3718354a1938143815081a371a94184a091a851a891a451a490a487a3718387a154a140a1a081a031a310 box17503_10_gram1884_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x51a495a3a94354a1a371a25193a853a891a451a47183a94354a1a37151a487a3718354a1938143815081a371a94184a091a851a891a451a490a4 box17503_10_gram1884_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x51a495a3a94354a1a371a25193a853a891a451a47183a94354a1a37151a487a3718354a1938143815081 box17503_10_gram1884_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x51a495a3a94354a1a371a25193a853a891a451a47183a94354a1 box17503_10_gram1884_run24_eq (box17503_10_gram1884_run32_eq))))

private def box17503_10_gram1884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1884_run32 0 0 8 10 (-36117040247765) false).map Grid.toRows)
private def box17503_10_gram1884_left : Option (Grid 11) := box17503_10_gram1884_leftRows.map Grid.ofRows
private theorem box17503_10_gram1884_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1884_run32 0 0 8 10 (-36117040247765) false = box17503_10_gram1884_left := by decide +kernel

private def box17503_10_gram1884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1884_run32 0 0 8 10 (-36117040247765) true).map Grid.toRows)
private def box17503_10_gram1884_right : Option (Grid 11) := box17503_10_gram1884_rightRows.map Grid.ofRows
private theorem box17503_10_gram1884_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1884_run32 0 0 8 10 (-36117040247765) true = box17503_10_gram1884_right := by decide +kernel

private def box17503_10_gram1885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1884_left.bind (run row17503Orientation.signs 8 0x9052927172619031503191302130321032a997a893a853a861a890a8619886a7a697a28591a4a94390524381a3719271725182a0215097a895a875a851a850a8a285718387a184a1a08182a0))).map Grid.toRows)
private def box17503_10_gram1885_run0 : Option (Grid 11) := box17503_10_gram1885_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1885_run0_eq : (box17503_10_gram1884_left.bind (run row17503Orientation.signs 8 0x9052927172619031503191302130321032a997a893a853a861a890a8619886a7a697a28591a4a94390524381a3719271725182a0215097a895a875a851a850a8a285718387a184a1a08182a0)) = box17503_10_gram1885_run0 := by decide +kernel

private def box17503_10_gram1885_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1885_run0.bind (run row17503Orientation.signs 8 0x9052927172619031503191302130321032a997a893a853a861a890a8619886a7a697a28591a4a94390524381a3719271725182a0215097a895a875a8))).map Grid.toRows)
private def box17503_10_gram1885_run8 : Option (Grid 11) := box17503_10_gram1885_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1885_run8_eq : (box17503_10_gram1885_run0.bind (run row17503Orientation.signs 8 0x9052927172619031503191302130321032a997a893a853a861a890a8619886a7a697a28591a4a94390524381a3719271725182a0215097a895a875a8)) = box17503_10_gram1885_run8 := by decide +kernel

private def box17503_10_gram1885_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1885_run8.bind (run row17503Orientation.signs 8 0x9052927172619031503191302130321032a997a893a853a861a890a8619886a7a697a28591a4a94390524381))).map Grid.toRows)
private def box17503_10_gram1885_run16 : Option (Grid 11) := box17503_10_gram1885_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1885_run16_eq : (box17503_10_gram1885_run8.bind (run row17503Orientation.signs 8 0x9052927172619031503191302130321032a997a893a853a861a890a8619886a7a697a28591a4a94390524381)) = box17503_10_gram1885_run16 := by decide +kernel

private def box17503_10_gram1885_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1885_run16.bind (run row17503Orientation.signs 8 0x9052927172619031503191302130321032a997a893a853a861a890a8))).map Grid.toRows)
private def box17503_10_gram1885_run24 : Option (Grid 11) := box17503_10_gram1885_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1885_run24_eq : (box17503_10_gram1885_run16.bind (run row17503Orientation.signs 8 0x9052927172619031503191302130321032a997a893a853a861a890a8)) = box17503_10_gram1885_run24 := by decide +kernel

private def box17503_10_gram1885_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1885_run24.bind (run row17503Orientation.signs 6 0x905292717261903150319130))).map Grid.toRows)
private def box17503_10_gram1885_run32 : Option (Grid 11) := box17503_10_gram1885_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1885_run32_eq : (box17503_10_gram1885_run24.bind (run row17503Orientation.signs 6 0x905292717261903150319130)) = box17503_10_gram1885_run32 := by decide +kernel

private theorem box17503_10_gram1885_run : box17503_10_gram1884_left.bind (run row17503Orientation.signs 38 0x9052927172619031503191302130321032a997a893a853a861a890a8619886a7a697a28591a4a94390524381a3719271725182a0215097a895a875a851a850a8a285718387a184a1a08182a0) = box17503_10_gram1885_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x9052927172619031503191302130321032a997a893a853a861a890a8619886a7a697a28591a4a94390524381a3719271725182a0215097a895a875a851a850a8a285718387a184a1a08182a0 box17503_10_gram1885_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x9052927172619031503191302130321032a997a893a853a861a890a8619886a7a697a28591a4a94390524381a3719271725182a0215097a895a875a8 box17503_10_gram1885_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x9052927172619031503191302130321032a997a893a853a861a890a8619886a7a697a28591a4a94390524381 box17503_10_gram1885_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x9052927172619031503191302130321032a997a893a853a861a890a8 box17503_10_gram1885_run24_eq (box17503_10_gram1885_run32_eq))))

def box17503_10_gram1885 : Tree 11 := .close 38 0x9052927172619031503191302130321032a997a893a853a861a890a8619886a7a697a28591a4a94390524381a3719271725182a0215097a895a875a851a850a8a285718387a184a1a08182a0
private theorem box17503_10_gram1885_checked : box17503_10_gram1885.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1884_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1885_run (by decide +kernel)

private def box17503_10_gram1886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1884_right.bind (run row17503Orientation.signs 8 0x312032a993a821a5a285a293a9434381a37182a08490a293718390529271a2517251503197a895a875a893a853a851a890a850a884a587a3))).map Grid.toRows)
private def box17503_10_gram1886_run0 : Option (Grid 11) := box17503_10_gram1886_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1886_run0_eq : (box17503_10_gram1884_right.bind (run row17503Orientation.signs 8 0x312032a993a821a5a285a293a9434381a37182a08490a293718390529271a2517251503197a895a875a893a853a851a890a850a884a587a3)) = box17503_10_gram1886_run0 := by decide +kernel

private def box17503_10_gram1886_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1886_run0.bind (run row17503Orientation.signs 8 0x312032a993a821a5a285a293a9434381a37182a08490a293718390529271a2517251503197a895a8))).map Grid.toRows)
private def box17503_10_gram1886_run8 : Option (Grid 11) := box17503_10_gram1886_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1886_run8_eq : (box17503_10_gram1886_run0.bind (run row17503Orientation.signs 8 0x312032a993a821a5a285a293a9434381a37182a08490a293718390529271a2517251503197a895a8)) = box17503_10_gram1886_run8 := by decide +kernel

private def box17503_10_gram1886_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1886_run8.bind (run row17503Orientation.signs 8 0x312032a993a821a5a285a293a9434381a37182a08490a293))).map Grid.toRows)
private def box17503_10_gram1886_run16 : Option (Grid 11) := box17503_10_gram1886_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1886_run16_eq : (box17503_10_gram1886_run8.bind (run row17503Orientation.signs 8 0x312032a993a821a5a285a293a9434381a37182a08490a293)) = box17503_10_gram1886_run16 := by decide +kernel

private def box17503_10_gram1886_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1886_run16.bind (run row17503Orientation.signs 4 0x312032a993a821a5))).map Grid.toRows)
private def box17503_10_gram1886_run24 : Option (Grid 11) := box17503_10_gram1886_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1886_run24_eq : (box17503_10_gram1886_run16.bind (run row17503Orientation.signs 4 0x312032a993a821a5)) = box17503_10_gram1886_run24 := by decide +kernel

private theorem box17503_10_gram1886_run : box17503_10_gram1884_right.bind (run row17503Orientation.signs 28 0x312032a993a821a5a285a293a9434381a37182a08490a293718390529271a2517251503197a895a875a893a853a851a890a850a884a587a3) = box17503_10_gram1886_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x312032a993a821a5a285a293a9434381a37182a08490a293718390529271a2517251503197a895a875a893a853a851a890a850a884a587a3 box17503_10_gram1886_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x312032a993a821a5a285a293a9434381a37182a08490a293718390529271a2517251503197a895a8 box17503_10_gram1886_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a993a821a5a285a293a9434381a37182a08490a293 box17503_10_gram1886_run16_eq (box17503_10_gram1886_run24_eq)))

def box17503_10_gram1886 : Tree 11 := .close 28 0x312032a993a821a5a285a293a9434381a37182a08490a293718390529271a2517251503197a895a875a893a853a851a890a850a884a587a3
private theorem box17503_10_gram1886_checked : box17503_10_gram1886.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1884_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1886_run (by decide +kernel)

def box17503_10_gram1884 : Tree 11 := .split 37 0x51a495a3a94354a1a371a25193a853a891a451a47183a94354a1a37151a487a3718354a1938143815081a371a94184a091a851a891a451a490a487a3718387a154a140a1a081a031a310 8 10 (-36117040247765) box17503_10_gram1885 box17503_10_gram1886
private theorem box17503_10_gram1884_checked : box17503_10_gram1884.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1876_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1884_run box17503_10_gram1884_left_eq box17503_10_gram1884_right_eq box17503_10_gram1885_checked box17503_10_gram1886_checked

def box17503_10_gram1876 : Tree 11 := .split 1 0x8031 1 10 (186420925855643) box17503_10_gram1877 box17503_10_gram1884
private theorem box17503_10_gram1876_checked : box17503_10_gram1876.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1875_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1876_run box17503_10_gram1876_left_eq box17503_10_gram1876_right_eq box17503_10_gram1877_checked box17503_10_gram1884_checked

private def box17503_10_gram1887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1875_right.bind (run row17503Orientation.signs 8 0x108551a454a1519891a451a454a1a94191a851a8))).map Grid.toRows)
private def box17503_10_gram1887_run0 : Option (Grid 11) := box17503_10_gram1887_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1887_run0_eq : (box17503_10_gram1875_right.bind (run row17503Orientation.signs 8 0x108551a454a1519891a451a454a1a94191a851a8)) = box17503_10_gram1887_run0 := by decide +kernel

private def box17503_10_gram1887_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1887_run0.bind (run row17503Orientation.signs 2 0x108551a4))).map Grid.toRows)
private def box17503_10_gram1887_run8 : Option (Grid 11) := box17503_10_gram1887_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1887_run8_eq : (box17503_10_gram1887_run0.bind (run row17503Orientation.signs 2 0x108551a4)) = box17503_10_gram1887_run8 := by decide +kernel

private theorem box17503_10_gram1887_run : box17503_10_gram1875_right.bind (run row17503Orientation.signs 10 0x108551a454a1519891a451a454a1a94191a851a8) = box17503_10_gram1887_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x108551a454a1519891a451a454a1a94191a851a8 box17503_10_gram1887_run0_eq (box17503_10_gram1887_run8_eq)

def box17503_10_gram1887 : Tree 11 := .close 10 0x108551a454a1519891a451a454a1a94191a851a8
private theorem box17503_10_gram1887_checked : box17503_10_gram1887.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1875_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1887_run (by decide +kernel)

def box17503_10_gram1875 : Tree 11 := .split 4 0x51a454a151a451a8 1 8 (174642295447019) box17503_10_gram1876 box17503_10_gram1887
private theorem box17503_10_gram1875_checked : box17503_10_gram1875.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1874_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1875_run box17503_10_gram1875_left_eq box17503_10_gram1875_right_eq box17503_10_gram1876_checked box17503_10_gram1887_checked

private def box17503_10_gram1888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1874_right.bind (run row17503Orientation.signs 8 0x84a551a454a151a454a151a453a851a8))).map Grid.toRows)
private def box17503_10_gram1888_run0 : Option (Grid 11) := box17503_10_gram1888_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1888_run0_eq : (box17503_10_gram1874_right.bind (run row17503Orientation.signs 8 0x84a551a454a151a454a151a453a851a8)) = box17503_10_gram1888_run0 := by decide +kernel

private theorem box17503_10_gram1888_run : box17503_10_gram1874_right.bind (run row17503Orientation.signs 8 0x84a551a454a151a454a151a453a851a8) = box17503_10_gram1888_run0 :=
  box17503_10_gram1888_run0_eq

private def box17503_10_gram1888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1888_run0 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram1888_left : Option (Grid 11) := box17503_10_gram1888_leftRows.map Grid.ofRows
private theorem box17503_10_gram1888_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1888_run0 0 0 1 8 (174642295447019) false = box17503_10_gram1888_left := by decide +kernel

private def box17503_10_gram1888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1888_run0 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram1888_right : Option (Grid 11) := box17503_10_gram1888_rightRows.map Grid.ofRows
private theorem box17503_10_gram1888_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1888_run0 0 0 1 8 (174642295447019) true = box17503_10_gram1888_right := by decide +kernel

private def box17503_10_gram1889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1888_left.bind (run row17503Orientation.signs 7 0x91a4a9419183938191a443818031))).map Grid.toRows)
private def box17503_10_gram1889_run0 : Option (Grid 11) := box17503_10_gram1889_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1889_run0_eq : (box17503_10_gram1888_left.bind (run row17503Orientation.signs 7 0x91a4a9419183938191a443818031)) = box17503_10_gram1889_run0 := by decide +kernel

private theorem box17503_10_gram1889_run : box17503_10_gram1888_left.bind (run row17503Orientation.signs 7 0x91a4a9419183938191a443818031) = box17503_10_gram1889_run0 :=
  box17503_10_gram1889_run0_eq

private def box17503_10_gram1889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1889_run0 0 0 1 10 (186420925855643) false).map Grid.toRows)
private def box17503_10_gram1889_left : Option (Grid 11) := box17503_10_gram1889_leftRows.map Grid.ofRows
private theorem box17503_10_gram1889_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1889_run0 0 0 1 10 (186420925855643) false = box17503_10_gram1889_left := by decide +kernel

private def box17503_10_gram1889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1889_run0 0 0 1 10 (186420925855643) true).map Grid.toRows)
private def box17503_10_gram1889_right : Option (Grid 11) := box17503_10_gram1889_rightRows.map Grid.ofRows
private theorem box17503_10_gram1889_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1889_run0 0 0 1 10 (186420925855643) true = box17503_10_gram1889_right := by decide +kernel

private def box17503_10_gram1890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1889_left.bind (run row17503Orientation.signs 5 0x91a491839381a371a941))).map Grid.toRows)
private def box17503_10_gram1890_run0 : Option (Grid 11) := box17503_10_gram1890_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1890_run0_eq : (box17503_10_gram1889_left.bind (run row17503Orientation.signs 5 0x91a491839381a371a941)) = box17503_10_gram1890_run0 := by decide +kernel

private theorem box17503_10_gram1890_run : box17503_10_gram1889_left.bind (run row17503Orientation.signs 5 0x91a491839381a371a941) = box17503_10_gram1890_run0 :=
  box17503_10_gram1890_run0_eq

private def box17503_10_gram1890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1890_run0 0 0 8 10 (-11066392646451) false).map Grid.toRows)
private def box17503_10_gram1890_left : Option (Grid 11) := box17503_10_gram1890_leftRows.map Grid.ofRows
private theorem box17503_10_gram1890_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1890_run0 0 0 8 10 (-11066392646451) false = box17503_10_gram1890_left := by decide +kernel

private def box17503_10_gram1890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1890_run0 0 0 8 10 (-11066392646451) true).map Grid.toRows)
private def box17503_10_gram1890_right : Option (Grid 11) := box17503_10_gram1890_rightRows.map Grid.ofRows
private theorem box17503_10_gram1890_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1890_run0 0 0 8 10 (-11066392646451) true = box17503_10_gram1890_right := by decide +kernel

private def box17503_10_gram1891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1890_left.bind (run row17503Orientation.signs 8 0x93a8a94191a49183a94193a891a4a94191a49183a941503193a891a451a454a1a251a94151a4918354a193a851a454a1a94191a451a4918354a1a94191a451a454a1a941903195a853a851a891a49381a941))).map Grid.toRows)
private def box17503_10_gram1891_run0 : Option (Grid 11) := box17503_10_gram1891_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1891_run0_eq : (box17503_10_gram1890_left.bind (run row17503Orientation.signs 8 0x93a8a94191a49183a94193a891a4a94191a49183a941503193a891a451a454a1a251a94151a4918354a193a851a454a1a94191a451a4918354a1a94191a451a454a1a941903195a853a851a891a49381a941)) = box17503_10_gram1891_run0 := by decide +kernel

private def box17503_10_gram1891_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1891_run0.bind (run row17503Orientation.signs 8 0x93a8a94191a49183a94193a891a4a94191a49183a941503193a891a451a454a1a251a94151a4918354a193a851a454a1a94191a451a4918354a1a94191a451a454a1))).map Grid.toRows)
private def box17503_10_gram1891_run8 : Option (Grid 11) := box17503_10_gram1891_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1891_run8_eq : (box17503_10_gram1891_run0.bind (run row17503Orientation.signs 8 0x93a8a94191a49183a94193a891a4a94191a49183a941503193a891a451a454a1a251a94151a4918354a193a851a454a1a94191a451a4918354a1a94191a451a454a1)) = box17503_10_gram1891_run8 := by decide +kernel

private def box17503_10_gram1891_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1891_run8.bind (run row17503Orientation.signs 8 0x93a8a94191a49183a94193a891a4a94191a49183a941503193a891a451a454a1a251a94151a4918354a193a851a454a1a941))).map Grid.toRows)
private def box17503_10_gram1891_run16 : Option (Grid 11) := box17503_10_gram1891_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1891_run16_eq : (box17503_10_gram1891_run8.bind (run row17503Orientation.signs 8 0x93a8a94191a49183a94193a891a4a94191a49183a941503193a891a451a454a1a251a94151a4918354a193a851a454a1a941)) = box17503_10_gram1891_run16 := by decide +kernel

private def box17503_10_gram1891_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1891_run16.bind (run row17503Orientation.signs 8 0x93a8a94191a49183a94193a891a4a94191a49183a941503193a891a451a454a1a251))).map Grid.toRows)
private def box17503_10_gram1891_run24 : Option (Grid 11) := box17503_10_gram1891_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1891_run24_eq : (box17503_10_gram1891_run16.bind (run row17503Orientation.signs 8 0x93a8a94191a49183a94193a891a4a94191a49183a941503193a891a451a454a1a251)) = box17503_10_gram1891_run24 := by decide +kernel

private def box17503_10_gram1891_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1891_run24.bind (run row17503Orientation.signs 8 0x93a8a94191a49183a94193a891a4a94191a4))).map Grid.toRows)
private def box17503_10_gram1891_run32 : Option (Grid 11) := box17503_10_gram1891_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1891_run32_eq : (box17503_10_gram1891_run24.bind (run row17503Orientation.signs 8 0x93a8a94191a49183a94193a891a4a94191a4)) = box17503_10_gram1891_run32 := by decide +kernel

private def box17503_10_gram1891_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1891_run32.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_10_gram1891_run40 : Option (Grid 11) := box17503_10_gram1891_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1891_run40_eq : (box17503_10_gram1891_run32.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_10_gram1891_run40 := by decide +kernel

private theorem box17503_10_gram1891_run : box17503_10_gram1890_left.bind (run row17503Orientation.signs 41 0x93a8a94191a49183a94193a891a4a94191a49183a941503193a891a451a454a1a251a94151a4918354a193a851a454a1a94191a451a4918354a1a94191a451a454a1a941903195a853a851a891a49381a941) = box17503_10_gram1891_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x93a8a94191a49183a94193a891a4a94191a49183a941503193a891a451a454a1a251a94151a4918354a193a851a454a1a94191a451a4918354a1a94191a451a454a1a941903195a853a851a891a49381a941 box17503_10_gram1891_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x93a8a94191a49183a94193a891a4a94191a49183a941503193a891a451a454a1a251a94151a4918354a193a851a454a1a94191a451a4918354a1a94191a451a454a1 box17503_10_gram1891_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x93a8a94191a49183a94193a891a4a94191a49183a941503193a891a451a454a1a251a94151a4918354a193a851a454a1a941 box17503_10_gram1891_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x93a8a94191a49183a94193a891a4a94191a49183a941503193a891a451a454a1a251 box17503_10_gram1891_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x93a8a94191a49183a94193a891a4a94191a4 box17503_10_gram1891_run32_eq (box17503_10_gram1891_run40_eq)))))

private def box17503_10_gram1891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1891_run40 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1891_left : Option (Grid 11) := box17503_10_gram1891_leftRows.map Grid.ofRows
private theorem box17503_10_gram1891_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1891_run40 0 0 1 8 (162490318342379) false = box17503_10_gram1891_left := by decide +kernel

private def box17503_10_gram1891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1891_run40 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1891_right : Option (Grid 11) := box17503_10_gram1891_rightRows.map Grid.ofRows
private theorem box17503_10_gram1891_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1891_run40 0 0 1 8 (162490318342379) true = box17503_10_gram1891_right := by decide +kernel

private def box17503_10_gram1892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1891_left.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419541a9809180913092a8a285905282a092a8a2859285954354a182a0a285a94382a093a853a891a851a890a850a8a943a3814381a08150818031))).map Grid.toRows)
private def box17503_10_gram1892_run0 : Option (Grid 11) := box17503_10_gram1892_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1892_run0_eq : (box17503_10_gram1891_left.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419541a9809180913092a8a285905282a092a8a2859285954354a182a0a285a94382a093a853a891a851a890a850a8a943a3814381a08150818031)) = box17503_10_gram1892_run0 := by decide +kernel

private def box17503_10_gram1892_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1892_run0.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419541a9809180913092a8a285905282a092a8a2859285954354a182a0a285a94382a093a853a891a851a8))).map Grid.toRows)
private def box17503_10_gram1892_run8 : Option (Grid 11) := box17503_10_gram1892_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1892_run8_eq : (box17503_10_gram1892_run0.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419541a9809180913092a8a285905282a092a8a2859285954354a182a0a285a94382a093a853a891a851a8)) = box17503_10_gram1892_run8 := by decide +kernel

private def box17503_10_gram1892_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1892_run8.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419541a9809180913092a8a285905282a092a8a2859285954354a1))).map Grid.toRows)
private def box17503_10_gram1892_run16 : Option (Grid 11) := box17503_10_gram1892_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1892_run16_eq : (box17503_10_gram1892_run8.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419541a9809180913092a8a285905282a092a8a2859285954354a1)) = box17503_10_gram1892_run16 := by decide +kernel

private def box17503_10_gram1892_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1892_run16.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419541a9809180913092a8))).map Grid.toRows)
private def box17503_10_gram1892_run24 : Option (Grid 11) := box17503_10_gram1892_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1892_run24_eq : (box17503_10_gram1892_run16.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419541a9809180913092a8)) = box17503_10_gram1892_run24 := by decide +kernel

private def box17503_10_gram1892_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1892_run24.bind (run row17503Orientation.signs 2 0x931093a8))).map Grid.toRows)
private def box17503_10_gram1892_run32 : Option (Grid 11) := box17503_10_gram1892_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1892_run32_eq : (box17503_10_gram1892_run24.bind (run row17503Orientation.signs 2 0x931093a8)) = box17503_10_gram1892_run32 := by decide +kernel

private theorem box17503_10_gram1892_run : box17503_10_gram1891_left.bind (run row17503Orientation.signs 34 0x931093a891a49052a9419541a9809180913092a8a285905282a092a8a2859285954354a182a0a285a94382a093a853a891a851a890a850a8a943a3814381a08150818031) = box17503_10_gram1892_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x931093a891a49052a9419541a9809180913092a8a285905282a092a8a2859285954354a182a0a285a94382a093a853a891a851a890a850a8a943a3814381a08150818031 box17503_10_gram1892_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x931093a891a49052a9419541a9809180913092a8a285905282a092a8a2859285954354a182a0a285a94382a093a853a891a851a8 box17503_10_gram1892_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x931093a891a49052a9419541a9809180913092a8a285905282a092a8a2859285954354a1 box17503_10_gram1892_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x931093a891a49052a9419541a9809180913092a8 box17503_10_gram1892_run24_eq (box17503_10_gram1892_run32_eq))))

def box17503_10_gram1892 : Tree 11 := .close 34 0x931093a891a49052a9419541a9809180913092a8a285905282a092a8a2859285954354a182a0a285a94382a093a853a891a851a890a850a8a943a3814381a08150818031
private theorem box17503_10_gram1892_checked : box17503_10_gram1892.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1891_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1892_run (by decide +kernel)

private def box17503_10_gram1893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1891_right.bind (run row17503Orientation.signs 8 0x932132909230213093203210329492a3905250814351a251425150312130321093a892a890a882a542a591a451a4329492a3a293a943954354a153814381a2514251215093a851a8a083a94384a1a381438150818031))).map Grid.toRows)
private def box17503_10_gram1893_run0 : Option (Grid 11) := box17503_10_gram1893_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1893_run0_eq : (box17503_10_gram1891_right.bind (run row17503Orientation.signs 8 0x932132909230213093203210329492a3905250814351a251425150312130321093a892a890a882a542a591a451a4329492a3a293a943954354a153814381a2514251215093a851a8a083a94384a1a381438150818031)) = box17503_10_gram1893_run0 := by decide +kernel

private def box17503_10_gram1893_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1893_run0.bind (run row17503Orientation.signs 8 0x932132909230213093203210329492a3905250814351a251425150312130321093a892a890a882a542a591a451a4329492a3a293a943954354a153814381a2514251215093a8))).map Grid.toRows)
private def box17503_10_gram1893_run8 : Option (Grid 11) := box17503_10_gram1893_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1893_run8_eq : (box17503_10_gram1893_run0.bind (run row17503Orientation.signs 8 0x932132909230213093203210329492a3905250814351a251425150312130321093a892a890a882a542a591a451a4329492a3a293a943954354a153814381a2514251215093a8)) = box17503_10_gram1893_run8 := by decide +kernel

private def box17503_10_gram1893_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1893_run8.bind (run row17503Orientation.signs 8 0x932132909230213093203210329492a3905250814351a251425150312130321093a892a890a882a542a591a451a4329492a3a293a943))).map Grid.toRows)
private def box17503_10_gram1893_run16 : Option (Grid 11) := box17503_10_gram1893_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1893_run16_eq : (box17503_10_gram1893_run8.bind (run row17503Orientation.signs 8 0x932132909230213093203210329492a3905250814351a251425150312130321093a892a890a882a542a591a451a4329492a3a293a943)) = box17503_10_gram1893_run16 := by decide +kernel

private def box17503_10_gram1893_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1893_run16.bind (run row17503Orientation.signs 8 0x932132909230213093203210329492a3905250814351a251425150312130321093a892a890a8))).map Grid.toRows)
private def box17503_10_gram1893_run24 : Option (Grid 11) := box17503_10_gram1893_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1893_run24_eq : (box17503_10_gram1893_run16.bind (run row17503Orientation.signs 8 0x932132909230213093203210329492a3905250814351a251425150312130321093a892a890a8)) = box17503_10_gram1893_run24 := by decide +kernel

private def box17503_10_gram1893_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1893_run24.bind (run row17503Orientation.signs 8 0x932132909230213093203210329492a3905250814351))).map Grid.toRows)
private def box17503_10_gram1893_run32 : Option (Grid 11) := box17503_10_gram1893_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1893_run32_eq : (box17503_10_gram1893_run24.bind (run row17503Orientation.signs 8 0x932132909230213093203210329492a3905250814351)) = box17503_10_gram1893_run32 := by decide +kernel

private def box17503_10_gram1893_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1893_run32.bind (run row17503Orientation.signs 3 0x932132909230))).map Grid.toRows)
private def box17503_10_gram1893_run40 : Option (Grid 11) := box17503_10_gram1893_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1893_run40_eq : (box17503_10_gram1893_run32.bind (run row17503Orientation.signs 3 0x932132909230)) = box17503_10_gram1893_run40 := by decide +kernel

private theorem box17503_10_gram1893_run : box17503_10_gram1891_right.bind (run row17503Orientation.signs 43 0x932132909230213093203210329492a3905250814351a251425150312130321093a892a890a882a542a591a451a4329492a3a293a943954354a153814381a2514251215093a851a8a083a94384a1a381438150818031) = box17503_10_gram1893_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x932132909230213093203210329492a3905250814351a251425150312130321093a892a890a882a542a591a451a4329492a3a293a943954354a153814381a2514251215093a851a8a083a94384a1a381438150818031 box17503_10_gram1893_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x932132909230213093203210329492a3905250814351a251425150312130321093a892a890a882a542a591a451a4329492a3a293a943954354a153814381a2514251215093a8 box17503_10_gram1893_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x932132909230213093203210329492a3905250814351a251425150312130321093a892a890a882a542a591a451a4329492a3a293a943 box17503_10_gram1893_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x932132909230213093203210329492a3905250814351a251425150312130321093a892a890a8 box17503_10_gram1893_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x932132909230213093203210329492a3905250814351 box17503_10_gram1893_run32_eq (box17503_10_gram1893_run40_eq)))))

def box17503_10_gram1893 : Tree 11 := .close 43 0x932132909230213093203210329492a3905250814351a251425150312130321093a892a890a882a542a591a451a4329492a3a293a943954354a153814381a2514251215093a851a8a083a94384a1a381438150818031
private theorem box17503_10_gram1893_checked : box17503_10_gram1893.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1891_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1893_run (by decide +kernel)

def box17503_10_gram1891 : Tree 11 := .split 41 0x93a8a94191a49183a94193a891a4a94191a49183a941503193a891a451a454a1a251a94151a4918354a193a851a454a1a94191a451a4918354a1a94191a451a454a1a941903195a853a851a891a49381a941 1 8 (162490318342379) box17503_10_gram1892 box17503_10_gram1893
private theorem box17503_10_gram1891_checked : box17503_10_gram1891.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1890_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1891_run box17503_10_gram1891_left_eq box17503_10_gram1891_right_eq box17503_10_gram1892_checked box17503_10_gram1893_checked

private def box17503_10_gram1894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1890_right.bind (run row17503Orientation.signs 8 0x93a884a551a432549183a94354a151a454a14351a2514251a31093a851a454a1a051a941503151a4918354a1903195a853a851a8918484a19381))).map Grid.toRows)
private def box17503_10_gram1894_run0 : Option (Grid 11) := box17503_10_gram1894_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1894_run0_eq : (box17503_10_gram1890_right.bind (run row17503Orientation.signs 8 0x93a884a551a432549183a94354a151a454a14351a2514251a31093a851a454a1a051a941503151a4918354a1903195a853a851a8918484a19381)) = box17503_10_gram1894_run0 := by decide +kernel

private def box17503_10_gram1894_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1894_run0.bind (run row17503Orientation.signs 8 0x93a884a551a432549183a94354a151a454a14351a2514251a31093a851a454a1a051a941503151a49183))).map Grid.toRows)
private def box17503_10_gram1894_run8 : Option (Grid 11) := box17503_10_gram1894_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1894_run8_eq : (box17503_10_gram1894_run0.bind (run row17503Orientation.signs 8 0x93a884a551a432549183a94354a151a454a14351a2514251a31093a851a454a1a051a941503151a49183)) = box17503_10_gram1894_run8 := by decide +kernel

private def box17503_10_gram1894_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1894_run8.bind (run row17503Orientation.signs 8 0x93a884a551a432549183a94354a151a454a14351a2514251a310))).map Grid.toRows)
private def box17503_10_gram1894_run16 : Option (Grid 11) := box17503_10_gram1894_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1894_run16_eq : (box17503_10_gram1894_run8.bind (run row17503Orientation.signs 8 0x93a884a551a432549183a94354a151a454a14351a2514251a310)) = box17503_10_gram1894_run16 := by decide +kernel

private def box17503_10_gram1894_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1894_run16.bind (run row17503Orientation.signs 5 0x93a884a551a432549183))).map Grid.toRows)
private def box17503_10_gram1894_run24 : Option (Grid 11) := box17503_10_gram1894_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1894_run24_eq : (box17503_10_gram1894_run16.bind (run row17503Orientation.signs 5 0x93a884a551a432549183)) = box17503_10_gram1894_run24 := by decide +kernel

private theorem box17503_10_gram1894_run : box17503_10_gram1890_right.bind (run row17503Orientation.signs 29 0x93a884a551a432549183a94354a151a454a14351a2514251a31093a851a454a1a051a941503151a4918354a1903195a853a851a8918484a19381) = box17503_10_gram1894_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x93a884a551a432549183a94354a151a454a14351a2514251a31093a851a454a1a051a941503151a4918354a1903195a853a851a8918484a19381 box17503_10_gram1894_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x93a884a551a432549183a94354a151a454a14351a2514251a31093a851a454a1a051a941503151a49183 box17503_10_gram1894_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x93a884a551a432549183a94354a151a454a14351a2514251a310 box17503_10_gram1894_run16_eq (box17503_10_gram1894_run24_eq)))

private def box17503_10_gram1894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1894_run24 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1894_left : Option (Grid 11) := box17503_10_gram1894_leftRows.map Grid.ofRows
private theorem box17503_10_gram1894_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1894_run24 0 0 1 8 (162490318342379) false = box17503_10_gram1894_left := by decide +kernel

private def box17503_10_gram1894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1894_run24 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1894_right : Option (Grid 11) := box17503_10_gram1894_rightRows.map Grid.ofRows
private theorem box17503_10_gram1894_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1894_run24 0 0 1 8 (162490318342379) true = box17503_10_gram1894_right := by decide +kernel

private def box17503_10_gram1895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1894_left.bind (run row17503Orientation.signs 8 0xa8408410a0984098905292514051215091a851a850a892a3a943954384a1a38153814381a08150818031))).map Grid.toRows)
private def box17503_10_gram1895_run0 : Option (Grid 11) := box17503_10_gram1895_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1895_run0_eq : (box17503_10_gram1894_left.bind (run row17503Orientation.signs 8 0xa8408410a0984098905292514051215091a851a850a892a3a943954384a1a38153814381a08150818031)) = box17503_10_gram1895_run0 := by decide +kernel

private def box17503_10_gram1895_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1895_run0.bind (run row17503Orientation.signs 8 0xa8408410a0984098905292514051215091a851a850a892a3a943))).map Grid.toRows)
private def box17503_10_gram1895_run8 : Option (Grid 11) := box17503_10_gram1895_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1895_run8_eq : (box17503_10_gram1895_run0.bind (run row17503Orientation.signs 8 0xa8408410a0984098905292514051215091a851a850a892a3a943)) = box17503_10_gram1895_run8 := by decide +kernel

private def box17503_10_gram1895_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1895_run8.bind (run row17503Orientation.signs 5 0xa8408410a09840989052))).map Grid.toRows)
private def box17503_10_gram1895_run16 : Option (Grid 11) := box17503_10_gram1895_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1895_run16_eq : (box17503_10_gram1895_run8.bind (run row17503Orientation.signs 5 0xa8408410a09840989052)) = box17503_10_gram1895_run16 := by decide +kernel

private theorem box17503_10_gram1895_run : box17503_10_gram1894_left.bind (run row17503Orientation.signs 21 0xa8408410a0984098905292514051215091a851a850a892a3a943954384a1a38153814381a08150818031) = box17503_10_gram1895_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa8408410a0984098905292514051215091a851a850a892a3a943954384a1a38153814381a08150818031 box17503_10_gram1895_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa8408410a0984098905292514051215091a851a850a892a3a943 box17503_10_gram1895_run8_eq (box17503_10_gram1895_run16_eq))

def box17503_10_gram1895 : Tree 11 := .close 21 0xa8408410a0984098905292514051215091a851a850a892a3a943954384a1a38153814381a08150818031
private theorem box17503_10_gram1895_checked : box17503_10_gram1895.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1894_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1895_run (by decide +kernel)

private def box17503_10_gram1896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1894_right.bind (run row17503Orientation.signs 8 0x905292a19581a251215091a851a890a8a943a38143815081))).map Grid.toRows)
private def box17503_10_gram1896_run0 : Option (Grid 11) := box17503_10_gram1896_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1896_run0_eq : (box17503_10_gram1894_right.bind (run row17503Orientation.signs 8 0x905292a19581a251215091a851a890a8a943a38143815081)) = box17503_10_gram1896_run0 := by decide +kernel

private def box17503_10_gram1896_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1896_run0.bind (run row17503Orientation.signs 4 0x905292a19581a251))).map Grid.toRows)
private def box17503_10_gram1896_run8 : Option (Grid 11) := box17503_10_gram1896_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1896_run8_eq : (box17503_10_gram1896_run0.bind (run row17503Orientation.signs 4 0x905292a19581a251)) = box17503_10_gram1896_run8 := by decide +kernel

private theorem box17503_10_gram1896_run : box17503_10_gram1894_right.bind (run row17503Orientation.signs 12 0x905292a19581a251215091a851a890a8a943a38143815081) = box17503_10_gram1896_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x905292a19581a251215091a851a890a8a943a38143815081 box17503_10_gram1896_run0_eq (box17503_10_gram1896_run8_eq)

def box17503_10_gram1896 : Tree 11 := .close 12 0x905292a19581a251215091a851a890a8a943a38143815081
private theorem box17503_10_gram1896_checked : box17503_10_gram1896.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1894_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1896_run (by decide +kernel)

def box17503_10_gram1894 : Tree 11 := .split 29 0x93a884a551a432549183a94354a151a454a14351a2514251a31093a851a454a1a051a941503151a4918354a1903195a853a851a8918484a19381 1 8 (162490318342379) box17503_10_gram1895 box17503_10_gram1896
private theorem box17503_10_gram1894_checked : box17503_10_gram1894.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1890_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1894_run box17503_10_gram1894_left_eq box17503_10_gram1894_right_eq box17503_10_gram1895_checked box17503_10_gram1896_checked

def box17503_10_gram1890 : Tree 11 := .split 5 0x91a491839381a371a941 8 10 (-11066392646451) box17503_10_gram1891 box17503_10_gram1894
private theorem box17503_10_gram1890_checked : box17503_10_gram1890.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1889_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1890_run box17503_10_gram1890_left_eq box17503_10_gram1890_right_eq box17503_10_gram1891_checked box17503_10_gram1894_checked

private def box17503_10_gram1897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1889_right.bind (run row17503Orientation.signs 8 0xa94393a851a4a94354a1a371435151a47183518354a1538193a851a454a1a94191a451a487a3518354a15381a941a31091a451a490a4918387a154a140a19381a941a041a031))).map Grid.toRows)
private def box17503_10_gram1897_run0 : Option (Grid 11) := box17503_10_gram1897_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1897_run0_eq : (box17503_10_gram1889_right.bind (run row17503Orientation.signs 8 0xa94393a851a4a94354a1a371435151a47183518354a1538193a851a454a1a94191a451a487a3518354a15381a941a31091a451a490a4918387a154a140a19381a941a041a031)) = box17503_10_gram1897_run0 := by decide +kernel

private def box17503_10_gram1897_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1897_run0.bind (run row17503Orientation.signs 8 0xa94393a851a4a94354a1a371435151a47183518354a1538193a851a454a1a94191a451a487a3518354a15381a941a31091a451a490a4))).map Grid.toRows)
private def box17503_10_gram1897_run8 : Option (Grid 11) := box17503_10_gram1897_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1897_run8_eq : (box17503_10_gram1897_run0.bind (run row17503Orientation.signs 8 0xa94393a851a4a94354a1a371435151a47183518354a1538193a851a454a1a94191a451a487a3518354a15381a941a31091a451a490a4)) = box17503_10_gram1897_run8 := by decide +kernel

private def box17503_10_gram1897_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1897_run8.bind (run row17503Orientation.signs 8 0xa94393a851a4a94354a1a371435151a47183518354a1538193a851a454a1a94191a451a487a3))).map Grid.toRows)
private def box17503_10_gram1897_run16 : Option (Grid 11) := box17503_10_gram1897_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1897_run16_eq : (box17503_10_gram1897_run8.bind (run row17503Orientation.signs 8 0xa94393a851a4a94354a1a371435151a47183518354a1538193a851a454a1a94191a451a487a3)) = box17503_10_gram1897_run16 := by decide +kernel

private def box17503_10_gram1897_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1897_run16.bind (run row17503Orientation.signs 8 0xa94393a851a4a94354a1a371435151a47183518354a1))).map Grid.toRows)
private def box17503_10_gram1897_run24 : Option (Grid 11) := box17503_10_gram1897_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1897_run24_eq : (box17503_10_gram1897_run16.bind (run row17503Orientation.signs 8 0xa94393a851a4a94354a1a371435151a47183518354a1)) = box17503_10_gram1897_run24 := by decide +kernel

private def box17503_10_gram1897_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1897_run24.bind (run row17503Orientation.signs 3 0xa94393a851a4))).map Grid.toRows)
private def box17503_10_gram1897_run32 : Option (Grid 11) := box17503_10_gram1897_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1897_run32_eq : (box17503_10_gram1897_run24.bind (run row17503Orientation.signs 3 0xa94393a851a4)) = box17503_10_gram1897_run32 := by decide +kernel

private theorem box17503_10_gram1897_run : box17503_10_gram1889_right.bind (run row17503Orientation.signs 35 0xa94393a851a4a94354a1a371435151a47183518354a1538193a851a454a1a94191a451a487a3518354a15381a941a31091a451a490a4918387a154a140a19381a941a041a031) = box17503_10_gram1897_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa94393a851a4a94354a1a371435151a47183518354a1538193a851a454a1a94191a451a487a3518354a15381a941a31091a451a490a4918387a154a140a19381a941a041a031 box17503_10_gram1897_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa94393a851a4a94354a1a371435151a47183518354a1538193a851a454a1a94191a451a487a3518354a15381a941a31091a451a490a4 box17503_10_gram1897_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa94393a851a4a94354a1a371435151a47183518354a1538193a851a454a1a94191a451a487a3 box17503_10_gram1897_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa94393a851a4a94354a1a371435151a47183518354a1 box17503_10_gram1897_run24_eq (box17503_10_gram1897_run32_eq))))

private def box17503_10_gram1897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1897_run32 0 0 8 10 (-11066392646451) false).map Grid.toRows)
private def box17503_10_gram1897_left : Option (Grid 11) := box17503_10_gram1897_leftRows.map Grid.ofRows
private theorem box17503_10_gram1897_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1897_run32 0 0 8 10 (-11066392646451) false = box17503_10_gram1897_left := by decide +kernel

private def box17503_10_gram1897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1897_run32 0 0 8 10 (-11066392646451) true).map Grid.toRows)
private def box17503_10_gram1897_right : Option (Grid 11) := box17503_10_gram1897_rightRows.map Grid.ofRows
private theorem box17503_10_gram1897_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1897_run32 0 0 8 10 (-11066392646451) true = box17503_10_gram1897_right := by decide +kernel

private def box17503_10_gram1898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1897_left.bind (run row17503Orientation.signs 8 0x904343929052438192717251425132519541849091302130321090a842963294a94390525081a37164514351425140515031215084a542a551a4619495a392a3a293918371836452615254a150816571a25142515031215097a875a893a853a891a451a487a3a94354a15081a371503195a853a851a851a47183615287a154a1))).map Grid.toRows)
private def box17503_10_gram1898_run0 : Option (Grid 11) := box17503_10_gram1898_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1898_run0_eq : (box17503_10_gram1897_left.bind (run row17503Orientation.signs 8 0x904343929052438192717251425132519541849091302130321090a842963294a94390525081a37164514351425140515031215084a542a551a4619495a392a3a293918371836452615254a150816571a25142515031215097a875a893a853a891a451a487a3a94354a15081a371503195a853a851a851a47183615287a154a1)) = box17503_10_gram1898_run0 := by decide +kernel

private def box17503_10_gram1898_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1898_run0.bind (run row17503Orientation.signs 8 0x904343929052438192717251425132519541849091302130321090a842963294a94390525081a37164514351425140515031215084a542a551a4619495a392a3a293918371836452615254a150816571a25142515031215097a875a893a853a891a451a487a3a94354a15081a3715031))).map Grid.toRows)
private def box17503_10_gram1898_run8 : Option (Grid 11) := box17503_10_gram1898_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1898_run8_eq : (box17503_10_gram1898_run0.bind (run row17503Orientation.signs 8 0x904343929052438192717251425132519541849091302130321090a842963294a94390525081a37164514351425140515031215084a542a551a4619495a392a3a293918371836452615254a150816571a25142515031215097a875a893a853a891a451a487a3a94354a15081a3715031)) = box17503_10_gram1898_run8 := by decide +kernel

private def box17503_10_gram1898_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1898_run8.bind (run row17503Orientation.signs 8 0x904343929052438192717251425132519541849091302130321090a842963294a94390525081a37164514351425140515031215084a542a551a4619495a392a3a293918371836452615254a150816571a25142515031215097a875a893a853a8))).map Grid.toRows)
private def box17503_10_gram1898_run16 : Option (Grid 11) := box17503_10_gram1898_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1898_run16_eq : (box17503_10_gram1898_run8.bind (run row17503Orientation.signs 8 0x904343929052438192717251425132519541849091302130321090a842963294a94390525081a37164514351425140515031215084a542a551a4619495a392a3a293918371836452615254a150816571a25142515031215097a875a893a853a8)) = box17503_10_gram1898_run16 := by decide +kernel

private def box17503_10_gram1898_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1898_run16.bind (run row17503Orientation.signs 8 0x904343929052438192717251425132519541849091302130321090a842963294a94390525081a37164514351425140515031215084a542a551a4619495a392a3a293918371836452615254a150816571))).map Grid.toRows)
private def box17503_10_gram1898_run24 : Option (Grid 11) := box17503_10_gram1898_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1898_run24_eq : (box17503_10_gram1898_run16.bind (run row17503Orientation.signs 8 0x904343929052438192717251425132519541849091302130321090a842963294a94390525081a37164514351425140515031215084a542a551a4619495a392a3a293918371836452615254a150816571)) = box17503_10_gram1898_run24 := by decide +kernel

private def box17503_10_gram1898_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1898_run24.bind (run row17503Orientation.signs 8 0x904343929052438192717251425132519541849091302130321090a842963294a94390525081a37164514351425140515031215084a542a551a4619495a392a3))).map Grid.toRows)
private def box17503_10_gram1898_run32 : Option (Grid 11) := box17503_10_gram1898_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1898_run32_eq : (box17503_10_gram1898_run24.bind (run row17503Orientation.signs 8 0x904343929052438192717251425132519541849091302130321090a842963294a94390525081a37164514351425140515031215084a542a551a4619495a392a3)) = box17503_10_gram1898_run32 := by decide +kernel

private def box17503_10_gram1898_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1898_run32.bind (run row17503Orientation.signs 8 0x904343929052438192717251425132519541849091302130321090a842963294a94390525081a3716451435142514051))).map Grid.toRows)
private def box17503_10_gram1898_run40 : Option (Grid 11) := box17503_10_gram1898_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1898_run40_eq : (box17503_10_gram1898_run32.bind (run row17503Orientation.signs 8 0x904343929052438192717251425132519541849091302130321090a842963294a94390525081a3716451435142514051)) = box17503_10_gram1898_run40 := by decide +kernel

private def box17503_10_gram1898_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1898_run40.bind (run row17503Orientation.signs 8 0x904343929052438192717251425132519541849091302130321090a842963294))).map Grid.toRows)
private def box17503_10_gram1898_run48 : Option (Grid 11) := box17503_10_gram1898_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1898_run48_eq : (box17503_10_gram1898_run40.bind (run row17503Orientation.signs 8 0x904343929052438192717251425132519541849091302130321090a842963294)) = box17503_10_gram1898_run48 := by decide +kernel

private def box17503_10_gram1898_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1898_run48.bind (run row17503Orientation.signs 8 0x90434392905243819271725142513251))).map Grid.toRows)
private def box17503_10_gram1898_run56 : Option (Grid 11) := box17503_10_gram1898_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1898_run56_eq : (box17503_10_gram1898_run48.bind (run row17503Orientation.signs 8 0x90434392905243819271725142513251)) = box17503_10_gram1898_run56 := by decide +kernel

private theorem box17503_10_gram1898_run : box17503_10_gram1897_left.bind (run row17503Orientation.signs 64 0x904343929052438192717251425132519541849091302130321090a842963294a94390525081a37164514351425140515031215084a542a551a4619495a392a3a293918371836452615254a150816571a25142515031215097a875a893a853a891a451a487a3a94354a15081a371503195a853a851a851a47183615287a154a1) = box17503_10_gram1898_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0x904343929052438192717251425132519541849091302130321090a842963294a94390525081a37164514351425140515031215084a542a551a4619495a392a3a293918371836452615254a150816571a25142515031215097a875a893a853a891a451a487a3a94354a15081a371503195a853a851a851a47183615287a154a1 box17503_10_gram1898_run0_eq (run_from_eq row17503Orientation.signs 8 48 0x904343929052438192717251425132519541849091302130321090a842963294a94390525081a37164514351425140515031215084a542a551a4619495a392a3a293918371836452615254a150816571a25142515031215097a875a893a853a891a451a487a3a94354a15081a3715031 box17503_10_gram1898_run8_eq (run_from_eq row17503Orientation.signs 8 40 0x904343929052438192717251425132519541849091302130321090a842963294a94390525081a37164514351425140515031215084a542a551a4619495a392a3a293918371836452615254a150816571a25142515031215097a875a893a853a8 box17503_10_gram1898_run16_eq (run_from_eq row17503Orientation.signs 8 32 0x904343929052438192717251425132519541849091302130321090a842963294a94390525081a37164514351425140515031215084a542a551a4619495a392a3a293918371836452615254a150816571 box17503_10_gram1898_run24_eq (run_from_eq row17503Orientation.signs 8 24 0x904343929052438192717251425132519541849091302130321090a842963294a94390525081a37164514351425140515031215084a542a551a4619495a392a3 box17503_10_gram1898_run32_eq (run_from_eq row17503Orientation.signs 8 16 0x904343929052438192717251425132519541849091302130321090a842963294a94390525081a3716451435142514051 box17503_10_gram1898_run40_eq (run_from_eq row17503Orientation.signs 8 8 0x904343929052438192717251425132519541849091302130321090a842963294 box17503_10_gram1898_run48_eq (box17503_10_gram1898_run56_eq)))))))

def box17503_10_gram1898 : Tree 11 := .close 64 0x904343929052438192717251425132519541849091302130321090a842963294a94390525081a37164514351425140515031215084a542a551a4619495a392a3a293918371836452615254a150816571a25142515031215097a875a893a853a891a451a487a3a94354a15081a371503195a853a851a851a47183615287a154a1
private theorem box17503_10_gram1898_checked : box17503_10_gram1898.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1897_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1898_run (by decide +kernel)

private def box17503_10_gram1899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1897_right.bind (run row17503Orientation.signs 8 0x943242a132914351a2513251923153212130321093a851a842a521a5a18591a451a43294a15492a3a29391835183a94354a153814351a251425132512150a31093a853a851a850a842a5a285a08353815081))).map Grid.toRows)
private def box17503_10_gram1899_run0 : Option (Grid 11) := box17503_10_gram1899_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1899_run0_eq : (box17503_10_gram1897_right.bind (run row17503Orientation.signs 8 0x943242a132914351a2513251923153212130321093a851a842a521a5a18591a451a43294a15492a3a29391835183a94354a153814351a251425132512150a31093a853a851a850a842a5a285a08353815081)) = box17503_10_gram1899_run0 := by decide +kernel

private def box17503_10_gram1899_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1899_run0.bind (run row17503Orientation.signs 8 0x943242a132914351a2513251923153212130321093a851a842a521a5a18591a451a43294a15492a3a29391835183a94354a153814351a251425132512150a31093a8))).map Grid.toRows)
private def box17503_10_gram1899_run8 : Option (Grid 11) := box17503_10_gram1899_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1899_run8_eq : (box17503_10_gram1899_run0.bind (run row17503Orientation.signs 8 0x943242a132914351a2513251923153212130321093a851a842a521a5a18591a451a43294a15492a3a29391835183a94354a153814351a251425132512150a31093a8)) = box17503_10_gram1899_run8 := by decide +kernel

private def box17503_10_gram1899_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1899_run8.bind (run row17503Orientation.signs 8 0x943242a132914351a2513251923153212130321093a851a842a521a5a18591a451a43294a15492a3a29391835183a94354a1))).map Grid.toRows)
private def box17503_10_gram1899_run16 : Option (Grid 11) := box17503_10_gram1899_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1899_run16_eq : (box17503_10_gram1899_run8.bind (run row17503Orientation.signs 8 0x943242a132914351a2513251923153212130321093a851a842a521a5a18591a451a43294a15492a3a29391835183a94354a1)) = box17503_10_gram1899_run16 := by decide +kernel

private def box17503_10_gram1899_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1899_run16.bind (run row17503Orientation.signs 8 0x943242a132914351a2513251923153212130321093a851a842a521a5a18591a451a4))).map Grid.toRows)
private def box17503_10_gram1899_run24 : Option (Grid 11) := box17503_10_gram1899_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1899_run24_eq : (box17503_10_gram1899_run16.bind (run row17503Orientation.signs 8 0x943242a132914351a2513251923153212130321093a851a842a521a5a18591a451a4)) = box17503_10_gram1899_run24 := by decide +kernel

private def box17503_10_gram1899_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1899_run24.bind (run row17503Orientation.signs 8 0x943242a132914351a2513251923153212130))).map Grid.toRows)
private def box17503_10_gram1899_run32 : Option (Grid 11) := box17503_10_gram1899_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1899_run32_eq : (box17503_10_gram1899_run24.bind (run row17503Orientation.signs 8 0x943242a132914351a2513251923153212130)) = box17503_10_gram1899_run32 := by decide +kernel

private def box17503_10_gram1899_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1899_run32.bind (run row17503Orientation.signs 1 0x9432))).map Grid.toRows)
private def box17503_10_gram1899_run40 : Option (Grid 11) := box17503_10_gram1899_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1899_run40_eq : (box17503_10_gram1899_run32.bind (run row17503Orientation.signs 1 0x9432)) = box17503_10_gram1899_run40 := by decide +kernel

private theorem box17503_10_gram1899_run : box17503_10_gram1897_right.bind (run row17503Orientation.signs 41 0x943242a132914351a2513251923153212130321093a851a842a521a5a18591a451a43294a15492a3a29391835183a94354a153814351a251425132512150a31093a853a851a850a842a5a285a08353815081) = box17503_10_gram1899_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x943242a132914351a2513251923153212130321093a851a842a521a5a18591a451a43294a15492a3a29391835183a94354a153814351a251425132512150a31093a853a851a850a842a5a285a08353815081 box17503_10_gram1899_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x943242a132914351a2513251923153212130321093a851a842a521a5a18591a451a43294a15492a3a29391835183a94354a153814351a251425132512150a31093a8 box17503_10_gram1899_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x943242a132914351a2513251923153212130321093a851a842a521a5a18591a451a43294a15492a3a29391835183a94354a1 box17503_10_gram1899_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x943242a132914351a2513251923153212130321093a851a842a521a5a18591a451a4 box17503_10_gram1899_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x943242a132914351a2513251923153212130 box17503_10_gram1899_run32_eq (box17503_10_gram1899_run40_eq)))))

def box17503_10_gram1899 : Tree 11 := .close 41 0x943242a132914351a2513251923153212130321093a851a842a521a5a18591a451a43294a15492a3a29391835183a94354a153814351a251425132512150a31093a853a851a850a842a5a285a08353815081
private theorem box17503_10_gram1899_checked : box17503_10_gram1899.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1897_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1899_run (by decide +kernel)

def box17503_10_gram1897 : Tree 11 := .split 35 0xa94393a851a4a94354a1a371435151a47183518354a1538193a851a454a1a94191a451a487a3518354a15381a941a31091a451a490a4918387a154a140a19381a941a041a031 8 10 (-11066392646451) box17503_10_gram1898 box17503_10_gram1899
private theorem box17503_10_gram1897_checked : box17503_10_gram1897.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1889_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1897_run box17503_10_gram1897_left_eq box17503_10_gram1897_right_eq box17503_10_gram1898_checked box17503_10_gram1899_checked

def box17503_10_gram1889 : Tree 11 := .split 7 0x91a4a9419183938191a443818031 1 10 (186420925855643) box17503_10_gram1890 box17503_10_gram1897
private theorem box17503_10_gram1889_checked : box17503_10_gram1889.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1888_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1889_run box17503_10_gram1889_left_eq box17503_10_gram1889_right_eq box17503_10_gram1890_checked box17503_10_gram1897_checked

private def box17503_10_gram1900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1888_right.bind (run row17503Orientation.signs 6 0x108551a454a1a15451835381))).map Grid.toRows)
private def box17503_10_gram1900_run0 : Option (Grid 11) := box17503_10_gram1900_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1900_run0_eq : (box17503_10_gram1888_right.bind (run row17503Orientation.signs 6 0x108551a454a1a15451835381)) = box17503_10_gram1900_run0 := by decide +kernel

private theorem box17503_10_gram1900_run : box17503_10_gram1888_right.bind (run row17503Orientation.signs 6 0x108551a454a1a15451835381) = box17503_10_gram1900_run0 :=
  box17503_10_gram1900_run0_eq

def box17503_10_gram1900 : Tree 11 := .close 6 0x108551a454a1a15451835381
private theorem box17503_10_gram1900_checked : box17503_10_gram1900.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1888_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1900_run (by decide +kernel)

def box17503_10_gram1888 : Tree 11 := .split 8 0x84a551a454a151a454a151a453a851a8 1 8 (174642295447019) box17503_10_gram1889 box17503_10_gram1900
private theorem box17503_10_gram1888_checked : box17503_10_gram1888.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1874_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1888_run box17503_10_gram1888_left_eq box17503_10_gram1888_right_eq box17503_10_gram1889_checked box17503_10_gram1900_checked

def box17503_10_gram1874 : Tree 11 := .split 1 0xa041 8 10 (-23591716447108) box17503_10_gram1875 box17503_10_gram1888
theorem box17503_10_gram1874_checked : box17503_10_gram1874.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1804_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1874_run box17503_10_gram1874_left_eq box17503_10_gram1874_right_eq box17503_10_gram1875_checked box17503_10_gram1888_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
