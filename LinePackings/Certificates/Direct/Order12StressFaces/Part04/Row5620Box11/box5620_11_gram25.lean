module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.Bounds

/-! # Gram checks for row 5620 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram13_right.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_11_gram25_run0 : Option (Grid 12) := box5620_11_gram25_run0Rows.map Grid.ofRows
private theorem box5620_11_gram25_run0_eq : (box5620_11_gram13_right.bind (run row5620Orientation.signs 1 0xa397)) = box5620_11_gram25_run0 := by decide +kernel

private theorem box5620_11_gram25_run : box5620_11_gram13_right.bind (run row5620Orientation.signs 1 0xa397) = box5620_11_gram25_run0 :=
  box5620_11_gram25_run0_eq

private def box5620_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram25_run0 0 0 1 9 (46168416962190) false).map Grid.toRows)
private def box5620_11_gram25_left : Option (Grid 12) := box5620_11_gram25_leftRows.map Grid.ofRows
private theorem box5620_11_gram25_left_eq : splitChild? row5620Orientation.signs box5620_11_gram25_run0 0 0 1 9 (46168416962190) false = box5620_11_gram25_left := by decide +kernel

private def box5620_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram25_run0 0 0 1 9 (46168416962190) true).map Grid.toRows)
private def box5620_11_gram25_right : Option (Grid 12) := box5620_11_gram25_rightRows.map Grid.ofRows
private theorem box5620_11_gram25_right_eq : splitChild? row5620Orientation.signs box5620_11_gram25_run0 0 0 1 9 (46168416962190) true = box5620_11_gram25_right := by decide +kernel

private def box5620_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram25_left.bind (run row5620Orientation.signs 1 0x9261))).map Grid.toRows)
private def box5620_11_gram26_run0 : Option (Grid 12) := box5620_11_gram26_run0Rows.map Grid.ofRows
private theorem box5620_11_gram26_run0_eq : (box5620_11_gram25_left.bind (run row5620Orientation.signs 1 0x9261)) = box5620_11_gram26_run0 := by decide +kernel

private theorem box5620_11_gram26_run : box5620_11_gram25_left.bind (run row5620Orientation.signs 1 0x9261) = box5620_11_gram26_run0 :=
  box5620_11_gram26_run0_eq

private def box5620_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram26_run0 0 0 3 9 (-148983501351281) false).map Grid.toRows)
private def box5620_11_gram26_left : Option (Grid 12) := box5620_11_gram26_leftRows.map Grid.ofRows
private theorem box5620_11_gram26_left_eq : splitChild? row5620Orientation.signs box5620_11_gram26_run0 0 0 3 9 (-148983501351281) false = box5620_11_gram26_left := by decide +kernel

private def box5620_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram26_run0 0 0 3 9 (-148983501351281) true).map Grid.toRows)
private def box5620_11_gram26_right : Option (Grid 12) := box5620_11_gram26_rightRows.map Grid.ofRows
private theorem box5620_11_gram26_right_eq : splitChild? row5620Orientation.signs box5620_11_gram26_run0 0 0 3 9 (-148983501351281) true = box5620_11_gram26_right := by decide +kernel

private def box5620_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram26_left.bind (run row5620Orientation.signs 8 0xa295906395a2603292612190321072a9a295a293906395a260329261326121903210a295a293906395a2603292612190321092613261219071637693a19390639031))).map Grid.toRows)
private def box5620_11_gram27_run0 : Option (Grid 12) := box5620_11_gram27_run0Rows.map Grid.ofRows
private theorem box5620_11_gram27_run0_eq : (box5620_11_gram26_left.bind (run row5620Orientation.signs 8 0xa295906395a2603292612190321072a9a295a293906395a260329261326121903210a295a293906395a2603292612190321092613261219071637693a19390639031)) = box5620_11_gram27_run0 := by decide +kernel

private def box5620_11_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram27_run0.bind (run row5620Orientation.signs 8 0xa295906395a2603292612190321072a9a295a293906395a260329261326121903210a295a293906395a26032926121903210))).map Grid.toRows)
private def box5620_11_gram27_run8 : Option (Grid 12) := box5620_11_gram27_run8Rows.map Grid.ofRows
private theorem box5620_11_gram27_run8_eq : (box5620_11_gram27_run0.bind (run row5620Orientation.signs 8 0xa295906395a2603292612190321072a9a295a293906395a260329261326121903210a295a293906395a26032926121903210)) = box5620_11_gram27_run8 := by decide +kernel

private def box5620_11_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram27_run8.bind (run row5620Orientation.signs 8 0xa295906395a2603292612190321072a9a295a293906395a260329261326121903210))).map Grid.toRows)
private def box5620_11_gram27_run16 : Option (Grid 12) := box5620_11_gram27_run16Rows.map Grid.ofRows
private theorem box5620_11_gram27_run16_eq : (box5620_11_gram27_run8.bind (run row5620Orientation.signs 8 0xa295906395a2603292612190321072a9a295a293906395a260329261326121903210)) = box5620_11_gram27_run16 := by decide +kernel

private def box5620_11_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram27_run16.bind (run row5620Orientation.signs 8 0xa295906395a2603292612190321072a9a295))).map Grid.toRows)
private def box5620_11_gram27_run24 : Option (Grid 12) := box5620_11_gram27_run24Rows.map Grid.ofRows
private theorem box5620_11_gram27_run24_eq : (box5620_11_gram27_run16.bind (run row5620Orientation.signs 8 0xa295906395a2603292612190321072a9a295)) = box5620_11_gram27_run24 := by decide +kernel

private def box5620_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram27_run24.bind (run row5620Orientation.signs 1 0xa295))).map Grid.toRows)
private def box5620_11_gram27_run32 : Option (Grid 12) := box5620_11_gram27_run32Rows.map Grid.ofRows
private theorem box5620_11_gram27_run32_eq : (box5620_11_gram27_run24.bind (run row5620Orientation.signs 1 0xa295)) = box5620_11_gram27_run32 := by decide +kernel

private theorem box5620_11_gram27_run : box5620_11_gram26_left.bind (run row5620Orientation.signs 33 0xa295906395a2603292612190321072a9a295a293906395a260329261326121903210a295a293906395a2603292612190321092613261219071637693a19390639031) = box5620_11_gram27_run32 :=
  run_from_eq row5620Orientation.signs 8 25 0xa295906395a2603292612190321072a9a295a293906395a260329261326121903210a295a293906395a2603292612190321092613261219071637693a19390639031 box5620_11_gram27_run0_eq (run_from_eq row5620Orientation.signs 8 17 0xa295906395a2603292612190321072a9a295a293906395a260329261326121903210a295a293906395a26032926121903210 box5620_11_gram27_run8_eq (run_from_eq row5620Orientation.signs 8 9 0xa295906395a2603292612190321072a9a295a293906395a260329261326121903210 box5620_11_gram27_run16_eq (run_from_eq row5620Orientation.signs 8 1 0xa295906395a2603292612190321072a9a295 box5620_11_gram27_run24_eq (box5620_11_gram27_run32_eq))))

private def box5620_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram27_run32 0 0 7 9 (-173960149593593) false).map Grid.toRows)
private def box5620_11_gram27_left : Option (Grid 12) := box5620_11_gram27_leftRows.map Grid.ofRows
private theorem box5620_11_gram27_left_eq : splitChild? row5620Orientation.signs box5620_11_gram27_run32 0 0 7 9 (-173960149593593) false = box5620_11_gram27_left := by decide +kernel

private def box5620_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram27_run32 0 0 7 9 (-173960149593593) true).map Grid.toRows)
private def box5620_11_gram27_right : Option (Grid 12) := box5620_11_gram27_rightRows.map Grid.ofRows
private theorem box5620_11_gram27_right_eq : splitChild? row5620Orientation.signs box5620_11_gram27_run32 0 0 7 9 (-173960149593593) true = box5620_11_gram27_right := by decide +kernel

private def box5620_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram27_left.bind (run row5620Orientation.signs 8 0x21a992a5a2535362a152952165212190512053a951a990a565925062a1326032952121905120321051a9a295a063906395a25062a1326032952121905120321051a9a297a176a69390635062a1326032926132612190321072a9a39776937293))).map Grid.toRows)
private def box5620_11_gram28_run0 : Option (Grid 12) := box5620_11_gram28_run0Rows.map Grid.ofRows
private theorem box5620_11_gram28_run0_eq : (box5620_11_gram27_left.bind (run row5620Orientation.signs 8 0x21a992a5a2535362a152952165212190512053a951a990a565925062a1326032952121905120321051a9a295a063906395a25062a1326032952121905120321051a9a297a176a69390635062a1326032926132612190321072a9a39776937293)) = box5620_11_gram28_run0 := by decide +kernel

private def box5620_11_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram28_run0.bind (run row5620Orientation.signs 8 0x21a992a5a2535362a152952165212190512053a951a990a565925062a1326032952121905120321051a9a295a063906395a25062a1326032952121905120321051a9a297a176a69390635062a1326032))).map Grid.toRows)
private def box5620_11_gram28_run8 : Option (Grid 12) := box5620_11_gram28_run8Rows.map Grid.ofRows
private theorem box5620_11_gram28_run8_eq : (box5620_11_gram28_run0.bind (run row5620Orientation.signs 8 0x21a992a5a2535362a152952165212190512053a951a990a565925062a1326032952121905120321051a9a295a063906395a25062a1326032952121905120321051a9a297a176a69390635062a1326032)) = box5620_11_gram28_run8 := by decide +kernel

private def box5620_11_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram28_run8.bind (run row5620Orientation.signs 8 0x21a992a5a2535362a152952165212190512053a951a990a565925062a1326032952121905120321051a9a295a063906395a25062a13260329521219051203210))).map Grid.toRows)
private def box5620_11_gram28_run16 : Option (Grid 12) := box5620_11_gram28_run16Rows.map Grid.ofRows
private theorem box5620_11_gram28_run16_eq : (box5620_11_gram28_run8.bind (run row5620Orientation.signs 8 0x21a992a5a2535362a152952165212190512053a951a990a565925062a1326032952121905120321051a9a295a063906395a25062a13260329521219051203210)) = box5620_11_gram28_run16 := by decide +kernel

private def box5620_11_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram28_run16.bind (run row5620Orientation.signs 8 0x21a992a5a2535362a152952165212190512053a951a990a565925062a1326032952121905120321051a9a295a0639063))).map Grid.toRows)
private def box5620_11_gram28_run24 : Option (Grid 12) := box5620_11_gram28_run24Rows.map Grid.ofRows
private theorem box5620_11_gram28_run24_eq : (box5620_11_gram28_run16.bind (run row5620Orientation.signs 8 0x21a992a5a2535362a152952165212190512053a951a990a565925062a1326032952121905120321051a9a295a0639063)) = box5620_11_gram28_run24 := by decide +kernel

private def box5620_11_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram28_run24.bind (run row5620Orientation.signs 8 0x21a992a5a2535362a152952165212190512053a951a990a565925062a1326032))).map Grid.toRows)
private def box5620_11_gram28_run32 : Option (Grid 12) := box5620_11_gram28_run32Rows.map Grid.ofRows
private theorem box5620_11_gram28_run32_eq : (box5620_11_gram28_run24.bind (run row5620Orientation.signs 8 0x21a992a5a2535362a152952165212190512053a951a990a565925062a1326032)) = box5620_11_gram28_run32 := by decide +kernel

private def box5620_11_gram28_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram28_run32.bind (run row5620Orientation.signs 8 0x21a992a5a2535362a152952165212190))).map Grid.toRows)
private def box5620_11_gram28_run40 : Option (Grid 12) := box5620_11_gram28_run40Rows.map Grid.ofRows
private theorem box5620_11_gram28_run40_eq : (box5620_11_gram28_run32.bind (run row5620Orientation.signs 8 0x21a992a5a2535362a152952165212190)) = box5620_11_gram28_run40 := by decide +kernel

private theorem box5620_11_gram28_run : box5620_11_gram27_left.bind (run row5620Orientation.signs 48 0x21a992a5a2535362a152952165212190512053a951a990a565925062a1326032952121905120321051a9a295a063906395a25062a1326032952121905120321051a9a297a176a69390635062a1326032926132612190321072a9a39776937293) = box5620_11_gram28_run40 :=
  run_from_eq row5620Orientation.signs 8 40 0x21a992a5a2535362a152952165212190512053a951a990a565925062a1326032952121905120321051a9a295a063906395a25062a1326032952121905120321051a9a297a176a69390635062a1326032926132612190321072a9a39776937293 box5620_11_gram28_run0_eq (run_from_eq row5620Orientation.signs 8 32 0x21a992a5a2535362a152952165212190512053a951a990a565925062a1326032952121905120321051a9a295a063906395a25062a1326032952121905120321051a9a297a176a69390635062a1326032 box5620_11_gram28_run8_eq (run_from_eq row5620Orientation.signs 8 24 0x21a992a5a2535362a152952165212190512053a951a990a565925062a1326032952121905120321051a9a295a063906395a25062a13260329521219051203210 box5620_11_gram28_run16_eq (run_from_eq row5620Orientation.signs 8 16 0x21a992a5a2535362a152952165212190512053a951a990a565925062a1326032952121905120321051a9a295a0639063 box5620_11_gram28_run24_eq (run_from_eq row5620Orientation.signs 8 8 0x21a992a5a2535362a152952165212190512053a951a990a565925062a1326032 box5620_11_gram28_run32_eq (box5620_11_gram28_run40_eq)))))

def box5620_11_gram28 : Tree 12 := .close 48 0x21a992a5a2535362a152952165212190512053a951a990a565925062a1326032952121905120321051a9a295a063906395a25062a1326032952121905120321051a9a297a176a69390635062a1326032926132612190321072a9a39776937293
private theorem box5620_11_gram28_checked : box5620_11_gram28.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box5620_11_gram28_run (by decide +kernel)

private def box5620_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram27_right.bind (run row5620Orientation.signs 8 0x21a5a1737163a1526152a2916521219051a992a590a5a152a29195212190512051a9906365925062a1326032a291952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a176a2957163a063906395a25062a13260329261326121903210a697a397a297a29576937293906395a260329261326121903210))).map Grid.toRows)
private def box5620_11_gram29_run0 : Option (Grid 12) := box5620_11_gram29_run0Rows.map Grid.ofRows
private theorem box5620_11_gram29_run0_eq : (box5620_11_gram27_right.bind (run row5620Orientation.signs 8 0x21a5a1737163a1526152a2916521219051a992a590a5a152a29195212190512051a9906365925062a1326032a291952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a176a2957163a063906395a25062a13260329261326121903210a697a397a297a29576937293906395a260329261326121903210)) = box5620_11_gram29_run0 := by decide +kernel

private def box5620_11_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram29_run0.bind (run row5620Orientation.signs 8 0x21a5a1737163a1526152a2916521219051a992a590a5a152a29195212190512051a9906365925062a1326032a291952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a176a2957163a063906395a25062a13260329261326121903210a697a397a297a2957693))).map Grid.toRows)
private def box5620_11_gram29_run8 : Option (Grid 12) := box5620_11_gram29_run8Rows.map Grid.ofRows
private theorem box5620_11_gram29_run8_eq : (box5620_11_gram29_run0.bind (run row5620Orientation.signs 8 0x21a5a1737163a1526152a2916521219051a992a590a5a152a29195212190512051a9906365925062a1326032a291952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a176a2957163a063906395a25062a13260329261326121903210a697a397a297a2957693)) = box5620_11_gram29_run8 := by decide +kernel

private def box5620_11_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram29_run8.bind (run row5620Orientation.signs 8 0x21a5a1737163a1526152a2916521219051a992a590a5a152a29195212190512051a9906365925062a1326032a291952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a176a2957163a063906395a25062a13260329261))).map Grid.toRows)
private def box5620_11_gram29_run16 : Option (Grid 12) := box5620_11_gram29_run16Rows.map Grid.ofRows
private theorem box5620_11_gram29_run16_eq : (box5620_11_gram29_run8.bind (run row5620Orientation.signs 8 0x21a5a1737163a1526152a2916521219051a992a590a5a152a29195212190512051a9906365925062a1326032a291952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a176a2957163a063906395a25062a13260329261)) = box5620_11_gram29_run16 := by decide +kernel

private def box5620_11_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram29_run16.bind (run row5620Orientation.signs 8 0x21a5a1737163a1526152a2916521219051a992a590a5a152a29195212190512051a9906365925062a1326032a291952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a176a295))).map Grid.toRows)
private def box5620_11_gram29_run24 : Option (Grid 12) := box5620_11_gram29_run24Rows.map Grid.ofRows
private theorem box5620_11_gram29_run24_eq : (box5620_11_gram29_run16.bind (run row5620Orientation.signs 8 0x21a5a1737163a1526152a2916521219051a992a590a5a152a29195212190512051a9906365925062a1326032a291952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a176a295)) = box5620_11_gram29_run24 := by decide +kernel

private def box5620_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram29_run24.bind (run row5620Orientation.signs 8 0x21a5a1737163a1526152a2916521219051a992a590a5a152a29195212190512051a9906365925062a1326032a291952121905120321051a9a295906395a25062a1326032a2919261))).map Grid.toRows)
private def box5620_11_gram29_run32 : Option (Grid 12) := box5620_11_gram29_run32Rows.map Grid.ofRows
private theorem box5620_11_gram29_run32_eq : (box5620_11_gram29_run24.bind (run row5620Orientation.signs 8 0x21a5a1737163a1526152a2916521219051a992a590a5a152a29195212190512051a9906365925062a1326032a291952121905120321051a9a295906395a25062a1326032a2919261)) = box5620_11_gram29_run32 := by decide +kernel

private def box5620_11_gram29_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram29_run32.bind (run row5620Orientation.signs 8 0x21a5a1737163a1526152a2916521219051a992a590a5a152a29195212190512051a9906365925062a1326032a291952121905120321051a9))).map Grid.toRows)
private def box5620_11_gram29_run40 : Option (Grid 12) := box5620_11_gram29_run40Rows.map Grid.ofRows
private theorem box5620_11_gram29_run40_eq : (box5620_11_gram29_run32.bind (run row5620Orientation.signs 8 0x21a5a1737163a1526152a2916521219051a992a590a5a152a29195212190512051a9906365925062a1326032a291952121905120321051a9)) = box5620_11_gram29_run40 := by decide +kernel

private def box5620_11_gram29_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram29_run40.bind (run row5620Orientation.signs 8 0x21a5a1737163a1526152a2916521219051a992a590a5a152a29195212190512051a9906365925062))).map Grid.toRows)
private def box5620_11_gram29_run48 : Option (Grid 12) := box5620_11_gram29_run48Rows.map Grid.ofRows
private theorem box5620_11_gram29_run48_eq : (box5620_11_gram29_run40.bind (run row5620Orientation.signs 8 0x21a5a1737163a1526152a2916521219051a992a590a5a152a29195212190512051a9906365925062)) = box5620_11_gram29_run48 := by decide +kernel

private def box5620_11_gram29_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram29_run48.bind (run row5620Orientation.signs 8 0x21a5a1737163a1526152a2916521219051a992a590a5a152))).map Grid.toRows)
private def box5620_11_gram29_run56 : Option (Grid 12) := box5620_11_gram29_run56Rows.map Grid.ofRows
private theorem box5620_11_gram29_run56_eq : (box5620_11_gram29_run48.bind (run row5620Orientation.signs 8 0x21a5a1737163a1526152a2916521219051a992a590a5a152)) = box5620_11_gram29_run56 := by decide +kernel

private def box5620_11_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram29_run56.bind (run row5620Orientation.signs 4 0x21a5a1737163a152))).map Grid.toRows)
private def box5620_11_gram29_run64 : Option (Grid 12) := box5620_11_gram29_run64Rows.map Grid.ofRows
private theorem box5620_11_gram29_run64_eq : (box5620_11_gram29_run56.bind (run row5620Orientation.signs 4 0x21a5a1737163a152)) = box5620_11_gram29_run64 := by decide +kernel

private theorem box5620_11_gram29_run : box5620_11_gram27_right.bind (run row5620Orientation.signs 68 0x21a5a1737163a1526152a2916521219051a992a590a5a152a29195212190512051a9906365925062a1326032a291952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a176a2957163a063906395a25062a13260329261326121903210a697a397a297a29576937293906395a260329261326121903210) = box5620_11_gram29_run64 :=
  run_from_eq row5620Orientation.signs 8 60 0x21a5a1737163a1526152a2916521219051a992a590a5a152a29195212190512051a9906365925062a1326032a291952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a176a2957163a063906395a25062a13260329261326121903210a697a397a297a29576937293906395a260329261326121903210 box5620_11_gram29_run0_eq (run_from_eq row5620Orientation.signs 8 52 0x21a5a1737163a1526152a2916521219051a992a590a5a152a29195212190512051a9906365925062a1326032a291952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a176a2957163a063906395a25062a13260329261326121903210a697a397a297a2957693 box5620_11_gram29_run8_eq (run_from_eq row5620Orientation.signs 8 44 0x21a5a1737163a1526152a2916521219051a992a590a5a152a29195212190512051a9906365925062a1326032a291952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a176a2957163a063906395a25062a13260329261 box5620_11_gram29_run16_eq (run_from_eq row5620Orientation.signs 8 36 0x21a5a1737163a1526152a2916521219051a992a590a5a152a29195212190512051a9906365925062a1326032a291952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a176a295 box5620_11_gram29_run24_eq (run_from_eq row5620Orientation.signs 8 28 0x21a5a1737163a1526152a2916521219051a992a590a5a152a29195212190512051a9906365925062a1326032a291952121905120321051a9a295906395a25062a1326032a2919261 box5620_11_gram29_run32_eq (run_from_eq row5620Orientation.signs 8 20 0x21a5a1737163a1526152a2916521219051a992a590a5a152a29195212190512051a9906365925062a1326032a291952121905120321051a9 box5620_11_gram29_run40_eq (run_from_eq row5620Orientation.signs 8 12 0x21a5a1737163a1526152a2916521219051a992a590a5a152a29195212190512051a9906365925062 box5620_11_gram29_run48_eq (run_from_eq row5620Orientation.signs 8 4 0x21a5a1737163a1526152a2916521219051a992a590a5a152 box5620_11_gram29_run56_eq (box5620_11_gram29_run64_eq))))))))

def box5620_11_gram29 : Tree 12 := .close 68 0x21a5a1737163a1526152a2916521219051a992a590a5a152a29195212190512051a9906365925062a1326032a291952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a176a2957163a063906395a25062a13260329261326121903210a697a397a297a29576937293906395a260329261326121903210
private theorem box5620_11_gram29_checked : box5620_11_gram29.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box5620_11_gram29_run (by decide +kernel)

def box5620_11_gram27 : Tree 12 := .split 33 0xa295906395a2603292612190321072a9a295a293906395a260329261326121903210a295a293906395a2603292612190321092613261219071637693a19390639031 7 9 (-173960149593593) box5620_11_gram28 box5620_11_gram29
private theorem box5620_11_gram27_checked : box5620_11_gram27.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram27_run box5620_11_gram27_left_eq box5620_11_gram27_right_eq box5620_11_gram28_checked box5620_11_gram29_checked

private def box5620_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram26_right.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a9a2935062a132603232919261213032103296a295a29395a2659292612130a3973296a293a193))).map Grid.toRows)
private def box5620_11_gram30_run0 : Option (Grid 12) := box5620_11_gram30_run0Rows.map Grid.ofRows
private theorem box5620_11_gram30_run0_eq : (box5620_11_gram26_right.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a9a2935062a132603232919261213032103296a295a29395a2659292612130a3973296a293a193)) = box5620_11_gram30_run0 := by decide +kernel

private def box5620_11_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram30_run0.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a9a2935062a132603232919261213032103296a295a293))).map Grid.toRows)
private def box5620_11_gram30_run8 : Option (Grid 12) := box5620_11_gram30_run8Rows.map Grid.ofRows
private theorem box5620_11_gram30_run8_eq : (box5620_11_gram30_run0.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a9a2935062a132603232919261213032103296a295a293)) = box5620_11_gram30_run8 := by decide +kernel

private def box5620_11_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram30_run8.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a9a2935062a132))).map Grid.toRows)
private def box5620_11_gram30_run16 : Option (Grid 12) := box5620_11_gram30_run16Rows.map Grid.ofRows
private theorem box5620_11_gram30_run16_eq : (box5620_11_gram30_run8.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a9a2935062a132)) = box5620_11_gram30_run16 := by decide +kernel

private def box5620_11_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram30_run16.bind (run row5620Orientation.signs 1 0x92a5))).map Grid.toRows)
private def box5620_11_gram30_run24 : Option (Grid 12) := box5620_11_gram30_run24Rows.map Grid.ofRows
private theorem box5620_11_gram30_run24_eq : (box5620_11_gram30_run16.bind (run row5620Orientation.signs 1 0x92a5)) = box5620_11_gram30_run24 := by decide +kernel

private theorem box5620_11_gram30_run : box5620_11_gram26_right.bind (run row5620Orientation.signs 25 0x92a5952121305120321051a9a2935062a132603232919261213032103296a295a29395a2659292612130a3973296a293a193) = box5620_11_gram30_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x92a5952121305120321051a9a2935062a132603232919261213032103296a295a29395a2659292612130a3973296a293a193 box5620_11_gram30_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x92a5952121305120321051a9a2935062a132603232919261213032103296a295a293 box5620_11_gram30_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x92a5952121305120321051a9a2935062a132 box5620_11_gram30_run16_eq (box5620_11_gram30_run24_eq)))

def box5620_11_gram30 : Tree 12 := .close 25 0x92a5952121305120321051a9a2935062a132603232919261213032103296a295a29395a2659292612130a3973296a293a193
private theorem box5620_11_gram30_checked : box5620_11_gram30.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box5620_11_gram30_run (by decide +kernel)

def box5620_11_gram26 : Tree 12 := .split 1 0x9261 3 9 (-148983501351281) box5620_11_gram27 box5620_11_gram30
private theorem box5620_11_gram26_checked : box5620_11_gram26.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram25_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram26_run box5620_11_gram26_left_eq box5620_11_gram26_right_eq box5620_11_gram27_checked box5620_11_gram30_checked

private def box5620_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram25_right.bind (run row5620Orientation.signs 5 0x803140318194a1934391))).map Grid.toRows)
private def box5620_11_gram31_run0 : Option (Grid 12) := box5620_11_gram31_run0Rows.map Grid.ofRows
private theorem box5620_11_gram31_run0_eq : (box5620_11_gram25_right.bind (run row5620Orientation.signs 5 0x803140318194a1934391)) = box5620_11_gram31_run0 := by decide +kernel

private theorem box5620_11_gram31_run : box5620_11_gram25_right.bind (run row5620Orientation.signs 5 0x803140318194a1934391) = box5620_11_gram31_run0 :=
  box5620_11_gram31_run0_eq

private def box5620_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram31_run0 0 0 3 9 (-148983501351281) false).map Grid.toRows)
private def box5620_11_gram31_left : Option (Grid 12) := box5620_11_gram31_leftRows.map Grid.ofRows
private theorem box5620_11_gram31_left_eq : splitChild? row5620Orientation.signs box5620_11_gram31_run0 0 0 3 9 (-148983501351281) false = box5620_11_gram31_left := by decide +kernel

private def box5620_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram31_run0 0 0 3 9 (-148983501351281) true).map Grid.toRows)
private def box5620_11_gram31_right : Option (Grid 12) := box5620_11_gram31_rightRows.map Grid.ofRows
private theorem box5620_11_gram31_right_eq : splitChild? row5620Orientation.signs box5620_11_gram31_run0 0 0 3 9 (-148983501351281) true = box5620_11_gram31_right := by decide +kernel

private def box5620_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram31_left.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a291429182619841813083969286806282919841429081303210a17671638043806282914091219083968194a6937693a1939063984343919031))).map Grid.toRows)
private def box5620_11_gram32_run0 : Option (Grid 12) := box5620_11_gram32_run0Rows.map Grid.ofRows
private theorem box5620_11_gram32_run0_eq : (box5620_11_gram31_left.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a291429182619841813083969286806282919841429081303210a17671638043806282914091219083968194a6937693a1939063984343919031)) = box5620_11_gram32_run0 := by decide +kernel

private def box5620_11_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram32_run0.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a291429182619841813083969286806282919841429081303210a1767163804380628291409121908396))).map Grid.toRows)
private def box5620_11_gram32_run8 : Option (Grid 12) := box5620_11_gram32_run8Rows.map Grid.ofRows
private theorem box5620_11_gram32_run8_eq : (box5620_11_gram32_run0.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a291429182619841813083969286806282919841429081303210a1767163804380628291409121908396)) = box5620_11_gram32_run8 := by decide +kernel

private def box5620_11_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram32_run8.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a291429182619841813083969286806282919841429081303210))).map Grid.toRows)
private def box5620_11_gram32_run16 : Option (Grid 12) := box5620_11_gram32_run16Rows.map Grid.ofRows
private theorem box5620_11_gram32_run16_eq : (box5620_11_gram32_run8.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a291429182619841813083969286806282919841429081303210)) = box5620_11_gram32_run16 := by decide +kernel

private def box5620_11_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram32_run16.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a2914291826198418130))).map Grid.toRows)
private def box5620_11_gram32_run24 : Option (Grid 12) := box5620_11_gram32_run24Rows.map Grid.ofRows
private theorem box5620_11_gram32_run24_eq : (box5620_11_gram32_run16.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a2914291826198418130)) = box5620_11_gram32_run24 := by decide +kernel

private def box5620_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram32_run24.bind (run row5620Orientation.signs 4 0x312032a99286a295))).map Grid.toRows)
private def box5620_11_gram32_run32 : Option (Grid 12) := box5620_11_gram32_run32Rows.map Grid.ofRows
private theorem box5620_11_gram32_run32_eq : (box5620_11_gram32_run24.bind (run row5620Orientation.signs 4 0x312032a99286a295)) = box5620_11_gram32_run32 := by decide +kernel

private theorem box5620_11_gram32_run : box5620_11_gram31_left.bind (run row5620Orientation.signs 36 0x312032a99286a2952194428395a2a291429182619841813083969286806282919841429081303210a17671638043806282914091219083968194a6937693a1939063984343919031) = box5620_11_gram32_run32 :=
  run_from_eq row5620Orientation.signs 8 28 0x312032a99286a2952194428395a2a291429182619841813083969286806282919841429081303210a17671638043806282914091219083968194a6937693a1939063984343919031 box5620_11_gram32_run0_eq (run_from_eq row5620Orientation.signs 8 20 0x312032a99286a2952194428395a2a291429182619841813083969286806282919841429081303210a1767163804380628291409121908396 box5620_11_gram32_run8_eq (run_from_eq row5620Orientation.signs 8 12 0x312032a99286a2952194428395a2a291429182619841813083969286806282919841429081303210 box5620_11_gram32_run16_eq (run_from_eq row5620Orientation.signs 8 4 0x312032a99286a2952194428395a2a2914291826198418130 box5620_11_gram32_run24_eq (box5620_11_gram32_run32_eq))))

def box5620_11_gram32 : Tree 12 := .close 36 0x312032a99286a2952194428395a2a291429182619841813083969286806282919841429081303210a17671638043806282914091219083968194a6937693a1939063984343919031
private theorem box5620_11_gram32_checked : box5620_11_gram32.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box5620_11_gram32_run (by decide +kernel)

private def box5620_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram31_right.bind (run row5620Orientation.signs 8 0x8162829121305120321081945062983260328291213032108194983282912130321021303210716342902130329676939063))).map Grid.toRows)
private def box5620_11_gram33_run0 : Option (Grid 12) := box5620_11_gram33_run0Rows.map Grid.ofRows
private theorem box5620_11_gram33_run0_eq : (box5620_11_gram31_right.bind (run row5620Orientation.signs 8 0x8162829121305120321081945062983260328291213032108194983282912130321021303210716342902130329676939063)) = box5620_11_gram33_run0 := by decide +kernel

private def box5620_11_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram33_run0.bind (run row5620Orientation.signs 8 0x81628291213051203210819450629832603282912130321081949832829121303210))).map Grid.toRows)
private def box5620_11_gram33_run8 : Option (Grid 12) := box5620_11_gram33_run8Rows.map Grid.ofRows
private theorem box5620_11_gram33_run8_eq : (box5620_11_gram33_run0.bind (run row5620Orientation.signs 8 0x81628291213051203210819450629832603282912130321081949832829121303210)) = box5620_11_gram33_run8 := by decide +kernel

private def box5620_11_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram33_run8.bind (run row5620Orientation.signs 8 0x816282912130512032108194506298326032))).map Grid.toRows)
private def box5620_11_gram33_run16 : Option (Grid 12) := box5620_11_gram33_run16Rows.map Grid.ofRows
private theorem box5620_11_gram33_run16_eq : (box5620_11_gram33_run8.bind (run row5620Orientation.signs 8 0x816282912130512032108194506298326032)) = box5620_11_gram33_run16 := by decide +kernel

private def box5620_11_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram33_run16.bind (run row5620Orientation.signs 1 0x8162))).map Grid.toRows)
private def box5620_11_gram33_run24 : Option (Grid 12) := box5620_11_gram33_run24Rows.map Grid.ofRows
private theorem box5620_11_gram33_run24_eq : (box5620_11_gram33_run16.bind (run row5620Orientation.signs 1 0x8162)) = box5620_11_gram33_run24 := by decide +kernel

private theorem box5620_11_gram33_run : box5620_11_gram31_right.bind (run row5620Orientation.signs 25 0x8162829121305120321081945062983260328291213032108194983282912130321021303210716342902130329676939063) = box5620_11_gram33_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x8162829121305120321081945062983260328291213032108194983282912130321021303210716342902130329676939063 box5620_11_gram33_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x81628291213051203210819450629832603282912130321081949832829121303210 box5620_11_gram33_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x816282912130512032108194506298326032 box5620_11_gram33_run16_eq (box5620_11_gram33_run24_eq)))

private def box5620_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram33_run24 0 0 7 9 (-173960149593593) false).map Grid.toRows)
private def box5620_11_gram33_left : Option (Grid 12) := box5620_11_gram33_leftRows.map Grid.ofRows
private theorem box5620_11_gram33_left_eq : splitChild? row5620Orientation.signs box5620_11_gram33_run24 0 0 7 9 (-173960149593593) false = box5620_11_gram33_left := by decide +kernel

private def box5620_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram33_run24 0 0 7 9 (-173960149593593) true).map Grid.toRows)
private def box5620_11_gram33_right : Option (Grid 12) := box5620_11_gram33_rightRows.map Grid.ofRows
private theorem box5620_11_gram33_right_eq : splitChild? row5620Orientation.signs box5620_11_gram33_run24 0 0 7 9 (-173960149593593) true = box5620_11_gram33_right := by decide +kernel

private def box5620_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram33_left.bind (run row5620Orientation.signs 8 0xa132a29595a2a29595a2a29595a2a176a693a293a3977693))).map Grid.toRows)
private def box5620_11_gram34_run0 : Option (Grid 12) := box5620_11_gram34_run0Rows.map Grid.ofRows
private theorem box5620_11_gram34_run0_eq : (box5620_11_gram33_left.bind (run row5620Orientation.signs 8 0xa132a29595a2a29595a2a29595a2a176a693a293a3977693)) = box5620_11_gram34_run0 := by decide +kernel

private def box5620_11_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram34_run0.bind (run row5620Orientation.signs 4 0xa132a29595a2a295))).map Grid.toRows)
private def box5620_11_gram34_run8 : Option (Grid 12) := box5620_11_gram34_run8Rows.map Grid.ofRows
private theorem box5620_11_gram34_run8_eq : (box5620_11_gram34_run0.bind (run row5620Orientation.signs 4 0xa132a29595a2a295)) = box5620_11_gram34_run8 := by decide +kernel

private theorem box5620_11_gram34_run : box5620_11_gram33_left.bind (run row5620Orientation.signs 12 0xa132a29595a2a29595a2a29595a2a176a693a293a3977693) = box5620_11_gram34_run8 :=
  run_from_eq row5620Orientation.signs 8 4 0xa132a29595a2a29595a2a29595a2a176a693a293a3977693 box5620_11_gram34_run0_eq (box5620_11_gram34_run8_eq)

private def box5620_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram34_run8 0 0 1 9 (56504640240736) false).map Grid.toRows)
private def box5620_11_gram34_left : Option (Grid 12) := box5620_11_gram34_leftRows.map Grid.ofRows
private theorem box5620_11_gram34_left_eq : splitChild? row5620Orientation.signs box5620_11_gram34_run8 0 0 1 9 (56504640240736) false = box5620_11_gram34_left := by decide +kernel

private def box5620_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram34_run8 0 0 1 9 (56504640240736) true).map Grid.toRows)
private def box5620_11_gram34_right : Option (Grid 12) := box5620_11_gram34_rightRows.map Grid.ofRows
private theorem box5620_11_gram34_right_eq : splitChild? row5620Orientation.signs box5620_11_gram34_run8 0 0 1 9 (56504640240736) true = box5620_11_gram34_right := by decide +kernel

private def box5620_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram34_left.bind (run row5620Orientation.signs 8 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a9329692a5a295819498a3a293a87395a2659281625062a152a8326032829192619841952121305120321051a983963296a295a29395a2816250629832a1326032829192619841952121305120321051a93296a2958194a893a29395a26592816250629832a1326032829192619521213051a93296a2958194a29395a2983243919261))).map Grid.toRows)
private def box5620_11_gram35_run0 : Option (Grid 12) := box5620_11_gram35_run0Rows.map Grid.ofRows
private theorem box5620_11_gram35_run0_eq : (box5620_11_gram34_left.bind (run row5620Orientation.signs 8 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a9329692a5a295819498a3a293a87395a2659281625062a152a8326032829192619841952121305120321051a983963296a295a29395a2816250629832a1326032829192619841952121305120321051a93296a2958194a893a29395a26592816250629832a1326032829192619521213051a93296a2958194a29395a2983243919261)) = box5620_11_gram35_run0 := by decide +kernel

private def box5620_11_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram35_run0.bind (run row5620Orientation.signs 8 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a9329692a5a295819498a3a293a87395a2659281625062a152a8326032829192619841952121305120321051a983963296a295a29395a2816250629832a1326032829192619841952121305120321051a93296a2958194a893a29395a26592816250629832a1326032829192619521213051a9))).map Grid.toRows)
private def box5620_11_gram35_run8 : Option (Grid 12) := box5620_11_gram35_run8Rows.map Grid.ofRows
private theorem box5620_11_gram35_run8_eq : (box5620_11_gram35_run0.bind (run row5620Orientation.signs 8 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a9329692a5a295819498a3a293a87395a2659281625062a152a8326032829192619841952121305120321051a983963296a295a29395a2816250629832a1326032829192619841952121305120321051a93296a2958194a893a29395a26592816250629832a1326032829192619521213051a9)) = box5620_11_gram35_run8 := by decide +kernel

private def box5620_11_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram35_run8.bind (run row5620Orientation.signs 8 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a9329692a5a295819498a3a293a87395a2659281625062a152a8326032829192619841952121305120321051a983963296a295a29395a2816250629832a1326032829192619841952121305120321051a93296a2958194a893a29395a2659281625062))).map Grid.toRows)
private def box5620_11_gram35_run16 : Option (Grid 12) := box5620_11_gram35_run16Rows.map Grid.ofRows
private theorem box5620_11_gram35_run16_eq : (box5620_11_gram35_run8.bind (run row5620Orientation.signs 8 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a9329692a5a295819498a3a293a87395a2659281625062a152a8326032829192619841952121305120321051a983963296a295a29395a2816250629832a1326032829192619841952121305120321051a93296a2958194a893a29395a2659281625062)) = box5620_11_gram35_run16 := by decide +kernel

private def box5620_11_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram35_run16.bind (run row5620Orientation.signs 8 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a9329692a5a295819498a3a293a87395a2659281625062a152a8326032829192619841952121305120321051a983963296a295a29395a2816250629832a1326032829192619841952121305120321051a93296))).map Grid.toRows)
private def box5620_11_gram35_run24 : Option (Grid 12) := box5620_11_gram35_run24Rows.map Grid.ofRows
private theorem box5620_11_gram35_run24_eq : (box5620_11_gram35_run16.bind (run row5620Orientation.signs 8 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a9329692a5a295819498a3a293a87395a2659281625062a152a8326032829192619841952121305120321051a983963296a295a29395a2816250629832a1326032829192619841952121305120321051a93296)) = box5620_11_gram35_run24 := by decide +kernel

private def box5620_11_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram35_run24.bind (run row5620Orientation.signs 8 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a9329692a5a295819498a3a293a87395a2659281625062a152a8326032829192619841952121305120321051a983963296a295a29395a2816250629832a13260328291))).map Grid.toRows)
private def box5620_11_gram35_run32 : Option (Grid 12) := box5620_11_gram35_run32Rows.map Grid.ofRows
private theorem box5620_11_gram35_run32_eq : (box5620_11_gram35_run24.bind (run row5620Orientation.signs 8 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a9329692a5a295819498a3a293a87395a2659281625062a152a8326032829192619841952121305120321051a983963296a295a29395a2816250629832a13260328291)) = box5620_11_gram35_run32 := by decide +kernel

private def box5620_11_gram35_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram35_run32.bind (run row5620Orientation.signs 8 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a9329692a5a295819498a3a293a87395a2659281625062a152a8326032829192619841952121305120321051a983963296a295))).map Grid.toRows)
private def box5620_11_gram35_run40 : Option (Grid 12) := box5620_11_gram35_run40Rows.map Grid.ofRows
private theorem box5620_11_gram35_run40_eq : (box5620_11_gram35_run32.bind (run row5620Orientation.signs 8 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a9329692a5a295819498a3a293a87395a2659281625062a152a8326032829192619841952121305120321051a983963296a295)) = box5620_11_gram35_run40 := by decide +kernel

private def box5620_11_gram35_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram35_run40.bind (run row5620Orientation.signs 8 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a9329692a5a295819498a3a293a87395a2659281625062a152a8326032829192619841))).map Grid.toRows)
private def box5620_11_gram35_run48 : Option (Grid 12) := box5620_11_gram35_run48Rows.map Grid.ofRows
private theorem box5620_11_gram35_run48_eq : (box5620_11_gram35_run40.bind (run row5620Orientation.signs 8 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a9329692a5a295819498a3a293a87395a2659281625062a152a8326032829192619841)) = box5620_11_gram35_run48 := by decide +kernel

private def box5620_11_gram35_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram35_run48.bind (run row5620Orientation.signs 8 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a9329692a5a295819498a3a293a87395a26592))).map Grid.toRows)
private def box5620_11_gram35_run56 : Option (Grid 12) := box5620_11_gram35_run56Rows.map Grid.ofRows
private theorem box5620_11_gram35_run56_eq : (box5620_11_gram35_run48.bind (run row5620Orientation.signs 8 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a9329692a5a295819498a3a293a87395a26592)) = box5620_11_gram35_run56 := by decide +kernel

private def box5620_11_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram35_run56.bind (run row5620Orientation.signs 8 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a93296))).map Grid.toRows)
private def box5620_11_gram35_run64 : Option (Grid 12) := box5620_11_gram35_run64Rows.map Grid.ofRows
private theorem box5620_11_gram35_run64_eq : (box5620_11_gram35_run56.bind (run row5620Orientation.signs 8 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a93296)) = box5620_11_gram35_run64 := by decide +kernel

private def box5620_11_gram35_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram35_run64.bind (run row5620Orientation.signs 8 0xa184a483a163a843a4928162a1526152a8328291))).map Grid.toRows)
private def box5620_11_gram35_run72 : Option (Grid 12) := box5620_11_gram35_run72Rows.map Grid.ofRows
private theorem box5620_11_gram35_run72_eq : (box5620_11_gram35_run64.bind (run row5620Orientation.signs 8 0xa184a483a163a843a4928162a1526152a8328291)) = box5620_11_gram35_run72 := by decide +kernel

private def box5620_11_gram35_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram35_run72.bind (run row5620Orientation.signs 2 0xa184a483))).map Grid.toRows)
private def box5620_11_gram35_run80 : Option (Grid 12) := box5620_11_gram35_run80Rows.map Grid.ofRows
private theorem box5620_11_gram35_run80_eq : (box5620_11_gram35_run72.bind (run row5620Orientation.signs 2 0xa184a483)) = box5620_11_gram35_run80 := by decide +kernel

private theorem box5620_11_gram35_run : box5620_11_gram34_left.bind (run row5620Orientation.signs 82 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a9329692a5a295819498a3a293a87395a2659281625062a152a8326032829192619841952121305120321051a983963296a295a29395a2816250629832a1326032829192619841952121305120321051a93296a2958194a893a29395a26592816250629832a1326032829192619521213051a93296a2958194a29395a2983243919261) = box5620_11_gram35_run80 :=
  run_from_eq row5620Orientation.signs 8 74 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a9329692a5a295819498a3a293a87395a2659281625062a152a8326032829192619841952121305120321051a983963296a295a29395a2816250629832a1326032829192619841952121305120321051a93296a2958194a893a29395a26592816250629832a1326032829192619521213051a93296a2958194a29395a2983243919261 box5620_11_gram35_run0_eq (run_from_eq row5620Orientation.signs 8 66 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a9329692a5a295819498a3a293a87395a2659281625062a152a8326032829192619841952121305120321051a983963296a295a29395a2816250629832a1326032829192619841952121305120321051a93296a2958194a893a29395a26592816250629832a1326032829192619521213051a9 box5620_11_gram35_run8_eq (run_from_eq row5620Orientation.signs 8 58 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a9329692a5a295819498a3a293a87395a2659281625062a152a8326032829192619841952121305120321051a983963296a295a29395a2816250629832a1326032829192619841952121305120321051a93296a2958194a893a29395a2659281625062 box5620_11_gram35_run16_eq (run_from_eq row5620Orientation.signs 8 50 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a9329692a5a295819498a3a293a87395a2659281625062a152a8326032829192619841952121305120321051a983963296a295a29395a2816250629832a1326032829192619841952121305120321051a93296 box5620_11_gram35_run24_eq (run_from_eq row5620Orientation.signs 8 42 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a9329692a5a295819498a3a293a87395a2659281625062a152a8326032829192619841952121305120321051a983963296a295a29395a2816250629832a13260328291 box5620_11_gram35_run32_eq (run_from_eq row5620Orientation.signs 8 34 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a9329692a5a295819498a3a293a87395a2659281625062a152a8326032829192619841952121305120321051a983963296a295 box5620_11_gram35_run40_eq (run_from_eq row5620Orientation.signs 8 26 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a9329692a5a295819498a3a293a87395a2659281625062a152a8326032829192619841 box5620_11_gram35_run48_eq (run_from_eq row5620Orientation.signs 8 18 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a9329692a5a295819498a3a293a87395a26592 box5620_11_gram35_run56_eq (run_from_eq row5620Orientation.signs 8 10 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a93296 box5620_11_gram35_run64_eq (run_from_eq row5620Orientation.signs 8 2 0xa184a483a163a843a4928162a1526152a8328291 box5620_11_gram35_run72_eq (box5620_11_gram35_run80_eq))))))))))

def box5620_11_gram35 : Tree 12 := .close 82 0xa184a483a163a843a4928162a1526152a832829142919841652142302130512051a9329692a5a295819498a3a293a87395a2659281625062a152a8326032829192619841952121305120321051a983963296a295a29395a2816250629832a1326032829192619841952121305120321051a93296a2958194a893a29395a26592816250629832a1326032829192619521213051a93296a2958194a29395a2983243919261
private theorem box5620_11_gram35_checked : box5620_11_gram35.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram34_left = true :=
  Tree.checkToFrom_close_eq box5620_11_gram35_run (by decide +kernel)

private def box5620_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram34_right.bind (run row5620Orientation.signs 8 0x329692843284428382914291984198214230813021308396329692868194804380629832439182918091409198419031))).map Grid.toRows)
private def box5620_11_gram36_run0 : Option (Grid 12) := box5620_11_gram36_run0Rows.map Grid.ofRows
private theorem box5620_11_gram36_run0_eq : (box5620_11_gram34_right.bind (run row5620Orientation.signs 8 0x329692843284428382914291984198214230813021308396329692868194804380629832439182918091409198419031)) = box5620_11_gram36_run0 := by decide +kernel

private def box5620_11_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram36_run0.bind (run row5620Orientation.signs 8 0x3296928432844283829142919841982142308130213083963296928681948043))).map Grid.toRows)
private def box5620_11_gram36_run8 : Option (Grid 12) := box5620_11_gram36_run8Rows.map Grid.ofRows
private theorem box5620_11_gram36_run8_eq : (box5620_11_gram36_run0.bind (run row5620Orientation.signs 8 0x3296928432844283829142919841982142308130213083963296928681948043)) = box5620_11_gram36_run8 := by decide +kernel

private def box5620_11_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram36_run8.bind (run row5620Orientation.signs 8 0x32969284328442838291429198419821))).map Grid.toRows)
private def box5620_11_gram36_run16 : Option (Grid 12) := box5620_11_gram36_run16Rows.map Grid.ofRows
private theorem box5620_11_gram36_run16_eq : (box5620_11_gram36_run8.bind (run row5620Orientation.signs 8 0x32969284328442838291429198419821)) = box5620_11_gram36_run16 := by decide +kernel

private theorem box5620_11_gram36_run : box5620_11_gram34_right.bind (run row5620Orientation.signs 24 0x329692843284428382914291984198214230813021308396329692868194804380629832439182918091409198419031) = box5620_11_gram36_run16 :=
  run_from_eq row5620Orientation.signs 8 16 0x329692843284428382914291984198214230813021308396329692868194804380629832439182918091409198419031 box5620_11_gram36_run0_eq (run_from_eq row5620Orientation.signs 8 8 0x3296928432844283829142919841982142308130213083963296928681948043 box5620_11_gram36_run8_eq (box5620_11_gram36_run16_eq))

def box5620_11_gram36 : Tree 12 := .close 24 0x329692843284428382914291984198214230813021308396329692868194804380629832439182918091409198419031
private theorem box5620_11_gram36_checked : box5620_11_gram36.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram34_right = true :=
  Tree.checkToFrom_close_eq box5620_11_gram36_run (by decide +kernel)

def box5620_11_gram34 : Tree 12 := .split 12 0xa132a29595a2a29595a2a29595a2a176a693a293a3977693 1 9 (56504640240736) box5620_11_gram35 box5620_11_gram36
private theorem box5620_11_gram34_checked : box5620_11_gram34.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram33_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram34_run box5620_11_gram34_left_eq box5620_11_gram34_right_eq box5620_11_gram35_checked box5620_11_gram36_checked

private def box5620_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram33_right.bind (run row5620Orientation.signs 3 0xa163a697a397))).map Grid.toRows)
private def box5620_11_gram37_run0 : Option (Grid 12) := box5620_11_gram37_run0Rows.map Grid.ofRows
private theorem box5620_11_gram37_run0_eq : (box5620_11_gram33_right.bind (run row5620Orientation.signs 3 0xa163a697a397)) = box5620_11_gram37_run0 := by decide +kernel

private theorem box5620_11_gram37_run : box5620_11_gram33_right.bind (run row5620Orientation.signs 3 0xa163a697a397) = box5620_11_gram37_run0 :=
  box5620_11_gram37_run0_eq

private def box5620_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram37_run0 0 0 1 9 (56504640240736) false).map Grid.toRows)
private def box5620_11_gram37_left : Option (Grid 12) := box5620_11_gram37_leftRows.map Grid.ofRows
private theorem box5620_11_gram37_left_eq : splitChild? row5620Orientation.signs box5620_11_gram37_run0 0 0 1 9 (56504640240736) false = box5620_11_gram37_left := by decide +kernel

private def box5620_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram37_run0 0 0 1 9 (56504640240736) true).map Grid.toRows)
private def box5620_11_gram37_right : Option (Grid 12) := box5620_11_gram37_rightRows.map Grid.ofRows
private theorem box5620_11_gram37_right_eq : splitChild? row5620Orientation.signs box5620_11_gram37_run0 0 0 1 9 (56504640240736) true = box5620_11_gram37_right := by decide +kernel

private def box5620_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram37_left.bind (run row5620Orientation.signs 8 0x21a992a5a295a29395a2a152952121305120321051a932969286a295a2935062a13260329841952121305120321051a932969286a295819495a2659281629832a13282919841952121305120321051a93296a2958194a29395a2816250629832a1326032829192619841213032103296a2958194a29395a265928162983282919261984121303296a2958194a29395a28162983282919261))).map Grid.toRows)
private def box5620_11_gram38_run0 : Option (Grid 12) := box5620_11_gram38_run0Rows.map Grid.ofRows
private theorem box5620_11_gram38_run0_eq : (box5620_11_gram37_left.bind (run row5620Orientation.signs 8 0x21a992a5a295a29395a2a152952121305120321051a932969286a295a2935062a13260329841952121305120321051a932969286a295819495a2659281629832a13282919841952121305120321051a93296a2958194a29395a2816250629832a1326032829192619841213032103296a2958194a29395a265928162983282919261984121303296a2958194a29395a28162983282919261)) = box5620_11_gram38_run0 := by decide +kernel

private def box5620_11_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram38_run0.bind (run row5620Orientation.signs 8 0x21a992a5a295a29395a2a152952121305120321051a932969286a295a2935062a13260329841952121305120321051a932969286a295819495a2659281629832a13282919841952121305120321051a93296a2958194a29395a2816250629832a1326032829192619841213032103296a2958194a29395a265928162983282919261984121303296))).map Grid.toRows)
private def box5620_11_gram38_run8 : Option (Grid 12) := box5620_11_gram38_run8Rows.map Grid.ofRows
private theorem box5620_11_gram38_run8_eq : (box5620_11_gram38_run0.bind (run row5620Orientation.signs 8 0x21a992a5a295a29395a2a152952121305120321051a932969286a295a2935062a13260329841952121305120321051a932969286a295819495a2659281629832a13282919841952121305120321051a93296a2958194a29395a2816250629832a1326032829192619841213032103296a2958194a29395a265928162983282919261984121303296)) = box5620_11_gram38_run8 := by decide +kernel

private def box5620_11_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram38_run8.bind (run row5620Orientation.signs 8 0x21a992a5a295a29395a2a152952121305120321051a932969286a295a2935062a13260329841952121305120321051a932969286a295819495a2659281629832a13282919841952121305120321051a93296a2958194a29395a2816250629832a1326032829192619841213032103296a2958194a29395a2))).map Grid.toRows)
private def box5620_11_gram38_run16 : Option (Grid 12) := box5620_11_gram38_run16Rows.map Grid.ofRows
private theorem box5620_11_gram38_run16_eq : (box5620_11_gram38_run8.bind (run row5620Orientation.signs 8 0x21a992a5a295a29395a2a152952121305120321051a932969286a295a2935062a13260329841952121305120321051a932969286a295819495a2659281629832a13282919841952121305120321051a93296a2958194a29395a2816250629832a1326032829192619841213032103296a2958194a29395a2)) = box5620_11_gram38_run16 := by decide +kernel

private def box5620_11_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram38_run16.bind (run row5620Orientation.signs 8 0x21a992a5a295a29395a2a152952121305120321051a932969286a295a2935062a13260329841952121305120321051a932969286a295819495a2659281629832a13282919841952121305120321051a93296a2958194a29395a2816250629832a132603282919261))).map Grid.toRows)
private def box5620_11_gram38_run24 : Option (Grid 12) := box5620_11_gram38_run24Rows.map Grid.ofRows
private theorem box5620_11_gram38_run24_eq : (box5620_11_gram38_run16.bind (run row5620Orientation.signs 8 0x21a992a5a295a29395a2a152952121305120321051a932969286a295a2935062a13260329841952121305120321051a932969286a295819495a2659281629832a13282919841952121305120321051a93296a2958194a29395a2816250629832a132603282919261)) = box5620_11_gram38_run24 := by decide +kernel

private def box5620_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram38_run24.bind (run row5620Orientation.signs 8 0x21a992a5a295a29395a2a152952121305120321051a932969286a295a2935062a13260329841952121305120321051a932969286a295819495a2659281629832a13282919841952121305120321051a93296a2958194a293))).map Grid.toRows)
private def box5620_11_gram38_run32 : Option (Grid 12) := box5620_11_gram38_run32Rows.map Grid.ofRows
private theorem box5620_11_gram38_run32_eq : (box5620_11_gram38_run24.bind (run row5620Orientation.signs 8 0x21a992a5a295a29395a2a152952121305120321051a932969286a295a2935062a13260329841952121305120321051a932969286a295819495a2659281629832a13282919841952121305120321051a93296a2958194a293)) = box5620_11_gram38_run32 := by decide +kernel

private def box5620_11_gram38_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram38_run32.bind (run row5620Orientation.signs 8 0x21a992a5a295a29395a2a152952121305120321051a932969286a295a2935062a13260329841952121305120321051a932969286a295819495a2659281629832a132829198419521))).map Grid.toRows)
private def box5620_11_gram38_run40 : Option (Grid 12) := box5620_11_gram38_run40Rows.map Grid.ofRows
private theorem box5620_11_gram38_run40_eq : (box5620_11_gram38_run32.bind (run row5620Orientation.signs 8 0x21a992a5a295a29395a2a152952121305120321051a932969286a295a2935062a13260329841952121305120321051a932969286a295819495a2659281629832a132829198419521)) = box5620_11_gram38_run40 := by decide +kernel

private def box5620_11_gram38_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram38_run40.bind (run row5620Orientation.signs 8 0x21a992a5a295a29395a2a152952121305120321051a932969286a295a2935062a13260329841952121305120321051a932969286a2958194))).map Grid.toRows)
private def box5620_11_gram38_run48 : Option (Grid 12) := box5620_11_gram38_run48Rows.map Grid.ofRows
private theorem box5620_11_gram38_run48_eq : (box5620_11_gram38_run40.bind (run row5620Orientation.signs 8 0x21a992a5a295a29395a2a152952121305120321051a932969286a295a2935062a13260329841952121305120321051a932969286a2958194)) = box5620_11_gram38_run48 := by decide +kernel

private def box5620_11_gram38_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram38_run48.bind (run row5620Orientation.signs 8 0x21a992a5a295a29395a2a152952121305120321051a932969286a295a2935062a132603298419521))).map Grid.toRows)
private def box5620_11_gram38_run56 : Option (Grid 12) := box5620_11_gram38_run56Rows.map Grid.ofRows
private theorem box5620_11_gram38_run56_eq : (box5620_11_gram38_run48.bind (run row5620Orientation.signs 8 0x21a992a5a295a29395a2a152952121305120321051a932969286a295a2935062a132603298419521)) = box5620_11_gram38_run56 := by decide +kernel

private def box5620_11_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram38_run56.bind (run row5620Orientation.signs 8 0x21a992a5a295a29395a2a152952121305120321051a93296))).map Grid.toRows)
private def box5620_11_gram38_run64 : Option (Grid 12) := box5620_11_gram38_run64Rows.map Grid.ofRows
private theorem box5620_11_gram38_run64_eq : (box5620_11_gram38_run56.bind (run row5620Orientation.signs 8 0x21a992a5a295a29395a2a152952121305120321051a93296)) = box5620_11_gram38_run64 := by decide +kernel

private def box5620_11_gram38_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram38_run64.bind (run row5620Orientation.signs 4 0x21a992a5a295a293))).map Grid.toRows)
private def box5620_11_gram38_run72 : Option (Grid 12) := box5620_11_gram38_run72Rows.map Grid.ofRows
private theorem box5620_11_gram38_run72_eq : (box5620_11_gram38_run64.bind (run row5620Orientation.signs 4 0x21a992a5a295a293)) = box5620_11_gram38_run72 := by decide +kernel

private theorem box5620_11_gram38_run : box5620_11_gram37_left.bind (run row5620Orientation.signs 76 0x21a992a5a295a29395a2a152952121305120321051a932969286a295a2935062a13260329841952121305120321051a932969286a295819495a2659281629832a13282919841952121305120321051a93296a2958194a29395a2816250629832a1326032829192619841213032103296a2958194a29395a265928162983282919261984121303296a2958194a29395a28162983282919261) = box5620_11_gram38_run72 :=
  run_from_eq row5620Orientation.signs 8 68 0x21a992a5a295a29395a2a152952121305120321051a932969286a295a2935062a13260329841952121305120321051a932969286a295819495a2659281629832a13282919841952121305120321051a93296a2958194a29395a2816250629832a1326032829192619841213032103296a2958194a29395a265928162983282919261984121303296a2958194a29395a28162983282919261 box5620_11_gram38_run0_eq (run_from_eq row5620Orientation.signs 8 60 0x21a992a5a295a29395a2a152952121305120321051a932969286a295a2935062a13260329841952121305120321051a932969286a295819495a2659281629832a13282919841952121305120321051a93296a2958194a29395a2816250629832a1326032829192619841213032103296a2958194a29395a265928162983282919261984121303296 box5620_11_gram38_run8_eq (run_from_eq row5620Orientation.signs 8 52 0x21a992a5a295a29395a2a152952121305120321051a932969286a295a2935062a13260329841952121305120321051a932969286a295819495a2659281629832a13282919841952121305120321051a93296a2958194a29395a2816250629832a1326032829192619841213032103296a2958194a29395a2 box5620_11_gram38_run16_eq (run_from_eq row5620Orientation.signs 8 44 0x21a992a5a295a29395a2a152952121305120321051a932969286a295a2935062a13260329841952121305120321051a932969286a295819495a2659281629832a13282919841952121305120321051a93296a2958194a29395a2816250629832a132603282919261 box5620_11_gram38_run24_eq (run_from_eq row5620Orientation.signs 8 36 0x21a992a5a295a29395a2a152952121305120321051a932969286a295a2935062a13260329841952121305120321051a932969286a295819495a2659281629832a13282919841952121305120321051a93296a2958194a293 box5620_11_gram38_run32_eq (run_from_eq row5620Orientation.signs 8 28 0x21a992a5a295a29395a2a152952121305120321051a932969286a295a2935062a13260329841952121305120321051a932969286a295819495a2659281629832a132829198419521 box5620_11_gram38_run40_eq (run_from_eq row5620Orientation.signs 8 20 0x21a992a5a295a29395a2a152952121305120321051a932969286a295a2935062a13260329841952121305120321051a932969286a2958194 box5620_11_gram38_run48_eq (run_from_eq row5620Orientation.signs 8 12 0x21a992a5a295a29395a2a152952121305120321051a932969286a295a2935062a132603298419521 box5620_11_gram38_run56_eq (run_from_eq row5620Orientation.signs 8 4 0x21a992a5a295a29395a2a152952121305120321051a93296 box5620_11_gram38_run64_eq (box5620_11_gram38_run72_eq)))))))))

def box5620_11_gram38 : Tree 12 := .close 76 0x21a992a5a295a29395a2a152952121305120321051a932969286a295a2935062a13260329841952121305120321051a932969286a295819495a2659281629832a13282919841952121305120321051a93296a2958194a29395a2816250629832a1326032829192619841213032103296a2958194a29395a265928162983282919261984121303296a2958194a29395a28162983282919261
private theorem box5620_11_gram38_checked : box5620_11_gram38.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box5620_11_gram38_run (by decide +kernel)

private def box5620_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram37_right.bind (run row5620Orientation.signs 8 0x329692843284428382914291984198214230813021308396329692868194804380629832439182918091409198419031))).map Grid.toRows)
private def box5620_11_gram39_run0 : Option (Grid 12) := box5620_11_gram39_run0Rows.map Grid.ofRows
private theorem box5620_11_gram39_run0_eq : (box5620_11_gram37_right.bind (run row5620Orientation.signs 8 0x329692843284428382914291984198214230813021308396329692868194804380629832439182918091409198419031)) = box5620_11_gram39_run0 := by decide +kernel

private def box5620_11_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram39_run0.bind (run row5620Orientation.signs 8 0x3296928432844283829142919841982142308130213083963296928681948043))).map Grid.toRows)
private def box5620_11_gram39_run8 : Option (Grid 12) := box5620_11_gram39_run8Rows.map Grid.ofRows
private theorem box5620_11_gram39_run8_eq : (box5620_11_gram39_run0.bind (run row5620Orientation.signs 8 0x3296928432844283829142919841982142308130213083963296928681948043)) = box5620_11_gram39_run8 := by decide +kernel

private def box5620_11_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram39_run8.bind (run row5620Orientation.signs 8 0x32969284328442838291429198419821))).map Grid.toRows)
private def box5620_11_gram39_run16 : Option (Grid 12) := box5620_11_gram39_run16Rows.map Grid.ofRows
private theorem box5620_11_gram39_run16_eq : (box5620_11_gram39_run8.bind (run row5620Orientation.signs 8 0x32969284328442838291429198419821)) = box5620_11_gram39_run16 := by decide +kernel

private theorem box5620_11_gram39_run : box5620_11_gram37_right.bind (run row5620Orientation.signs 24 0x329692843284428382914291984198214230813021308396329692868194804380629832439182918091409198419031) = box5620_11_gram39_run16 :=
  run_from_eq row5620Orientation.signs 8 16 0x329692843284428382914291984198214230813021308396329692868194804380629832439182918091409198419031 box5620_11_gram39_run0_eq (run_from_eq row5620Orientation.signs 8 8 0x3296928432844283829142919841982142308130213083963296928681948043 box5620_11_gram39_run8_eq (box5620_11_gram39_run16_eq))

def box5620_11_gram39 : Tree 12 := .close 24 0x329692843284428382914291984198214230813021308396329692868194804380629832439182918091409198419031
private theorem box5620_11_gram39_checked : box5620_11_gram39.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box5620_11_gram39_run (by decide +kernel)

def box5620_11_gram37 : Tree 12 := .split 3 0xa163a697a397 1 9 (56504640240736) box5620_11_gram38 box5620_11_gram39
private theorem box5620_11_gram37_checked : box5620_11_gram37.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram33_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram37_run box5620_11_gram37_left_eq box5620_11_gram37_right_eq box5620_11_gram38_checked box5620_11_gram39_checked

def box5620_11_gram33 : Tree 12 := .split 25 0x8162829121305120321081945062983260328291213032108194983282912130321021303210716342902130329676939063 7 9 (-173960149593593) box5620_11_gram34 box5620_11_gram37
private theorem box5620_11_gram33_checked : box5620_11_gram33.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram33_run box5620_11_gram33_left_eq box5620_11_gram33_right_eq box5620_11_gram34_checked box5620_11_gram37_checked

def box5620_11_gram31 : Tree 12 := .split 5 0x803140318194a1934391 3 9 (-148983501351281) box5620_11_gram32 box5620_11_gram33
private theorem box5620_11_gram31_checked : box5620_11_gram31.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram31_run box5620_11_gram31_left_eq box5620_11_gram31_right_eq box5620_11_gram32_checked box5620_11_gram33_checked

def box5620_11_gram25 : Tree 12 := .split 1 0xa397 1 9 (46168416962190) box5620_11_gram26 box5620_11_gram31
theorem box5620_11_gram25_checked : box5620_11_gram25.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram25_run box5620_11_gram25_left_eq box5620_11_gram25_right_eq box5620_11_gram26_checked box5620_11_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
