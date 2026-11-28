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
private def box17503_12_gram1949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1948_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_12_gram1949_run0 : Option (Grid 11) := box17503_12_gram1949_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1949_run0_eq : (box17503_12_gram1948_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_12_gram1949_run0 := by decide +kernel

private theorem box17503_12_gram1949_run : box17503_12_gram1948_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_12_gram1949_run0 :=
  box17503_12_gram1949_run0_eq

private def box17503_12_gram1949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1949_run0 0 0 1 10 (162524551325042) false).map Grid.toRows)
private def box17503_12_gram1949_left : Option (Grid 11) := box17503_12_gram1949_leftRows.map Grid.ofRows
private theorem box17503_12_gram1949_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1949_run0 0 0 1 10 (162524551325042) false = box17503_12_gram1949_left := by decide +kernel

private def box17503_12_gram1949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1949_run0 0 0 1 10 (162524551325042) true).map Grid.toRows)
private def box17503_12_gram1949_right : Option (Grid 11) := box17503_12_gram1949_rightRows.map Grid.ofRows
private theorem box17503_12_gram1949_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1949_run0 0 0 1 10 (162524551325042) true = box17503_12_gram1949_right := by decide +kernel

private def box17503_12_gram1950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1949_left.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_12_gram1950_run0 : Option (Grid 11) := box17503_12_gram1950_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1950_run0_eq : (box17503_12_gram1949_left.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_12_gram1950_run0 := by decide +kernel

private theorem box17503_12_gram1950_run : box17503_12_gram1949_left.bind (run row17503Orientation.signs 1 0x51a4) = box17503_12_gram1950_run0 :=
  box17503_12_gram1950_run0_eq

private def box17503_12_gram1950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1950_run0 0 0 8 10 (-63107408756384) false).map Grid.toRows)
private def box17503_12_gram1950_left : Option (Grid 11) := box17503_12_gram1950_leftRows.map Grid.ofRows
private theorem box17503_12_gram1950_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1950_run0 0 0 8 10 (-63107408756384) false = box17503_12_gram1950_left := by decide +kernel

private def box17503_12_gram1950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1950_run0 0 0 8 10 (-63107408756384) true).map Grid.toRows)
private def box17503_12_gram1950_right : Option (Grid 11) := box17503_12_gram1950_rightRows.map Grid.ofRows
private theorem box17503_12_gram1950_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1950_run0 0 0 8 10 (-63107408756384) true = box17503_12_gram1950_right := by decide +kernel

private def box17503_12_gram1951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1950_left.bind (run row17503Orientation.signs 8 0x84a554a1903191a451a454a19381a94153a891a851a8a381))).map Grid.toRows)
private def box17503_12_gram1951_run0 : Option (Grid 11) := box17503_12_gram1951_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1951_run0_eq : (box17503_12_gram1950_left.bind (run row17503Orientation.signs 8 0x84a554a1903191a451a454a19381a94153a891a851a8a381)) = box17503_12_gram1951_run0 := by decide +kernel

private def box17503_12_gram1951_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1951_run0.bind (run row17503Orientation.signs 4 0x84a554a1903191a4))).map Grid.toRows)
private def box17503_12_gram1951_run8 : Option (Grid 11) := box17503_12_gram1951_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1951_run8_eq : (box17503_12_gram1951_run0.bind (run row17503Orientation.signs 4 0x84a554a1903191a4)) = box17503_12_gram1951_run8 := by decide +kernel

private theorem box17503_12_gram1951_run : box17503_12_gram1950_left.bind (run row17503Orientation.signs 12 0x84a554a1903191a451a454a19381a94153a891a851a8a381) = box17503_12_gram1951_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x84a554a1903191a451a454a19381a94153a891a851a8a381 box17503_12_gram1951_run0_eq (box17503_12_gram1951_run8_eq)

private def box17503_12_gram1951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1951_run8 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1951_left : Option (Grid 11) := box17503_12_gram1951_leftRows.map Grid.ofRows
private theorem box17503_12_gram1951_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1951_run8 0 0 1 8 (163608991697155) false = box17503_12_gram1951_left := by decide +kernel

private def box17503_12_gram1951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1951_run8 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1951_right : Option (Grid 11) := box17503_12_gram1951_rightRows.map Grid.ofRows
private theorem box17503_12_gram1951_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1951_run8 0 0 1 8 (163608991697155) true = box17503_12_gram1951_right := by decide +kernel

private def box17503_12_gram1952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1951_left.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409890a2a092905292a1a941a280918021802130321095a832a8a0988295a28591a4905240814251a9419180213095a832a8829592859052a941918095a891a490529081a9419180321095a8928591a4a943905295a893a8a2859285a943908182a095a893a8a28591a4a94382a093a8a94395434381a251215051a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1952_run0 : Option (Grid 11) := box17503_12_gram1952_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1952_run0_eq : (box17503_12_gram1951_left.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409890a2a092905292a1a941a280918021802130321095a832a8a0988295a28591a4905240814251a9419180213095a832a8829592859052a941918095a891a490529081a9419180321095a8928591a4a943905295a893a8a2859285a943908182a095a893a8a28591a4a94382a093a8a94395434381a251215051a850a884a1a3819381a0818031)) = box17503_12_gram1952_run0 := by decide +kernel

private def box17503_12_gram1952_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1952_run0.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409890a2a092905292a1a941a280918021802130321095a832a8a0988295a28591a4905240814251a9419180213095a832a8829592859052a941918095a891a490529081a9419180321095a8928591a4a943905295a893a8a2859285a943908182a095a893a8a28591a4a94382a093a8a94395434381a251))).map Grid.toRows)
private def box17503_12_gram1952_run8 : Option (Grid 11) := box17503_12_gram1952_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1952_run8_eq : (box17503_12_gram1952_run0.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409890a2a092905292a1a941a280918021802130321095a832a8a0988295a28591a4905240814251a9419180213095a832a8829592859052a941918095a891a490529081a9419180321095a8928591a4a943905295a893a8a2859285a943908182a095a893a8a28591a4a94382a093a8a94395434381a251)) = box17503_12_gram1952_run8 := by decide +kernel

private def box17503_12_gram1952_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1952_run8.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409890a2a092905292a1a941a280918021802130321095a832a8a0988295a28591a4905240814251a9419180213095a832a8829592859052a941918095a891a490529081a9419180321095a8928591a4a943905295a893a8a2859285a943908182a095a893a8a285))).map Grid.toRows)
private def box17503_12_gram1952_run16 : Option (Grid 11) := box17503_12_gram1952_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1952_run16_eq : (box17503_12_gram1952_run8.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409890a2a092905292a1a941a280918021802130321095a832a8a0988295a28591a4905240814251a9419180213095a832a8829592859052a941918095a891a490529081a9419180321095a8928591a4a943905295a893a8a2859285a943908182a095a893a8a285)) = box17503_12_gram1952_run16 := by decide +kernel

private def box17503_12_gram1952_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1952_run16.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409890a2a092905292a1a941a280918021802130321095a832a8a0988295a28591a4905240814251a9419180213095a832a8829592859052a941918095a891a490529081a9419180321095a8928591a4a943905295a893a8))).map Grid.toRows)
private def box17503_12_gram1952_run24 : Option (Grid 11) := box17503_12_gram1952_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1952_run24_eq : (box17503_12_gram1952_run16.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409890a2a092905292a1a941a280918021802130321095a832a8a0988295a28591a4905240814251a9419180213095a832a8829592859052a941918095a891a490529081a9419180321095a8928591a4a943905295a893a8)) = box17503_12_gram1952_run24 := by decide +kernel

private def box17503_12_gram1952_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1952_run24.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409890a2a092905292a1a941a280918021802130321095a832a8a0988295a28591a4905240814251a9419180213095a832a8829592859052a941918095a891a490529081a9419180))).map Grid.toRows)
private def box17503_12_gram1952_run32 : Option (Grid 11) := box17503_12_gram1952_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1952_run32_eq : (box17503_12_gram1952_run24.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409890a2a092905292a1a941a280918021802130321095a832a8a0988295a28591a4905240814251a9419180213095a832a8829592859052a941918095a891a490529081a9419180)) = box17503_12_gram1952_run32 := by decide +kernel

private def box17503_12_gram1952_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1952_run32.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409890a2a092905292a1a941a280918021802130321095a832a8a0988295a28591a4905240814251a9419180213095a832a8829592859052))).map Grid.toRows)
private def box17503_12_gram1952_run40 : Option (Grid 11) := box17503_12_gram1952_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1952_run40_eq : (box17503_12_gram1952_run32.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409890a2a092905292a1a941a280918021802130321095a832a8a0988295a28591a4905240814251a9419180213095a832a8829592859052)) = box17503_12_gram1952_run40 := by decide +kernel

private def box17503_12_gram1952_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1952_run40.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409890a2a092905292a1a941a280918021802130321095a832a8a0988295a28591a4905240814251))).map Grid.toRows)
private def box17503_12_gram1952_run48 : Option (Grid 11) := box17503_12_gram1952_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1952_run48_eq : (box17503_12_gram1952_run40.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409890a2a092905292a1a941a280918021802130321095a832a8a0988295a28591a4905240814251)) = box17503_12_gram1952_run48 := by decide +kernel

private def box17503_12_gram1952_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1952_run48.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409890a2a092905292a1a941a280918021802130321095a8))).map Grid.toRows)
private def box17503_12_gram1952_run56 : Option (Grid 11) := box17503_12_gram1952_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1952_run56_eq : (box17503_12_gram1952_run48.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409890a2a092905292a1a941a280918021802130321095a8)) = box17503_12_gram1952_run56 := by decide +kernel

private def box17503_12_gram1952_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1952_run56.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409890a2a0929052))).map Grid.toRows)
private def box17503_12_gram1952_run64 : Option (Grid 11) := box17503_12_gram1952_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1952_run64_eq : (box17503_12_gram1952_run56.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409890a2a0929052)) = box17503_12_gram1952_run64 := by decide +kernel

private def box17503_12_gram1952_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1952_run64.bind (run row17503Orientation.signs 1 0x8420))).map Grid.toRows)
private def box17503_12_gram1952_run72 : Option (Grid 11) := box17503_12_gram1952_run72Rows.map Grid.ofRows
private theorem box17503_12_gram1952_run72_eq : (box17503_12_gram1952_run64.bind (run row17503Orientation.signs 1 0x8420)) = box17503_12_gram1952_run72 := by decide +kernel

private theorem box17503_12_gram1952_run : box17503_12_gram1951_left.bind (run row17503Orientation.signs 73 0x84208410421082a921a9409890a2a092905292a1a941a280918021802130321095a832a8a0988295a28591a4905240814251a9419180213095a832a8829592859052a941918095a891a490529081a9419180321095a8928591a4a943905295a893a8a2859285a943908182a095a893a8a28591a4a94382a093a8a94395434381a251215051a850a884a1a3819381a0818031) = box17503_12_gram1952_run72 :=
  run_from_eq row17503Orientation.signs 8 65 0x84208410421082a921a9409890a2a092905292a1a941a280918021802130321095a832a8a0988295a28591a4905240814251a9419180213095a832a8829592859052a941918095a891a490529081a9419180321095a8928591a4a943905295a893a8a2859285a943908182a095a893a8a28591a4a94382a093a8a94395434381a251215051a850a884a1a3819381a0818031 box17503_12_gram1952_run0_eq (run_from_eq row17503Orientation.signs 8 57 0x84208410421082a921a9409890a2a092905292a1a941a280918021802130321095a832a8a0988295a28591a4905240814251a9419180213095a832a8829592859052a941918095a891a490529081a9419180321095a8928591a4a943905295a893a8a2859285a943908182a095a893a8a28591a4a94382a093a8a94395434381a251 box17503_12_gram1952_run8_eq (run_from_eq row17503Orientation.signs 8 49 0x84208410421082a921a9409890a2a092905292a1a941a280918021802130321095a832a8a0988295a28591a4905240814251a9419180213095a832a8829592859052a941918095a891a490529081a9419180321095a8928591a4a943905295a893a8a2859285a943908182a095a893a8a285 box17503_12_gram1952_run16_eq (run_from_eq row17503Orientation.signs 8 41 0x84208410421082a921a9409890a2a092905292a1a941a280918021802130321095a832a8a0988295a28591a4905240814251a9419180213095a832a8829592859052a941918095a891a490529081a9419180321095a8928591a4a943905295a893a8 box17503_12_gram1952_run24_eq (run_from_eq row17503Orientation.signs 8 33 0x84208410421082a921a9409890a2a092905292a1a941a280918021802130321095a832a8a0988295a28591a4905240814251a9419180213095a832a8829592859052a941918095a891a490529081a9419180 box17503_12_gram1952_run32_eq (run_from_eq row17503Orientation.signs 8 25 0x84208410421082a921a9409890a2a092905292a1a941a280918021802130321095a832a8a0988295a28591a4905240814251a9419180213095a832a8829592859052 box17503_12_gram1952_run40_eq (run_from_eq row17503Orientation.signs 8 17 0x84208410421082a921a9409890a2a092905292a1a941a280918021802130321095a832a8a0988295a28591a4905240814251 box17503_12_gram1952_run48_eq (run_from_eq row17503Orientation.signs 8 9 0x84208410421082a921a9409890a2a092905292a1a941a280918021802130321095a8 box17503_12_gram1952_run56_eq (run_from_eq row17503Orientation.signs 8 1 0x84208410421082a921a9409890a2a0929052 box17503_12_gram1952_run64_eq (box17503_12_gram1952_run72_eq)))))))))

def box17503_12_gram1952 : Tree 11 := .close 73 0x84208410421082a921a9409890a2a092905292a1a941a280918021802130321095a832a8a0988295a28591a4905240814251a9419180213095a832a8829592859052a941918095a891a490529081a9419180321095a8928591a4a943905295a893a8a2859285a943908182a095a893a8a28591a4a94382a093a8a94395434381a251215051a850a884a1a3819381a0818031
private theorem box17503_12_gram1952_checked : box17503_12_gram1952.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1951_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1952_run (by decide +kernel)

private def box17503_12_gram1953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1951_right.bind (run row17503Orientation.signs 8 0x91a8954350a193814381a08184318031))).map Grid.toRows)
private def box17503_12_gram1953_run0 : Option (Grid 11) := box17503_12_gram1953_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1953_run0_eq : (box17503_12_gram1951_right.bind (run row17503Orientation.signs 8 0x91a8954350a193814381a08184318031)) = box17503_12_gram1953_run0 := by decide +kernel

private theorem box17503_12_gram1953_run : box17503_12_gram1951_right.bind (run row17503Orientation.signs 8 0x91a8954350a193814381a08184318031) = box17503_12_gram1953_run0 :=
  box17503_12_gram1953_run0_eq

private def box17503_12_gram1953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1953_run0 0 0 1 10 (156310979914501) false).map Grid.toRows)
private def box17503_12_gram1953_left : Option (Grid 11) := box17503_12_gram1953_leftRows.map Grid.ofRows
private theorem box17503_12_gram1953_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1953_run0 0 0 1 10 (156310979914501) false = box17503_12_gram1953_left := by decide +kernel

private def box17503_12_gram1953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1953_run0 0 0 1 10 (156310979914501) true).map Grid.toRows)
private def box17503_12_gram1953_right : Option (Grid 11) := box17503_12_gram1953_rightRows.map Grid.ofRows
private theorem box17503_12_gram1953_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1953_run0 0 0 1 10 (156310979914501) true = box17503_12_gram1953_right := by decide +kernel

private def box17503_12_gram1954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1953_left.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a25191802130321093a832a8429682a5a285a943905292a19081a25142512130321064a932a88295928591a495a893a882a551a4a94354a14381a251215093a851a850a851a484a154a1a381a081a941))).map Grid.toRows)
private def box17503_12_gram1954_run0 : Option (Grid 11) := box17503_12_gram1954_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1954_run0_eq : (box17503_12_gram1953_left.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a25191802130321093a832a8429682a5a285a943905292a19081a25142512130321064a932a88295928591a495a893a882a551a4a94354a14381a251215093a851a850a851a484a154a1a381a081a941)) = box17503_12_gram1954_run0 := by decide +kernel

private def box17503_12_gram1954_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1954_run0.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a25191802130321093a832a8429682a5a285a943905292a19081a25142512130321064a932a88295928591a495a893a882a551a4a94354a14381a251215093a8))).map Grid.toRows)
private def box17503_12_gram1954_run8 : Option (Grid 11) := box17503_12_gram1954_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1954_run8_eq : (box17503_12_gram1954_run0.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a25191802130321093a832a8429682a5a285a943905292a19081a25142512130321064a932a88295928591a495a893a882a551a4a94354a14381a251215093a8)) = box17503_12_gram1954_run8 := by decide +kernel

private def box17503_12_gram1954_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1954_run8.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a25191802130321093a832a8429682a5a285a943905292a19081a25142512130321064a932a88295928591a495a893a8))).map Grid.toRows)
private def box17503_12_gram1954_run16 : Option (Grid 11) := box17503_12_gram1954_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1954_run16_eq : (box17503_12_gram1954_run8.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a25191802130321093a832a8429682a5a285a943905292a19081a25142512130321064a932a88295928591a495a893a8)) = box17503_12_gram1954_run16 := by decide +kernel

private def box17503_12_gram1954_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1954_run16.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a25191802130321093a832a8429682a5a285a943905292a19081a25142512130))).map Grid.toRows)
private def box17503_12_gram1954_run24 : Option (Grid 11) := box17503_12_gram1954_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1954_run24_eq : (box17503_12_gram1954_run16.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a25191802130321093a832a8429682a5a285a943905292a19081a25142512130)) = box17503_12_gram1954_run24 := by decide +kernel

private def box17503_12_gram1954_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1954_run24.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a25191802130321093a832a8429682a5))).map Grid.toRows)
private def box17503_12_gram1954_run32 : Option (Grid 11) := box17503_12_gram1954_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1954_run32_eq : (box17503_12_gram1954_run24.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a25191802130321093a832a8429682a5)) = box17503_12_gram1954_run32 := by decide +kernel

private def box17503_12_gram1954_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1954_run32.bind (run row17503Orientation.signs 6 0x321032942194429392a142a1))).map Grid.toRows)
private def box17503_12_gram1954_run40 : Option (Grid 11) := box17503_12_gram1954_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1954_run40_eq : (box17503_12_gram1954_run32.bind (run row17503Orientation.signs 6 0x321032942194429392a142a1)) = box17503_12_gram1954_run40 := by decide +kernel

private theorem box17503_12_gram1954_run : box17503_12_gram1953_left.bind (run row17503Orientation.signs 46 0x321032942194429392a142a1a25191802130321093a832a8429682a5a285a943905292a19081a25142512130321064a932a88295928591a495a893a882a551a4a94354a14381a251215093a851a850a851a484a154a1a381a081a941) = box17503_12_gram1954_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x321032942194429392a142a1a25191802130321093a832a8429682a5a285a943905292a19081a25142512130321064a932a88295928591a495a893a882a551a4a94354a14381a251215093a851a850a851a484a154a1a381a081a941 box17503_12_gram1954_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x321032942194429392a142a1a25191802130321093a832a8429682a5a285a943905292a19081a25142512130321064a932a88295928591a495a893a882a551a4a94354a14381a251215093a8 box17503_12_gram1954_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x321032942194429392a142a1a25191802130321093a832a8429682a5a285a943905292a19081a25142512130321064a932a88295928591a495a893a8 box17503_12_gram1954_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x321032942194429392a142a1a25191802130321093a832a8429682a5a285a943905292a19081a25142512130 box17503_12_gram1954_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x321032942194429392a142a1a25191802130321093a832a8429682a5 box17503_12_gram1954_run32_eq (box17503_12_gram1954_run40_eq)))))

def box17503_12_gram1954 : Tree 11 := .close 46 0x321032942194429392a142a1a25191802130321093a832a8429682a5a285a943905292a19081a25142512130321064a932a88295928591a495a893a882a551a4a94354a14381a251215093a851a850a851a484a154a1a381a081a941
private theorem box17503_12_gram1954_checked : box17503_12_gram1954.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1953_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1954_run (by decide +kernel)

private def box17503_12_gram1955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1953_right.bind (run row17503Orientation.signs 8 0x3210325421544293924354a142513240213093a832a8429682a5829592a3a9434351a251425164802150321064a995a893a851a4a943605284a154a14351215093a853a851a850a886a787a140a1a381a081a941a031))).map Grid.toRows)
private def box17503_12_gram1955_run0 : Option (Grid 11) := box17503_12_gram1955_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1955_run0_eq : (box17503_12_gram1953_right.bind (run row17503Orientation.signs 8 0x3210325421544293924354a142513240213093a832a8429682a5829592a3a9434351a251425164802150321064a995a893a851a4a943605284a154a14351215093a853a851a850a886a787a140a1a381a081a941a031)) = box17503_12_gram1955_run0 := by decide +kernel

private def box17503_12_gram1955_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1955_run0.bind (run row17503Orientation.signs 8 0x3210325421544293924354a142513240213093a832a8429682a5829592a3a9434351a251425164802150321064a995a893a851a4a943605284a154a14351215093a853a851a8))).map Grid.toRows)
private def box17503_12_gram1955_run8 : Option (Grid 11) := box17503_12_gram1955_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1955_run8_eq : (box17503_12_gram1955_run0.bind (run row17503Orientation.signs 8 0x3210325421544293924354a142513240213093a832a8429682a5829592a3a9434351a251425164802150321064a995a893a851a4a943605284a154a14351215093a853a851a8)) = box17503_12_gram1955_run8 := by decide +kernel

private def box17503_12_gram1955_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1955_run8.bind (run row17503Orientation.signs 8 0x3210325421544293924354a142513240213093a832a8429682a5829592a3a9434351a251425164802150321064a995a893a851a4a943))).map Grid.toRows)
private def box17503_12_gram1955_run16 : Option (Grid 11) := box17503_12_gram1955_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1955_run16_eq : (box17503_12_gram1955_run8.bind (run row17503Orientation.signs 8 0x3210325421544293924354a142513240213093a832a8429682a5829592a3a9434351a251425164802150321064a995a893a851a4a943)) = box17503_12_gram1955_run16 := by decide +kernel

private def box17503_12_gram1955_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1955_run16.bind (run row17503Orientation.signs 8 0x3210325421544293924354a142513240213093a832a8429682a5829592a3a9434351a2514251))).map Grid.toRows)
private def box17503_12_gram1955_run24 : Option (Grid 11) := box17503_12_gram1955_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1955_run24_eq : (box17503_12_gram1955_run16.bind (run row17503Orientation.signs 8 0x3210325421544293924354a142513240213093a832a8429682a5829592a3a9434351a2514251)) = box17503_12_gram1955_run24 := by decide +kernel

private def box17503_12_gram1955_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1955_run24.bind (run row17503Orientation.signs 8 0x3210325421544293924354a142513240213093a832a8))).map Grid.toRows)
private def box17503_12_gram1955_run32 : Option (Grid 11) := box17503_12_gram1955_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1955_run32_eq : (box17503_12_gram1955_run24.bind (run row17503Orientation.signs 8 0x3210325421544293924354a142513240213093a832a8)) = box17503_12_gram1955_run32 := by decide +kernel

private def box17503_12_gram1955_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1955_run32.bind (run row17503Orientation.signs 3 0x321032542154))).map Grid.toRows)
private def box17503_12_gram1955_run40 : Option (Grid 11) := box17503_12_gram1955_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1955_run40_eq : (box17503_12_gram1955_run32.bind (run row17503Orientation.signs 3 0x321032542154)) = box17503_12_gram1955_run40 := by decide +kernel

private theorem box17503_12_gram1955_run : box17503_12_gram1953_right.bind (run row17503Orientation.signs 43 0x3210325421544293924354a142513240213093a832a8429682a5829592a3a9434351a251425164802150321064a995a893a851a4a943605284a154a14351215093a853a851a850a886a787a140a1a381a081a941a031) = box17503_12_gram1955_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x3210325421544293924354a142513240213093a832a8429682a5829592a3a9434351a251425164802150321064a995a893a851a4a943605284a154a14351215093a853a851a850a886a787a140a1a381a081a941a031 box17503_12_gram1955_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x3210325421544293924354a142513240213093a832a8429682a5829592a3a9434351a251425164802150321064a995a893a851a4a943605284a154a14351215093a853a851a8 box17503_12_gram1955_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x3210325421544293924354a142513240213093a832a8429682a5829592a3a9434351a251425164802150321064a995a893a851a4a943 box17503_12_gram1955_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x3210325421544293924354a142513240213093a832a8429682a5829592a3a9434351a2514251 box17503_12_gram1955_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x3210325421544293924354a142513240213093a832a8 box17503_12_gram1955_run32_eq (box17503_12_gram1955_run40_eq)))))

def box17503_12_gram1955 : Tree 11 := .close 43 0x3210325421544293924354a142513240213093a832a8429682a5829592a3a9434351a251425164802150321064a995a893a851a4a943605284a154a14351215093a853a851a850a886a787a140a1a381a081a941a031
private theorem box17503_12_gram1955_checked : box17503_12_gram1955.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1953_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1955_run (by decide +kernel)

def box17503_12_gram1953 : Tree 11 := .split 8 0x91a8954350a193814381a08184318031 1 10 (156310979914501) box17503_12_gram1954 box17503_12_gram1955
private theorem box17503_12_gram1953_checked : box17503_12_gram1953.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1951_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1953_run box17503_12_gram1953_left_eq box17503_12_gram1953_right_eq box17503_12_gram1954_checked box17503_12_gram1955_checked

def box17503_12_gram1951 : Tree 11 := .split 12 0x84a554a1903191a451a454a19381a94153a891a851a8a381 1 8 (163608991697155) box17503_12_gram1952 box17503_12_gram1953
private theorem box17503_12_gram1951_checked : box17503_12_gram1951.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1950_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1951_run box17503_12_gram1951_left_eq box17503_12_gram1951_right_eq box17503_12_gram1952_checked box17503_12_gram1953_checked

private def box17503_12_gram1956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1950_right.bind (run row17503Orientation.signs 8 0x90319381a25191a451a454a184a1a94184a591a451a454a191a851a8))).map Grid.toRows)
private def box17503_12_gram1956_run0 : Option (Grid 11) := box17503_12_gram1956_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1956_run0_eq : (box17503_12_gram1950_right.bind (run row17503Orientation.signs 8 0x90319381a25191a451a454a184a1a94184a591a451a454a191a851a8)) = box17503_12_gram1956_run0 := by decide +kernel

private def box17503_12_gram1956_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1956_run0.bind (run row17503Orientation.signs 6 0x90319381a25191a451a454a1))).map Grid.toRows)
private def box17503_12_gram1956_run8 : Option (Grid 11) := box17503_12_gram1956_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1956_run8_eq : (box17503_12_gram1956_run0.bind (run row17503Orientation.signs 6 0x90319381a25191a451a454a1)) = box17503_12_gram1956_run8 := by decide +kernel

private theorem box17503_12_gram1956_run : box17503_12_gram1950_right.bind (run row17503Orientation.signs 14 0x90319381a25191a451a454a184a1a94184a591a451a454a191a851a8) = box17503_12_gram1956_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x90319381a25191a451a454a184a1a94184a591a451a454a191a851a8 box17503_12_gram1956_run0_eq (box17503_12_gram1956_run8_eq)

private def box17503_12_gram1956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1956_run8 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1956_left : Option (Grid 11) := box17503_12_gram1956_leftRows.map Grid.ofRows
private theorem box17503_12_gram1956_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1956_run8 0 0 1 8 (163608991697155) false = box17503_12_gram1956_left := by decide +kernel

private def box17503_12_gram1956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1956_run8 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1956_right : Option (Grid 11) := box17503_12_gram1956_rightRows.map Grid.ofRows
private theorem box17503_12_gram1956_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1956_run8 0 0 1 8 (163608991697155) true = box17503_12_gram1956_right := by decide +kernel

private def box17503_12_gram1957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1956_left.bind (run row17503Orientation.signs 8 0xa8408410a0984098a94390524381408184909285905282a095a8a2859285a94382a095a893a8a285a94395434381408182a093a853a850a8a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_12_gram1957_run0 : Option (Grid 11) := box17503_12_gram1957_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1957_run0_eq : (box17503_12_gram1956_left.bind (run row17503Orientation.signs 8 0xa8408410a0984098a94390524381408184909285905282a095a8a2859285a94382a095a893a8a285a94395434381408182a093a853a850a8a94384a1a38193814381a0818031)) = box17503_12_gram1957_run0 := by decide +kernel

private def box17503_12_gram1957_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1957_run0.bind (run row17503Orientation.signs 8 0xa8408410a0984098a94390524381408184909285905282a095a8a2859285a94382a095a893a8a285a94395434381408182a093a853a8))).map Grid.toRows)
private def box17503_12_gram1957_run8 : Option (Grid 11) := box17503_12_gram1957_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1957_run8_eq : (box17503_12_gram1957_run0.bind (run row17503Orientation.signs 8 0xa8408410a0984098a94390524381408184909285905282a095a8a2859285a94382a095a893a8a285a94395434381408182a093a853a8)) = box17503_12_gram1957_run8 := by decide +kernel

private def box17503_12_gram1957_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1957_run8.bind (run row17503Orientation.signs 8 0xa8408410a0984098a94390524381408184909285905282a095a8a2859285a94382a095a893a8))).map Grid.toRows)
private def box17503_12_gram1957_run16 : Option (Grid 11) := box17503_12_gram1957_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1957_run16_eq : (box17503_12_gram1957_run8.bind (run row17503Orientation.signs 8 0xa8408410a0984098a94390524381408184909285905282a095a8a2859285a94382a095a893a8)) = box17503_12_gram1957_run16 := by decide +kernel

private def box17503_12_gram1957_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1957_run16.bind (run row17503Orientation.signs 8 0xa8408410a0984098a943905243814081849092859052))).map Grid.toRows)
private def box17503_12_gram1957_run24 : Option (Grid 11) := box17503_12_gram1957_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1957_run24_eq : (box17503_12_gram1957_run16.bind (run row17503Orientation.signs 8 0xa8408410a0984098a943905243814081849092859052)) = box17503_12_gram1957_run24 := by decide +kernel

private def box17503_12_gram1957_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1957_run24.bind (run row17503Orientation.signs 3 0xa8408410a098))).map Grid.toRows)
private def box17503_12_gram1957_run32 : Option (Grid 11) := box17503_12_gram1957_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1957_run32_eq : (box17503_12_gram1957_run24.bind (run row17503Orientation.signs 3 0xa8408410a098)) = box17503_12_gram1957_run32 := by decide +kernel

private theorem box17503_12_gram1957_run : box17503_12_gram1956_left.bind (run row17503Orientation.signs 35 0xa8408410a0984098a94390524381408184909285905282a095a8a2859285a94382a095a893a8a285a94395434381408182a093a853a850a8a94384a1a38193814381a0818031) = box17503_12_gram1957_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa8408410a0984098a94390524381408184909285905282a095a8a2859285a94382a095a893a8a285a94395434381408182a093a853a850a8a94384a1a38193814381a0818031 box17503_12_gram1957_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa8408410a0984098a94390524381408184909285905282a095a8a2859285a94382a095a893a8a285a94395434381408182a093a853a8 box17503_12_gram1957_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa8408410a0984098a94390524381408184909285905282a095a8a2859285a94382a095a893a8 box17503_12_gram1957_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa8408410a0984098a943905243814081849092859052 box17503_12_gram1957_run24_eq (box17503_12_gram1957_run32_eq))))

def box17503_12_gram1957 : Tree 11 := .close 35 0xa8408410a0984098a94390524381408184909285905282a095a8a2859285a94382a095a893a8a285a94395434381408182a093a853a850a8a94384a1a38193814381a0818031
private theorem box17503_12_gram1957_checked : box17503_12_gram1957.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1956_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1957_run (by decide +kernel)

private def box17503_12_gram1958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1956_right.bind (run row17503Orientation.signs 8 0xa2858295928582a0a2858295928582a095a8a28582959285a94382a095a893a8a25151a4a94354a193a851a4a943954354a1438193a853a851a8a94384a1a38193814381a08150818031))).map Grid.toRows)
private def box17503_12_gram1958_run0 : Option (Grid 11) := box17503_12_gram1958_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1958_run0_eq : (box17503_12_gram1956_right.bind (run row17503Orientation.signs 8 0xa2858295928582a0a2858295928582a095a8a28582959285a94382a095a893a8a25151a4a94354a193a851a4a943954354a1438193a853a851a8a94384a1a38193814381a08150818031)) = box17503_12_gram1958_run0 := by decide +kernel

private def box17503_12_gram1958_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1958_run0.bind (run row17503Orientation.signs 8 0xa2858295928582a0a2858295928582a095a8a28582959285a94382a095a893a8a25151a4a94354a193a851a4a943954354a1438193a853a851a8))).map Grid.toRows)
private def box17503_12_gram1958_run8 : Option (Grid 11) := box17503_12_gram1958_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1958_run8_eq : (box17503_12_gram1958_run0.bind (run row17503Orientation.signs 8 0xa2858295928582a0a2858295928582a095a8a28582959285a94382a095a893a8a25151a4a94354a193a851a4a943954354a1438193a853a851a8)) = box17503_12_gram1958_run8 := by decide +kernel

private def box17503_12_gram1958_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1958_run8.bind (run row17503Orientation.signs 8 0xa2858295928582a0a2858295928582a095a8a28582959285a94382a095a893a8a25151a4a94354a193a8))).map Grid.toRows)
private def box17503_12_gram1958_run16 : Option (Grid 11) := box17503_12_gram1958_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1958_run16_eq : (box17503_12_gram1958_run8.bind (run row17503Orientation.signs 8 0xa2858295928582a0a2858295928582a095a8a28582959285a94382a095a893a8a25151a4a94354a193a8)) = box17503_12_gram1958_run16 := by decide +kernel

private def box17503_12_gram1958_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1958_run16.bind (run row17503Orientation.signs 8 0xa2858295928582a0a2858295928582a095a8a28582959285a943))).map Grid.toRows)
private def box17503_12_gram1958_run24 : Option (Grid 11) := box17503_12_gram1958_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1958_run24_eq : (box17503_12_gram1958_run16.bind (run row17503Orientation.signs 8 0xa2858295928582a0a2858295928582a095a8a28582959285a943)) = box17503_12_gram1958_run24 := by decide +kernel

private def box17503_12_gram1958_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1958_run24.bind (run row17503Orientation.signs 5 0xa2858295928582a0a285))).map Grid.toRows)
private def box17503_12_gram1958_run32 : Option (Grid 11) := box17503_12_gram1958_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1958_run32_eq : (box17503_12_gram1958_run24.bind (run row17503Orientation.signs 5 0xa2858295928582a0a285)) = box17503_12_gram1958_run32 := by decide +kernel

private theorem box17503_12_gram1958_run : box17503_12_gram1956_right.bind (run row17503Orientation.signs 37 0xa2858295928582a0a2858295928582a095a8a28582959285a94382a095a893a8a25151a4a94354a193a851a4a943954354a1438193a853a851a8a94384a1a38193814381a08150818031) = box17503_12_gram1958_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa2858295928582a0a2858295928582a095a8a28582959285a94382a095a893a8a25151a4a94354a193a851a4a943954354a1438193a853a851a8a94384a1a38193814381a08150818031 box17503_12_gram1958_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa2858295928582a0a2858295928582a095a8a28582959285a94382a095a893a8a25151a4a94354a193a851a4a943954354a1438193a853a851a8 box17503_12_gram1958_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa2858295928582a0a2858295928582a095a8a28582959285a94382a095a893a8a25151a4a94354a193a8 box17503_12_gram1958_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa2858295928582a0a2858295928582a095a8a28582959285a943 box17503_12_gram1958_run24_eq (box17503_12_gram1958_run32_eq))))

private def box17503_12_gram1958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1958_run32 0 0 8 10 (-56893837345843) false).map Grid.toRows)
private def box17503_12_gram1958_left : Option (Grid 11) := box17503_12_gram1958_leftRows.map Grid.ofRows
private theorem box17503_12_gram1958_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1958_run32 0 0 8 10 (-56893837345843) false = box17503_12_gram1958_left := by decide +kernel

private def box17503_12_gram1958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1958_run32 0 0 8 10 (-56893837345843) true).map Grid.toRows)
private def box17503_12_gram1958_right : Option (Grid 11) := box17503_12_gram1958_rightRows.map Grid.ofRows
private theorem box17503_12_gram1958_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1958_run32 0 0 8 10 (-56893837345843) true = box17503_12_gram1958_right := by decide +kernel

private def box17503_12_gram1959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1958_left.bind (run row17503Orientation.signs 8 0xa291a921a28091802130321032a882a5905292a19081a2515021918021802130321032a88295a285905282a095a88295a2859285a94343819081a25182a0215095a893a891a851a850a88295a285928591a4a94384a1a381a08182a0))).map Grid.toRows)
private def box17503_12_gram1959_run0 : Option (Grid 11) := box17503_12_gram1959_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1959_run0_eq : (box17503_12_gram1958_left.bind (run row17503Orientation.signs 8 0xa291a921a28091802130321032a882a5905292a19081a2515021918021802130321032a88295a285905282a095a88295a2859285a94343819081a25182a0215095a893a891a851a850a88295a285928591a4a94384a1a381a08182a0)) = box17503_12_gram1959_run0 := by decide +kernel

private def box17503_12_gram1959_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1959_run0.bind (run row17503Orientation.signs 8 0xa291a921a28091802130321032a882a5905292a19081a2515021918021802130321032a88295a285905282a095a88295a2859285a94343819081a25182a0215095a893a891a851a850a88295))).map Grid.toRows)
private def box17503_12_gram1959_run8 : Option (Grid 11) := box17503_12_gram1959_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1959_run8_eq : (box17503_12_gram1959_run0.bind (run row17503Orientation.signs 8 0xa291a921a28091802130321032a882a5905292a19081a2515021918021802130321032a88295a285905282a095a88295a2859285a94343819081a25182a0215095a893a891a851a850a88295)) = box17503_12_gram1959_run8 := by decide +kernel

private def box17503_12_gram1959_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1959_run8.bind (run row17503Orientation.signs 8 0xa291a921a28091802130321032a882a5905292a19081a2515021918021802130321032a88295a285905282a095a88295a2859285a94343819081a251))).map Grid.toRows)
private def box17503_12_gram1959_run16 : Option (Grid 11) := box17503_12_gram1959_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1959_run16_eq : (box17503_12_gram1959_run8.bind (run row17503Orientation.signs 8 0xa291a921a28091802130321032a882a5905292a19081a2515021918021802130321032a88295a285905282a095a88295a2859285a94343819081a251)) = box17503_12_gram1959_run16 := by decide +kernel

private def box17503_12_gram1959_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1959_run16.bind (run row17503Orientation.signs 8 0xa291a921a28091802130321032a882a5905292a19081a2515021918021802130321032a88295a285905282a0))).map Grid.toRows)
private def box17503_12_gram1959_run24 : Option (Grid 11) := box17503_12_gram1959_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1959_run24_eq : (box17503_12_gram1959_run16.bind (run row17503Orientation.signs 8 0xa291a921a28091802130321032a882a5905292a19081a2515021918021802130321032a88295a285905282a0)) = box17503_12_gram1959_run24 := by decide +kernel

private def box17503_12_gram1959_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1959_run24.bind (run row17503Orientation.signs 8 0xa291a921a28091802130321032a882a5905292a19081a25150219180))).map Grid.toRows)
private def box17503_12_gram1959_run32 : Option (Grid 11) := box17503_12_gram1959_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1959_run32_eq : (box17503_12_gram1959_run24.bind (run row17503Orientation.signs 8 0xa291a921a28091802130321032a882a5905292a19081a25150219180)) = box17503_12_gram1959_run32 := by decide +kernel

private def box17503_12_gram1959_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1959_run32.bind (run row17503Orientation.signs 6 0xa291a921a280918021303210))).map Grid.toRows)
private def box17503_12_gram1959_run40 : Option (Grid 11) := box17503_12_gram1959_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1959_run40_eq : (box17503_12_gram1959_run32.bind (run row17503Orientation.signs 6 0xa291a921a280918021303210)) = box17503_12_gram1959_run40 := by decide +kernel

private theorem box17503_12_gram1959_run : box17503_12_gram1958_left.bind (run row17503Orientation.signs 46 0xa291a921a28091802130321032a882a5905292a19081a2515021918021802130321032a88295a285905282a095a88295a2859285a94343819081a25182a0215095a893a891a851a850a88295a285928591a4a94384a1a381a08182a0) = box17503_12_gram1959_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0xa291a921a28091802130321032a882a5905292a19081a2515021918021802130321032a88295a285905282a095a88295a2859285a94343819081a25182a0215095a893a891a851a850a88295a285928591a4a94384a1a381a08182a0 box17503_12_gram1959_run0_eq (run_from_eq row17503Orientation.signs 8 30 0xa291a921a28091802130321032a882a5905292a19081a2515021918021802130321032a88295a285905282a095a88295a2859285a94343819081a25182a0215095a893a891a851a850a88295 box17503_12_gram1959_run8_eq (run_from_eq row17503Orientation.signs 8 22 0xa291a921a28091802130321032a882a5905292a19081a2515021918021802130321032a88295a285905282a095a88295a2859285a94343819081a251 box17503_12_gram1959_run16_eq (run_from_eq row17503Orientation.signs 8 14 0xa291a921a28091802130321032a882a5905292a19081a2515021918021802130321032a88295a285905282a0 box17503_12_gram1959_run24_eq (run_from_eq row17503Orientation.signs 8 6 0xa291a921a28091802130321032a882a5905292a19081a25150219180 box17503_12_gram1959_run32_eq (box17503_12_gram1959_run40_eq)))))

def box17503_12_gram1959 : Tree 11 := .close 46 0xa291a921a28091802130321032a882a5905292a19081a2515021918021802130321032a88295a285905282a095a88295a2859285a94343819081a25182a0215095a893a891a851a850a88295a285928591a4a94384a1a381a08182a0
private theorem box17503_12_gram1959_checked : box17503_12_gram1959.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1958_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1959_run (by decide +kernel)

private def box17503_12_gram1960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1958_right.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a298a285a943438182a084908295a285905282a095a88295a2859285a943a25182a0215095a893a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1960_run0 : Option (Grid 11) := box17503_12_gram1960_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1960_run0_eq : (box17503_12_gram1958_right.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a298a285a943438182a084908295a285905282a095a88295a2859285a943a25182a0215095a893a851a850a8a94384a140a1a381a081)) = box17503_12_gram1960_run0 := by decide +kernel

private def box17503_12_gram1960_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1960_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a298a285a943438182a084908295a285905282a095a88295a2859285a943a25182a0215095a8))).map Grid.toRows)
private def box17503_12_gram1960_run8 : Option (Grid 11) := box17503_12_gram1960_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1960_run8_eq : (box17503_12_gram1960_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a298a285a943438182a084908295a285905282a095a88295a2859285a943a25182a0215095a8)) = box17503_12_gram1960_run8 := by decide +kernel

private def box17503_12_gram1960_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1960_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a298a285a943438182a084908295a285905282a095a8))).map Grid.toRows)
private def box17503_12_gram1960_run16 : Option (Grid 11) := box17503_12_gram1960_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1960_run16_eq : (box17503_12_gram1960_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a298a285a943438182a084908295a285905282a095a8)) = box17503_12_gram1960_run16 := by decide +kernel

private def box17503_12_gram1960_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1960_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a298a285a943))).map Grid.toRows)
private def box17503_12_gram1960_run24 : Option (Grid 11) := box17503_12_gram1960_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1960_run24_eq : (box17503_12_gram1960_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a298a285a943)) = box17503_12_gram1960_run24 := by decide +kernel

private theorem box17503_12_gram1960_run : box17503_12_gram1958_right.bind (run row17503Orientation.signs 32 0x312032a921a993a891a8a298a285a943438182a084908295a285905282a095a88295a2859285a943a25182a0215095a893a851a850a8a94384a140a1a381a081) = box17503_12_gram1960_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x312032a921a993a891a8a298a285a943438182a084908295a285905282a095a88295a2859285a943a25182a0215095a893a851a850a8a94384a140a1a381a081 box17503_12_gram1960_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x312032a921a993a891a8a298a285a943438182a084908295a285905282a095a88295a2859285a943a25182a0215095a8 box17503_12_gram1960_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x312032a921a993a891a8a298a285a943438182a084908295a285905282a095a8 box17503_12_gram1960_run16_eq (box17503_12_gram1960_run24_eq)))

def box17503_12_gram1960 : Tree 11 := .close 32 0x312032a921a993a891a8a298a285a943438182a084908295a285905282a095a88295a2859285a943a25182a0215095a893a851a850a8a94384a140a1a381a081
private theorem box17503_12_gram1960_checked : box17503_12_gram1960.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1958_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1960_run (by decide +kernel)

def box17503_12_gram1958 : Tree 11 := .split 37 0xa2858295928582a0a2858295928582a095a8a28582959285a94382a095a893a8a25151a4a94354a193a851a4a943954354a1438193a853a851a8a94384a1a38193814381a08150818031 8 10 (-56893837345843) box17503_12_gram1959 box17503_12_gram1960
private theorem box17503_12_gram1958_checked : box17503_12_gram1958.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1956_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1958_run box17503_12_gram1958_left_eq box17503_12_gram1958_right_eq box17503_12_gram1959_checked box17503_12_gram1960_checked

def box17503_12_gram1956 : Tree 11 := .split 14 0x90319381a25191a451a454a184a1a94184a591a451a454a191a851a8 1 8 (163608991697155) box17503_12_gram1957 box17503_12_gram1958
private theorem box17503_12_gram1956_checked : box17503_12_gram1956.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1950_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1956_run box17503_12_gram1956_left_eq box17503_12_gram1956_right_eq box17503_12_gram1957_checked box17503_12_gram1958_checked

def box17503_12_gram1950 : Tree 11 := .split 1 0x51a4 8 10 (-63107408756384) box17503_12_gram1951 box17503_12_gram1956
private theorem box17503_12_gram1950_checked : box17503_12_gram1950.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1949_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1950_run box17503_12_gram1950_left_eq box17503_12_gram1950_right_eq box17503_12_gram1951_checked box17503_12_gram1956_checked

private def box17503_12_gram1961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1949_right.bind (run row17503Orientation.signs 8 0x91a451a454a19381519851a484a140a1a081a371a031))).map Grid.toRows)
private def box17503_12_gram1961_run0 : Option (Grid 11) := box17503_12_gram1961_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1961_run0_eq : (box17503_12_gram1949_right.bind (run row17503Orientation.signs 8 0x91a451a454a19381519851a484a140a1a081a371a031)) = box17503_12_gram1961_run0 := by decide +kernel

private def box17503_12_gram1961_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1961_run0.bind (run row17503Orientation.signs 3 0x91a451a454a1))).map Grid.toRows)
private def box17503_12_gram1961_run8 : Option (Grid 11) := box17503_12_gram1961_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1961_run8_eq : (box17503_12_gram1961_run0.bind (run row17503Orientation.signs 3 0x91a451a454a1)) = box17503_12_gram1961_run8 := by decide +kernel

private theorem box17503_12_gram1961_run : box17503_12_gram1949_right.bind (run row17503Orientation.signs 11 0x91a451a454a19381519851a484a140a1a081a371a031) = box17503_12_gram1961_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x91a451a454a19381519851a484a140a1a081a371a031 box17503_12_gram1961_run0_eq (box17503_12_gram1961_run8_eq)

private def box17503_12_gram1961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1961_run8 0 0 8 10 (-63107408756384) false).map Grid.toRows)
private def box17503_12_gram1961_left : Option (Grid 11) := box17503_12_gram1961_leftRows.map Grid.ofRows
private theorem box17503_12_gram1961_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1961_run8 0 0 8 10 (-63107408756384) false = box17503_12_gram1961_left := by decide +kernel

private def box17503_12_gram1961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1961_run8 0 0 8 10 (-63107408756384) true).map Grid.toRows)
private def box17503_12_gram1961_right : Option (Grid 11) := box17503_12_gram1961_rightRows.map Grid.ofRows
private theorem box17503_12_gram1961_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1961_run8 0 0 8 10 (-63107408756384) true = box17503_12_gram1961_right := by decide +kernel

private def box17503_12_gram1962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1961_left.bind (run row17503Orientation.signs 8 0x954354a1849193814381903153a891a851a891a487a184a150a140a1a981a381a081))).map Grid.toRows)
private def box17503_12_gram1962_run0 : Option (Grid 11) := box17503_12_gram1962_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1962_run0_eq : (box17503_12_gram1961_left.bind (run row17503Orientation.signs 8 0x954354a1849193814381903153a891a851a891a487a184a150a140a1a981a381a081)) = box17503_12_gram1962_run0 := by decide +kernel

private def box17503_12_gram1962_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1962_run0.bind (run row17503Orientation.signs 8 0x954354a1849193814381903153a891a851a8))).map Grid.toRows)
private def box17503_12_gram1962_run8 : Option (Grid 11) := box17503_12_gram1962_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1962_run8_eq : (box17503_12_gram1962_run0.bind (run row17503Orientation.signs 8 0x954354a1849193814381903153a891a851a8)) = box17503_12_gram1962_run8 := by decide +kernel

private def box17503_12_gram1962_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1962_run8.bind (run row17503Orientation.signs 1 0x9543))).map Grid.toRows)
private def box17503_12_gram1962_run16 : Option (Grid 11) := box17503_12_gram1962_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1962_run16_eq : (box17503_12_gram1962_run8.bind (run row17503Orientation.signs 1 0x9543)) = box17503_12_gram1962_run16 := by decide +kernel

private theorem box17503_12_gram1962_run : box17503_12_gram1961_left.bind (run row17503Orientation.signs 17 0x954354a1849193814381903153a891a851a891a487a184a150a140a1a981a381a081) = box17503_12_gram1962_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x954354a1849193814381903153a891a851a891a487a184a150a140a1a981a381a081 box17503_12_gram1962_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x954354a1849193814381903153a891a851a8 box17503_12_gram1962_run8_eq (box17503_12_gram1962_run16_eq))

private def box17503_12_gram1962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1962_run16 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1962_left : Option (Grid 11) := box17503_12_gram1962_leftRows.map Grid.ofRows
private theorem box17503_12_gram1962_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1962_run16 0 0 1 8 (163608991697155) false = box17503_12_gram1962_left := by decide +kernel

private def box17503_12_gram1962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1962_run16 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1962_right : Option (Grid 11) := box17503_12_gram1962_rightRows.map Grid.ofRows
private theorem box17503_12_gram1962_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1962_run16 0 0 1 8 (163608991697155) true = box17503_12_gram1962_right := by decide +kernel

private def box17503_12_gram1963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1962_left.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a941a241918021808240213032a850984296829591a4a94392439052a251425164803240213095a893a842963295a9439243438190818671425195a893a8429651a4619492a3a94384a154a14381a251648021506120321064a993a891a451a484a37183a94360524381215093a853a851a890a850a886a787a384a3a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_12_gram1963_run0 : Option (Grid 11) := box17503_12_gram1963_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1963_run0_eq : (box17503_12_gram1962_left.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a941a241918021808240213032a850984296829591a4a94392439052a251425164803240213095a893a842963295a9439243438190818671425195a893a8429651a4619492a3a94384a154a14381a251648021506120321064a993a891a451a484a37183a94360524381215093a853a851a890a850a886a787a384a3a94384a1a3814381a0818031)) = box17503_12_gram1963_run0 := by decide +kernel

private def box17503_12_gram1963_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1963_run0.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a941a241918021808240213032a850984296829591a4a94392439052a251425164803240213095a893a842963295a9439243438190818671425195a893a8429651a4619492a3a94384a154a14381a251648021506120321064a993a891a451a484a37183a94360524381215093a853a851a890a850a886a7))).map Grid.toRows)
private def box17503_12_gram1963_run8 : Option (Grid 11) := box17503_12_gram1963_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1963_run8_eq : (box17503_12_gram1963_run0.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a941a241918021808240213032a850984296829591a4a94392439052a251425164803240213095a893a842963295a9439243438190818671425195a893a8429651a4619492a3a94384a154a14381a251648021506120321064a993a891a451a484a37183a94360524381215093a853a851a890a850a886a7)) = box17503_12_gram1963_run8 := by decide +kernel

private def box17503_12_gram1963_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1963_run8.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a941a241918021808240213032a850984296829591a4a94392439052a251425164803240213095a893a842963295a9439243438190818671425195a893a8429651a4619492a3a94384a154a14381a251648021506120321064a993a891a451a484a37183a9436052))).map Grid.toRows)
private def box17503_12_gram1963_run16 : Option (Grid 11) := box17503_12_gram1963_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1963_run16_eq : (box17503_12_gram1963_run8.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a941a241918021808240213032a850984296829591a4a94392439052a251425164803240213095a893a842963295a9439243438190818671425195a893a8429651a4619492a3a94384a154a14381a251648021506120321064a993a891a451a484a37183a9436052)) = box17503_12_gram1963_run16 := by decide +kernel

private def box17503_12_gram1963_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1963_run16.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a941a241918021808240213032a850984296829591a4a94392439052a251425164803240213095a893a842963295a9439243438190818671425195a893a8429651a4619492a3a94384a154a14381a2516480215061203210))).map Grid.toRows)
private def box17503_12_gram1963_run24 : Option (Grid 11) := box17503_12_gram1963_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1963_run24_eq : (box17503_12_gram1963_run16.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a941a241918021808240213032a850984296829591a4a94392439052a251425164803240213095a893a842963295a9439243438190818671425195a893a8429651a4619492a3a94384a154a14381a2516480215061203210)) = box17503_12_gram1963_run24 := by decide +kernel

private def box17503_12_gram1963_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1963_run24.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a941a241918021808240213032a850984296829591a4a94392439052a251425164803240213095a893a842963295a9439243438190818671425195a893a8429651a4619492a3a943))).map Grid.toRows)
private def box17503_12_gram1963_run32 : Option (Grid 11) := box17503_12_gram1963_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1963_run32_eq : (box17503_12_gram1963_run24.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a941a241918021808240213032a850984296829591a4a94392439052a251425164803240213095a893a842963295a9439243438190818671425195a893a8429651a4619492a3a943)) = box17503_12_gram1963_run32 := by decide +kernel

private def box17503_12_gram1963_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1963_run32.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a941a241918021808240213032a850984296829591a4a94392439052a251425164803240213095a893a842963295a9439243438190818671))).map Grid.toRows)
private def box17503_12_gram1963_run40 : Option (Grid 11) := box17503_12_gram1963_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1963_run40_eq : (box17503_12_gram1963_run32.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a941a241918021808240213032a850984296829591a4a94392439052a251425164803240213095a893a842963295a9439243438190818671)) = box17503_12_gram1963_run40 := by decide +kernel

private def box17503_12_gram1963_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1963_run40.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a941a241918021808240213032a850984296829591a4a94392439052a251425164803240213095a8))).map Grid.toRows)
private def box17503_12_gram1963_run48 : Option (Grid 11) := box17503_12_gram1963_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1963_run48_eq : (box17503_12_gram1963_run40.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a941a241918021808240213032a850984296829591a4a94392439052a251425164803240213095a8)) = box17503_12_gram1963_run48 := by decide +kernel

private def box17503_12_gram1963_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1963_run48.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a941a241918021808240213032a850984296829591a4a943))).map Grid.toRows)
private def box17503_12_gram1963_run56 : Option (Grid 11) := box17503_12_gram1963_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1963_run56_eq : (box17503_12_gram1963_run48.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a941a241918021808240213032a850984296829591a4a943)) = box17503_12_gram1963_run56 := by decide +kernel

private def box17503_12_gram1963_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1963_run56.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a941a24191802180))).map Grid.toRows)
private def box17503_12_gram1963_run64 : Option (Grid 11) := box17503_12_gram1963_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1963_run64_eq : (box17503_12_gram1963_run56.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a941a24191802180)) = box17503_12_gram1963_run64 := by decide +kernel

private def box17503_12_gram1963_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1963_run64.bind (run row17503Orientation.signs 2 0x90525042))).map Grid.toRows)
private def box17503_12_gram1963_run72 : Option (Grid 11) := box17503_12_gram1963_run72Rows.map Grid.ofRows
private theorem box17503_12_gram1963_run72_eq : (box17503_12_gram1963_run64.bind (run row17503Orientation.signs 2 0x90525042)) = box17503_12_gram1963_run72 := by decide +kernel

private theorem box17503_12_gram1963_run : box17503_12_gram1962_left.bind (run row17503Orientation.signs 74 0x9052504254a192a19081a251a941a241918021808240213032a850984296829591a4a94392439052a251425164803240213095a893a842963295a9439243438190818671425195a893a8429651a4619492a3a94384a154a14381a251648021506120321064a993a891a451a484a37183a94360524381215093a853a851a890a850a886a787a384a3a94384a1a3814381a0818031) = box17503_12_gram1963_run72 :=
  run_from_eq row17503Orientation.signs 8 66 0x9052504254a192a19081a251a941a241918021808240213032a850984296829591a4a94392439052a251425164803240213095a893a842963295a9439243438190818671425195a893a8429651a4619492a3a94384a154a14381a251648021506120321064a993a891a451a484a37183a94360524381215093a853a851a890a850a886a787a384a3a94384a1a3814381a0818031 box17503_12_gram1963_run0_eq (run_from_eq row17503Orientation.signs 8 58 0x9052504254a192a19081a251a941a241918021808240213032a850984296829591a4a94392439052a251425164803240213095a893a842963295a9439243438190818671425195a893a8429651a4619492a3a94384a154a14381a251648021506120321064a993a891a451a484a37183a94360524381215093a853a851a890a850a886a7 box17503_12_gram1963_run8_eq (run_from_eq row17503Orientation.signs 8 50 0x9052504254a192a19081a251a941a241918021808240213032a850984296829591a4a94392439052a251425164803240213095a893a842963295a9439243438190818671425195a893a8429651a4619492a3a94384a154a14381a251648021506120321064a993a891a451a484a37183a9436052 box17503_12_gram1963_run16_eq (run_from_eq row17503Orientation.signs 8 42 0x9052504254a192a19081a251a941a241918021808240213032a850984296829591a4a94392439052a251425164803240213095a893a842963295a9439243438190818671425195a893a8429651a4619492a3a94384a154a14381a2516480215061203210 box17503_12_gram1963_run24_eq (run_from_eq row17503Orientation.signs 8 34 0x9052504254a192a19081a251a941a241918021808240213032a850984296829591a4a94392439052a251425164803240213095a893a842963295a9439243438190818671425195a893a8429651a4619492a3a943 box17503_12_gram1963_run32_eq (run_from_eq row17503Orientation.signs 8 26 0x9052504254a192a19081a251a941a241918021808240213032a850984296829591a4a94392439052a251425164803240213095a893a842963295a9439243438190818671 box17503_12_gram1963_run40_eq (run_from_eq row17503Orientation.signs 8 18 0x9052504254a192a19081a251a941a241918021808240213032a850984296829591a4a94392439052a251425164803240213095a8 box17503_12_gram1963_run48_eq (run_from_eq row17503Orientation.signs 8 10 0x9052504254a192a19081a251a941a241918021808240213032a850984296829591a4a943 box17503_12_gram1963_run56_eq (run_from_eq row17503Orientation.signs 8 2 0x9052504254a192a19081a251a941a24191802180 box17503_12_gram1963_run64_eq (box17503_12_gram1963_run72_eq)))))))))

def box17503_12_gram1963 : Tree 11 := .close 74 0x9052504254a192a19081a251a941a241918021808240213032a850984296829591a4a94392439052a251425164803240213095a893a842963295a9439243438190818671425195a893a8429651a4619492a3a94384a154a14381a251648021506120321064a993a891a451a484a37183a94360524381215093a853a851a890a850a886a787a384a3a94384a1a3814381a0818031
private theorem box17503_12_gram1963_checked : box17503_12_gram1963.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1962_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1963_run (by decide +kernel)

private def box17503_12_gram1964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1962_right.bind (run row17503Orientation.signs 8 0x428082404230842032a8429682954251648095a886a7a69784a354a392a3a943605293814351a251215097a853a891a851a850a891a451a487a3a94387a184a1a3814381a08184318031))).map Grid.toRows)
private def box17503_12_gram1964_run0 : Option (Grid 11) := box17503_12_gram1964_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1964_run0_eq : (box17503_12_gram1962_right.bind (run row17503Orientation.signs 8 0x428082404230842032a8429682954251648095a886a7a69784a354a392a3a943605293814351a251215097a853a891a851a850a891a451a487a3a94387a184a1a3814381a08184318031)) = box17503_12_gram1964_run0 := by decide +kernel

private def box17503_12_gram1964_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1964_run0.bind (run row17503Orientation.signs 8 0x428082404230842032a8429682954251648095a886a7a69784a354a392a3a943605293814351a251215097a853a891a851a850a891a451a487a3))).map Grid.toRows)
private def box17503_12_gram1964_run8 : Option (Grid 11) := box17503_12_gram1964_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1964_run8_eq : (box17503_12_gram1964_run0.bind (run row17503Orientation.signs 8 0x428082404230842032a8429682954251648095a886a7a69784a354a392a3a943605293814351a251215097a853a891a851a850a891a451a487a3)) = box17503_12_gram1964_run8 := by decide +kernel

private def box17503_12_gram1964_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1964_run8.bind (run row17503Orientation.signs 8 0x428082404230842032a8429682954251648095a886a7a69784a354a392a3a943605293814351a2512150))).map Grid.toRows)
private def box17503_12_gram1964_run16 : Option (Grid 11) := box17503_12_gram1964_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1964_run16_eq : (box17503_12_gram1964_run8.bind (run row17503Orientation.signs 8 0x428082404230842032a8429682954251648095a886a7a69784a354a392a3a943605293814351a2512150)) = box17503_12_gram1964_run16 := by decide +kernel

private def box17503_12_gram1964_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1964_run16.bind (run row17503Orientation.signs 8 0x428082404230842032a8429682954251648095a886a7a69784a3))).map Grid.toRows)
private def box17503_12_gram1964_run24 : Option (Grid 11) := box17503_12_gram1964_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1964_run24_eq : (box17503_12_gram1964_run16.bind (run row17503Orientation.signs 8 0x428082404230842032a8429682954251648095a886a7a69784a3)) = box17503_12_gram1964_run24 := by decide +kernel

private def box17503_12_gram1964_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1964_run24.bind (run row17503Orientation.signs 5 0x428082404230842032a8))).map Grid.toRows)
private def box17503_12_gram1964_run32 : Option (Grid 11) := box17503_12_gram1964_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1964_run32_eq : (box17503_12_gram1964_run24.bind (run row17503Orientation.signs 5 0x428082404230842032a8)) = box17503_12_gram1964_run32 := by decide +kernel

private theorem box17503_12_gram1964_run : box17503_12_gram1962_right.bind (run row17503Orientation.signs 37 0x428082404230842032a8429682954251648095a886a7a69784a354a392a3a943605293814351a251215097a853a891a851a850a891a451a487a3a94387a184a1a3814381a08184318031) = box17503_12_gram1964_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x428082404230842032a8429682954251648095a886a7a69784a354a392a3a943605293814351a251215097a853a891a851a850a891a451a487a3a94387a184a1a3814381a08184318031 box17503_12_gram1964_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x428082404230842032a8429682954251648095a886a7a69784a354a392a3a943605293814351a251215097a853a891a851a850a891a451a487a3 box17503_12_gram1964_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x428082404230842032a8429682954251648095a886a7a69784a354a392a3a943605293814351a2512150 box17503_12_gram1964_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x428082404230842032a8429682954251648095a886a7a69784a3 box17503_12_gram1964_run24_eq (box17503_12_gram1964_run32_eq))))

def box17503_12_gram1964 : Tree 11 := .close 37 0x428082404230842032a8429682954251648095a886a7a69784a354a392a3a943605293814351a251215097a853a891a851a850a891a451a487a3a94387a184a1a3814381a08184318031
private theorem box17503_12_gram1964_checked : box17503_12_gram1964.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1962_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1964_run (by decide +kernel)

def box17503_12_gram1962 : Tree 11 := .split 17 0x954354a1849193814381903153a891a851a891a487a184a150a140a1a981a381a081 1 8 (163608991697155) box17503_12_gram1963 box17503_12_gram1964
private theorem box17503_12_gram1962_checked : box17503_12_gram1962.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1961_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1962_run box17503_12_gram1962_left_eq box17503_12_gram1962_right_eq box17503_12_gram1963_checked box17503_12_gram1964_checked

private def box17503_12_gram1965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1961_right.bind (run row17503Orientation.signs 8 0x93a884a551a4504354a14381a941903184a591a451a454a1a94153a891a851a8))).map Grid.toRows)
private def box17503_12_gram1965_run0 : Option (Grid 11) := box17503_12_gram1965_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1965_run0_eq : (box17503_12_gram1961_right.bind (run row17503Orientation.signs 8 0x93a884a551a4504354a14381a941903184a591a451a454a1a94153a891a851a8)) = box17503_12_gram1965_run0 := by decide +kernel

private def box17503_12_gram1965_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1965_run0.bind (run row17503Orientation.signs 8 0x93a884a551a4504354a14381a9419031))).map Grid.toRows)
private def box17503_12_gram1965_run8 : Option (Grid 11) := box17503_12_gram1965_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1965_run8_eq : (box17503_12_gram1965_run0.bind (run row17503Orientation.signs 8 0x93a884a551a4504354a14381a9419031)) = box17503_12_gram1965_run8 := by decide +kernel

private theorem box17503_12_gram1965_run : box17503_12_gram1961_right.bind (run row17503Orientation.signs 16 0x93a884a551a4504354a14381a941903184a591a451a454a1a94153a891a851a8) = box17503_12_gram1965_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x93a884a551a4504354a14381a941903184a591a451a454a1a94153a891a851a8 box17503_12_gram1965_run0_eq (box17503_12_gram1965_run8_eq)

private def box17503_12_gram1965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1965_run8 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1965_left : Option (Grid 11) := box17503_12_gram1965_leftRows.map Grid.ofRows
private theorem box17503_12_gram1965_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1965_run8 0 0 1 8 (163608991697155) false = box17503_12_gram1965_left := by decide +kernel

private def box17503_12_gram1965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1965_run8 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1965_right : Option (Grid 11) := box17503_12_gram1965_rightRows.map Grid.ofRows
private theorem box17503_12_gram1965_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1965_run8 0 0 1 8 (163608991697155) true = box17503_12_gram1965_right := by decide +kernel

private def box17503_12_gram1966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1965_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2802180213032a8a0988295a2859285a943905282a095a893a8a285928591a4a943438182a084908295a285905282a095a88295a2859285a94382a095a893a8a9434381a251215093a851a850a8a943954384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_12_gram1966_run0 : Option (Grid 11) := box17503_12_gram1966_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1966_run0_eq : (box17503_12_gram1965_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2802180213032a8a0988295a2859285a943905282a095a893a8a285928591a4a943438182a084908295a285905282a095a88295a2859285a94382a095a893a8a9434381a251215093a851a850a8a943954384a140a1a3814381a0818031)) = box17503_12_gram1966_run0 := by decide +kernel

private def box17503_12_gram1966_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1966_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2802180213032a8a0988295a2859285a943905282a095a893a8a285928591a4a943438182a084908295a285905282a095a88295a2859285a94382a095a893a8a9434381a251215093a851a850a8))).map Grid.toRows)
private def box17503_12_gram1966_run8 : Option (Grid 11) := box17503_12_gram1966_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1966_run8_eq : (box17503_12_gram1966_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2802180213032a8a0988295a2859285a943905282a095a893a8a285928591a4a943438182a084908295a285905282a095a88295a2859285a94382a095a893a8a9434381a251215093a851a850a8)) = box17503_12_gram1966_run8 := by decide +kernel

private def box17503_12_gram1966_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1966_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2802180213032a8a0988295a2859285a943905282a095a893a8a285928591a4a943438182a084908295a285905282a095a88295a2859285a94382a095a8))).map Grid.toRows)
private def box17503_12_gram1966_run16 : Option (Grid 11) := box17503_12_gram1966_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1966_run16_eq : (box17503_12_gram1966_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2802180213032a8a0988295a2859285a943905282a095a893a8a285928591a4a943438182a084908295a285905282a095a88295a2859285a94382a095a8)) = box17503_12_gram1966_run16 := by decide +kernel

private def box17503_12_gram1966_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1966_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2802180213032a8a0988295a2859285a943905282a095a893a8a285928591a4a943438182a084908295a2859052))).map Grid.toRows)
private def box17503_12_gram1966_run24 : Option (Grid 11) := box17503_12_gram1966_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1966_run24_eq : (box17503_12_gram1966_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2802180213032a8a0988295a2859285a943905282a095a893a8a285928591a4a943438182a084908295a2859052)) = box17503_12_gram1966_run24 := by decide +kernel

private def box17503_12_gram1966_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1966_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2802180213032a8a0988295a2859285a943905282a095a893a8a2859285))).map Grid.toRows)
private def box17503_12_gram1966_run32 : Option (Grid 11) := box17503_12_gram1966_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1966_run32_eq : (box17503_12_gram1966_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2802180213032a8a0988295a2859285a943905282a095a893a8a2859285)) = box17503_12_gram1966_run32 := by decide +kernel

private def box17503_12_gram1966_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1966_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2802180213032a8a0988295a285))).map Grid.toRows)
private def box17503_12_gram1966_run40 : Option (Grid 11) := box17503_12_gram1966_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1966_run40_eq : (box17503_12_gram1966_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2802180213032a8a0988295a285)) = box17503_12_gram1966_run40 := by decide +kernel

private def box17503_12_gram1966_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1966_run40.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_12_gram1966_run48 : Option (Grid 11) := box17503_12_gram1966_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1966_run48_eq : (box17503_12_gram1966_run40.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_12_gram1966_run48 := by decide +kernel

private theorem box17503_12_gram1966_run : box17503_12_gram1965_left.bind (run row17503Orientation.signs 51 0x321032a921a993a8a2802180213032a8a0988295a2859285a943905282a095a893a8a285928591a4a943438182a084908295a285905282a095a88295a2859285a94382a095a893a8a9434381a251215093a851a850a8a943954384a140a1a3814381a0818031) = box17503_12_gram1966_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x321032a921a993a8a2802180213032a8a0988295a2859285a943905282a095a893a8a285928591a4a943438182a084908295a285905282a095a88295a2859285a94382a095a893a8a9434381a251215093a851a850a8a943954384a140a1a3814381a0818031 box17503_12_gram1966_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x321032a921a993a8a2802180213032a8a0988295a2859285a943905282a095a893a8a285928591a4a943438182a084908295a285905282a095a88295a2859285a94382a095a893a8a9434381a251215093a851a850a8 box17503_12_gram1966_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x321032a921a993a8a2802180213032a8a0988295a2859285a943905282a095a893a8a285928591a4a943438182a084908295a285905282a095a88295a2859285a94382a095a8 box17503_12_gram1966_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a921a993a8a2802180213032a8a0988295a2859285a943905282a095a893a8a285928591a4a943438182a084908295a2859052 box17503_12_gram1966_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a921a993a8a2802180213032a8a0988295a2859285a943905282a095a893a8a2859285 box17503_12_gram1966_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a993a8a2802180213032a8a0988295a285 box17503_12_gram1966_run40_eq (box17503_12_gram1966_run48_eq))))))

def box17503_12_gram1966 : Tree 11 := .close 51 0x321032a921a993a8a2802180213032a8a0988295a2859285a943905282a095a893a8a285928591a4a943438182a084908295a285905282a095a88295a2859285a94382a095a893a8a9434381a251215093a851a850a8a943954384a140a1a3814381a0818031
private theorem box17503_12_gram1966_checked : box17503_12_gram1966.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1965_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1966_run (by decide +kernel)

private def box17503_12_gram1967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1965_right.bind (run row17503Orientation.signs 8 0x21a4a293429392717261a251425121306120321093a832a8429682a582959271a25172512130321064a997a895a832a882a5829591a4619492a3a9434381a251215064a995a893a884a551a4a943605275a154a1438193a851a850a884a37183a943954387a184a1a3814381a0818031))).map Grid.toRows)
private def box17503_12_gram1967_run0 : Option (Grid 11) := box17503_12_gram1967_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1967_run0_eq : (box17503_12_gram1965_right.bind (run row17503Orientation.signs 8 0x21a4a293429392717261a251425121306120321093a832a8429682a582959271a25172512130321064a997a895a832a882a5829591a4619492a3a9434381a251215064a995a893a884a551a4a943605275a154a1438193a851a850a884a37183a943954387a184a1a3814381a0818031)) = box17503_12_gram1967_run0 := by decide +kernel

private def box17503_12_gram1967_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1967_run0.bind (run row17503Orientation.signs 8 0x21a4a293429392717261a251425121306120321093a832a8429682a582959271a25172512130321064a997a895a832a882a5829591a4619492a3a9434381a251215064a995a893a884a551a4a943605275a154a1438193a851a850a884a37183))).map Grid.toRows)
private def box17503_12_gram1967_run8 : Option (Grid 11) := box17503_12_gram1967_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1967_run8_eq : (box17503_12_gram1967_run0.bind (run row17503Orientation.signs 8 0x21a4a293429392717261a251425121306120321093a832a8429682a582959271a25172512130321064a997a895a832a882a5829591a4619492a3a9434381a251215064a995a893a884a551a4a943605275a154a1438193a851a850a884a37183)) = box17503_12_gram1967_run8 := by decide +kernel

private def box17503_12_gram1967_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1967_run8.bind (run row17503Orientation.signs 8 0x21a4a293429392717261a251425121306120321093a832a8429682a582959271a25172512130321064a997a895a832a882a5829591a4619492a3a9434381a251215064a995a893a884a551a4a9436052))).map Grid.toRows)
private def box17503_12_gram1967_run16 : Option (Grid 11) := box17503_12_gram1967_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1967_run16_eq : (box17503_12_gram1967_run8.bind (run row17503Orientation.signs 8 0x21a4a293429392717261a251425121306120321093a832a8429682a582959271a25172512130321064a997a895a832a882a5829591a4619492a3a9434381a251215064a995a893a884a551a4a9436052)) = box17503_12_gram1967_run16 := by decide +kernel

private def box17503_12_gram1967_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1967_run16.bind (run row17503Orientation.signs 8 0x21a4a293429392717261a251425121306120321093a832a8429682a582959271a25172512130321064a997a895a832a882a5829591a4619492a3a9434381a251))).map Grid.toRows)
private def box17503_12_gram1967_run24 : Option (Grid 11) := box17503_12_gram1967_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1967_run24_eq : (box17503_12_gram1967_run16.bind (run row17503Orientation.signs 8 0x21a4a293429392717261a251425121306120321093a832a8429682a582959271a25172512130321064a997a895a832a882a5829591a4619492a3a9434381a251)) = box17503_12_gram1967_run24 := by decide +kernel

private def box17503_12_gram1967_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1967_run24.bind (run row17503Orientation.signs 8 0x21a4a293429392717261a251425121306120321093a832a8429682a582959271a25172512130321064a997a895a832a8))).map Grid.toRows)
private def box17503_12_gram1967_run32 : Option (Grid 11) := box17503_12_gram1967_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1967_run32_eq : (box17503_12_gram1967_run24.bind (run row17503Orientation.signs 8 0x21a4a293429392717261a251425121306120321093a832a8429682a582959271a25172512130321064a997a895a832a8)) = box17503_12_gram1967_run32 := by decide +kernel

private def box17503_12_gram1967_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1967_run32.bind (run row17503Orientation.signs 8 0x21a4a293429392717261a251425121306120321093a832a8429682a582959271))).map Grid.toRows)
private def box17503_12_gram1967_run40 : Option (Grid 11) := box17503_12_gram1967_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1967_run40_eq : (box17503_12_gram1967_run32.bind (run row17503Orientation.signs 8 0x21a4a293429392717261a251425121306120321093a832a8429682a582959271)) = box17503_12_gram1967_run40 := by decide +kernel

private def box17503_12_gram1967_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1967_run40.bind (run row17503Orientation.signs 8 0x21a4a293429392717261a25142512130))).map Grid.toRows)
private def box17503_12_gram1967_run48 : Option (Grid 11) := box17503_12_gram1967_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1967_run48_eq : (box17503_12_gram1967_run40.bind (run row17503Orientation.signs 8 0x21a4a293429392717261a25142512130)) = box17503_12_gram1967_run48 := by decide +kernel

private theorem box17503_12_gram1967_run : box17503_12_gram1965_right.bind (run row17503Orientation.signs 56 0x21a4a293429392717261a251425121306120321093a832a8429682a582959271a25172512130321064a997a895a832a882a5829591a4619492a3a9434381a251215064a995a893a884a551a4a943605275a154a1438193a851a850a884a37183a943954387a184a1a3814381a0818031) = box17503_12_gram1967_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x21a4a293429392717261a251425121306120321093a832a8429682a582959271a25172512130321064a997a895a832a882a5829591a4619492a3a9434381a251215064a995a893a884a551a4a943605275a154a1438193a851a850a884a37183a943954387a184a1a3814381a0818031 box17503_12_gram1967_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x21a4a293429392717261a251425121306120321093a832a8429682a582959271a25172512130321064a997a895a832a882a5829591a4619492a3a9434381a251215064a995a893a884a551a4a943605275a154a1438193a851a850a884a37183 box17503_12_gram1967_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x21a4a293429392717261a251425121306120321093a832a8429682a582959271a25172512130321064a997a895a832a882a5829591a4619492a3a9434381a251215064a995a893a884a551a4a9436052 box17503_12_gram1967_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x21a4a293429392717261a251425121306120321093a832a8429682a582959271a25172512130321064a997a895a832a882a5829591a4619492a3a9434381a251 box17503_12_gram1967_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x21a4a293429392717261a251425121306120321093a832a8429682a582959271a25172512130321064a997a895a832a8 box17503_12_gram1967_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x21a4a293429392717261a251425121306120321093a832a8429682a582959271 box17503_12_gram1967_run40_eq (box17503_12_gram1967_run48_eq))))))

def box17503_12_gram1967 : Tree 11 := .close 56 0x21a4a293429392717261a251425121306120321093a832a8429682a582959271a25172512130321064a997a895a832a882a5829591a4619492a3a9434381a251215064a995a893a884a551a4a943605275a154a1438193a851a850a884a37183a943954387a184a1a3814381a0818031
private theorem box17503_12_gram1967_checked : box17503_12_gram1967.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1965_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1967_run (by decide +kernel)

def box17503_12_gram1965 : Tree 11 := .split 16 0x93a884a551a4504354a14381a941903184a591a451a454a1a94153a891a851a8 1 8 (163608991697155) box17503_12_gram1966 box17503_12_gram1967
private theorem box17503_12_gram1965_checked : box17503_12_gram1965.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1961_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1965_run box17503_12_gram1965_left_eq box17503_12_gram1965_right_eq box17503_12_gram1966_checked box17503_12_gram1967_checked

def box17503_12_gram1961 : Tree 11 := .split 11 0x91a451a454a19381519851a484a140a1a081a371a031 8 10 (-63107408756384) box17503_12_gram1962 box17503_12_gram1965
private theorem box17503_12_gram1961_checked : box17503_12_gram1961.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1949_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1961_run box17503_12_gram1961_left_eq box17503_12_gram1961_right_eq box17503_12_gram1962_checked box17503_12_gram1965_checked

def box17503_12_gram1949 : Tree 11 := .split 1 0x8031 1 10 (162524551325042) box17503_12_gram1950 box17503_12_gram1961
theorem box17503_12_gram1949_checked : box17503_12_gram1949.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1948_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1949_run box17503_12_gram1949_left_eq box17503_12_gram1949_right_eq box17503_12_gram1950_checked box17503_12_gram1961_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
