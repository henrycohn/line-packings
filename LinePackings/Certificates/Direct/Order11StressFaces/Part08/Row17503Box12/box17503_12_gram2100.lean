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
private def box17503_12_gram2100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2076_right.bind (run row17503Orientation.signs 2 0x938191a8))).map Grid.toRows)
private def box17503_12_gram2100_run0 : Option (Grid 11) := box17503_12_gram2100_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2100_run0_eq : (box17503_12_gram2076_right.bind (run row17503Orientation.signs 2 0x938191a8)) = box17503_12_gram2100_run0 := by decide +kernel

private theorem box17503_12_gram2100_run : box17503_12_gram2076_right.bind (run row17503Orientation.signs 2 0x938191a8) = box17503_12_gram2100_run0 :=
  box17503_12_gram2100_run0_eq

private def box17503_12_gram2100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2100_run0 0 0 1 10 (162524551325042) false).map Grid.toRows)
private def box17503_12_gram2100_left : Option (Grid 11) := box17503_12_gram2100_leftRows.map Grid.ofRows
private theorem box17503_12_gram2100_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2100_run0 0 0 1 10 (162524551325042) false = box17503_12_gram2100_left := by decide +kernel

private def box17503_12_gram2100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2100_run0 0 0 1 10 (162524551325042) true).map Grid.toRows)
private def box17503_12_gram2100_right : Option (Grid 11) := box17503_12_gram2100_rightRows.map Grid.ofRows
private theorem box17503_12_gram2100_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2100_run0 0 0 1 10 (162524551325042) true = box17503_12_gram2100_right := by decide +kernel

private theorem box17503_12_gram2101_run : box17503_12_gram2100_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram2100_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram2100_left

private def box17503_12_gram2101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2100_left 0 0 8 10 (-38253123114219) false).map Grid.toRows)
private def box17503_12_gram2101_left : Option (Grid 11) := box17503_12_gram2101_leftRows.map Grid.ofRows
private theorem box17503_12_gram2101_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2100_left 0 0 8 10 (-38253123114219) false = box17503_12_gram2101_left := by decide +kernel

private def box17503_12_gram2101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2100_left 0 0 8 10 (-38253123114219) true).map Grid.toRows)
private def box17503_12_gram2101_right : Option (Grid 11) := box17503_12_gram2101_rightRows.map Grid.ofRows
private theorem box17503_12_gram2101_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2100_left 0 0 8 10 (-38253123114219) true = box17503_12_gram2101_right := by decide +kernel

private def box17503_12_gram2102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2101_left.bind (run row17503Orientation.signs 8 0x503193a884a551a454a151a454a1a94153a891a451a491a851a884a1))).map Grid.toRows)
private def box17503_12_gram2102_run0 : Option (Grid 11) := box17503_12_gram2102_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2102_run0_eq : (box17503_12_gram2101_left.bind (run row17503Orientation.signs 8 0x503193a884a551a454a151a454a1a94153a891a451a491a851a884a1)) = box17503_12_gram2102_run0 := by decide +kernel

private def box17503_12_gram2102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2102_run0.bind (run row17503Orientation.signs 6 0x503193a884a551a454a151a4))).map Grid.toRows)
private def box17503_12_gram2102_run8 : Option (Grid 11) := box17503_12_gram2102_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2102_run8_eq : (box17503_12_gram2102_run0.bind (run row17503Orientation.signs 6 0x503193a884a551a454a151a4)) = box17503_12_gram2102_run8 := by decide +kernel

private theorem box17503_12_gram2102_run : box17503_12_gram2101_left.bind (run row17503Orientation.signs 14 0x503193a884a551a454a151a454a1a94153a891a451a491a851a884a1) = box17503_12_gram2102_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x503193a884a551a454a151a454a1a94153a891a451a491a851a884a1 box17503_12_gram2102_run0_eq (box17503_12_gram2102_run8_eq)

private def box17503_12_gram2102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2102_run8 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram2102_left : Option (Grid 11) := box17503_12_gram2102_leftRows.map Grid.ofRows
private theorem box17503_12_gram2102_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2102_run8 0 0 1 8 (187740317091245) false = box17503_12_gram2102_left := by decide +kernel

private def box17503_12_gram2102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2102_run8 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram2102_right : Option (Grid 11) := box17503_12_gram2102_rightRows.map Grid.ofRows
private theorem box17503_12_gram2102_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2102_run8 0 0 1 8 (187740317091245) true = box17503_12_gram2102_right := by decide +kernel

private def box17503_12_gram2103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2102_left.bind (run row17503Orientation.signs 8 0xa2858295928551a4903195a893a882a5a94393a8a94354a14381a25151a8954384a1a381438150818031))).map Grid.toRows)
private def box17503_12_gram2103_run0 : Option (Grid 11) := box17503_12_gram2103_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2103_run0_eq : (box17503_12_gram2102_left.bind (run row17503Orientation.signs 8 0xa2858295928551a4903195a893a882a5a94393a8a94354a14381a25151a8954384a1a381438150818031)) = box17503_12_gram2103_run0 := by decide +kernel

private def box17503_12_gram2103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2103_run0.bind (run row17503Orientation.signs 8 0xa2858295928551a4903195a893a882a5a94393a8a94354a14381))).map Grid.toRows)
private def box17503_12_gram2103_run8 : Option (Grid 11) := box17503_12_gram2103_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2103_run8_eq : (box17503_12_gram2103_run0.bind (run row17503Orientation.signs 8 0xa2858295928551a4903195a893a882a5a94393a8a94354a14381)) = box17503_12_gram2103_run8 := by decide +kernel

private def box17503_12_gram2103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2103_run8.bind (run row17503Orientation.signs 5 0xa2858295928551a49031))).map Grid.toRows)
private def box17503_12_gram2103_run16 : Option (Grid 11) := box17503_12_gram2103_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2103_run16_eq : (box17503_12_gram2103_run8.bind (run row17503Orientation.signs 5 0xa2858295928551a49031)) = box17503_12_gram2103_run16 := by decide +kernel

private theorem box17503_12_gram2103_run : box17503_12_gram2102_left.bind (run row17503Orientation.signs 21 0xa2858295928551a4903195a893a882a5a94393a8a94354a14381a25151a8954384a1a381438150818031) = box17503_12_gram2103_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa2858295928551a4903195a893a882a5a94393a8a94354a14381a25151a8954384a1a381438150818031 box17503_12_gram2103_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa2858295928551a4903195a893a882a5a94393a8a94354a14381 box17503_12_gram2103_run8_eq (box17503_12_gram2103_run16_eq))

private def box17503_12_gram2103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2103_run16 0 0 1 10 (156310979914501) false).map Grid.toRows)
private def box17503_12_gram2103_left : Option (Grid 11) := box17503_12_gram2103_leftRows.map Grid.ofRows
private theorem box17503_12_gram2103_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2103_run16 0 0 1 10 (156310979914501) false = box17503_12_gram2103_left := by decide +kernel

private def box17503_12_gram2103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2103_run16 0 0 1 10 (156310979914501) true).map Grid.toRows)
private def box17503_12_gram2103_right : Option (Grid 11) := box17503_12_gram2103_rightRows.map Grid.ofRows
private theorem box17503_12_gram2103_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2103_run16 0 0 1 10 (156310979914501) true = box17503_12_gram2103_right := by decide +kernel

private def box17503_12_gram2104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2103_left.bind (run row17503Orientation.signs 8 0x205442935043509292a150a14381a2514251a04121a084909180321093a8a09840984296a28591a4a943904390524381a2518490215064a995a893a8509882959285a9435043905254a1438182a0849095a893a8928551a4a9435043905254a14381a251503182a0215095a893a853a892a851a850a882a551a4a94384a154a140a1a381a081a251))).map Grid.toRows)
private def box17503_12_gram2104_run0 : Option (Grid 11) := box17503_12_gram2104_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2104_run0_eq : (box17503_12_gram2103_left.bind (run row17503Orientation.signs 8 0x205442935043509292a150a14381a2514251a04121a084909180321093a8a09840984296a28591a4a943904390524381a2518490215064a995a893a8509882959285a9435043905254a1438182a0849095a893a8928551a4a9435043905254a14381a251503182a0215095a893a853a892a851a850a882a551a4a94384a154a140a1a381a081a251)) = box17503_12_gram2104_run0 := by decide +kernel

private def box17503_12_gram2104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2104_run0.bind (run row17503Orientation.signs 8 0x205442935043509292a150a14381a2514251a04121a084909180321093a8a09840984296a28591a4a943904390524381a2518490215064a995a893a8509882959285a9435043905254a1438182a0849095a893a8928551a4a9435043905254a14381a251503182a0215095a893a853a892a851a850a882a5))).map Grid.toRows)
private def box17503_12_gram2104_run8 : Option (Grid 11) := box17503_12_gram2104_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2104_run8_eq : (box17503_12_gram2104_run0.bind (run row17503Orientation.signs 8 0x205442935043509292a150a14381a2514251a04121a084909180321093a8a09840984296a28591a4a943904390524381a2518490215064a995a893a8509882959285a9435043905254a1438182a0849095a893a8928551a4a9435043905254a14381a251503182a0215095a893a853a892a851a850a882a5)) = box17503_12_gram2104_run8 := by decide +kernel

private def box17503_12_gram2104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2104_run8.bind (run row17503Orientation.signs 8 0x205442935043509292a150a14381a2514251a04121a084909180321093a8a09840984296a28591a4a943904390524381a2518490215064a995a893a8509882959285a9435043905254a1438182a0849095a893a8928551a4a9435043905254a14381a251503182a0))).map Grid.toRows)
private def box17503_12_gram2104_run16 : Option (Grid 11) := box17503_12_gram2104_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2104_run16_eq : (box17503_12_gram2104_run8.bind (run row17503Orientation.signs 8 0x205442935043509292a150a14381a2514251a04121a084909180321093a8a09840984296a28591a4a943904390524381a2518490215064a995a893a8509882959285a9435043905254a1438182a0849095a893a8928551a4a9435043905254a14381a251503182a0)) = box17503_12_gram2104_run16 := by decide +kernel

private def box17503_12_gram2104_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2104_run16.bind (run row17503Orientation.signs 8 0x205442935043509292a150a14381a2514251a04121a084909180321093a8a09840984296a28591a4a943904390524381a2518490215064a995a893a8509882959285a9435043905254a1438182a0849095a893a8928551a4))).map Grid.toRows)
private def box17503_12_gram2104_run24 : Option (Grid 11) := box17503_12_gram2104_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2104_run24_eq : (box17503_12_gram2104_run16.bind (run row17503Orientation.signs 8 0x205442935043509292a150a14381a2514251a04121a084909180321093a8a09840984296a28591a4a943904390524381a2518490215064a995a893a8509882959285a9435043905254a1438182a0849095a893a8928551a4)) = box17503_12_gram2104_run24 := by decide +kernel

private def box17503_12_gram2104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2104_run24.bind (run row17503Orientation.signs 8 0x205442935043509292a150a14381a2514251a04121a084909180321093a8a09840984296a28591a4a943904390524381a2518490215064a995a893a8509882959285a94350439052))).map Grid.toRows)
private def box17503_12_gram2104_run32 : Option (Grid 11) := box17503_12_gram2104_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2104_run32_eq : (box17503_12_gram2104_run24.bind (run row17503Orientation.signs 8 0x205442935043509292a150a14381a2514251a04121a084909180321093a8a09840984296a28591a4a943904390524381a2518490215064a995a893a8509882959285a94350439052)) = box17503_12_gram2104_run32 := by decide +kernel

private def box17503_12_gram2104_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2104_run32.bind (run row17503Orientation.signs 8 0x205442935043509292a150a14381a2514251a04121a084909180321093a8a09840984296a28591a4a943904390524381a2518490215064a9))).map Grid.toRows)
private def box17503_12_gram2104_run40 : Option (Grid 11) := box17503_12_gram2104_run40Rows.map Grid.ofRows
private theorem box17503_12_gram2104_run40_eq : (box17503_12_gram2104_run32.bind (run row17503Orientation.signs 8 0x205442935043509292a150a14381a2514251a04121a084909180321093a8a09840984296a28591a4a943904390524381a2518490215064a9)) = box17503_12_gram2104_run40 := by decide +kernel

private def box17503_12_gram2104_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2104_run40.bind (run row17503Orientation.signs 8 0x205442935043509292a150a14381a2514251a04121a084909180321093a8a09840984296a28591a4))).map Grid.toRows)
private def box17503_12_gram2104_run48 : Option (Grid 11) := box17503_12_gram2104_run48Rows.map Grid.ofRows
private theorem box17503_12_gram2104_run48_eq : (box17503_12_gram2104_run40.bind (run row17503Orientation.signs 8 0x205442935043509292a150a14381a2514251a04121a084909180321093a8a09840984296a28591a4)) = box17503_12_gram2104_run48 := by decide +kernel

private def box17503_12_gram2104_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2104_run48.bind (run row17503Orientation.signs 8 0x205442935043509292a150a14381a2514251a04121a08490))).map Grid.toRows)
private def box17503_12_gram2104_run56 : Option (Grid 11) := box17503_12_gram2104_run56Rows.map Grid.ofRows
private theorem box17503_12_gram2104_run56_eq : (box17503_12_gram2104_run48.bind (run row17503Orientation.signs 8 0x205442935043509292a150a14381a2514251a04121a08490)) = box17503_12_gram2104_run56 := by decide +kernel

private def box17503_12_gram2104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2104_run56.bind (run row17503Orientation.signs 4 0x2054429350435092))).map Grid.toRows)
private def box17503_12_gram2104_run64 : Option (Grid 11) := box17503_12_gram2104_run64Rows.map Grid.ofRows
private theorem box17503_12_gram2104_run64_eq : (box17503_12_gram2104_run56.bind (run row17503Orientation.signs 4 0x2054429350435092)) = box17503_12_gram2104_run64 := by decide +kernel

private theorem box17503_12_gram2104_run : box17503_12_gram2103_left.bind (run row17503Orientation.signs 68 0x205442935043509292a150a14381a2514251a04121a084909180321093a8a09840984296a28591a4a943904390524381a2518490215064a995a893a8509882959285a9435043905254a1438182a0849095a893a8928551a4a9435043905254a14381a251503182a0215095a893a853a892a851a850a882a551a4a94384a154a140a1a381a081a251) = box17503_12_gram2104_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x205442935043509292a150a14381a2514251a04121a084909180321093a8a09840984296a28591a4a943904390524381a2518490215064a995a893a8509882959285a9435043905254a1438182a0849095a893a8928551a4a9435043905254a14381a251503182a0215095a893a853a892a851a850a882a551a4a94384a154a140a1a381a081a251 box17503_12_gram2104_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x205442935043509292a150a14381a2514251a04121a084909180321093a8a09840984296a28591a4a943904390524381a2518490215064a995a893a8509882959285a9435043905254a1438182a0849095a893a8928551a4a9435043905254a14381a251503182a0215095a893a853a892a851a850a882a5 box17503_12_gram2104_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x205442935043509292a150a14381a2514251a04121a084909180321093a8a09840984296a28591a4a943904390524381a2518490215064a995a893a8509882959285a9435043905254a1438182a0849095a893a8928551a4a9435043905254a14381a251503182a0 box17503_12_gram2104_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x205442935043509292a150a14381a2514251a04121a084909180321093a8a09840984296a28591a4a943904390524381a2518490215064a995a893a8509882959285a9435043905254a1438182a0849095a893a8928551a4 box17503_12_gram2104_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x205442935043509292a150a14381a2514251a04121a084909180321093a8a09840984296a28591a4a943904390524381a2518490215064a995a893a8509882959285a94350439052 box17503_12_gram2104_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x205442935043509292a150a14381a2514251a04121a084909180321093a8a09840984296a28591a4a943904390524381a2518490215064a9 box17503_12_gram2104_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x205442935043509292a150a14381a2514251a04121a084909180321093a8a09840984296a28591a4 box17503_12_gram2104_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x205442935043509292a150a14381a2514251a04121a08490 box17503_12_gram2104_run56_eq (box17503_12_gram2104_run64_eq))))))))

def box17503_12_gram2104 : Tree 11 := .close 68 0x205442935043509292a150a14381a2514251a04121a084909180321093a8a09840984296a28591a4a943904390524381a2518490215064a995a893a8509882959285a9435043905254a1438182a0849095a893a8928551a4a9435043905254a14381a251503182a0215095a893a853a892a851a850a882a551a4a94384a154a140a1a381a081a251
private theorem box17503_12_gram2104_checked : box17503_12_gram2104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2103_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2104_run (by decide +kernel)

private def box17503_12_gram2105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2103_right.bind (run row17503Orientation.signs 8 0xa932a251329092302130321032a993a8a9439043905292a14381a25150318490215095a893a8509891a451a4a943905254a14381503195a893a892a851a850a851a4a94384a154a140a1a381a081a031))).map Grid.toRows)
private def box17503_12_gram2105_run0 : Option (Grid 11) := box17503_12_gram2105_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2105_run0_eq : (box17503_12_gram2103_right.bind (run row17503Orientation.signs 8 0xa932a251329092302130321032a993a8a9439043905292a14381a25150318490215095a893a8509891a451a4a943905254a14381503195a893a892a851a850a851a4a94384a154a140a1a381a081a031)) = box17503_12_gram2105_run0 := by decide +kernel

private def box17503_12_gram2105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2105_run0.bind (run row17503Orientation.signs 8 0xa932a251329092302130321032a993a8a9439043905292a14381a25150318490215095a893a8509891a451a4a943905254a14381503195a893a892a851a850a8))).map Grid.toRows)
private def box17503_12_gram2105_run8 : Option (Grid 11) := box17503_12_gram2105_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2105_run8_eq : (box17503_12_gram2105_run0.bind (run row17503Orientation.signs 8 0xa932a251329092302130321032a993a8a9439043905292a14381a25150318490215095a893a8509891a451a4a943905254a14381503195a893a892a851a850a8)) = box17503_12_gram2105_run8 := by decide +kernel

private def box17503_12_gram2105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2105_run8.bind (run row17503Orientation.signs 8 0xa932a251329092302130321032a993a8a9439043905292a14381a25150318490215095a893a8509891a451a4a9439052))).map Grid.toRows)
private def box17503_12_gram2105_run16 : Option (Grid 11) := box17503_12_gram2105_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2105_run16_eq : (box17503_12_gram2105_run8.bind (run row17503Orientation.signs 8 0xa932a251329092302130321032a993a8a9439043905292a14381a25150318490215095a893a8509891a451a4a9439052)) = box17503_12_gram2105_run16 := by decide +kernel

private def box17503_12_gram2105_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2105_run16.bind (run row17503Orientation.signs 8 0xa932a251329092302130321032a993a8a9439043905292a14381a25150318490))).map Grid.toRows)
private def box17503_12_gram2105_run24 : Option (Grid 11) := box17503_12_gram2105_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2105_run24_eq : (box17503_12_gram2105_run16.bind (run row17503Orientation.signs 8 0xa932a251329092302130321032a993a8a9439043905292a14381a25150318490)) = box17503_12_gram2105_run24 := by decide +kernel

private def box17503_12_gram2105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2105_run24.bind (run row17503Orientation.signs 8 0xa932a251329092302130321032a993a8))).map Grid.toRows)
private def box17503_12_gram2105_run32 : Option (Grid 11) := box17503_12_gram2105_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2105_run32_eq : (box17503_12_gram2105_run24.bind (run row17503Orientation.signs 8 0xa932a251329092302130321032a993a8)) = box17503_12_gram2105_run32 := by decide +kernel

private theorem box17503_12_gram2105_run : box17503_12_gram2103_right.bind (run row17503Orientation.signs 40 0xa932a251329092302130321032a993a8a9439043905292a14381a25150318490215095a893a8509891a451a4a943905254a14381503195a893a892a851a850a851a4a94384a154a140a1a381a081a031) = box17503_12_gram2105_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa932a251329092302130321032a993a8a9439043905292a14381a25150318490215095a893a8509891a451a4a943905254a14381503195a893a892a851a850a851a4a94384a154a140a1a381a081a031 box17503_12_gram2105_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa932a251329092302130321032a993a8a9439043905292a14381a25150318490215095a893a8509891a451a4a943905254a14381503195a893a892a851a850a8 box17503_12_gram2105_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa932a251329092302130321032a993a8a9439043905292a14381a25150318490215095a893a8509891a451a4a9439052 box17503_12_gram2105_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa932a251329092302130321032a993a8a9439043905292a14381a25150318490 box17503_12_gram2105_run24_eq (box17503_12_gram2105_run32_eq))))

def box17503_12_gram2105 : Tree 11 := .close 40 0xa932a251329092302130321032a993a8a9439043905292a14381a25150318490215095a893a8509891a451a4a943905254a14381503195a893a892a851a850a851a4a94384a154a140a1a381a081a031
private theorem box17503_12_gram2105_checked : box17503_12_gram2105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2103_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2105_run (by decide +kernel)

def box17503_12_gram2103 : Tree 11 := .split 21 0xa2858295928551a4903195a893a882a5a94393a8a94354a14381a25151a8954384a1a381438150818031 1 10 (156310979914501) box17503_12_gram2104 box17503_12_gram2105
private theorem box17503_12_gram2103_checked : box17503_12_gram2103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2102_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2103_run box17503_12_gram2103_left_eq box17503_12_gram2103_right_eq box17503_12_gram2104_checked box17503_12_gram2105_checked

private def box17503_12_gram2106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2102_right.bind (run row17503Orientation.signs 8 0xa291a251a921a28091302130321082a932a993a8a29882a582959052a2519251a9419031918091302130321032a995a893a891a4a9439243905243815081a2514251903150312150321095a893a892a884a582a5829591a451a4a94354a192a143818451a2515031215095a893a851a89183a083a943954384a1a381438150818031))).map Grid.toRows)
private def box17503_12_gram2106_run0 : Option (Grid 11) := box17503_12_gram2106_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2106_run0_eq : (box17503_12_gram2102_right.bind (run row17503Orientation.signs 8 0xa291a251a921a28091302130321082a932a993a8a29882a582959052a2519251a9419031918091302130321032a995a893a891a4a9439243905243815081a2514251903150312150321095a893a892a884a582a5829591a451a4a94354a192a143818451a2515031215095a893a851a89183a083a943954384a1a381438150818031)) = box17503_12_gram2106_run0 := by decide +kernel

private def box17503_12_gram2106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2106_run0.bind (run row17503Orientation.signs 8 0xa291a251a921a28091302130321082a932a993a8a29882a582959052a2519251a9419031918091302130321032a995a893a891a4a9439243905243815081a2514251903150312150321095a893a892a884a582a5829591a451a4a94354a192a143818451a2515031215095a893a851a89183))).map Grid.toRows)
private def box17503_12_gram2106_run8 : Option (Grid 11) := box17503_12_gram2106_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2106_run8_eq : (box17503_12_gram2106_run0.bind (run row17503Orientation.signs 8 0xa291a251a921a28091302130321082a932a993a8a29882a582959052a2519251a9419031918091302130321032a995a893a891a4a9439243905243815081a2514251903150312150321095a893a892a884a582a5829591a451a4a94354a192a143818451a2515031215095a893a851a89183)) = box17503_12_gram2106_run8 := by decide +kernel

private def box17503_12_gram2106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2106_run8.bind (run row17503Orientation.signs 8 0xa291a251a921a28091302130321082a932a993a8a29882a582959052a2519251a9419031918091302130321032a995a893a891a4a9439243905243815081a2514251903150312150321095a893a892a884a582a5829591a451a4a94354a192a14381))).map Grid.toRows)
private def box17503_12_gram2106_run16 : Option (Grid 11) := box17503_12_gram2106_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2106_run16_eq : (box17503_12_gram2106_run8.bind (run row17503Orientation.signs 8 0xa291a251a921a28091302130321082a932a993a8a29882a582959052a2519251a9419031918091302130321032a995a893a891a4a9439243905243815081a2514251903150312150321095a893a892a884a582a5829591a451a4a94354a192a14381)) = box17503_12_gram2106_run16 := by decide +kernel

private def box17503_12_gram2106_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2106_run16.bind (run row17503Orientation.signs 8 0xa291a251a921a28091302130321082a932a993a8a29882a582959052a2519251a9419031918091302130321032a995a893a891a4a9439243905243815081a2514251903150312150321095a893a892a884a5))).map Grid.toRows)
private def box17503_12_gram2106_run24 : Option (Grid 11) := box17503_12_gram2106_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2106_run24_eq : (box17503_12_gram2106_run16.bind (run row17503Orientation.signs 8 0xa291a251a921a28091302130321082a932a993a8a29882a582959052a2519251a9419031918091302130321032a995a893a891a4a9439243905243815081a2514251903150312150321095a893a892a884a5)) = box17503_12_gram2106_run24 := by decide +kernel

private def box17503_12_gram2106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2106_run24.bind (run row17503Orientation.signs 8 0xa291a251a921a28091302130321082a932a993a8a29882a582959052a2519251a9419031918091302130321032a995a893a891a4a9439243905243815081a2514251))).map Grid.toRows)
private def box17503_12_gram2106_run32 : Option (Grid 11) := box17503_12_gram2106_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2106_run32_eq : (box17503_12_gram2106_run24.bind (run row17503Orientation.signs 8 0xa291a251a921a28091302130321082a932a993a8a29882a582959052a2519251a9419031918091302130321032a995a893a891a4a9439243905243815081a2514251)) = box17503_12_gram2106_run32 := by decide +kernel

private def box17503_12_gram2106_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2106_run32.bind (run row17503Orientation.signs 8 0xa291a251a921a28091302130321082a932a993a8a29882a582959052a2519251a9419031918091302130321032a995a893a8))).map Grid.toRows)
private def box17503_12_gram2106_run40 : Option (Grid 11) := box17503_12_gram2106_run40Rows.map Grid.ofRows
private theorem box17503_12_gram2106_run40_eq : (box17503_12_gram2106_run32.bind (run row17503Orientation.signs 8 0xa291a251a921a28091302130321082a932a993a8a29882a582959052a2519251a9419031918091302130321032a995a893a8)) = box17503_12_gram2106_run40 := by decide +kernel

private def box17503_12_gram2106_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2106_run40.bind (run row17503Orientation.signs 8 0xa291a251a921a28091302130321082a932a993a8a29882a582959052a2519251a941))).map Grid.toRows)
private def box17503_12_gram2106_run48 : Option (Grid 11) := box17503_12_gram2106_run48Rows.map Grid.ofRows
private theorem box17503_12_gram2106_run48_eq : (box17503_12_gram2106_run40.bind (run row17503Orientation.signs 8 0xa291a251a921a28091302130321082a932a993a8a29882a582959052a2519251a941)) = box17503_12_gram2106_run48 := by decide +kernel

private def box17503_12_gram2106_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2106_run48.bind (run row17503Orientation.signs 8 0xa291a251a921a28091302130321082a932a9))).map Grid.toRows)
private def box17503_12_gram2106_run56 : Option (Grid 11) := box17503_12_gram2106_run56Rows.map Grid.ofRows
private theorem box17503_12_gram2106_run56_eq : (box17503_12_gram2106_run48.bind (run row17503Orientation.signs 8 0xa291a251a921a28091302130321082a932a9)) = box17503_12_gram2106_run56 := by decide +kernel

private def box17503_12_gram2106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2106_run56.bind (run row17503Orientation.signs 1 0xa291))).map Grid.toRows)
private def box17503_12_gram2106_run64 : Option (Grid 11) := box17503_12_gram2106_run64Rows.map Grid.ofRows
private theorem box17503_12_gram2106_run64_eq : (box17503_12_gram2106_run56.bind (run row17503Orientation.signs 1 0xa291)) = box17503_12_gram2106_run64 := by decide +kernel

private theorem box17503_12_gram2106_run : box17503_12_gram2102_right.bind (run row17503Orientation.signs 65 0xa291a251a921a28091302130321082a932a993a8a29882a582959052a2519251a9419031918091302130321032a995a893a891a4a9439243905243815081a2514251903150312150321095a893a892a884a582a5829591a451a4a94354a192a143818451a2515031215095a893a851a89183a083a943954384a1a381438150818031) = box17503_12_gram2106_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0xa291a251a921a28091302130321082a932a993a8a29882a582959052a2519251a9419031918091302130321032a995a893a891a4a9439243905243815081a2514251903150312150321095a893a892a884a582a5829591a451a4a94354a192a143818451a2515031215095a893a851a89183a083a943954384a1a381438150818031 box17503_12_gram2106_run0_eq (run_from_eq row17503Orientation.signs 8 49 0xa291a251a921a28091302130321082a932a993a8a29882a582959052a2519251a9419031918091302130321032a995a893a891a4a9439243905243815081a2514251903150312150321095a893a892a884a582a5829591a451a4a94354a192a143818451a2515031215095a893a851a89183 box17503_12_gram2106_run8_eq (run_from_eq row17503Orientation.signs 8 41 0xa291a251a921a28091302130321082a932a993a8a29882a582959052a2519251a9419031918091302130321032a995a893a891a4a9439243905243815081a2514251903150312150321095a893a892a884a582a5829591a451a4a94354a192a14381 box17503_12_gram2106_run16_eq (run_from_eq row17503Orientation.signs 8 33 0xa291a251a921a28091302130321082a932a993a8a29882a582959052a2519251a9419031918091302130321032a995a893a891a4a9439243905243815081a2514251903150312150321095a893a892a884a5 box17503_12_gram2106_run24_eq (run_from_eq row17503Orientation.signs 8 25 0xa291a251a921a28091302130321082a932a993a8a29882a582959052a2519251a9419031918091302130321032a995a893a891a4a9439243905243815081a2514251 box17503_12_gram2106_run32_eq (run_from_eq row17503Orientation.signs 8 17 0xa291a251a921a28091302130321082a932a993a8a29882a582959052a2519251a9419031918091302130321032a995a893a8 box17503_12_gram2106_run40_eq (run_from_eq row17503Orientation.signs 8 9 0xa291a251a921a28091302130321082a932a993a8a29882a582959052a2519251a941 box17503_12_gram2106_run48_eq (run_from_eq row17503Orientation.signs 8 1 0xa291a251a921a28091302130321082a932a9 box17503_12_gram2106_run56_eq (box17503_12_gram2106_run64_eq))))))))

def box17503_12_gram2106 : Tree 11 := .close 65 0xa291a251a921a28091302130321082a932a993a8a29882a582959052a2519251a9419031918091302130321032a995a893a891a4a9439243905243815081a2514251903150312150321095a893a892a884a582a5829591a451a4a94354a192a143818451a2515031215095a893a851a89183a083a943954384a1a381438150818031
private theorem box17503_12_gram2106_checked : box17503_12_gram2106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2102_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2106_run (by decide +kernel)

def box17503_12_gram2102 : Tree 11 := .split 14 0x503193a884a551a454a151a454a1a94153a891a451a491a851a884a1 1 8 (187740317091245) box17503_12_gram2103 box17503_12_gram2106
private theorem box17503_12_gram2102_checked : box17503_12_gram2102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2101_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2102_run box17503_12_gram2102_left_eq box17503_12_gram2102_right_eq box17503_12_gram2103_checked box17503_12_gram2106_checked

private def box17503_12_gram2107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2101_right.bind (run row17503Orientation.signs 8 0x93a8503184a551a454a1a94191a451a453a851a8))).map Grid.toRows)
private def box17503_12_gram2107_run0 : Option (Grid 11) := box17503_12_gram2107_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2107_run0_eq : (box17503_12_gram2101_right.bind (run row17503Orientation.signs 8 0x93a8503184a551a454a1a94191a451a453a851a8)) = box17503_12_gram2107_run0 := by decide +kernel

private def box17503_12_gram2107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2107_run0.bind (run row17503Orientation.signs 2 0x93a85031))).map Grid.toRows)
private def box17503_12_gram2107_run8 : Option (Grid 11) := box17503_12_gram2107_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2107_run8_eq : (box17503_12_gram2107_run0.bind (run row17503Orientation.signs 2 0x93a85031)) = box17503_12_gram2107_run8 := by decide +kernel

private theorem box17503_12_gram2107_run : box17503_12_gram2101_right.bind (run row17503Orientation.signs 10 0x93a8503184a551a454a1a94191a451a453a851a8) = box17503_12_gram2107_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93a8503184a551a454a1a94191a451a453a851a8 box17503_12_gram2107_run0_eq (box17503_12_gram2107_run8_eq)

private def box17503_12_gram2107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2107_run8 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram2107_left : Option (Grid 11) := box17503_12_gram2107_leftRows.map Grid.ofRows
private theorem box17503_12_gram2107_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2107_run8 0 0 1 8 (187740317091245) false = box17503_12_gram2107_left := by decide +kernel

private def box17503_12_gram2107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2107_run8 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram2107_right : Option (Grid 11) := box17503_12_gram2107_rightRows.map Grid.ofRows
private theorem box17503_12_gram2107_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2107_run8 0 0 1 8 (187740317091245) true = box17503_12_gram2107_right := by decide +kernel

private def box17503_12_gram2108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2107_left.bind (run row17503Orientation.signs 8 0x928595a882a5a943954354a14381a25193a853a851a8a94384a1a3814381508190318031))).map Grid.toRows)
private def box17503_12_gram2108_run0 : Option (Grid 11) := box17503_12_gram2108_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2108_run0_eq : (box17503_12_gram2107_left.bind (run row17503Orientation.signs 8 0x928595a882a5a943954354a14381a25193a853a851a8a94384a1a3814381508190318031)) = box17503_12_gram2108_run0 := by decide +kernel

private def box17503_12_gram2108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2108_run0.bind (run row17503Orientation.signs 8 0x928595a882a5a943954354a14381a25193a853a8))).map Grid.toRows)
private def box17503_12_gram2108_run8 : Option (Grid 11) := box17503_12_gram2108_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2108_run8_eq : (box17503_12_gram2108_run0.bind (run row17503Orientation.signs 8 0x928595a882a5a943954354a14381a25193a853a8)) = box17503_12_gram2108_run8 := by decide +kernel

private def box17503_12_gram2108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2108_run8.bind (run row17503Orientation.signs 2 0x928595a8))).map Grid.toRows)
private def box17503_12_gram2108_run16 : Option (Grid 11) := box17503_12_gram2108_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2108_run16_eq : (box17503_12_gram2108_run8.bind (run row17503Orientation.signs 2 0x928595a8)) = box17503_12_gram2108_run16 := by decide +kernel

private theorem box17503_12_gram2108_run : box17503_12_gram2107_left.bind (run row17503Orientation.signs 18 0x928595a882a5a943954354a14381a25193a853a851a8a94384a1a3814381508190318031) = box17503_12_gram2108_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x928595a882a5a943954354a14381a25193a853a851a8a94384a1a3814381508190318031 box17503_12_gram2108_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x928595a882a5a943954354a14381a25193a853a8 box17503_12_gram2108_run8_eq (box17503_12_gram2108_run16_eq))

private def box17503_12_gram2108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2108_run16 0 0 8 10 (-32039551703678) false).map Grid.toRows)
private def box17503_12_gram2108_left : Option (Grid 11) := box17503_12_gram2108_leftRows.map Grid.ofRows
private theorem box17503_12_gram2108_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2108_run16 0 0 8 10 (-32039551703678) false = box17503_12_gram2108_left := by decide +kernel

private def box17503_12_gram2108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2108_run16 0 0 8 10 (-32039551703678) true).map Grid.toRows)
private def box17503_12_gram2108_right : Option (Grid 11) := box17503_12_gram2108_rightRows.map Grid.ofRows
private theorem box17503_12_gram2108_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2108_run16 0 0 8 10 (-32039551703678) true = box17503_12_gram2108_right := by decide +kernel

private def box17503_12_gram2109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2108_left.bind (run row17503Orientation.signs 8 0xa8418490905250a140a1a04195a892a8409882a58295a94390524381a2515031215095a893a853a851a850a8a94384a1a381a081))).map Grid.toRows)
private def box17503_12_gram2109_run0 : Option (Grid 11) := box17503_12_gram2109_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2109_run0_eq : (box17503_12_gram2108_left.bind (run row17503Orientation.signs 8 0xa8418490905250a140a1a04195a892a8409882a58295a94390524381a2515031215095a893a853a851a850a8a94384a1a381a081)) = box17503_12_gram2109_run0 := by decide +kernel

private def box17503_12_gram2109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2109_run0.bind (run row17503Orientation.signs 8 0xa8418490905250a140a1a04195a892a8409882a58295a94390524381a2515031215095a8))).map Grid.toRows)
private def box17503_12_gram2109_run8 : Option (Grid 11) := box17503_12_gram2109_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2109_run8_eq : (box17503_12_gram2109_run0.bind (run row17503Orientation.signs 8 0xa8418490905250a140a1a04195a892a8409882a58295a94390524381a2515031215095a8)) = box17503_12_gram2109_run8 := by decide +kernel

private def box17503_12_gram2109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2109_run8.bind (run row17503Orientation.signs 8 0xa8418490905250a140a1a04195a892a8409882a5))).map Grid.toRows)
private def box17503_12_gram2109_run16 : Option (Grid 11) := box17503_12_gram2109_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2109_run16_eq : (box17503_12_gram2109_run8.bind (run row17503Orientation.signs 8 0xa8418490905250a140a1a04195a892a8409882a5)) = box17503_12_gram2109_run16 := by decide +kernel

private def box17503_12_gram2109_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2109_run16.bind (run row17503Orientation.signs 2 0xa8418490))).map Grid.toRows)
private def box17503_12_gram2109_run24 : Option (Grid 11) := box17503_12_gram2109_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2109_run24_eq : (box17503_12_gram2109_run16.bind (run row17503Orientation.signs 2 0xa8418490)) = box17503_12_gram2109_run24 := by decide +kernel

private theorem box17503_12_gram2109_run : box17503_12_gram2108_left.bind (run row17503Orientation.signs 26 0xa8418490905250a140a1a04195a892a8409882a58295a94390524381a2515031215095a893a853a851a850a8a94384a1a381a081) = box17503_12_gram2109_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa8418490905250a140a1a04195a892a8409882a58295a94390524381a2515031215095a893a853a851a850a8a94384a1a381a081 box17503_12_gram2109_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa8418490905250a140a1a04195a892a8409882a58295a94390524381a2515031215095a8 box17503_12_gram2109_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa8418490905250a140a1a04195a892a8409882a5 box17503_12_gram2109_run16_eq (box17503_12_gram2109_run24_eq)))

def box17503_12_gram2109 : Tree 11 := .close 26 0xa8418490905250a140a1a04195a892a8409882a58295a94390524381a2515031215095a893a853a851a850a8a94384a1a381a081
private theorem box17503_12_gram2109_checked : box17503_12_gram2109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2108_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2109_run (by decide +kernel)

private def box17503_12_gram2110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2108_right.bind (run row17503Orientation.signs 8 0x908490528041504192a08490a0984098905295a890a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram2110_run0 : Option (Grid 11) := box17503_12_gram2110_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2110_run0_eq : (box17503_12_gram2108_right.bind (run row17503Orientation.signs 8 0x908490528041504192a08490a0984098905295a890a850a8a94384a140a1a381a081)) = box17503_12_gram2110_run0 := by decide +kernel

private def box17503_12_gram2110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2110_run0.bind (run row17503Orientation.signs 8 0x908490528041504192a08490a09840989052))).map Grid.toRows)
private def box17503_12_gram2110_run8 : Option (Grid 11) := box17503_12_gram2110_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2110_run8_eq : (box17503_12_gram2110_run0.bind (run row17503Orientation.signs 8 0x908490528041504192a08490a09840989052)) = box17503_12_gram2110_run8 := by decide +kernel

private def box17503_12_gram2110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2110_run8.bind (run row17503Orientation.signs 1 0x9084))).map Grid.toRows)
private def box17503_12_gram2110_run16 : Option (Grid 11) := box17503_12_gram2110_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2110_run16_eq : (box17503_12_gram2110_run8.bind (run row17503Orientation.signs 1 0x9084)) = box17503_12_gram2110_run16 := by decide +kernel

private theorem box17503_12_gram2110_run : box17503_12_gram2108_right.bind (run row17503Orientation.signs 17 0x908490528041504192a08490a0984098905295a890a850a8a94384a140a1a381a081) = box17503_12_gram2110_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x908490528041504192a08490a0984098905295a890a850a8a94384a140a1a381a081 box17503_12_gram2110_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x908490528041504192a08490a09840989052 box17503_12_gram2110_run8_eq (box17503_12_gram2110_run16_eq))

def box17503_12_gram2110 : Tree 11 := .close 17 0x908490528041504192a08490a0984098905295a890a850a8a94384a140a1a381a081
private theorem box17503_12_gram2110_checked : box17503_12_gram2110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2108_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2110_run (by decide +kernel)

def box17503_12_gram2108 : Tree 11 := .split 18 0x928595a882a5a943954354a14381a25193a853a851a8a94384a1a3814381508190318031 8 10 (-32039551703678) box17503_12_gram2109 box17503_12_gram2110
private theorem box17503_12_gram2108_checked : box17503_12_gram2108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2107_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2108_run box17503_12_gram2108_left_eq box17503_12_gram2108_right_eq box17503_12_gram2109_checked box17503_12_gram2110_checked

private def box17503_12_gram2111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2107_right.bind (run row17503Orientation.signs 8 0x1053509292a1a251a9419541903191302130321093a8a29882a5829592853294a9439052a2519251425190315031215095a893a892a882a591a451a49183a943954354a192a14381a25182515031215093a851a8a94384a1a38143815081))).map Grid.toRows)
private def box17503_12_gram2111_run0 : Option (Grid 11) := box17503_12_gram2111_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2111_run0_eq : (box17503_12_gram2107_right.bind (run row17503Orientation.signs 8 0x1053509292a1a251a9419541903191302130321093a8a29882a5829592853294a9439052a2519251425190315031215095a893a892a882a591a451a49183a943954354a192a14381a25182515031215093a851a8a94384a1a38143815081)) = box17503_12_gram2111_run0 := by decide +kernel

private def box17503_12_gram2111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2111_run0.bind (run row17503Orientation.signs 8 0x1053509292a1a251a9419541903191302130321093a8a29882a5829592853294a9439052a2519251425190315031215095a893a892a882a591a451a49183a943954354a192a14381a25182515031))).map Grid.toRows)
private def box17503_12_gram2111_run8 : Option (Grid 11) := box17503_12_gram2111_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2111_run8_eq : (box17503_12_gram2111_run0.bind (run row17503Orientation.signs 8 0x1053509292a1a251a9419541903191302130321093a8a29882a5829592853294a9439052a2519251425190315031215095a893a892a882a591a451a49183a943954354a192a14381a25182515031)) = box17503_12_gram2111_run8 := by decide +kernel

private def box17503_12_gram2111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2111_run8.bind (run row17503Orientation.signs 8 0x1053509292a1a251a9419541903191302130321093a8a29882a5829592853294a9439052a2519251425190315031215095a893a892a882a591a451a49183))).map Grid.toRows)
private def box17503_12_gram2111_run16 : Option (Grid 11) := box17503_12_gram2111_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2111_run16_eq : (box17503_12_gram2111_run8.bind (run row17503Orientation.signs 8 0x1053509292a1a251a9419541903191302130321093a8a29882a5829592853294a9439052a2519251425190315031215095a893a892a882a591a451a49183)) = box17503_12_gram2111_run16 := by decide +kernel

private def box17503_12_gram2111_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2111_run16.bind (run row17503Orientation.signs 8 0x1053509292a1a251a9419541903191302130321093a8a29882a5829592853294a9439052a2519251425190315031))).map Grid.toRows)
private def box17503_12_gram2111_run24 : Option (Grid 11) := box17503_12_gram2111_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2111_run24_eq : (box17503_12_gram2111_run16.bind (run row17503Orientation.signs 8 0x1053509292a1a251a9419541903191302130321093a8a29882a5829592853294a9439052a2519251425190315031)) = box17503_12_gram2111_run24 := by decide +kernel

private def box17503_12_gram2111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2111_run24.bind (run row17503Orientation.signs 8 0x1053509292a1a251a9419541903191302130321093a8a29882a582959285))).map Grid.toRows)
private def box17503_12_gram2111_run32 : Option (Grid 11) := box17503_12_gram2111_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2111_run32_eq : (box17503_12_gram2111_run24.bind (run row17503Orientation.signs 8 0x1053509292a1a251a9419541903191302130321093a8a29882a582959285)) = box17503_12_gram2111_run32 := by decide +kernel

private def box17503_12_gram2111_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2111_run32.bind (run row17503Orientation.signs 7 0x1053509292a1a251a94195419031))).map Grid.toRows)
private def box17503_12_gram2111_run40 : Option (Grid 11) := box17503_12_gram2111_run40Rows.map Grid.ofRows
private theorem box17503_12_gram2111_run40_eq : (box17503_12_gram2111_run32.bind (run row17503Orientation.signs 7 0x1053509292a1a251a94195419031)) = box17503_12_gram2111_run40 := by decide +kernel

private theorem box17503_12_gram2111_run : box17503_12_gram2107_right.bind (run row17503Orientation.signs 47 0x1053509292a1a251a9419541903191302130321093a8a29882a5829592853294a9439052a2519251425190315031215095a893a892a882a591a451a49183a943954354a192a14381a25182515031215093a851a8a94384a1a38143815081) = box17503_12_gram2111_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x1053509292a1a251a9419541903191302130321093a8a29882a5829592853294a9439052a2519251425190315031215095a893a892a882a591a451a49183a943954354a192a14381a25182515031215093a851a8a94384a1a38143815081 box17503_12_gram2111_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x1053509292a1a251a9419541903191302130321093a8a29882a5829592853294a9439052a2519251425190315031215095a893a892a882a591a451a49183a943954354a192a14381a25182515031 box17503_12_gram2111_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x1053509292a1a251a9419541903191302130321093a8a29882a5829592853294a9439052a2519251425190315031215095a893a892a882a591a451a49183 box17503_12_gram2111_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x1053509292a1a251a9419541903191302130321093a8a29882a5829592853294a9439052a2519251425190315031 box17503_12_gram2111_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x1053509292a1a251a9419541903191302130321093a8a29882a582959285 box17503_12_gram2111_run32_eq (box17503_12_gram2111_run40_eq)))))

def box17503_12_gram2111 : Tree 11 := .close 47 0x1053509292a1a251a9419541903191302130321093a8a29882a5829592853294a9439052a2519251425190315031215095a893a892a882a591a451a49183a943954354a192a14381a25182515031215093a851a8a94384a1a38143815081
private theorem box17503_12_gram2111_checked : box17503_12_gram2111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2107_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2111_run (by decide +kernel)

def box17503_12_gram2107 : Tree 11 := .split 10 0x93a8503184a551a454a1a94191a451a453a851a8 1 8 (187740317091245) box17503_12_gram2108 box17503_12_gram2111
private theorem box17503_12_gram2107_checked : box17503_12_gram2107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2101_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2107_run box17503_12_gram2107_left_eq box17503_12_gram2107_right_eq box17503_12_gram2108_checked box17503_12_gram2111_checked

def box17503_12_gram2101 : Tree 11 := .split 0 0x0 8 10 (-38253123114219) box17503_12_gram2102 box17503_12_gram2107
private theorem box17503_12_gram2101_checked : box17503_12_gram2101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2100_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2101_run box17503_12_gram2101_left_eq box17503_12_gram2101_right_eq box17503_12_gram2102_checked box17503_12_gram2107_checked

private def box17503_12_gram2112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2100_right.bind (run row17503Orientation.signs 8 0x508191a451a454a1a94191a451a454a1a31091a851a851a484a140a1a081a941a031))).map Grid.toRows)
private def box17503_12_gram2112_run0 : Option (Grid 11) := box17503_12_gram2112_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2112_run0_eq : (box17503_12_gram2100_right.bind (run row17503Orientation.signs 8 0x508191a451a454a1a94191a451a454a1a31091a851a851a484a140a1a081a941a031)) = box17503_12_gram2112_run0 := by decide +kernel

private def box17503_12_gram2112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2112_run0.bind (run row17503Orientation.signs 8 0x508191a451a454a1a94191a451a454a1a310))).map Grid.toRows)
private def box17503_12_gram2112_run8 : Option (Grid 11) := box17503_12_gram2112_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2112_run8_eq : (box17503_12_gram2112_run0.bind (run row17503Orientation.signs 8 0x508191a451a454a1a94191a451a454a1a310)) = box17503_12_gram2112_run8 := by decide +kernel

private def box17503_12_gram2112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2112_run8.bind (run row17503Orientation.signs 1 0x5081))).map Grid.toRows)
private def box17503_12_gram2112_run16 : Option (Grid 11) := box17503_12_gram2112_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2112_run16_eq : (box17503_12_gram2112_run8.bind (run row17503Orientation.signs 1 0x5081)) = box17503_12_gram2112_run16 := by decide +kernel

private theorem box17503_12_gram2112_run : box17503_12_gram2100_right.bind (run row17503Orientation.signs 17 0x508191a451a454a1a94191a451a454a1a31091a851a851a484a140a1a081a941a031) = box17503_12_gram2112_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x508191a451a454a1a94191a451a454a1a31091a851a851a484a140a1a081a941a031 box17503_12_gram2112_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x508191a451a454a1a94191a451a454a1a310 box17503_12_gram2112_run8_eq (box17503_12_gram2112_run16_eq))

private def box17503_12_gram2112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2112_run16 0 0 8 10 (-38253123114219) false).map Grid.toRows)
private def box17503_12_gram2112_left : Option (Grid 11) := box17503_12_gram2112_leftRows.map Grid.ofRows
private theorem box17503_12_gram2112_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2112_run16 0 0 8 10 (-38253123114219) false = box17503_12_gram2112_left := by decide +kernel

private def box17503_12_gram2112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2112_run16 0 0 8 10 (-38253123114219) true).map Grid.toRows)
private def box17503_12_gram2112_right : Option (Grid 11) := box17503_12_gram2112_rightRows.map Grid.ofRows
private theorem box17503_12_gram2112_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2112_run16 0 0 8 10 (-38253123114219) true = box17503_12_gram2112_right := by decide +kernel

private def box17503_12_gram2113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2112_left.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a84296924390524381508164514251a9419031503184902150321095a893a892a8429684a582a58295928591a451a46194905254a1508165716451a251a94190315031215095a892a882a5829591a451a4619492a3718354a150816571a251a9415031215064a995a875a893a853a891a451a487a354a1a94195415031a31053a891a861a851a887a140a1a081))).map Grid.toRows)
private def box17503_12_gram2113_run0 : Option (Grid 11) := box17503_12_gram2113_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2113_run0_eq : (box17503_12_gram2112_left.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a84296924390524381508164514251a9419031503184902150321095a893a892a8429684a582a58295928591a451a46194905254a1508165716451a251a94190315031215095a892a882a5829591a451a4619492a3718354a150816571a251a9415031215064a995a875a893a853a891a451a487a354a1a94195415031a31053a891a861a851a887a140a1a081)) = box17503_12_gram2113_run0 := by decide +kernel

private def box17503_12_gram2113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2113_run0.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a84296924390524381508164514251a9419031503184902150321095a893a892a8429684a582a58295928591a451a46194905254a1508165716451a251a94190315031215095a892a882a5829591a451a4619492a3718354a150816571a251a9415031215064a995a875a893a853a891a451a487a354a1a94195415031))).map Grid.toRows)
private def box17503_12_gram2113_run8 : Option (Grid 11) := box17503_12_gram2113_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2113_run8_eq : (box17503_12_gram2113_run0.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a84296924390524381508164514251a9419031503184902150321095a893a892a8429684a582a58295928591a451a46194905254a1508165716451a251a94190315031215095a892a882a5829591a451a4619492a3718354a150816571a251a9415031215064a995a875a893a853a891a451a487a354a1a94195415031)) = box17503_12_gram2113_run8 := by decide +kernel

private def box17503_12_gram2113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2113_run8.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a84296924390524381508164514251a9419031503184902150321095a893a892a8429684a582a58295928591a451a46194905254a1508165716451a251a94190315031215095a892a882a5829591a451a4619492a3718354a150816571a251a9415031215064a995a875a893a8))).map Grid.toRows)
private def box17503_12_gram2113_run16 : Option (Grid 11) := box17503_12_gram2113_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2113_run16_eq : (box17503_12_gram2113_run8.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a84296924390524381508164514251a9419031503184902150321095a893a892a8429684a582a58295928591a451a46194905254a1508165716451a251a94190315031215095a892a882a5829591a451a4619492a3718354a150816571a251a9415031215064a995a875a893a8)) = box17503_12_gram2113_run16 := by decide +kernel

private def box17503_12_gram2113_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2113_run16.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a84296924390524381508164514251a9419031503184902150321095a893a892a8429684a582a58295928591a451a46194905254a1508165716451a251a94190315031215095a892a882a5829591a451a4619492a3718354a150816571))).map Grid.toRows)
private def box17503_12_gram2113_run24 : Option (Grid 11) := box17503_12_gram2113_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2113_run24_eq : (box17503_12_gram2113_run16.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a84296924390524381508164514251a9419031503184902150321095a893a892a8429684a582a58295928591a451a46194905254a1508165716451a251a94190315031215095a892a882a5829591a451a4619492a3718354a150816571)) = box17503_12_gram2113_run24 := by decide +kernel

private def box17503_12_gram2113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2113_run24.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a84296924390524381508164514251a9419031503184902150321095a893a892a8429684a582a58295928591a451a46194905254a1508165716451a251a94190315031215095a892a882a58295))).map Grid.toRows)
private def box17503_12_gram2113_run32 : Option (Grid 11) := box17503_12_gram2113_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2113_run32_eq : (box17503_12_gram2113_run24.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a84296924390524381508164514251a9419031503184902150321095a893a892a8429684a582a58295928591a451a46194905254a1508165716451a251a94190315031215095a892a882a58295)) = box17503_12_gram2113_run32 := by decide +kernel

private def box17503_12_gram2113_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2113_run32.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a84296924390524381508164514251a9419031503184902150321095a893a892a8429684a582a58295928591a451a46194905254a1508165716451a251))).map Grid.toRows)
private def box17503_12_gram2113_run40 : Option (Grid 11) := box17503_12_gram2113_run40Rows.map Grid.ofRows
private theorem box17503_12_gram2113_run40_eq : (box17503_12_gram2113_run32.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a84296924390524381508164514251a9419031503184902150321095a893a892a8429684a582a58295928591a451a46194905254a1508165716451a251)) = box17503_12_gram2113_run40 := by decide +kernel

private def box17503_12_gram2113_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2113_run40.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a84296924390524381508164514251a9419031503184902150321095a893a892a8429684a582a58295928591a4))).map Grid.toRows)
private def box17503_12_gram2113_run48 : Option (Grid 11) := box17503_12_gram2113_run48Rows.map Grid.ofRows
private theorem box17503_12_gram2113_run48_eq : (box17503_12_gram2113_run40.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a84296924390524381508164514251a9419031503184902150321095a893a892a8429684a582a58295928591a4)) = box17503_12_gram2113_run48 := by decide +kernel

private def box17503_12_gram2113_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2113_run48.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a84296924390524381508164514251a9419031503184902150321095a8))).map Grid.toRows)
private def box17503_12_gram2113_run56 : Option (Grid 11) := box17503_12_gram2113_run56Rows.map Grid.ofRows
private theorem box17503_12_gram2113_run56_eq : (box17503_12_gram2113_run48.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a84296924390524381508164514251a9419031503184902150321095a8)) = box17503_12_gram2113_run56 := by decide +kernel

private def box17503_12_gram2113_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2113_run56.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a8429692439052438150816451))).map Grid.toRows)
private def box17503_12_gram2113_run64 : Option (Grid 11) := box17503_12_gram2113_run64Rows.map Grid.ofRows
private theorem box17503_12_gram2113_run64_eq : (box17503_12_gram2113_run56.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a8429692439052438150816451)) = box17503_12_gram2113_run64 := by decide +kernel

private def box17503_12_gram2113_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2113_run64.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a94190318490215091303210))).map Grid.toRows)
private def box17503_12_gram2113_run72 : Option (Grid 11) := box17503_12_gram2113_run72Rows.map Grid.ofRows
private theorem box17503_12_gram2113_run72_eq : (box17503_12_gram2113_run64.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a94190318490215091303210)) = box17503_12_gram2113_run72 := by decide +kernel

private def box17503_12_gram2113_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2113_run72.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a492439052))).map Grid.toRows)
private def box17503_12_gram2113_run80 : Option (Grid 11) := box17503_12_gram2113_run80Rows.map Grid.ofRows
private theorem box17503_12_gram2113_run80_eq : (box17503_12_gram2113_run72.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a492439052)) = box17503_12_gram2113_run80 := by decide +kernel

private def box17503_12_gram2113_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2113_run80.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a941))).map Grid.toRows)
private def box17503_12_gram2113_run88 : Option (Grid 11) := box17503_12_gram2113_run88Rows.map Grid.ofRows
private theorem box17503_12_gram2113_run88_eq : (box17503_12_gram2113_run80.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a941)) = box17503_12_gram2113_run88 := by decide +kernel

private def box17503_12_gram2113_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2113_run88.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8))).map Grid.toRows)
private def box17503_12_gram2113_run96 : Option (Grid 11) := box17503_12_gram2113_run96Rows.map Grid.ofRows
private theorem box17503_12_gram2113_run96_eq : (box17503_12_gram2113_run88.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8)) = box17503_12_gram2113_run96 := by decide +kernel

private def box17503_12_gram2113_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2113_run96.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a3914381))).map Grid.toRows)
private def box17503_12_gram2113_run104 : Option (Grid 11) := box17503_12_gram2113_run104Rows.map Grid.ofRows
private theorem box17503_12_gram2113_run104_eq : (box17503_12_gram2113_run96.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130321032a993a8429640939052a3914381)) = box17503_12_gram2113_run104 := by decide +kernel

private def box17503_12_gram2113_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2113_run104.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130))).map Grid.toRows)
private def box17503_12_gram2113_run112 : Option (Grid 11) := box17503_12_gram2113_run112Rows.map Grid.ofRows
private theorem box17503_12_gram2113_run112_eq : (box17503_12_gram2113_run104.bind (run row17503Orientation.signs 8 0x3210325421544293924343814251849032402130)) = box17503_12_gram2113_run112 := by decide +kernel

private def box17503_12_gram2113_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2113_run112.bind (run row17503Orientation.signs 2 0x32103254))).map Grid.toRows)
private def box17503_12_gram2113_run120 : Option (Grid 11) := box17503_12_gram2113_run120Rows.map Grid.ofRows
private theorem box17503_12_gram2113_run120_eq : (box17503_12_gram2113_run112.bind (run row17503Orientation.signs 2 0x32103254)) = box17503_12_gram2113_run120 := by decide +kernel

private theorem box17503_12_gram2113_run : box17503_12_gram2112_left.bind (run row17503Orientation.signs 122 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a84296924390524381508164514251a9419031503184902150321095a893a892a8429684a582a58295928591a451a46194905254a1508165716451a251a94190315031215095a892a882a5829591a451a4619492a3718354a150816571a251a9415031215064a995a875a893a853a891a451a487a354a1a94195415031a31053a891a861a851a887a140a1a081) = box17503_12_gram2113_run120 :=
  run_from_eq row17503Orientation.signs 8 114 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a84296924390524381508164514251a9419031503184902150321095a893a892a8429684a582a58295928591a451a46194905254a1508165716451a251a94190315031215095a892a882a5829591a451a4619492a3718354a150816571a251a9415031215064a995a875a893a853a891a451a487a354a1a94195415031a31053a891a861a851a887a140a1a081 box17503_12_gram2113_run0_eq (run_from_eq row17503Orientation.signs 8 106 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a84296924390524381508164514251a9419031503184902150321095a893a892a8429684a582a58295928591a451a46194905254a1508165716451a251a94190315031215095a892a882a5829591a451a4619492a3718354a150816571a251a9415031215064a995a875a893a853a891a451a487a354a1a94195415031 box17503_12_gram2113_run8_eq (run_from_eq row17503Orientation.signs 8 98 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a84296924390524381508164514251a9419031503184902150321095a893a892a8429684a582a58295928591a451a46194905254a1508165716451a251a94190315031215095a892a882a5829591a451a4619492a3718354a150816571a251a9415031215064a995a875a893a8 box17503_12_gram2113_run16_eq (run_from_eq row17503Orientation.signs 8 90 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a84296924390524381508164514251a9419031503184902150321095a893a892a8429684a582a58295928591a451a46194905254a1508165716451a251a94190315031215095a892a882a5829591a451a4619492a3718354a150816571 box17503_12_gram2113_run24_eq (run_from_eq row17503Orientation.signs 8 82 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a84296924390524381508164514251a9419031503184902150321095a893a892a8429684a582a58295928591a451a46194905254a1508165716451a251a94190315031215095a892a882a58295 box17503_12_gram2113_run32_eq (run_from_eq row17503Orientation.signs 8 74 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a84296924390524381508164514251a9419031503184902150321095a893a892a8429684a582a58295928591a451a46194905254a1508165716451a251 box17503_12_gram2113_run40_eq (run_from_eq row17503Orientation.signs 8 66 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a84296924390524381508164514251a9419031503184902150321095a893a892a8429684a582a58295928591a4 box17503_12_gram2113_run48_eq (run_from_eq row17503Orientation.signs 8 58 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a84296924390524381508164514251a9419031503184902150321095a8 box17503_12_gram2113_run56_eq (run_from_eq row17503Orientation.signs 8 50 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a8429692439052438150816451 box17503_12_gram2113_run64_eq (run_from_eq row17503Orientation.signs 8 42 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a94190318490215091303210 box17503_12_gram2113_run72_eq (run_from_eq row17503Orientation.signs 8 34 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a492439052 box17503_12_gram2113_run80_eq (run_from_eq row17503Orientation.signs 8 26 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a941 box17503_12_gram2113_run88_eq (run_from_eq row17503Orientation.signs 8 18 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8 box17503_12_gram2113_run96_eq (run_from_eq row17503Orientation.signs 8 10 0x3210325421544293924343814251849032402130321032a993a8429640939052a3914381 box17503_12_gram2113_run104_eq (run_from_eq row17503Orientation.signs 8 2 0x3210325421544293924343814251849032402130 box17503_12_gram2113_run112_eq (box17503_12_gram2113_run120_eq)))))))))))))))

def box17503_12_gram2113 : Tree 11 := .close 122 0x3210325421544293924343814251849032402130321032a993a8429640939052a39143816451a251a94184902150913095a893a8509891a461949243905254a14381a94190318490913095a893a891a49243905243814251a9419031849021509130321095a893a84296924390524381508164514251a9419031503184902150321095a893a892a8429684a582a58295928591a451a46194905254a1508165716451a251a94190315031215095a892a882a5829591a451a4619492a3718354a150816571a251a9415031215064a995a875a893a853a891a451a487a354a1a94195415031a31053a891a861a851a887a140a1a081
private theorem box17503_12_gram2113_checked : box17503_12_gram2113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2112_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2113_run (by decide +kernel)

private def box17503_12_gram2114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2112_right.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a5928591a490525081a251a94190312150913095a893a8928591a451a4905254a1a94190315031913095a893a882a5928591a451a4905254a15081a251a94190315031215095a893a882a5928591a451a454a15081a251a9415031215095a882a591a451a454a15081a251a94195415031215091a451a454a1a941503153a891a851a8))).map Grid.toRows)
private def box17503_12_gram2114_run0 : Option (Grid 11) := box17503_12_gram2114_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2114_run0_eq : (box17503_12_gram2112_right.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a5928591a490525081a251a94190312150913095a893a8928591a451a4905254a1a94190315031913095a893a882a5928591a451a4905254a15081a251a94190315031215095a893a882a5928591a451a454a15081a251a9415031215095a882a591a451a454a15081a251a94195415031215091a451a454a1a941503153a891a851a8)) = box17503_12_gram2114_run0 := by decide +kernel

private def box17503_12_gram2114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2114_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a5928591a490525081a251a94190312150913095a893a8928591a451a4905254a1a94190315031913095a893a882a5928591a451a4905254a15081a251a94190315031215095a893a882a5928591a451a454a15081a251a9415031215095a882a591a451a454a15081a251a941954150312150))).map Grid.toRows)
private def box17503_12_gram2114_run8 : Option (Grid 11) := box17503_12_gram2114_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2114_run8_eq : (box17503_12_gram2114_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a5928591a490525081a251a94190312150913095a893a8928591a451a4905254a1a94190315031913095a893a882a5928591a451a4905254a15081a251a94190315031215095a893a882a5928591a451a454a15081a251a9415031215095a882a591a451a454a15081a251a941954150312150)) = box17503_12_gram2114_run8 := by decide +kernel

private def box17503_12_gram2114_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2114_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a5928591a490525081a251a94190312150913095a893a8928591a451a4905254a1a94190315031913095a893a882a5928591a451a4905254a15081a251a94190315031215095a893a882a5928591a451a454a15081a251a9415031215095a882a591a4))).map Grid.toRows)
private def box17503_12_gram2114_run16 : Option (Grid 11) := box17503_12_gram2114_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2114_run16_eq : (box17503_12_gram2114_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a5928591a490525081a251a94190312150913095a893a8928591a451a4905254a1a94190315031913095a893a882a5928591a451a4905254a15081a251a94190315031215095a893a882a5928591a451a454a15081a251a9415031215095a882a591a4)) = box17503_12_gram2114_run16 := by decide +kernel

private def box17503_12_gram2114_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2114_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a5928591a490525081a251a94190312150913095a893a8928591a451a4905254a1a94190315031913095a893a882a5928591a451a4905254a15081a251a94190315031215095a893a882a5928591a451a454a1))).map Grid.toRows)
private def box17503_12_gram2114_run24 : Option (Grid 11) := box17503_12_gram2114_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2114_run24_eq : (box17503_12_gram2114_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a5928591a490525081a251a94190312150913095a893a8928591a451a4905254a1a94190315031913095a893a882a5928591a451a4905254a15081a251a94190315031215095a893a882a5928591a451a454a1)) = box17503_12_gram2114_run24 := by decide +kernel

private def box17503_12_gram2114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2114_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a5928591a490525081a251a94190312150913095a893a8928591a451a4905254a1a94190315031913095a893a882a5928591a451a4905254a15081a251a94190315031))).map Grid.toRows)
private def box17503_12_gram2114_run32 : Option (Grid 11) := box17503_12_gram2114_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2114_run32_eq : (box17503_12_gram2114_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a5928591a490525081a251a94190312150913095a893a8928591a451a4905254a1a94190315031913095a893a882a5928591a451a4905254a15081a251a94190315031)) = box17503_12_gram2114_run32 := by decide +kernel

private def box17503_12_gram2114_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2114_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a5928591a490525081a251a94190312150913095a893a8928591a451a4905254a1a94190315031913095a893a882a5928591a4))).map Grid.toRows)
private def box17503_12_gram2114_run40 : Option (Grid 11) := box17503_12_gram2114_run40Rows.map Grid.ofRows
private theorem box17503_12_gram2114_run40_eq : (box17503_12_gram2114_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a5928591a490525081a251a94190312150913095a893a8928591a451a4905254a1a94190315031913095a893a882a5928591a4)) = box17503_12_gram2114_run40 := by decide +kernel

private def box17503_12_gram2114_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2114_run40.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a5928591a490525081a251a94190312150913095a893a8928591a451a4905254a1a941))).map Grid.toRows)
private def box17503_12_gram2114_run48 : Option (Grid 11) := box17503_12_gram2114_run48Rows.map Grid.ofRows
private theorem box17503_12_gram2114_run48_eq : (box17503_12_gram2114_run40.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a5928591a490525081a251a94190312150913095a893a8928591a451a4905254a1a941)) = box17503_12_gram2114_run48 := by decide +kernel

private def box17503_12_gram2114_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2114_run48.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a5928591a490525081a251a941903121509130))).map Grid.toRows)
private def box17503_12_gram2114_run56 : Option (Grid 11) := box17503_12_gram2114_run56Rows.map Grid.ofRows
private theorem box17503_12_gram2114_run56_eq : (box17503_12_gram2114_run48.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a5928591a490525081a251a941903121509130)) = box17503_12_gram2114_run56 := by decide +kernel

private def box17503_12_gram2114_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2114_run56.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a59285))).map Grid.toRows)
private def box17503_12_gram2114_run64 : Option (Grid 11) := box17503_12_gram2114_run64Rows.map Grid.ofRows
private theorem box17503_12_gram2114_run64_eq : (box17503_12_gram2114_run56.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a59285)) = box17503_12_gram2114_run64 := by decide +kernel

private def box17503_12_gram2114_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2114_run64.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052))).map Grid.toRows)
private def box17503_12_gram2114_run72 : Option (Grid 11) := box17503_12_gram2114_run72Rows.map Grid.ofRows
private theorem box17503_12_gram2114_run72_eq : (box17503_12_gram2114_run64.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052)) = box17503_12_gram2114_run72 := by decide +kernel

private def box17503_12_gram2114_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2114_run72.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a9419031))).map Grid.toRows)
private def box17503_12_gram2114_run80 : Option (Grid 11) := box17503_12_gram2114_run80Rows.map Grid.ofRows
private theorem box17503_12_gram2114_run80_eq : (box17503_12_gram2114_run72.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a9419031)) = box17503_12_gram2114_run80 := by decide +kernel

private def box17503_12_gram2114_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2114_run80.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a89285))).map Grid.toRows)
private def box17503_12_gram2114_run88 : Option (Grid 11) := box17503_12_gram2114_run88Rows.map Grid.ofRows
private theorem box17503_12_gram2114_run88_eq : (box17503_12_gram2114_run80.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a89285)) = box17503_12_gram2114_run88 := by decide +kernel

private def box17503_12_gram2114_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2114_run88.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a58295a391))).map Grid.toRows)
private def box17503_12_gram2114_run96 : Option (Grid 11) := box17503_12_gram2114_run96Rows.map Grid.ofRows
private theorem box17503_12_gram2114_run96_eq : (box17503_12_gram2114_run88.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a58295a391)) = box17503_12_gram2114_run96 := by decide +kernel

private def box17503_12_gram2114_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2114_run96.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_12_gram2114_run104 : Option (Grid 11) := box17503_12_gram2114_run104Rows.map Grid.ofRows
private theorem box17503_12_gram2114_run104_eq : (box17503_12_gram2114_run96.bind (run row17503Orientation.signs 1 0x3210)) = box17503_12_gram2114_run104 := by decide +kernel

private theorem box17503_12_gram2114_run : box17503_12_gram2112_right.bind (run row17503Orientation.signs 105 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a5928591a490525081a251a94190312150913095a893a8928591a451a4905254a1a94190315031913095a893a882a5928591a451a4905254a15081a251a94190315031215095a893a882a5928591a451a454a15081a251a9415031215095a882a591a451a454a15081a251a94195415031215091a451a454a1a941503153a891a851a8) = box17503_12_gram2114_run104 :=
  run_from_eq row17503Orientation.signs 8 97 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a5928591a490525081a251a94190312150913095a893a8928591a451a4905254a1a94190315031913095a893a882a5928591a451a4905254a15081a251a94190315031215095a893a882a5928591a451a454a15081a251a9415031215095a882a591a451a454a15081a251a94195415031215091a451a454a1a941503153a891a851a8 box17503_12_gram2114_run0_eq (run_from_eq row17503Orientation.signs 8 89 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a5928591a490525081a251a94190312150913095a893a8928591a451a4905254a1a94190315031913095a893a882a5928591a451a4905254a15081a251a94190315031215095a893a882a5928591a451a454a15081a251a9415031215095a882a591a451a454a15081a251a941954150312150 box17503_12_gram2114_run8_eq (run_from_eq row17503Orientation.signs 8 81 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a5928591a490525081a251a94190312150913095a893a8928591a451a4905254a1a94190315031913095a893a882a5928591a451a4905254a15081a251a94190315031215095a893a882a5928591a451a454a15081a251a9415031215095a882a591a4 box17503_12_gram2114_run16_eq (run_from_eq row17503Orientation.signs 8 73 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a5928591a490525081a251a94190312150913095a893a8928591a451a4905254a1a94190315031913095a893a882a5928591a451a4905254a15081a251a94190315031215095a893a882a5928591a451a454a1 box17503_12_gram2114_run24_eq (run_from_eq row17503Orientation.signs 8 65 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a5928591a490525081a251a94190312150913095a893a8928591a451a4905254a1a94190315031913095a893a882a5928591a451a4905254a15081a251a94190315031 box17503_12_gram2114_run32_eq (run_from_eq row17503Orientation.signs 8 57 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a5928591a490525081a251a94190312150913095a893a8928591a451a4905254a1a94190315031913095a893a882a5928591a4 box17503_12_gram2114_run40_eq (run_from_eq row17503Orientation.signs 8 49 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a5928591a490525081a251a94190312150913095a893a8928591a451a4905254a1a941 box17503_12_gram2114_run48_eq (run_from_eq row17503Orientation.signs 8 41 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a5928591a490525081a251a941903121509130 box17503_12_gram2114_run56_eq (run_from_eq row17503Orientation.signs 8 33 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a59285 box17503_12_gram2114_run64_eq (run_from_eq row17503Orientation.signs 8 25 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052 box17503_12_gram2114_run72_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a9419031 box17503_12_gram2114_run80_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a89285 box17503_12_gram2114_run88_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a993a892a8a29882a58295a391 box17503_12_gram2114_run96_eq (box17503_12_gram2114_run104_eq)))))))))))))

def box17503_12_gram2114 : Tree 11 := .close 105 0x321032a921a993a892a8a29882a58295a391a251a94191302130321095a893a8928591a432949052a39143814251a941903184902150913095a893a8928591a49052a9419031913095a893a884a582a5928591a490525081a251a94190312150913095a893a8928591a451a4905254a1a94190315031913095a893a882a5928591a451a4905254a15081a251a94190315031215095a893a882a5928591a451a454a15081a251a9415031215095a882a591a451a454a15081a251a94195415031215091a451a454a1a941503153a891a851a8
private theorem box17503_12_gram2114_checked : box17503_12_gram2114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2112_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2114_run (by decide +kernel)

def box17503_12_gram2112 : Tree 11 := .split 17 0x508191a451a454a1a94191a451a454a1a31091a851a851a484a140a1a081a941a031 8 10 (-38253123114219) box17503_12_gram2113 box17503_12_gram2114
private theorem box17503_12_gram2112_checked : box17503_12_gram2112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2100_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2112_run box17503_12_gram2112_left_eq box17503_12_gram2112_right_eq box17503_12_gram2113_checked box17503_12_gram2114_checked

def box17503_12_gram2100 : Tree 11 := .split 2 0x938191a8 1 10 (162524551325042) box17503_12_gram2101 box17503_12_gram2112
theorem box17503_12_gram2100_checked : box17503_12_gram2100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2076_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2100_run box17503_12_gram2100_left_eq box17503_12_gram2100_right_eq box17503_12_gram2101_checked box17503_12_gram2112_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
