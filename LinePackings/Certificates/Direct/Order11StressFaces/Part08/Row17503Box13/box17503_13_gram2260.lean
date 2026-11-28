module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram2260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2238_right.bind (run row17503Orientation.signs 3 0x938191a88031))).map Grid.toRows)
private def box17503_13_gram2260_run0 : Option (Grid 11) := box17503_13_gram2260_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2260_run0_eq : (box17503_13_gram2238_right.bind (run row17503Orientation.signs 3 0x938191a88031)) = box17503_13_gram2260_run0 := by decide +kernel

private theorem box17503_13_gram2260_run : box17503_13_gram2238_right.bind (run row17503Orientation.signs 3 0x938191a88031) = box17503_13_gram2260_run0 :=
  box17503_13_gram2260_run0_eq

private def box17503_13_gram2260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2260_run0 0 0 1 10 (163102426405524) false).map Grid.toRows)
private def box17503_13_gram2260_left : Option (Grid 11) := box17503_13_gram2260_leftRows.map Grid.ofRows
private theorem box17503_13_gram2260_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2260_run0 0 0 1 10 (163102426405524) false = box17503_13_gram2260_left := by decide +kernel

private def box17503_13_gram2260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2260_run0 0 0 1 10 (163102426405524) true).map Grid.toRows)
private def box17503_13_gram2260_right : Option (Grid 11) := box17503_13_gram2260_rightRows.map Grid.ofRows
private theorem box17503_13_gram2260_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2260_run0 0 0 1 10 (163102426405524) true = box17503_13_gram2260_right := by decide +kernel

private def box17503_13_gram2261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2260_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_13_gram2261_run0 : Option (Grid 11) := box17503_13_gram2261_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2261_run0_eq : (box17503_13_gram2260_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_13_gram2261_run0 := by decide +kernel

private theorem box17503_13_gram2261_run : box17503_13_gram2260_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_13_gram2261_run0 :=
  box17503_13_gram2261_run0_eq

private def box17503_13_gram2261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2261_run0 0 0 8 10 (-39324364909653) false).map Grid.toRows)
private def box17503_13_gram2261_left : Option (Grid 11) := box17503_13_gram2261_leftRows.map Grid.ofRows
private theorem box17503_13_gram2261_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2261_run0 0 0 8 10 (-39324364909653) false = box17503_13_gram2261_left := by decide +kernel

private def box17503_13_gram2261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2261_run0 0 0 8 10 (-39324364909653) true).map Grid.toRows)
private def box17503_13_gram2261_right : Option (Grid 11) := box17503_13_gram2261_rightRows.map Grid.ofRows
private theorem box17503_13_gram2261_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2261_run0 0 0 8 10 (-39324364909653) true = box17503_13_gram2261_right := by decide +kernel

private def box17503_13_gram2262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2261_left.bind (run row17503Orientation.signs 8 0x93a884a554a1a941503191a451a454a151a453a891a851a884a1))).map Grid.toRows)
private def box17503_13_gram2262_run0 : Option (Grid 11) := box17503_13_gram2262_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2262_run0_eq : (box17503_13_gram2261_left.bind (run row17503Orientation.signs 8 0x93a884a554a1a941503191a451a454a151a453a891a851a884a1)) = box17503_13_gram2262_run0 := by decide +kernel

private def box17503_13_gram2262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2262_run0.bind (run row17503Orientation.signs 5 0x93a884a554a1a9415031))).map Grid.toRows)
private def box17503_13_gram2262_run8 : Option (Grid 11) := box17503_13_gram2262_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2262_run8_eq : (box17503_13_gram2262_run0.bind (run row17503Orientation.signs 5 0x93a884a554a1a9415031)) = box17503_13_gram2262_run8 := by decide +kernel

private theorem box17503_13_gram2262_run : box17503_13_gram2261_left.bind (run row17503Orientation.signs 13 0x93a884a554a1a941503191a451a454a151a453a891a851a884a1) = box17503_13_gram2262_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x93a884a554a1a941503191a451a454a151a453a891a851a884a1 box17503_13_gram2262_run0_eq (box17503_13_gram2262_run8_eq)

private def box17503_13_gram2262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2262_run8 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram2262_left : Option (Grid 11) := box17503_13_gram2262_leftRows.map Grid.ofRows
private theorem box17503_13_gram2262_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2262_run8 0 0 1 8 (188213684013902) false = box17503_13_gram2262_left := by decide +kernel

private def box17503_13_gram2262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2262_run8 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram2262_right : Option (Grid 11) := box17503_13_gram2262_rightRows.map Grid.ofRows
private theorem box17503_13_gram2262_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2262_run8 0 0 1 8 (188213684013902) true = box17503_13_gram2262_right := by decide +kernel

private def box17503_13_gram2263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2262_left.bind (run row17503Orientation.signs 8 0xa28582959031503195a893a8928551a4a94395a893a882a5a9434381a25151a8954384a1a381438150818031))).map Grid.toRows)
private def box17503_13_gram2263_run0 : Option (Grid 11) := box17503_13_gram2263_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2263_run0_eq : (box17503_13_gram2262_left.bind (run row17503Orientation.signs 8 0xa28582959031503195a893a8928551a4a94395a893a882a5a9434381a25151a8954384a1a381438150818031)) = box17503_13_gram2263_run0 := by decide +kernel

private def box17503_13_gram2263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2263_run0.bind (run row17503Orientation.signs 8 0xa28582959031503195a893a8928551a4a94395a893a882a5a9434381))).map Grid.toRows)
private def box17503_13_gram2263_run8 : Option (Grid 11) := box17503_13_gram2263_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2263_run8_eq : (box17503_13_gram2263_run0.bind (run row17503Orientation.signs 8 0xa28582959031503195a893a8928551a4a94395a893a882a5a9434381)) = box17503_13_gram2263_run8 := by decide +kernel

private def box17503_13_gram2263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2263_run8.bind (run row17503Orientation.signs 6 0xa28582959031503195a893a8))).map Grid.toRows)
private def box17503_13_gram2263_run16 : Option (Grid 11) := box17503_13_gram2263_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2263_run16_eq : (box17503_13_gram2263_run8.bind (run row17503Orientation.signs 6 0xa28582959031503195a893a8)) = box17503_13_gram2263_run16 := by decide +kernel

private theorem box17503_13_gram2263_run : box17503_13_gram2262_left.bind (run row17503Orientation.signs 22 0xa28582959031503195a893a8928551a4a94395a893a882a5a9434381a25151a8954384a1a381438150818031) = box17503_13_gram2263_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa28582959031503195a893a8928551a4a94395a893a882a5a9434381a25151a8954384a1a381438150818031 box17503_13_gram2263_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa28582959031503195a893a8928551a4a94395a893a882a5a9434381 box17503_13_gram2263_run8_eq (box17503_13_gram2263_run16_eq))

private def box17503_13_gram2263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2263_run16 0 0 1 10 (156913523330730) false).map Grid.toRows)
private def box17503_13_gram2263_left : Option (Grid 11) := box17503_13_gram2263_leftRows.map Grid.ofRows
private theorem box17503_13_gram2263_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2263_run16 0 0 1 10 (156913523330730) false = box17503_13_gram2263_left := by decide +kernel

private def box17503_13_gram2263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2263_run16 0 0 1 10 (156913523330730) true).map Grid.toRows)
private def box17503_13_gram2263_right : Option (Grid 11) := box17503_13_gram2263_rightRows.map Grid.ofRows
private theorem box17503_13_gram2263_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2263_run16 0 0 1 10 (156913523330730) true = box17503_13_gram2263_right := by decide +kernel

private def box17503_13_gram2264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2263_left.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a08490321093a8a0984296a285a943905243818490215064a995a893a892a85098a9435043905254a14381a25182a08490215095a893a850988295a2859285a9439052a251503182a095a893a88295928551a4a94354a14381a25182a0215095a893a853a851a850a851a4a94384a154a140a1a381a081a251))).map Grid.toRows)
private def box17503_13_gram2264_run0 : Option (Grid 11) := box17503_13_gram2264_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2264_run0_eq : (box17503_13_gram2263_left.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a08490321093a8a0984296a285a943905243818490215064a995a893a892a85098a9435043905254a14381a25182a08490215095a893a850988295a2859285a9439052a251503182a095a893a88295928551a4a94354a14381a25182a0215095a893a853a851a850a851a4a94384a154a140a1a381a081a251)) = box17503_13_gram2264_run0 := by decide +kernel

private def box17503_13_gram2264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2264_run0.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a08490321093a8a0984296a285a943905243818490215064a995a893a892a85098a9435043905254a14381a25182a08490215095a893a850988295a2859285a9439052a251503182a095a893a88295928551a4a94354a14381a25182a0215095a893a853a851a850a8))).map Grid.toRows)
private def box17503_13_gram2264_run8 : Option (Grid 11) := box17503_13_gram2264_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2264_run8_eq : (box17503_13_gram2264_run0.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a08490321093a8a0984296a285a943905243818490215064a995a893a892a85098a9435043905254a14381a25182a08490215095a893a850988295a2859285a9439052a251503182a095a893a88295928551a4a94354a14381a25182a0215095a893a853a851a850a8)) = box17503_13_gram2264_run8 := by decide +kernel

private def box17503_13_gram2264_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2264_run8.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a08490321093a8a0984296a285a943905243818490215064a995a893a892a85098a9435043905254a14381a25182a08490215095a893a850988295a2859285a9439052a251503182a095a893a88295928551a4a94354a14381))).map Grid.toRows)
private def box17503_13_gram2264_run16 : Option (Grid 11) := box17503_13_gram2264_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2264_run16_eq : (box17503_13_gram2264_run8.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a08490321093a8a0984296a285a943905243818490215064a995a893a892a85098a9435043905254a14381a25182a08490215095a893a850988295a2859285a9439052a251503182a095a893a88295928551a4a94354a14381)) = box17503_13_gram2264_run16 := by decide +kernel

private def box17503_13_gram2264_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2264_run16.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a08490321093a8a0984296a285a943905243818490215064a995a893a892a85098a9435043905254a14381a25182a08490215095a893a850988295a2859285a9439052a251503182a0))).map Grid.toRows)
private def box17503_13_gram2264_run24 : Option (Grid 11) := box17503_13_gram2264_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2264_run24_eq : (box17503_13_gram2264_run16.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a08490321093a8a0984296a285a943905243818490215064a995a893a892a85098a9435043905254a14381a25182a08490215095a893a850988295a2859285a9439052a251503182a0)) = box17503_13_gram2264_run24 := by decide +kernel

private def box17503_13_gram2264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2264_run24.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a08490321093a8a0984296a285a943905243818490215064a995a893a892a85098a9435043905254a14381a25182a08490215095a893a85098))).map Grid.toRows)
private def box17503_13_gram2264_run32 : Option (Grid 11) := box17503_13_gram2264_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2264_run32_eq : (box17503_13_gram2264_run24.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a08490321093a8a0984296a285a943905243818490215064a995a893a892a85098a9435043905254a14381a25182a08490215095a893a85098)) = box17503_13_gram2264_run32 := by decide +kernel

private def box17503_13_gram2264_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2264_run32.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a08490321093a8a0984296a285a943905243818490215064a995a893a892a85098a9435043905254a1))).map Grid.toRows)
private def box17503_13_gram2264_run40 : Option (Grid 11) := box17503_13_gram2264_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2264_run40_eq : (box17503_13_gram2264_run32.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a08490321093a8a0984296a285a943905243818490215064a995a893a892a85098a9435043905254a1)) = box17503_13_gram2264_run40 := by decide +kernel

private def box17503_13_gram2264_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2264_run40.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a08490321093a8a0984296a285a943905243818490215064a9))).map Grid.toRows)
private def box17503_13_gram2264_run48 : Option (Grid 11) := box17503_13_gram2264_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2264_run48_eq : (box17503_13_gram2264_run40.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a08490321093a8a0984296a285a943905243818490215064a9)) = box17503_13_gram2264_run48 := by decide +kernel

private def box17503_13_gram2264_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2264_run48.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a08490321093a8a098))).map Grid.toRows)
private def box17503_13_gram2264_run56 : Option (Grid 11) := box17503_13_gram2264_run56Rows.map Grid.ofRows
private theorem box17503_13_gram2264_run56_eq : (box17503_13_gram2264_run48.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a08490321093a8a098)) = box17503_13_gram2264_run56 := by decide +kernel

private def box17503_13_gram2264_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2264_run56.bind (run row17503Orientation.signs 4 0x3210325421544293))).map Grid.toRows)
private def box17503_13_gram2264_run64 : Option (Grid 11) := box17503_13_gram2264_run64Rows.map Grid.ofRows
private theorem box17503_13_gram2264_run64_eq : (box17503_13_gram2264_run56.bind (run row17503Orientation.signs 4 0x3210325421544293)) = box17503_13_gram2264_run64 := by decide +kernel

private theorem box17503_13_gram2264_run : box17503_13_gram2263_left.bind (run row17503Orientation.signs 68 0x321032542154429392434381425121a08490321093a8a0984296a285a943905243818490215064a995a893a892a85098a9435043905254a14381a25182a08490215095a893a850988295a2859285a9439052a251503182a095a893a88295928551a4a94354a14381a25182a0215095a893a853a851a850a851a4a94384a154a140a1a381a081a251) = box17503_13_gram2264_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x321032542154429392434381425121a08490321093a8a0984296a285a943905243818490215064a995a893a892a85098a9435043905254a14381a25182a08490215095a893a850988295a2859285a9439052a251503182a095a893a88295928551a4a94354a14381a25182a0215095a893a853a851a850a851a4a94384a154a140a1a381a081a251 box17503_13_gram2264_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x321032542154429392434381425121a08490321093a8a0984296a285a943905243818490215064a995a893a892a85098a9435043905254a14381a25182a08490215095a893a850988295a2859285a9439052a251503182a095a893a88295928551a4a94354a14381a25182a0215095a893a853a851a850a8 box17503_13_gram2264_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x321032542154429392434381425121a08490321093a8a0984296a285a943905243818490215064a995a893a892a85098a9435043905254a14381a25182a08490215095a893a850988295a2859285a9439052a251503182a095a893a88295928551a4a94354a14381 box17503_13_gram2264_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x321032542154429392434381425121a08490321093a8a0984296a285a943905243818490215064a995a893a892a85098a9435043905254a14381a25182a08490215095a893a850988295a2859285a9439052a251503182a0 box17503_13_gram2264_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x321032542154429392434381425121a08490321093a8a0984296a285a943905243818490215064a995a893a892a85098a9435043905254a14381a25182a08490215095a893a85098 box17503_13_gram2264_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x321032542154429392434381425121a08490321093a8a0984296a285a943905243818490215064a995a893a892a85098a9435043905254a1 box17503_13_gram2264_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x321032542154429392434381425121a08490321093a8a0984296a285a943905243818490215064a9 box17503_13_gram2264_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x321032542154429392434381425121a08490321093a8a098 box17503_13_gram2264_run56_eq (box17503_13_gram2264_run64_eq))))))))

def box17503_13_gram2264 : Tree 11 := .close 68 0x321032542154429392434381425121a08490321093a8a0984296a285a943905243818490215064a995a893a892a85098a9435043905254a14381a25182a08490215095a893a850988295a2859285a9439052a251503182a095a893a88295928551a4a94354a14381a25182a0215095a893a853a851a850a851a4a94384a154a140a1a381a081a251
private theorem box17503_13_gram2264_checked : box17503_13_gram2264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2263_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2264_run (by decide +kernel)

private def box17503_13_gram2265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2263_right.bind (run row17503Orientation.signs 8 0x943292a142a1a2919231a9213290a2809280923091302130321082a932a993a8429682a58295a285a943904390524381a2518490215064a995a893a892a8509884a582a5829591a451a4a943905254a192a14381a25142515031215095a893a851a850a891a451a4a94384a154a140a1a381a081a031))).map Grid.toRows)
private def box17503_13_gram2265_run0 : Option (Grid 11) := box17503_13_gram2265_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2265_run0_eq : (box17503_13_gram2263_right.bind (run row17503Orientation.signs 8 0x943292a142a1a2919231a9213290a2809280923091302130321082a932a993a8429682a58295a285a943904390524381a2518490215064a995a893a892a8509884a582a5829591a451a4a943905254a192a14381a25142515031215095a893a851a850a891a451a4a94384a154a140a1a381a081a031)) = box17503_13_gram2265_run0 := by decide +kernel

private def box17503_13_gram2265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2265_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a2919231a9213290a2809280923091302130321082a932a993a8429682a58295a285a943904390524381a2518490215064a995a893a892a8509884a582a5829591a451a4a943905254a192a14381a25142515031215095a893a851a850a891a4))).map Grid.toRows)
private def box17503_13_gram2265_run8 : Option (Grid 11) := box17503_13_gram2265_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2265_run8_eq : (box17503_13_gram2265_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a2919231a9213290a2809280923091302130321082a932a993a8429682a58295a285a943904390524381a2518490215064a995a893a892a8509884a582a5829591a451a4a943905254a192a14381a25142515031215095a893a851a850a891a4)) = box17503_13_gram2265_run8 := by decide +kernel

private def box17503_13_gram2265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2265_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a2919231a9213290a2809280923091302130321082a932a993a8429682a58295a285a943904390524381a2518490215064a995a893a892a8509884a582a5829591a451a4a943905254a192a14381a251))).map Grid.toRows)
private def box17503_13_gram2265_run16 : Option (Grid 11) := box17503_13_gram2265_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2265_run16_eq : (box17503_13_gram2265_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a2919231a9213290a2809280923091302130321082a932a993a8429682a58295a285a943904390524381a2518490215064a995a893a892a8509884a582a5829591a451a4a943905254a192a14381a251)) = box17503_13_gram2265_run16 := by decide +kernel

private def box17503_13_gram2265_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2265_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a2919231a9213290a2809280923091302130321082a932a993a8429682a58295a285a943904390524381a2518490215064a995a893a892a8509884a582a58295))).map Grid.toRows)
private def box17503_13_gram2265_run24 : Option (Grid 11) := box17503_13_gram2265_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2265_run24_eq : (box17503_13_gram2265_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a2919231a9213290a2809280923091302130321082a932a993a8429682a58295a285a943904390524381a2518490215064a995a893a892a8509884a582a58295)) = box17503_13_gram2265_run24 := by decide +kernel

private def box17503_13_gram2265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2265_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a2919231a9213290a2809280923091302130321082a932a993a8429682a58295a285a943904390524381a25184902150))).map Grid.toRows)
private def box17503_13_gram2265_run32 : Option (Grid 11) := box17503_13_gram2265_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2265_run32_eq : (box17503_13_gram2265_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a2919231a9213290a2809280923091302130321082a932a993a8429682a58295a285a943904390524381a25184902150)) = box17503_13_gram2265_run32 := by decide +kernel

private def box17503_13_gram2265_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2265_run32.bind (run row17503Orientation.signs 8 0x943292a142a1a2919231a9213290a2809280923091302130321082a932a993a8429682a58295))).map Grid.toRows)
private def box17503_13_gram2265_run40 : Option (Grid 11) := box17503_13_gram2265_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2265_run40_eq : (box17503_13_gram2265_run32.bind (run row17503Orientation.signs 8 0x943292a142a1a2919231a9213290a2809280923091302130321082a932a993a8429682a58295)) = box17503_13_gram2265_run40 := by decide +kernel

private def box17503_13_gram2265_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2265_run40.bind (run row17503Orientation.signs 8 0x943292a142a1a2919231a9213290a280928092309130))).map Grid.toRows)
private def box17503_13_gram2265_run48 : Option (Grid 11) := box17503_13_gram2265_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2265_run48_eq : (box17503_13_gram2265_run40.bind (run row17503Orientation.signs 8 0x943292a142a1a2919231a9213290a280928092309130)) = box17503_13_gram2265_run48 := by decide +kernel

private def box17503_13_gram2265_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2265_run48.bind (run row17503Orientation.signs 3 0x943292a142a1))).map Grid.toRows)
private def box17503_13_gram2265_run56 : Option (Grid 11) := box17503_13_gram2265_run56Rows.map Grid.ofRows
private theorem box17503_13_gram2265_run56_eq : (box17503_13_gram2265_run48.bind (run row17503Orientation.signs 3 0x943292a142a1)) = box17503_13_gram2265_run56 := by decide +kernel

private theorem box17503_13_gram2265_run : box17503_13_gram2263_right.bind (run row17503Orientation.signs 59 0x943292a142a1a2919231a9213290a2809280923091302130321082a932a993a8429682a58295a285a943904390524381a2518490215064a995a893a892a8509884a582a5829591a451a4a943905254a192a14381a25142515031215095a893a851a850a891a451a4a94384a154a140a1a381a081a031) = box17503_13_gram2265_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x943292a142a1a2919231a9213290a2809280923091302130321082a932a993a8429682a58295a285a943904390524381a2518490215064a995a893a892a8509884a582a5829591a451a4a943905254a192a14381a25142515031215095a893a851a850a891a451a4a94384a154a140a1a381a081a031 box17503_13_gram2265_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x943292a142a1a2919231a9213290a2809280923091302130321082a932a993a8429682a58295a285a943904390524381a2518490215064a995a893a892a8509884a582a5829591a451a4a943905254a192a14381a25142515031215095a893a851a850a891a4 box17503_13_gram2265_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x943292a142a1a2919231a9213290a2809280923091302130321082a932a993a8429682a58295a285a943904390524381a2518490215064a995a893a892a8509884a582a5829591a451a4a943905254a192a14381a251 box17503_13_gram2265_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x943292a142a1a2919231a9213290a2809280923091302130321082a932a993a8429682a58295a285a943904390524381a2518490215064a995a893a892a8509884a582a58295 box17503_13_gram2265_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x943292a142a1a2919231a9213290a2809280923091302130321082a932a993a8429682a58295a285a943904390524381a25184902150 box17503_13_gram2265_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x943292a142a1a2919231a9213290a2809280923091302130321082a932a993a8429682a58295 box17503_13_gram2265_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x943292a142a1a2919231a9213290a280928092309130 box17503_13_gram2265_run48_eq (box17503_13_gram2265_run56_eq)))))))

def box17503_13_gram2265 : Tree 11 := .close 59 0x943292a142a1a2919231a9213290a2809280923091302130321082a932a993a8429682a58295a285a943904390524381a2518490215064a995a893a892a8509884a582a5829591a451a4a943905254a192a14381a25142515031215095a893a851a850a891a451a4a94384a154a140a1a381a081a031
private theorem box17503_13_gram2265_checked : box17503_13_gram2265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2263_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2265_run (by decide +kernel)

def box17503_13_gram2263 : Tree 11 := .split 22 0xa28582959031503195a893a8928551a4a94395a893a882a5a9434381a25151a8954384a1a381438150818031 1 10 (156913523330730) box17503_13_gram2264 box17503_13_gram2265
private theorem box17503_13_gram2263_checked : box17503_13_gram2263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2262_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2263_run box17503_13_gram2263_left_eq box17503_13_gram2263_right_eq box17503_13_gram2264_checked box17503_13_gram2265_checked

private def box17503_13_gram2266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2262_right.bind (run row17503Orientation.signs 8 0x439292a14381a2514251849032902130321032a993a8a9439052438150818451a251925190319180215095a893a892a882a5829591a451a4a943905254a192a140a143818451a25190315031215095a893a891a851a891a4a083a943954384a1a3814381508184518031))).map Grid.toRows)
private def box17503_13_gram2266_run0 : Option (Grid 11) := box17503_13_gram2266_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2266_run0_eq : (box17503_13_gram2262_right.bind (run row17503Orientation.signs 8 0x439292a14381a2514251849032902130321032a993a8a9439052438150818451a251925190319180215095a893a892a882a5829591a451a4a943905254a192a140a143818451a25190315031215095a893a891a851a891a4a083a943954384a1a3814381508184518031)) = box17503_13_gram2266_run0 := by decide +kernel

private def box17503_13_gram2266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2266_run0.bind (run row17503Orientation.signs 8 0x439292a14381a2514251849032902130321032a993a8a9439052438150818451a251925190319180215095a893a892a882a5829591a451a4a943905254a192a140a143818451a25190315031215095a893a891a851a891a4a083))).map Grid.toRows)
private def box17503_13_gram2266_run8 : Option (Grid 11) := box17503_13_gram2266_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2266_run8_eq : (box17503_13_gram2266_run0.bind (run row17503Orientation.signs 8 0x439292a14381a2514251849032902130321032a993a8a9439052438150818451a251925190319180215095a893a892a882a5829591a451a4a943905254a192a140a143818451a25190315031215095a893a891a851a891a4a083)) = box17503_13_gram2266_run8 := by decide +kernel

private def box17503_13_gram2266_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2266_run8.bind (run row17503Orientation.signs 8 0x439292a14381a2514251849032902130321032a993a8a9439052438150818451a251925190319180215095a893a892a882a5829591a451a4a943905254a192a140a143818451a2519031))).map Grid.toRows)
private def box17503_13_gram2266_run16 : Option (Grid 11) := box17503_13_gram2266_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2266_run16_eq : (box17503_13_gram2266_run8.bind (run row17503Orientation.signs 8 0x439292a14381a2514251849032902130321032a993a8a9439052438150818451a251925190319180215095a893a892a882a5829591a451a4a943905254a192a140a143818451a2519031)) = box17503_13_gram2266_run16 := by decide +kernel

private def box17503_13_gram2266_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2266_run16.bind (run row17503Orientation.signs 8 0x439292a14381a2514251849032902130321032a993a8a9439052438150818451a251925190319180215095a893a892a882a5829591a451a4a943))).map Grid.toRows)
private def box17503_13_gram2266_run24 : Option (Grid 11) := box17503_13_gram2266_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2266_run24_eq : (box17503_13_gram2266_run16.bind (run row17503Orientation.signs 8 0x439292a14381a2514251849032902130321032a993a8a9439052438150818451a251925190319180215095a893a892a882a5829591a451a4a943)) = box17503_13_gram2266_run24 := by decide +kernel

private def box17503_13_gram2266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2266_run24.bind (run row17503Orientation.signs 8 0x439292a14381a2514251849032902130321032a993a8a9439052438150818451a2519251903191802150))).map Grid.toRows)
private def box17503_13_gram2266_run32 : Option (Grid 11) := box17503_13_gram2266_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2266_run32_eq : (box17503_13_gram2266_run24.bind (run row17503Orientation.signs 8 0x439292a14381a2514251849032902130321032a993a8a9439052438150818451a2519251903191802150)) = box17503_13_gram2266_run32 := by decide +kernel

private def box17503_13_gram2266_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2266_run32.bind (run row17503Orientation.signs 8 0x439292a14381a2514251849032902130321032a993a8a9439052))).map Grid.toRows)
private def box17503_13_gram2266_run40 : Option (Grid 11) := box17503_13_gram2266_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2266_run40_eq : (box17503_13_gram2266_run32.bind (run row17503Orientation.signs 8 0x439292a14381a2514251849032902130321032a993a8a9439052)) = box17503_13_gram2266_run40 := by decide +kernel

private def box17503_13_gram2266_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2266_run40.bind (run row17503Orientation.signs 5 0x439292a14381a2514251))).map Grid.toRows)
private def box17503_13_gram2266_run48 : Option (Grid 11) := box17503_13_gram2266_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2266_run48_eq : (box17503_13_gram2266_run40.bind (run row17503Orientation.signs 5 0x439292a14381a2514251)) = box17503_13_gram2266_run48 := by decide +kernel

private theorem box17503_13_gram2266_run : box17503_13_gram2262_right.bind (run row17503Orientation.signs 53 0x439292a14381a2514251849032902130321032a993a8a9439052438150818451a251925190319180215095a893a892a882a5829591a451a4a943905254a192a140a143818451a25190315031215095a893a891a851a891a4a083a943954384a1a3814381508184518031) = box17503_13_gram2266_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x439292a14381a2514251849032902130321032a993a8a9439052438150818451a251925190319180215095a893a892a882a5829591a451a4a943905254a192a140a143818451a25190315031215095a893a891a851a891a4a083a943954384a1a3814381508184518031 box17503_13_gram2266_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x439292a14381a2514251849032902130321032a993a8a9439052438150818451a251925190319180215095a893a892a882a5829591a451a4a943905254a192a140a143818451a25190315031215095a893a891a851a891a4a083 box17503_13_gram2266_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x439292a14381a2514251849032902130321032a993a8a9439052438150818451a251925190319180215095a893a892a882a5829591a451a4a943905254a192a140a143818451a2519031 box17503_13_gram2266_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x439292a14381a2514251849032902130321032a993a8a9439052438150818451a251925190319180215095a893a892a882a5829591a451a4a943 box17503_13_gram2266_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x439292a14381a2514251849032902130321032a993a8a9439052438150818451a2519251903191802150 box17503_13_gram2266_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x439292a14381a2514251849032902130321032a993a8a9439052 box17503_13_gram2266_run40_eq (box17503_13_gram2266_run48_eq))))))

def box17503_13_gram2266 : Tree 11 := .close 53 0x439292a14381a2514251849032902130321032a993a8a9439052438150818451a251925190319180215095a893a892a882a5829591a451a4a943905254a192a140a143818451a25190315031215095a893a891a851a891a4a083a943954384a1a3814381508184518031
private theorem box17503_13_gram2266_checked : box17503_13_gram2266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2262_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2266_run (by decide +kernel)

def box17503_13_gram2262 : Tree 11 := .split 13 0x93a884a554a1a941503191a451a454a151a453a891a851a884a1 1 8 (188213684013902) box17503_13_gram2263 box17503_13_gram2266
private theorem box17503_13_gram2262_checked : box17503_13_gram2262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2261_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2262_run box17503_13_gram2262_left_eq box17503_13_gram2262_right_eq box17503_13_gram2263_checked box17503_13_gram2266_checked

private def box17503_13_gram2267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2261_right.bind (run row17503Orientation.signs 8 0x503193a884a551a454a151a454a1a94191a451a4a94153a851a8))).map Grid.toRows)
private def box17503_13_gram2267_run0 : Option (Grid 11) := box17503_13_gram2267_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2267_run0_eq : (box17503_13_gram2261_right.bind (run row17503Orientation.signs 8 0x503193a884a551a454a151a454a1a94191a451a4a94153a851a8)) = box17503_13_gram2267_run0 := by decide +kernel

private def box17503_13_gram2267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2267_run0.bind (run row17503Orientation.signs 5 0x503193a884a551a454a1))).map Grid.toRows)
private def box17503_13_gram2267_run8 : Option (Grid 11) := box17503_13_gram2267_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2267_run8_eq : (box17503_13_gram2267_run0.bind (run row17503Orientation.signs 5 0x503193a884a551a454a1)) = box17503_13_gram2267_run8 := by decide +kernel

private theorem box17503_13_gram2267_run : box17503_13_gram2261_right.bind (run row17503Orientation.signs 13 0x503193a884a551a454a151a454a1a94191a451a4a94153a851a8) = box17503_13_gram2267_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x503193a884a551a454a151a454a1a94191a451a4a94153a851a8 box17503_13_gram2267_run0_eq (box17503_13_gram2267_run8_eq)

private def box17503_13_gram2267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2267_run8 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram2267_left : Option (Grid 11) := box17503_13_gram2267_leftRows.map Grid.ofRows
private theorem box17503_13_gram2267_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2267_run8 0 0 1 8 (188213684013902) false = box17503_13_gram2267_left := by decide +kernel

private def box17503_13_gram2267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2267_run8 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram2267_right : Option (Grid 11) := box17503_13_gram2267_rightRows.map Grid.ofRows
private theorem box17503_13_gram2267_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2267_run8 0 0 1 8 (188213684013902) true = box17503_13_gram2267_right := by decide +kernel

private def box17503_13_gram2268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2267_left.bind (run row17503Orientation.signs 8 0x928595a893a882a5a94395434381a251903193a853a8a94384a1a381438150818031))).map Grid.toRows)
private def box17503_13_gram2268_run0 : Option (Grid 11) := box17503_13_gram2268_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2268_run0_eq : (box17503_13_gram2267_left.bind (run row17503Orientation.signs 8 0x928595a893a882a5a94395434381a251903193a853a8a94384a1a381438150818031)) = box17503_13_gram2268_run0 := by decide +kernel

private def box17503_13_gram2268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2268_run0.bind (run row17503Orientation.signs 8 0x928595a893a882a5a94395434381a2519031))).map Grid.toRows)
private def box17503_13_gram2268_run8 : Option (Grid 11) := box17503_13_gram2268_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2268_run8_eq : (box17503_13_gram2268_run0.bind (run row17503Orientation.signs 8 0x928595a893a882a5a94395434381a2519031)) = box17503_13_gram2268_run8 := by decide +kernel

private def box17503_13_gram2268_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2268_run8.bind (run row17503Orientation.signs 1 0x9285))).map Grid.toRows)
private def box17503_13_gram2268_run16 : Option (Grid 11) := box17503_13_gram2268_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2268_run16_eq : (box17503_13_gram2268_run8.bind (run row17503Orientation.signs 1 0x9285)) = box17503_13_gram2268_run16 := by decide +kernel

private theorem box17503_13_gram2268_run : box17503_13_gram2267_left.bind (run row17503Orientation.signs 17 0x928595a893a882a5a94395434381a251903193a853a8a94384a1a381438150818031) = box17503_13_gram2268_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x928595a893a882a5a94395434381a251903193a853a8a94384a1a381438150818031 box17503_13_gram2268_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x928595a893a882a5a94395434381a2519031 box17503_13_gram2268_run8_eq (box17503_13_gram2268_run16_eq))

private def box17503_13_gram2268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2268_run16 0 0 8 10 (-33135461834859) false).map Grid.toRows)
private def box17503_13_gram2268_left : Option (Grid 11) := box17503_13_gram2268_leftRows.map Grid.ofRows
private theorem box17503_13_gram2268_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2268_run16 0 0 8 10 (-33135461834859) false = box17503_13_gram2268_left := by decide +kernel

private def box17503_13_gram2268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2268_run16 0 0 8 10 (-33135461834859) true).map Grid.toRows)
private def box17503_13_gram2268_right : Option (Grid 11) := box17503_13_gram2268_rightRows.map Grid.ofRows
private theorem box17503_13_gram2268_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2268_run16 0 0 8 10 (-33135461834859) true = box17503_13_gram2268_right := by decide +kernel

private def box17503_13_gram2269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2268_left.bind (run row17503Orientation.signs 8 0xa290a28082a992a890a8a298a09882a58295a94392434381a25142518490215095a893a85098a94390524381503195a853a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram2269_run0 : Option (Grid 11) := box17503_13_gram2269_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2269_run0_eq : (box17503_13_gram2268_left.bind (run row17503Orientation.signs 8 0xa290a28082a992a890a8a298a09882a58295a94392434381a25142518490215095a893a85098a94390524381503195a853a851a850a8a94384a140a1a381a081)) = box17503_13_gram2269_run0 := by decide +kernel

private def box17503_13_gram2269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2269_run0.bind (run row17503Orientation.signs 8 0xa290a28082a992a890a8a298a09882a58295a94392434381a25142518490215095a893a85098a94390524381503195a8))).map Grid.toRows)
private def box17503_13_gram2269_run8 : Option (Grid 11) := box17503_13_gram2269_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2269_run8_eq : (box17503_13_gram2269_run0.bind (run row17503Orientation.signs 8 0xa290a28082a992a890a8a298a09882a58295a94392434381a25142518490215095a893a85098a94390524381503195a8)) = box17503_13_gram2269_run8 := by decide +kernel

private def box17503_13_gram2269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2269_run8.bind (run row17503Orientation.signs 8 0xa290a28082a992a890a8a298a09882a58295a94392434381a251425184902150))).map Grid.toRows)
private def box17503_13_gram2269_run16 : Option (Grid 11) := box17503_13_gram2269_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2269_run16_eq : (box17503_13_gram2269_run8.bind (run row17503Orientation.signs 8 0xa290a28082a992a890a8a298a09882a58295a94392434381a251425184902150)) = box17503_13_gram2269_run16 := by decide +kernel

private def box17503_13_gram2269_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2269_run16.bind (run row17503Orientation.signs 8 0xa290a28082a992a890a8a298a09882a5))).map Grid.toRows)
private def box17503_13_gram2269_run24 : Option (Grid 11) := box17503_13_gram2269_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2269_run24_eq : (box17503_13_gram2269_run16.bind (run row17503Orientation.signs 8 0xa290a28082a992a890a8a298a09882a5)) = box17503_13_gram2269_run24 := by decide +kernel

private theorem box17503_13_gram2269_run : box17503_13_gram2268_left.bind (run row17503Orientation.signs 32 0xa290a28082a992a890a8a298a09882a58295a94392434381a25142518490215095a893a85098a94390524381503195a853a851a850a8a94384a140a1a381a081) = box17503_13_gram2269_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa290a28082a992a890a8a298a09882a58295a94392434381a25142518490215095a893a85098a94390524381503195a853a851a850a8a94384a140a1a381a081 box17503_13_gram2269_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa290a28082a992a890a8a298a09882a58295a94392434381a25142518490215095a893a85098a94390524381503195a8 box17503_13_gram2269_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa290a28082a992a890a8a298a09882a58295a94392434381a251425184902150 box17503_13_gram2269_run16_eq (box17503_13_gram2269_run24_eq)))

def box17503_13_gram2269 : Tree 11 := .close 32 0xa290a28082a992a890a8a298a09882a58295a94392434381a25142518490215095a893a85098a94390524381503195a853a851a850a8a94384a140a1a381a081
private theorem box17503_13_gram2269_checked : box17503_13_gram2269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2268_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2269_run (by decide +kernel)

private def box17503_13_gram2270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2268_right.bind (run row17503Orientation.signs 8 0x9084905250a140a19541a04184909180913040989285905254a1503195a853a851a890a850a882a5a94384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram2270_run0 : Option (Grid 11) := box17503_13_gram2270_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2270_run0_eq : (box17503_13_gram2268_right.bind (run row17503Orientation.signs 8 0x9084905250a140a19541a04184909180913040989285905254a1503195a853a851a890a850a882a5a94384a140a1a381a081)) = box17503_13_gram2270_run0 := by decide +kernel

private def box17503_13_gram2270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2270_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a19541a04184909180913040989285905254a1503195a853a851a8))).map Grid.toRows)
private def box17503_13_gram2270_run8 : Option (Grid 11) := box17503_13_gram2270_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2270_run8_eq : (box17503_13_gram2270_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a19541a04184909180913040989285905254a1503195a853a851a8)) = box17503_13_gram2270_run8 := by decide +kernel

private def box17503_13_gram2270_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2270_run8.bind (run row17503Orientation.signs 8 0x9084905250a140a19541a041849091809130))).map Grid.toRows)
private def box17503_13_gram2270_run16 : Option (Grid 11) := box17503_13_gram2270_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2270_run16_eq : (box17503_13_gram2270_run8.bind (run row17503Orientation.signs 8 0x9084905250a140a19541a041849091809130)) = box17503_13_gram2270_run16 := by decide +kernel

private def box17503_13_gram2270_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2270_run16.bind (run row17503Orientation.signs 1 0x9084))).map Grid.toRows)
private def box17503_13_gram2270_run24 : Option (Grid 11) := box17503_13_gram2270_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2270_run24_eq : (box17503_13_gram2270_run16.bind (run row17503Orientation.signs 1 0x9084)) = box17503_13_gram2270_run24 := by decide +kernel

private theorem box17503_13_gram2270_run : box17503_13_gram2268_right.bind (run row17503Orientation.signs 25 0x9084905250a140a19541a04184909180913040989285905254a1503195a853a851a890a850a882a5a94384a140a1a381a081) = box17503_13_gram2270_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x9084905250a140a19541a04184909180913040989285905254a1503195a853a851a890a850a882a5a94384a140a1a381a081 box17503_13_gram2270_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x9084905250a140a19541a04184909180913040989285905254a1503195a853a851a8 box17503_13_gram2270_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x9084905250a140a19541a041849091809130 box17503_13_gram2270_run16_eq (box17503_13_gram2270_run24_eq)))

def box17503_13_gram2270 : Tree 11 := .close 25 0x9084905250a140a19541a04184909180913040989285905254a1503195a853a851a890a850a882a5a94384a140a1a381a081
private theorem box17503_13_gram2270_checked : box17503_13_gram2270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2268_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2270_run (by decide +kernel)

def box17503_13_gram2268 : Tree 11 := .split 17 0x928595a893a882a5a94395434381a251903193a853a8a94384a1a381438150818031 8 10 (-33135461834859) box17503_13_gram2269 box17503_13_gram2270
private theorem box17503_13_gram2268_checked : box17503_13_gram2268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2267_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2268_run box17503_13_gram2268_left_eq box17503_13_gram2268_right_eq box17503_13_gram2269_checked box17503_13_gram2270_checked

private def box17503_13_gram2271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2267_right.bind (run row17503Orientation.signs 8 0x3210329421544293924343814251849021504210321093a8409884a5a943905254a192a140a143818451a25190315031215095a893a891a851a891a4a083a9439543a38153814381a081508184518031))).map Grid.toRows)
private def box17503_13_gram2271_run0 : Option (Grid 11) := box17503_13_gram2271_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2271_run0_eq : (box17503_13_gram2267_right.bind (run row17503Orientation.signs 8 0x3210329421544293924343814251849021504210321093a8409884a5a943905254a192a140a143818451a25190315031215095a893a891a851a891a4a083a9439543a38153814381a081508184518031)) = box17503_13_gram2271_run0 := by decide +kernel

private def box17503_13_gram2271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2271_run0.bind (run row17503Orientation.signs 8 0x3210329421544293924343814251849021504210321093a8409884a5a943905254a192a140a143818451a25190315031215095a893a891a851a891a4a083a943))).map Grid.toRows)
private def box17503_13_gram2271_run8 : Option (Grid 11) := box17503_13_gram2271_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2271_run8_eq : (box17503_13_gram2271_run0.bind (run row17503Orientation.signs 8 0x3210329421544293924343814251849021504210321093a8409884a5a943905254a192a140a143818451a25190315031215095a893a891a851a891a4a083a943)) = box17503_13_gram2271_run8 := by decide +kernel

private def box17503_13_gram2271_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2271_run8.bind (run row17503Orientation.signs 8 0x3210329421544293924343814251849021504210321093a8409884a5a943905254a192a140a143818451a25190315031))).map Grid.toRows)
private def box17503_13_gram2271_run16 : Option (Grid 11) := box17503_13_gram2271_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2271_run16_eq : (box17503_13_gram2271_run8.bind (run row17503Orientation.signs 8 0x3210329421544293924343814251849021504210321093a8409884a5a943905254a192a140a143818451a25190315031)) = box17503_13_gram2271_run16 := by decide +kernel

private def box17503_13_gram2271_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2271_run16.bind (run row17503Orientation.signs 8 0x3210329421544293924343814251849021504210321093a8409884a5a9439052))).map Grid.toRows)
private def box17503_13_gram2271_run24 : Option (Grid 11) := box17503_13_gram2271_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2271_run24_eq : (box17503_13_gram2271_run16.bind (run row17503Orientation.signs 8 0x3210329421544293924343814251849021504210321093a8409884a5a9439052)) = box17503_13_gram2271_run24 := by decide +kernel

private def box17503_13_gram2271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2271_run24.bind (run row17503Orientation.signs 8 0x32103294215442939243438142518490))).map Grid.toRows)
private def box17503_13_gram2271_run32 : Option (Grid 11) := box17503_13_gram2271_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2271_run32_eq : (box17503_13_gram2271_run24.bind (run row17503Orientation.signs 8 0x32103294215442939243438142518490)) = box17503_13_gram2271_run32 := by decide +kernel

private theorem box17503_13_gram2271_run : box17503_13_gram2267_right.bind (run row17503Orientation.signs 40 0x3210329421544293924343814251849021504210321093a8409884a5a943905254a192a140a143818451a25190315031215095a893a891a851a891a4a083a9439543a38153814381a081508184518031) = box17503_13_gram2271_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x3210329421544293924343814251849021504210321093a8409884a5a943905254a192a140a143818451a25190315031215095a893a891a851a891a4a083a9439543a38153814381a081508184518031 box17503_13_gram2271_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x3210329421544293924343814251849021504210321093a8409884a5a943905254a192a140a143818451a25190315031215095a893a891a851a891a4a083a943 box17503_13_gram2271_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x3210329421544293924343814251849021504210321093a8409884a5a943905254a192a140a143818451a25190315031 box17503_13_gram2271_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x3210329421544293924343814251849021504210321093a8409884a5a9439052 box17503_13_gram2271_run24_eq (box17503_13_gram2271_run32_eq))))

def box17503_13_gram2271 : Tree 11 := .close 40 0x3210329421544293924343814251849021504210321093a8409884a5a943905254a192a140a143818451a25190315031215095a893a891a851a891a4a083a9439543a38153814381a081508184518031
private theorem box17503_13_gram2271_checked : box17503_13_gram2271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2267_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2271_run (by decide +kernel)

def box17503_13_gram2267 : Tree 11 := .split 13 0x503193a884a551a454a151a454a1a94191a451a4a94153a851a8 1 8 (188213684013902) box17503_13_gram2268 box17503_13_gram2271
private theorem box17503_13_gram2267_checked : box17503_13_gram2267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2261_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2267_run box17503_13_gram2267_left_eq box17503_13_gram2267_right_eq box17503_13_gram2268_checked box17503_13_gram2271_checked

def box17503_13_gram2261 : Tree 11 := .split 1 0xa371 8 10 (-39324364909653) box17503_13_gram2262 box17503_13_gram2267
private theorem box17503_13_gram2261_checked : box17503_13_gram2261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2260_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2261_run box17503_13_gram2261_left_eq box17503_13_gram2261_right_eq box17503_13_gram2262_checked box17503_13_gram2267_checked

private def box17503_13_gram2272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2260_right.bind (run row17503Orientation.signs 8 0x508191a451a454a1a941503151a454a191a451a487a354a1a941a31053a891a851a891a451a487a184a1a081a031))).map Grid.toRows)
private def box17503_13_gram2272_run0 : Option (Grid 11) := box17503_13_gram2272_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2272_run0_eq : (box17503_13_gram2260_right.bind (run row17503Orientation.signs 8 0x508191a451a454a1a941503151a454a191a451a487a354a1a941a31053a891a851a891a451a487a184a1a081a031)) = box17503_13_gram2272_run0 := by decide +kernel

private def box17503_13_gram2272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2272_run0.bind (run row17503Orientation.signs 8 0x508191a451a454a1a941503151a454a191a451a487a354a1a941a31053a8))).map Grid.toRows)
private def box17503_13_gram2272_run8 : Option (Grid 11) := box17503_13_gram2272_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2272_run8_eq : (box17503_13_gram2272_run0.bind (run row17503Orientation.signs 8 0x508191a451a454a1a941503151a454a191a451a487a354a1a941a31053a8)) = box17503_13_gram2272_run8 := by decide +kernel

private def box17503_13_gram2272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2272_run8.bind (run row17503Orientation.signs 7 0x508191a451a454a1a941503151a4))).map Grid.toRows)
private def box17503_13_gram2272_run16 : Option (Grid 11) := box17503_13_gram2272_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2272_run16_eq : (box17503_13_gram2272_run8.bind (run row17503Orientation.signs 7 0x508191a451a454a1a941503151a4)) = box17503_13_gram2272_run16 := by decide +kernel

private theorem box17503_13_gram2272_run : box17503_13_gram2260_right.bind (run row17503Orientation.signs 23 0x508191a451a454a1a941503151a454a191a451a487a354a1a941a31053a891a851a891a451a487a184a1a081a031) = box17503_13_gram2272_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x508191a451a454a1a941503151a454a191a451a487a354a1a941a31053a891a851a891a451a487a184a1a081a031 box17503_13_gram2272_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x508191a451a454a1a941503151a454a191a451a487a354a1a941a31053a8 box17503_13_gram2272_run8_eq (box17503_13_gram2272_run16_eq))

private def box17503_13_gram2272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2272_run16 0 0 8 10 (-39324364909653) false).map Grid.toRows)
private def box17503_13_gram2272_left : Option (Grid 11) := box17503_13_gram2272_leftRows.map Grid.ofRows
private theorem box17503_13_gram2272_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2272_run16 0 0 8 10 (-39324364909653) false = box17503_13_gram2272_left := by decide +kernel

private def box17503_13_gram2272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2272_run16 0 0 8 10 (-39324364909653) true).map Grid.toRows)
private def box17503_13_gram2272_right : Option (Grid 11) := box17503_13_gram2272_rightRows.map Grid.ofRows
private theorem box17503_13_gram2272_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2272_run16 0 0 8 10 (-39324364909653) true = box17503_13_gram2272_right := by decide +kernel

private def box17503_13_gram2273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2272_left.bind (run row17503Orientation.signs 8 0x21a4a2934293a3914381a2514251a94184903290324091302130321093a84296928532949052438150818451645182514251a941903184902170913095a893a84296928591a451a46194905254a150819271645182517251a94190315031217097a895a875a893a853a8619886a791a451a487a3708354a165717251a94195412150a31075a891a861a851a870a8718387a140a1a081))).map Grid.toRows)
private def box17503_13_gram2273_run0 : Option (Grid 11) := box17503_13_gram2273_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2273_run0_eq : (box17503_13_gram2272_left.bind (run row17503Orientation.signs 8 0x21a4a2934293a3914381a2514251a94184903290324091302130321093a84296928532949052438150818451645182514251a941903184902170913095a893a84296928591a451a46194905254a150819271645182517251a94190315031217097a895a875a893a853a8619886a791a451a487a3708354a165717251a94195412150a31075a891a861a851a870a8718387a140a1a081)) = box17503_13_gram2273_run0 := by decide +kernel

private def box17503_13_gram2273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2273_run0.bind (run row17503Orientation.signs 8 0x21a4a2934293a3914381a2514251a94184903290324091302130321093a84296928532949052438150818451645182514251a941903184902170913095a893a84296928591a451a46194905254a150819271645182517251a94190315031217097a895a875a893a853a8619886a791a451a487a3708354a165717251a94195412150a31075a8))).map Grid.toRows)
private def box17503_13_gram2273_run8 : Option (Grid 11) := box17503_13_gram2273_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2273_run8_eq : (box17503_13_gram2273_run0.bind (run row17503Orientation.signs 8 0x21a4a2934293a3914381a2514251a94184903290324091302130321093a84296928532949052438150818451645182514251a941903184902170913095a893a84296928591a451a46194905254a150819271645182517251a94190315031217097a895a875a893a853a8619886a791a451a487a3708354a165717251a94195412150a31075a8)) = box17503_13_gram2273_run8 := by decide +kernel

private def box17503_13_gram2273_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2273_run8.bind (run row17503Orientation.signs 8 0x21a4a2934293a3914381a2514251a94184903290324091302130321093a84296928532949052438150818451645182514251a941903184902170913095a893a84296928591a451a46194905254a150819271645182517251a94190315031217097a895a875a893a853a8619886a791a451a487a37083))).map Grid.toRows)
private def box17503_13_gram2273_run16 : Option (Grid 11) := box17503_13_gram2273_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2273_run16_eq : (box17503_13_gram2273_run8.bind (run row17503Orientation.signs 8 0x21a4a2934293a3914381a2514251a94184903290324091302130321093a84296928532949052438150818451645182514251a941903184902170913095a893a84296928591a451a46194905254a150819271645182517251a94190315031217097a895a875a893a853a8619886a791a451a487a37083)) = box17503_13_gram2273_run16 := by decide +kernel

private def box17503_13_gram2273_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2273_run16.bind (run row17503Orientation.signs 8 0x21a4a2934293a3914381a2514251a94184903290324091302130321093a84296928532949052438150818451645182514251a941903184902170913095a893a84296928591a451a46194905254a150819271645182517251a94190315031217097a895a875a8))).map Grid.toRows)
private def box17503_13_gram2273_run24 : Option (Grid 11) := box17503_13_gram2273_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2273_run24_eq : (box17503_13_gram2273_run16.bind (run row17503Orientation.signs 8 0x21a4a2934293a3914381a2514251a94184903290324091302130321093a84296928532949052438150818451645182514251a941903184902170913095a893a84296928591a451a46194905254a150819271645182517251a94190315031217097a895a875a8)) = box17503_13_gram2273_run24 := by decide +kernel

private def box17503_13_gram2273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2273_run24.bind (run row17503Orientation.signs 8 0x21a4a2934293a3914381a2514251a94184903290324091302130321093a84296928532949052438150818451645182514251a941903184902170913095a893a84296928591a451a46194905254a15081927164518251))).map Grid.toRows)
private def box17503_13_gram2273_run32 : Option (Grid 11) := box17503_13_gram2273_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2273_run32_eq : (box17503_13_gram2273_run24.bind (run row17503Orientation.signs 8 0x21a4a2934293a3914381a2514251a94184903290324091302130321093a84296928532949052438150818451645182514251a941903184902170913095a893a84296928591a451a46194905254a15081927164518251)) = box17503_13_gram2273_run32 := by decide +kernel

private def box17503_13_gram2273_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2273_run32.bind (run row17503Orientation.signs 8 0x21a4a2934293a3914381a2514251a94184903290324091302130321093a84296928532949052438150818451645182514251a941903184902170913095a893a84296928591a4))).map Grid.toRows)
private def box17503_13_gram2273_run40 : Option (Grid 11) := box17503_13_gram2273_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2273_run40_eq : (box17503_13_gram2273_run32.bind (run row17503Orientation.signs 8 0x21a4a2934293a3914381a2514251a94184903290324091302130321093a84296928532949052438150818451645182514251a941903184902170913095a893a84296928591a4)) = box17503_13_gram2273_run40 := by decide +kernel

private def box17503_13_gram2273_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2273_run40.bind (run row17503Orientation.signs 8 0x21a4a2934293a3914381a2514251a94184903290324091302130321093a84296928532949052438150818451645182514251a9419031))).map Grid.toRows)
private def box17503_13_gram2273_run48 : Option (Grid 11) := box17503_13_gram2273_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2273_run48_eq : (box17503_13_gram2273_run40.bind (run row17503Orientation.signs 8 0x21a4a2934293a3914381a2514251a94184903290324091302130321093a84296928532949052438150818451645182514251a9419031)) = box17503_13_gram2273_run48 := by decide +kernel

private def box17503_13_gram2273_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2273_run48.bind (run row17503Orientation.signs 8 0x21a4a2934293a3914381a2514251a94184903290324091302130321093a84296928532949052))).map Grid.toRows)
private def box17503_13_gram2273_run56 : Option (Grid 11) := box17503_13_gram2273_run56Rows.map Grid.ofRows
private theorem box17503_13_gram2273_run56_eq : (box17503_13_gram2273_run48.bind (run row17503Orientation.signs 8 0x21a4a2934293a3914381a2514251a94184903290324091302130321093a84296928532949052)) = box17503_13_gram2273_run56 := by decide +kernel

private def box17503_13_gram2273_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2273_run56.bind (run row17503Orientation.signs 8 0x21a4a2934293a3914381a2514251a941849032903240))).map Grid.toRows)
private def box17503_13_gram2273_run64 : Option (Grid 11) := box17503_13_gram2273_run64Rows.map Grid.ofRows
private theorem box17503_13_gram2273_run64_eq : (box17503_13_gram2273_run56.bind (run row17503Orientation.signs 8 0x21a4a2934293a3914381a2514251a941849032903240)) = box17503_13_gram2273_run64 := by decide +kernel

private def box17503_13_gram2273_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2273_run64.bind (run row17503Orientation.signs 3 0x21a4a2934293))).map Grid.toRows)
private def box17503_13_gram2273_run72 : Option (Grid 11) := box17503_13_gram2273_run72Rows.map Grid.ofRows
private theorem box17503_13_gram2273_run72_eq : (box17503_13_gram2273_run64.bind (run row17503Orientation.signs 3 0x21a4a2934293)) = box17503_13_gram2273_run72 := by decide +kernel

private theorem box17503_13_gram2273_run : box17503_13_gram2272_left.bind (run row17503Orientation.signs 75 0x21a4a2934293a3914381a2514251a94184903290324091302130321093a84296928532949052438150818451645182514251a941903184902170913095a893a84296928591a451a46194905254a150819271645182517251a94190315031217097a895a875a893a853a8619886a791a451a487a3708354a165717251a94195412150a31075a891a861a851a870a8718387a140a1a081) = box17503_13_gram2273_run72 :=
  run_from_eq row17503Orientation.signs 8 67 0x21a4a2934293a3914381a2514251a94184903290324091302130321093a84296928532949052438150818451645182514251a941903184902170913095a893a84296928591a451a46194905254a150819271645182517251a94190315031217097a895a875a893a853a8619886a791a451a487a3708354a165717251a94195412150a31075a891a861a851a870a8718387a140a1a081 box17503_13_gram2273_run0_eq (run_from_eq row17503Orientation.signs 8 59 0x21a4a2934293a3914381a2514251a94184903290324091302130321093a84296928532949052438150818451645182514251a941903184902170913095a893a84296928591a451a46194905254a150819271645182517251a94190315031217097a895a875a893a853a8619886a791a451a487a3708354a165717251a94195412150a31075a8 box17503_13_gram2273_run8_eq (run_from_eq row17503Orientation.signs 8 51 0x21a4a2934293a3914381a2514251a94184903290324091302130321093a84296928532949052438150818451645182514251a941903184902170913095a893a84296928591a451a46194905254a150819271645182517251a94190315031217097a895a875a893a853a8619886a791a451a487a37083 box17503_13_gram2273_run16_eq (run_from_eq row17503Orientation.signs 8 43 0x21a4a2934293a3914381a2514251a94184903290324091302130321093a84296928532949052438150818451645182514251a941903184902170913095a893a84296928591a451a46194905254a150819271645182517251a94190315031217097a895a875a8 box17503_13_gram2273_run24_eq (run_from_eq row17503Orientation.signs 8 35 0x21a4a2934293a3914381a2514251a94184903290324091302130321093a84296928532949052438150818451645182514251a941903184902170913095a893a84296928591a451a46194905254a15081927164518251 box17503_13_gram2273_run32_eq (run_from_eq row17503Orientation.signs 8 27 0x21a4a2934293a3914381a2514251a94184903290324091302130321093a84296928532949052438150818451645182514251a941903184902170913095a893a84296928591a4 box17503_13_gram2273_run40_eq (run_from_eq row17503Orientation.signs 8 19 0x21a4a2934293a3914381a2514251a94184903290324091302130321093a84296928532949052438150818451645182514251a9419031 box17503_13_gram2273_run48_eq (run_from_eq row17503Orientation.signs 8 11 0x21a4a2934293a3914381a2514251a94184903290324091302130321093a84296928532949052 box17503_13_gram2273_run56_eq (run_from_eq row17503Orientation.signs 8 3 0x21a4a2934293a3914381a2514251a941849032903240 box17503_13_gram2273_run64_eq (box17503_13_gram2273_run72_eq)))))))))

def box17503_13_gram2273 : Tree 11 := .close 75 0x21a4a2934293a3914381a2514251a94184903290324091302130321093a84296928532949052438150818451645182514251a941903184902170913095a893a84296928591a451a46194905254a150819271645182517251a94190315031217097a895a875a893a853a8619886a791a451a487a3708354a165717251a94195412150a31075a891a861a851a870a8718387a140a1a081
private theorem box17503_13_gram2273_checked : box17503_13_gram2273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2272_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2273_run (by decide +kernel)

private def box17503_13_gram2274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2272_right.bind (run row17503Orientation.signs 8 0x82944293924343818251425184902130321093a8429632949052438164514251a94184902150913095a893a89285619464526152905254a15081657142514051a94190315031215095a893a892a884a582a591a451a454a192a15081a2518251a94195415031215051a4718354a1503175a853a891a861a851a887a3))).map Grid.toRows)
private def box17503_13_gram2274_run0 : Option (Grid 11) := box17503_13_gram2274_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2274_run0_eq : (box17503_13_gram2272_right.bind (run row17503Orientation.signs 8 0x82944293924343818251425184902130321093a8429632949052438164514251a94184902150913095a893a89285619464526152905254a15081657142514051a94190315031215095a893a892a884a582a591a451a454a192a15081a2518251a94195415031215051a4718354a1503175a853a891a861a851a887a3)) = box17503_13_gram2274_run0 := by decide +kernel

private def box17503_13_gram2274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2274_run0.bind (run row17503Orientation.signs 8 0x82944293924343818251425184902130321093a8429632949052438164514251a94184902150913095a893a89285619464526152905254a15081657142514051a94190315031215095a893a892a884a582a591a451a454a192a15081a2518251a94195415031215051a47183))).map Grid.toRows)
private def box17503_13_gram2274_run8 : Option (Grid 11) := box17503_13_gram2274_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2274_run8_eq : (box17503_13_gram2274_run0.bind (run row17503Orientation.signs 8 0x82944293924343818251425184902130321093a8429632949052438164514251a94184902150913095a893a89285619464526152905254a15081657142514051a94190315031215095a893a892a884a582a591a451a454a192a15081a2518251a94195415031215051a47183)) = box17503_13_gram2274_run8 := by decide +kernel

private def box17503_13_gram2274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2274_run8.bind (run row17503Orientation.signs 8 0x82944293924343818251425184902130321093a8429632949052438164514251a94184902150913095a893a89285619464526152905254a15081657142514051a94190315031215095a893a892a884a582a591a451a454a192a15081))).map Grid.toRows)
private def box17503_13_gram2274_run16 : Option (Grid 11) := box17503_13_gram2274_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2274_run16_eq : (box17503_13_gram2274_run8.bind (run row17503Orientation.signs 8 0x82944293924343818251425184902130321093a8429632949052438164514251a94184902150913095a893a89285619464526152905254a15081657142514051a94190315031215095a893a892a884a582a591a451a454a192a15081)) = box17503_13_gram2274_run16 := by decide +kernel

private def box17503_13_gram2274_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2274_run16.bind (run row17503Orientation.signs 8 0x82944293924343818251425184902130321093a8429632949052438164514251a94184902150913095a893a89285619464526152905254a15081657142514051a94190315031215095a893a8))).map Grid.toRows)
private def box17503_13_gram2274_run24 : Option (Grid 11) := box17503_13_gram2274_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2274_run24_eq : (box17503_13_gram2274_run16.bind (run row17503Orientation.signs 8 0x82944293924343818251425184902130321093a8429632949052438164514251a94184902150913095a893a89285619464526152905254a15081657142514051a94190315031215095a893a8)) = box17503_13_gram2274_run24 := by decide +kernel

private def box17503_13_gram2274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2274_run24.bind (run row17503Orientation.signs 8 0x82944293924343818251425184902130321093a8429632949052438164514251a94184902150913095a893a89285619464526152905254a150816571))).map Grid.toRows)
private def box17503_13_gram2274_run32 : Option (Grid 11) := box17503_13_gram2274_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2274_run32_eq : (box17503_13_gram2274_run24.bind (run row17503Orientation.signs 8 0x82944293924343818251425184902130321093a8429632949052438164514251a94184902150913095a893a89285619464526152905254a150816571)) = box17503_13_gram2274_run32 := by decide +kernel

private def box17503_13_gram2274_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2274_run32.bind (run row17503Orientation.signs 8 0x82944293924343818251425184902130321093a8429632949052438164514251a94184902150913095a893a8))).map Grid.toRows)
private def box17503_13_gram2274_run40 : Option (Grid 11) := box17503_13_gram2274_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2274_run40_eq : (box17503_13_gram2274_run32.bind (run row17503Orientation.signs 8 0x82944293924343818251425184902130321093a8429632949052438164514251a94184902150913095a893a8)) = box17503_13_gram2274_run40 := by decide +kernel

private def box17503_13_gram2274_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2274_run40.bind (run row17503Orientation.signs 8 0x82944293924343818251425184902130321093a84296329490524381))).map Grid.toRows)
private def box17503_13_gram2274_run48 : Option (Grid 11) := box17503_13_gram2274_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2274_run48_eq : (box17503_13_gram2274_run40.bind (run row17503Orientation.signs 8 0x82944293924343818251425184902130321093a84296329490524381)) = box17503_13_gram2274_run48 := by decide +kernel

private def box17503_13_gram2274_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2274_run48.bind (run row17503Orientation.signs 6 0x829442939243438182514251))).map Grid.toRows)
private def box17503_13_gram2274_run56 : Option (Grid 11) := box17503_13_gram2274_run56Rows.map Grid.ofRows
private theorem box17503_13_gram2274_run56_eq : (box17503_13_gram2274_run48.bind (run row17503Orientation.signs 6 0x829442939243438182514251)) = box17503_13_gram2274_run56 := by decide +kernel

private theorem box17503_13_gram2274_run : box17503_13_gram2272_right.bind (run row17503Orientation.signs 62 0x82944293924343818251425184902130321093a8429632949052438164514251a94184902150913095a893a89285619464526152905254a15081657142514051a94190315031215095a893a892a884a582a591a451a454a192a15081a2518251a94195415031215051a4718354a1503175a853a891a861a851a887a3) = box17503_13_gram2274_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x82944293924343818251425184902130321093a8429632949052438164514251a94184902150913095a893a89285619464526152905254a15081657142514051a94190315031215095a893a892a884a582a591a451a454a192a15081a2518251a94195415031215051a4718354a1503175a853a891a861a851a887a3 box17503_13_gram2274_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x82944293924343818251425184902130321093a8429632949052438164514251a94184902150913095a893a89285619464526152905254a15081657142514051a94190315031215095a893a892a884a582a591a451a454a192a15081a2518251a94195415031215051a47183 box17503_13_gram2274_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x82944293924343818251425184902130321093a8429632949052438164514251a94184902150913095a893a89285619464526152905254a15081657142514051a94190315031215095a893a892a884a582a591a451a454a192a15081 box17503_13_gram2274_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x82944293924343818251425184902130321093a8429632949052438164514251a94184902150913095a893a89285619464526152905254a15081657142514051a94190315031215095a893a8 box17503_13_gram2274_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x82944293924343818251425184902130321093a8429632949052438164514251a94184902150913095a893a89285619464526152905254a150816571 box17503_13_gram2274_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x82944293924343818251425184902130321093a8429632949052438164514251a94184902150913095a893a8 box17503_13_gram2274_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x82944293924343818251425184902130321093a84296329490524381 box17503_13_gram2274_run48_eq (box17503_13_gram2274_run56_eq)))))))

def box17503_13_gram2274 : Tree 11 := .close 62 0x82944293924343818251425184902130321093a8429632949052438164514251a94184902150913095a893a89285619464526152905254a15081657142514051a94190315031215095a893a892a884a582a591a451a454a192a15081a2518251a94195415031215051a4718354a1503175a853a891a861a851a887a3
private theorem box17503_13_gram2274_checked : box17503_13_gram2274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2272_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2274_run (by decide +kernel)

def box17503_13_gram2272 : Tree 11 := .split 23 0x508191a451a454a1a941503151a454a191a451a487a354a1a941a31053a891a851a891a451a487a184a1a081a031 8 10 (-39324364909653) box17503_13_gram2273 box17503_13_gram2274
private theorem box17503_13_gram2272_checked : box17503_13_gram2272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2260_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2272_run box17503_13_gram2272_left_eq box17503_13_gram2272_right_eq box17503_13_gram2273_checked box17503_13_gram2274_checked

def box17503_13_gram2260 : Tree 11 := .split 3 0x938191a88031 1 10 (163102426405524) box17503_13_gram2261 box17503_13_gram2272
theorem box17503_13_gram2260_checked : box17503_13_gram2260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2238_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2260_run box17503_13_gram2260_left_eq box17503_13_gram2260_right_eq box17503_13_gram2261_checked box17503_13_gram2272_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
