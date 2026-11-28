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
private def box17503_10_gram1324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1323_left.bind (run row17503Orientation.signs 2 0x54a1a371))).map Grid.toRows)
private def box17503_10_gram1324_run0 : Option (Grid 11) := box17503_10_gram1324_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1324_run0_eq : (box17503_10_gram1323_left.bind (run row17503Orientation.signs 2 0x54a1a371)) = box17503_10_gram1324_run0 := by decide +kernel

private theorem box17503_10_gram1324_run : box17503_10_gram1323_left.bind (run row17503Orientation.signs 2 0x54a1a371) = box17503_10_gram1324_run0 :=
  box17503_10_gram1324_run0_eq

private def box17503_10_gram1324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1324_run0 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram1324_left : Option (Grid 11) := box17503_10_gram1324_leftRows.map Grid.ofRows
private theorem box17503_10_gram1324_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1324_run0 0 0 8 10 (-86218335450391) false = box17503_10_gram1324_left := by decide +kernel

private def box17503_10_gram1324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1324_run0 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram1324_right : Option (Grid 11) := box17503_10_gram1324_rightRows.map Grid.ofRows
private theorem box17503_10_gram1324_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1324_run0 0 0 8 10 (-86218335450391) true = box17503_10_gram1324_right := by decide +kernel

private def box17503_10_gram1325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1324_left.bind (run row17503Orientation.signs 8 0x95a895a174a17451a251a941903175a891a851a887a1))).map Grid.toRows)
private def box17503_10_gram1325_run0 : Option (Grid 11) := box17503_10_gram1325_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1325_run0_eq : (box17503_10_gram1324_left.bind (run row17503Orientation.signs 8 0x95a895a174a17451a251a941903175a891a851a887a1)) = box17503_10_gram1325_run0 := by decide +kernel

private def box17503_10_gram1325_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1325_run0.bind (run row17503Orientation.signs 3 0x95a895a174a1))).map Grid.toRows)
private def box17503_10_gram1325_run8 : Option (Grid 11) := box17503_10_gram1325_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1325_run8_eq : (box17503_10_gram1325_run0.bind (run row17503Orientation.signs 3 0x95a895a174a1)) = box17503_10_gram1325_run8 := by decide +kernel

private theorem box17503_10_gram1325_run : box17503_10_gram1324_left.bind (run row17503Orientation.signs 11 0x95a895a174a17451a251a941903175a891a851a887a1) = box17503_10_gram1325_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x95a895a174a17451a251a941903175a891a851a887a1 box17503_10_gram1325_run0_eq (box17503_10_gram1325_run8_eq)

private def box17503_10_gram1325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1325_run8 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1325_left : Option (Grid 11) := box17503_10_gram1325_leftRows.map Grid.ofRows
private theorem box17503_10_gram1325_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1325_run8 0 0 1 8 (186794272551659) false = box17503_10_gram1325_left := by decide +kernel

private def box17503_10_gram1325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1325_run8 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1325_right : Option (Grid 11) := box17503_10_gram1325_rightRows.map Grid.ofRows
private theorem box17503_10_gram1325_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1325_run8 0 0 1 8 (186794272551659) true = box17503_10_gram1325_right := by decide +kernel

private def box17503_10_gram1326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1325_left.bind (run row17503Orientation.signs 3 0x5198a0818031))).map Grid.toRows)
private def box17503_10_gram1326_run0 : Option (Grid 11) := box17503_10_gram1326_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1326_run0_eq : (box17503_10_gram1325_left.bind (run row17503Orientation.signs 3 0x5198a0818031)) = box17503_10_gram1326_run0 := by decide +kernel

private theorem box17503_10_gram1326_run : box17503_10_gram1325_left.bind (run row17503Orientation.signs 3 0x5198a0818031) = box17503_10_gram1326_run0 :=
  box17503_10_gram1326_run0_eq

private def box17503_10_gram1326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1326_run0 0 0 1 10 (130056968752688) false).map Grid.toRows)
private def box17503_10_gram1326_left : Option (Grid 11) := box17503_10_gram1326_leftRows.map Grid.ofRows
private theorem box17503_10_gram1326_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1326_run0 0 0 1 10 (130056968752688) false = box17503_10_gram1326_left := by decide +kernel

private def box17503_10_gram1326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1326_run0 0 0 1 10 (130056968752688) true).map Grid.toRows)
private def box17503_10_gram1326_right : Option (Grid 11) := box17503_10_gram1326_rightRows.map Grid.ofRows
private theorem box17503_10_gram1326_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1326_run0 0 0 1 10 (130056968752688) true = box17503_10_gram1326_right := by decide +kernel

private def box17503_10_gram1327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1326_left.bind (run row17503Orientation.signs 8 0x829592a1a285829592a1a285a25121508295504392a1a25140312150504354a1438164a995a853a851a884a140a1a381a941))).map Grid.toRows)
private def box17503_10_gram1327_run0 : Option (Grid 11) := box17503_10_gram1327_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1327_run0_eq : (box17503_10_gram1326_left.bind (run row17503Orientation.signs 8 0x829592a1a285829592a1a285a25121508295504392a1a25140312150504354a1438164a995a853a851a884a140a1a381a941)) = box17503_10_gram1327_run0 := by decide +kernel

private def box17503_10_gram1327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1327_run0.bind (run row17503Orientation.signs 8 0x829592a1a285829592a1a285a25121508295504392a1a25140312150504354a14381))).map Grid.toRows)
private def box17503_10_gram1327_run8 : Option (Grid 11) := box17503_10_gram1327_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1327_run8_eq : (box17503_10_gram1327_run0.bind (run row17503Orientation.signs 8 0x829592a1a285829592a1a285a25121508295504392a1a25140312150504354a14381)) = box17503_10_gram1327_run8 := by decide +kernel

private def box17503_10_gram1327_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1327_run8.bind (run row17503Orientation.signs 8 0x829592a1a285829592a1a285a25121508295))).map Grid.toRows)
private def box17503_10_gram1327_run16 : Option (Grid 11) := box17503_10_gram1327_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1327_run16_eq : (box17503_10_gram1327_run8.bind (run row17503Orientation.signs 8 0x829592a1a285829592a1a285a25121508295)) = box17503_10_gram1327_run16 := by decide +kernel

private def box17503_10_gram1327_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1327_run16.bind (run row17503Orientation.signs 1 0x8295))).map Grid.toRows)
private def box17503_10_gram1327_run24 : Option (Grid 11) := box17503_10_gram1327_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1327_run24_eq : (box17503_10_gram1327_run16.bind (run row17503Orientation.signs 1 0x8295)) = box17503_10_gram1327_run24 := by decide +kernel

private theorem box17503_10_gram1327_run : box17503_10_gram1326_left.bind (run row17503Orientation.signs 25 0x829592a1a285829592a1a285a25121508295504392a1a25140312150504354a1438164a995a853a851a884a140a1a381a941) = box17503_10_gram1327_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x829592a1a285829592a1a285a25121508295504392a1a25140312150504354a1438164a995a853a851a884a140a1a381a941 box17503_10_gram1327_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x829592a1a285829592a1a285a25121508295504392a1a25140312150504354a14381 box17503_10_gram1327_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x829592a1a285829592a1a285a25121508295 box17503_10_gram1327_run16_eq (box17503_10_gram1327_run24_eq)))

private def box17503_10_gram1327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1327_run24 0 0 8 10 (-92480997350719) false).map Grid.toRows)
private def box17503_10_gram1327_left : Option (Grid 11) := box17503_10_gram1327_leftRows.map Grid.ofRows
private theorem box17503_10_gram1327_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1327_run24 0 0 8 10 (-92480997350719) false = box17503_10_gram1327_left := by decide +kernel

private def box17503_10_gram1327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1327_run24 0 0 8 10 (-92480997350719) true).map Grid.toRows)
private def box17503_10_gram1327_right : Option (Grid 11) := box17503_10_gram1327_rightRows.map Grid.ofRows
private theorem box17503_10_gram1327_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1327_run24 0 0 8 10 (-92480997350719) true = box17503_10_gram1327_right := by decide +kernel

private def box17503_10_gram1328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1327_left.bind (run row17503Orientation.signs 8 0x7152726121306120321032a882a582956194605275a192a16571a2512130321064a995a8519832956194504375a192a193814351a251a941215095a853a891a861a851a850a8a285718387a1a381a081))).map Grid.toRows)
private def box17503_10_gram1328_run0 : Option (Grid 11) := box17503_10_gram1328_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1328_run0_eq : (box17503_10_gram1327_left.bind (run row17503Orientation.signs 8 0x7152726121306120321032a882a582956194605275a192a16571a2512130321064a995a8519832956194504375a192a193814351a251a941215095a853a891a861a851a850a8a285718387a1a381a081)) = box17503_10_gram1328_run0 := by decide +kernel

private def box17503_10_gram1328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1328_run0.bind (run row17503Orientation.signs 8 0x7152726121306120321032a882a582956194605275a192a16571a2512130321064a995a8519832956194504375a192a193814351a251a941215095a853a891a8))).map Grid.toRows)
private def box17503_10_gram1328_run8 : Option (Grid 11) := box17503_10_gram1328_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1328_run8_eq : (box17503_10_gram1328_run0.bind (run row17503Orientation.signs 8 0x7152726121306120321032a882a582956194605275a192a16571a2512130321064a995a8519832956194504375a192a193814351a251a941215095a853a891a8)) = box17503_10_gram1328_run8 := by decide +kernel

private def box17503_10_gram1328_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1328_run8.bind (run row17503Orientation.signs 8 0x7152726121306120321032a882a582956194605275a192a16571a2512130321064a995a8519832956194504375a192a1))).map Grid.toRows)
private def box17503_10_gram1328_run16 : Option (Grid 11) := box17503_10_gram1328_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1328_run16_eq : (box17503_10_gram1328_run8.bind (run row17503Orientation.signs 8 0x7152726121306120321032a882a582956194605275a192a16571a2512130321064a995a8519832956194504375a192a1)) = box17503_10_gram1328_run16 := by decide +kernel

private def box17503_10_gram1328_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1328_run16.bind (run row17503Orientation.signs 8 0x7152726121306120321032a882a582956194605275a192a16571a25121303210))).map Grid.toRows)
private def box17503_10_gram1328_run24 : Option (Grid 11) := box17503_10_gram1328_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1328_run24_eq : (box17503_10_gram1328_run16.bind (run row17503Orientation.signs 8 0x7152726121306120321032a882a582956194605275a192a16571a25121303210)) = box17503_10_gram1328_run24 := by decide +kernel

private def box17503_10_gram1328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1328_run24.bind (run row17503Orientation.signs 8 0x7152726121306120321032a882a58295))).map Grid.toRows)
private def box17503_10_gram1328_run32 : Option (Grid 11) := box17503_10_gram1328_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1328_run32_eq : (box17503_10_gram1328_run24.bind (run row17503Orientation.signs 8 0x7152726121306120321032a882a58295)) = box17503_10_gram1328_run32 := by decide +kernel

private theorem box17503_10_gram1328_run : box17503_10_gram1327_left.bind (run row17503Orientation.signs 40 0x7152726121306120321032a882a582956194605275a192a16571a2512130321064a995a8519832956194504375a192a193814351a251a941215095a853a891a861a851a850a8a285718387a1a381a081) = box17503_10_gram1328_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x7152726121306120321032a882a582956194605275a192a16571a2512130321064a995a8519832956194504375a192a193814351a251a941215095a853a891a861a851a850a8a285718387a1a381a081 box17503_10_gram1328_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x7152726121306120321032a882a582956194605275a192a16571a2512130321064a995a8519832956194504375a192a193814351a251a941215095a853a891a8 box17503_10_gram1328_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x7152726121306120321032a882a582956194605275a192a16571a2512130321064a995a8519832956194504375a192a1 box17503_10_gram1328_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x7152726121306120321032a882a582956194605275a192a16571a25121303210 box17503_10_gram1328_run24_eq (box17503_10_gram1328_run32_eq))))

def box17503_10_gram1328 : Tree 11 := .close 40 0x7152726121306120321032a882a582956194605275a192a16571a2512130321064a995a8519832956194504375a192a193814351a251a941215095a853a891a861a851a850a8a285718387a1a381a081
private theorem box17503_10_gram1328_checked : box17503_10_gram1328.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1327_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1328_run (by decide +kernel)

private def box17503_10_gram1329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1327_right.bind (run row17503Orientation.signs 8 0x2164615442936492648261728652615292a142a1a27172616451a251725142518231652121306120321093a832a8429682a582956194a943605292a14351a2512130321064a995a832a8659882a58295a94375a154a192a14351a251215095a893a853a851a8a285a381))).map Grid.toRows)
private def box17503_10_gram1329_run0 : Option (Grid 11) := box17503_10_gram1329_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1329_run0_eq : (box17503_10_gram1327_right.bind (run row17503Orientation.signs 8 0x2164615442936492648261728652615292a142a1a27172616451a251725142518231652121306120321093a832a8429682a582956194a943605292a14351a2512130321064a995a832a8659882a58295a94375a154a192a14351a251215095a893a853a851a8a285a381)) = box17503_10_gram1329_run0 := by decide +kernel

private def box17503_10_gram1329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1329_run0.bind (run row17503Orientation.signs 8 0x2164615442936492648261728652615292a142a1a27172616451a251725142518231652121306120321093a832a8429682a582956194a943605292a14351a2512130321064a995a832a8659882a58295a94375a154a192a14351))).map Grid.toRows)
private def box17503_10_gram1329_run8 : Option (Grid 11) := box17503_10_gram1329_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1329_run8_eq : (box17503_10_gram1329_run0.bind (run row17503Orientation.signs 8 0x2164615442936492648261728652615292a142a1a27172616451a251725142518231652121306120321093a832a8429682a582956194a943605292a14351a2512130321064a995a832a8659882a58295a94375a154a192a14351)) = box17503_10_gram1329_run8 := by decide +kernel

private def box17503_10_gram1329_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1329_run8.bind (run row17503Orientation.signs 8 0x2164615442936492648261728652615292a142a1a27172616451a251725142518231652121306120321093a832a8429682a582956194a943605292a14351a2512130321064a995a832a8))).map Grid.toRows)
private def box17503_10_gram1329_run16 : Option (Grid 11) := box17503_10_gram1329_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1329_run16_eq : (box17503_10_gram1329_run8.bind (run row17503Orientation.signs 8 0x2164615442936492648261728652615292a142a1a27172616451a251725142518231652121306120321093a832a8429682a582956194a943605292a14351a2512130321064a995a832a8)) = box17503_10_gram1329_run16 := by decide +kernel

private def box17503_10_gram1329_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1329_run16.bind (run row17503Orientation.signs 8 0x2164615442936492648261728652615292a142a1a27172616451a251725142518231652121306120321093a832a8429682a582956194a9436052))).map Grid.toRows)
private def box17503_10_gram1329_run24 : Option (Grid 11) := box17503_10_gram1329_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1329_run24_eq : (box17503_10_gram1329_run16.bind (run row17503Orientation.signs 8 0x2164615442936492648261728652615292a142a1a27172616451a251725142518231652121306120321093a832a8429682a582956194a9436052)) = box17503_10_gram1329_run24 := by decide +kernel

private def box17503_10_gram1329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1329_run24.bind (run row17503Orientation.signs 8 0x2164615442936492648261728652615292a142a1a27172616451a2517251425182316521213061203210))).map Grid.toRows)
private def box17503_10_gram1329_run32 : Option (Grid 11) := box17503_10_gram1329_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1329_run32_eq : (box17503_10_gram1329_run24.bind (run row17503Orientation.signs 8 0x2164615442936492648261728652615292a142a1a27172616451a2517251425182316521213061203210)) = box17503_10_gram1329_run32 := by decide +kernel

private def box17503_10_gram1329_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1329_run32.bind (run row17503Orientation.signs 8 0x2164615442936492648261728652615292a142a1a27172616451))).map Grid.toRows)
private def box17503_10_gram1329_run40 : Option (Grid 11) := box17503_10_gram1329_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1329_run40_eq : (box17503_10_gram1329_run32.bind (run row17503Orientation.signs 8 0x2164615442936492648261728652615292a142a1a27172616451)) = box17503_10_gram1329_run40 := by decide +kernel

private def box17503_10_gram1329_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1329_run40.bind (run row17503Orientation.signs 5 0x21646154429364926482))).map Grid.toRows)
private def box17503_10_gram1329_run48 : Option (Grid 11) := box17503_10_gram1329_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1329_run48_eq : (box17503_10_gram1329_run40.bind (run row17503Orientation.signs 5 0x21646154429364926482)) = box17503_10_gram1329_run48 := by decide +kernel

private theorem box17503_10_gram1329_run : box17503_10_gram1327_right.bind (run row17503Orientation.signs 53 0x2164615442936492648261728652615292a142a1a27172616451a251725142518231652121306120321093a832a8429682a582956194a943605292a14351a2512130321064a995a832a8659882a58295a94375a154a192a14351a251215095a893a853a851a8a285a381) = box17503_10_gram1329_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x2164615442936492648261728652615292a142a1a27172616451a251725142518231652121306120321093a832a8429682a582956194a943605292a14351a2512130321064a995a832a8659882a58295a94375a154a192a14351a251215095a893a853a851a8a285a381 box17503_10_gram1329_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x2164615442936492648261728652615292a142a1a27172616451a251725142518231652121306120321093a832a8429682a582956194a943605292a14351a2512130321064a995a832a8659882a58295a94375a154a192a14351 box17503_10_gram1329_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x2164615442936492648261728652615292a142a1a27172616451a251725142518231652121306120321093a832a8429682a582956194a943605292a14351a2512130321064a995a832a8 box17503_10_gram1329_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x2164615442936492648261728652615292a142a1a27172616451a251725142518231652121306120321093a832a8429682a582956194a9436052 box17503_10_gram1329_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x2164615442936492648261728652615292a142a1a27172616451a2517251425182316521213061203210 box17503_10_gram1329_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x2164615442936492648261728652615292a142a1a27172616451 box17503_10_gram1329_run40_eq (box17503_10_gram1329_run48_eq))))))

def box17503_10_gram1329 : Tree 11 := .close 53 0x2164615442936492648261728652615292a142a1a27172616451a251725142518231652121306120321093a832a8429682a582956194a943605292a14351a2512130321064a995a832a8659882a58295a94375a154a192a14351a251215095a893a853a851a8a285a381
private theorem box17503_10_gram1329_checked : box17503_10_gram1329.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1327_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1329_run (by decide +kernel)

def box17503_10_gram1327 : Tree 11 := .split 25 0x829592a1a285829592a1a285a25121508295504392a1a25140312150504354a1438164a995a853a851a884a140a1a381a941 8 10 (-92480997350719) box17503_10_gram1328 box17503_10_gram1329
private theorem box17503_10_gram1327_checked : box17503_10_gram1327.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1326_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1327_run box17503_10_gram1327_left_eq box17503_10_gram1327_right_eq box17503_10_gram1328_checked box17503_10_gram1329_checked

private def box17503_10_gram1330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1326_right.bind (run row17503Orientation.signs 8 0x70637092609263729072607297627062605292a16571a27172616351a25172516521502121306120321032a8509882a582959052605292a16571a2512130321032956194504375a192a1a2514031215064a995a85198504354a1938190814351a94153a891a861a851a890a891a4718387a154a140a1a381))).map Grid.toRows)
private def box17503_10_gram1330_run0 : Option (Grid 11) := box17503_10_gram1330_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1330_run0_eq : (box17503_10_gram1326_right.bind (run row17503Orientation.signs 8 0x70637092609263729072607297627062605292a16571a27172616351a25172516521502121306120321032a8509882a582959052605292a16571a2512130321032956194504375a192a1a2514031215064a995a85198504354a1938190814351a94153a891a861a851a890a891a4718387a154a140a1a381)) = box17503_10_gram1330_run0 := by decide +kernel

private def box17503_10_gram1330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1330_run0.bind (run row17503Orientation.signs 8 0x70637092609263729072607297627062605292a16571a27172616351a25172516521502121306120321032a8509882a582959052605292a16571a2512130321032956194504375a192a1a2514031215064a995a85198504354a1938190814351a94153a891a861a8))).map Grid.toRows)
private def box17503_10_gram1330_run8 : Option (Grid 11) := box17503_10_gram1330_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1330_run8_eq : (box17503_10_gram1330_run0.bind (run row17503Orientation.signs 8 0x70637092609263729072607297627062605292a16571a27172616351a25172516521502121306120321032a8509882a582959052605292a16571a2512130321032956194504375a192a1a2514031215064a995a85198504354a1938190814351a94153a891a861a8)) = box17503_10_gram1330_run8 := by decide +kernel

private def box17503_10_gram1330_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1330_run8.bind (run row17503Orientation.signs 8 0x70637092609263729072607297627062605292a16571a27172616351a25172516521502121306120321032a8509882a582959052605292a16571a2512130321032956194504375a192a1a2514031215064a995a851985043))).map Grid.toRows)
private def box17503_10_gram1330_run16 : Option (Grid 11) := box17503_10_gram1330_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1330_run16_eq : (box17503_10_gram1330_run8.bind (run row17503Orientation.signs 8 0x70637092609263729072607297627062605292a16571a27172616351a25172516521502121306120321032a8509882a582959052605292a16571a2512130321032956194504375a192a1a2514031215064a995a851985043)) = box17503_10_gram1330_run16 := by decide +kernel

private def box17503_10_gram1330_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1330_run16.bind (run row17503Orientation.signs 8 0x70637092609263729072607297627062605292a16571a27172616351a25172516521502121306120321032a8509882a582959052605292a16571a2512130321032956194504375a1))).map Grid.toRows)
private def box17503_10_gram1330_run24 : Option (Grid 11) := box17503_10_gram1330_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1330_run24_eq : (box17503_10_gram1330_run16.bind (run row17503Orientation.signs 8 0x70637092609263729072607297627062605292a16571a27172616351a25172516521502121306120321032a8509882a582959052605292a16571a2512130321032956194504375a1)) = box17503_10_gram1330_run24 := by decide +kernel

private def box17503_10_gram1330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1330_run24.bind (run row17503Orientation.signs 8 0x70637092609263729072607297627062605292a16571a27172616351a25172516521502121306120321032a8509882a582959052605292a1))).map Grid.toRows)
private def box17503_10_gram1330_run32 : Option (Grid 11) := box17503_10_gram1330_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1330_run32_eq : (box17503_10_gram1330_run24.bind (run row17503Orientation.signs 8 0x70637092609263729072607297627062605292a16571a27172616351a25172516521502121306120321032a8509882a582959052605292a1)) = box17503_10_gram1330_run32 := by decide +kernel

private def box17503_10_gram1330_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1330_run32.bind (run row17503Orientation.signs 8 0x70637092609263729072607297627062605292a16571a27172616351a25172516521502121306120))).map Grid.toRows)
private def box17503_10_gram1330_run40 : Option (Grid 11) := box17503_10_gram1330_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1330_run40_eq : (box17503_10_gram1330_run32.bind (run row17503Orientation.signs 8 0x70637092609263729072607297627062605292a16571a27172616351a25172516521502121306120)) = box17503_10_gram1330_run40 := by decide +kernel

private def box17503_10_gram1330_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1330_run40.bind (run row17503Orientation.signs 8 0x70637092609263729072607297627062605292a16571a271))).map Grid.toRows)
private def box17503_10_gram1330_run48 : Option (Grid 11) := box17503_10_gram1330_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1330_run48_eq : (box17503_10_gram1330_run40.bind (run row17503Orientation.signs 8 0x70637092609263729072607297627062605292a16571a271)) = box17503_10_gram1330_run48 := by decide +kernel

private def box17503_10_gram1330_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1330_run48.bind (run row17503Orientation.signs 4 0x7063709260926372))).map Grid.toRows)
private def box17503_10_gram1330_run56 : Option (Grid 11) := box17503_10_gram1330_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1330_run56_eq : (box17503_10_gram1330_run48.bind (run row17503Orientation.signs 4 0x7063709260926372)) = box17503_10_gram1330_run56 := by decide +kernel

private theorem box17503_10_gram1330_run : box17503_10_gram1326_right.bind (run row17503Orientation.signs 60 0x70637092609263729072607297627062605292a16571a27172616351a25172516521502121306120321032a8509882a582959052605292a16571a2512130321032956194504375a192a1a2514031215064a995a85198504354a1938190814351a94153a891a861a851a890a891a4718387a154a140a1a381) = box17503_10_gram1330_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x70637092609263729072607297627062605292a16571a27172616351a25172516521502121306120321032a8509882a582959052605292a16571a2512130321032956194504375a192a1a2514031215064a995a85198504354a1938190814351a94153a891a861a851a890a891a4718387a154a140a1a381 box17503_10_gram1330_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x70637092609263729072607297627062605292a16571a27172616351a25172516521502121306120321032a8509882a582959052605292a16571a2512130321032956194504375a192a1a2514031215064a995a85198504354a1938190814351a94153a891a861a8 box17503_10_gram1330_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x70637092609263729072607297627062605292a16571a27172616351a25172516521502121306120321032a8509882a582959052605292a16571a2512130321032956194504375a192a1a2514031215064a995a851985043 box17503_10_gram1330_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x70637092609263729072607297627062605292a16571a27172616351a25172516521502121306120321032a8509882a582959052605292a16571a2512130321032956194504375a1 box17503_10_gram1330_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x70637092609263729072607297627062605292a16571a27172616351a25172516521502121306120321032a8509882a582959052605292a1 box17503_10_gram1330_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x70637092609263729072607297627062605292a16571a27172616351a25172516521502121306120 box17503_10_gram1330_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x70637092609263729072607297627062605292a16571a271 box17503_10_gram1330_run48_eq (box17503_10_gram1330_run56_eq)))))))

def box17503_10_gram1330 : Tree 11 := .close 60 0x70637092609263729072607297627062605292a16571a27172616351a25172516521502121306120321032a8509882a582959052605292a16571a2512130321032956194504375a192a1a2514031215064a995a85198504354a1938190814351a94153a891a861a851a890a891a4718387a154a140a1a381
private theorem box17503_10_gram1330_checked : box17503_10_gram1330.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1326_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1330_run (by decide +kernel)

def box17503_10_gram1326 : Tree 11 := .split 3 0x5198a0818031 1 10 (130056968752688) box17503_10_gram1327 box17503_10_gram1330
private theorem box17503_10_gram1326_checked : box17503_10_gram1326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1325_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1326_run box17503_10_gram1326_left_eq box17503_10_gram1326_right_eq box17503_10_gram1327_checked box17503_10_gram1330_checked

private def box17503_10_gram1331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1325_right.bind (run row17503Orientation.signs 8 0x7064605440937083706387a274a2649260926082865264529052605254a192a142a1a291a2717261a2514031652150212130321032a865985198429682a582956394619492a14351a2512130321064a995a832a8519882a554a193819081a251a941503121a0a21053a891a861a851a890a8a381a0818031))).map Grid.toRows)
private def box17503_10_gram1331_run0 : Option (Grid 11) := box17503_10_gram1331_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1331_run0_eq : (box17503_10_gram1325_right.bind (run row17503Orientation.signs 8 0x7064605440937083706387a274a2649260926082865264529052605254a192a142a1a291a2717261a2514031652150212130321032a865985198429682a582956394619492a14351a2512130321064a995a832a8519882a554a193819081a251a941503121a0a21053a891a861a851a890a8a381a0818031)) = box17503_10_gram1331_run0 := by decide +kernel

private def box17503_10_gram1331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1331_run0.bind (run row17503Orientation.signs 8 0x7064605440937083706387a274a2649260926082865264529052605254a192a142a1a291a2717261a2514031652150212130321032a865985198429682a582956394619492a14351a2512130321064a995a832a8519882a554a193819081a251a941503121a0a210))).map Grid.toRows)
private def box17503_10_gram1331_run8 : Option (Grid 11) := box17503_10_gram1331_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1331_run8_eq : (box17503_10_gram1331_run0.bind (run row17503Orientation.signs 8 0x7064605440937083706387a274a2649260926082865264529052605254a192a142a1a291a2717261a2514031652150212130321032a865985198429682a582956394619492a14351a2512130321064a995a832a8519882a554a193819081a251a941503121a0a210)) = box17503_10_gram1331_run8 := by decide +kernel

private def box17503_10_gram1331_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1331_run8.bind (run row17503Orientation.signs 8 0x7064605440937083706387a274a2649260926082865264529052605254a192a142a1a291a2717261a2514031652150212130321032a865985198429682a582956394619492a14351a2512130321064a995a832a8519882a5))).map Grid.toRows)
private def box17503_10_gram1331_run16 : Option (Grid 11) := box17503_10_gram1331_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1331_run16_eq : (box17503_10_gram1331_run8.bind (run row17503Orientation.signs 8 0x7064605440937083706387a274a2649260926082865264529052605254a192a142a1a291a2717261a2514031652150212130321032a865985198429682a582956394619492a14351a2512130321064a995a832a8519882a5)) = box17503_10_gram1331_run16 := by decide +kernel

private def box17503_10_gram1331_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1331_run16.bind (run row17503Orientation.signs 8 0x7064605440937083706387a274a2649260926082865264529052605254a192a142a1a291a2717261a2514031652150212130321032a865985198429682a582956394619492a14351))).map Grid.toRows)
private def box17503_10_gram1331_run24 : Option (Grid 11) := box17503_10_gram1331_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1331_run24_eq : (box17503_10_gram1331_run16.bind (run row17503Orientation.signs 8 0x7064605440937083706387a274a2649260926082865264529052605254a192a142a1a291a2717261a2514031652150212130321032a865985198429682a582956394619492a14351)) = box17503_10_gram1331_run24 := by decide +kernel

private def box17503_10_gram1331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1331_run24.bind (run row17503Orientation.signs 8 0x7064605440937083706387a274a2649260926082865264529052605254a192a142a1a291a2717261a2514031652150212130321032a86598))).map Grid.toRows)
private def box17503_10_gram1331_run32 : Option (Grid 11) := box17503_10_gram1331_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1331_run32_eq : (box17503_10_gram1331_run24.bind (run row17503Orientation.signs 8 0x7064605440937083706387a274a2649260926082865264529052605254a192a142a1a291a2717261a2514031652150212130321032a86598)) = box17503_10_gram1331_run32 := by decide +kernel

private def box17503_10_gram1331_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1331_run32.bind (run row17503Orientation.signs 8 0x7064605440937083706387a274a2649260926082865264529052605254a192a142a1a291a2717261))).map Grid.toRows)
private def box17503_10_gram1331_run40 : Option (Grid 11) := box17503_10_gram1331_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1331_run40_eq : (box17503_10_gram1331_run32.bind (run row17503Orientation.signs 8 0x7064605440937083706387a274a2649260926082865264529052605254a192a142a1a291a2717261)) = box17503_10_gram1331_run40 := by decide +kernel

private def box17503_10_gram1331_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1331_run40.bind (run row17503Orientation.signs 8 0x7064605440937083706387a274a264926092608286526452))).map Grid.toRows)
private def box17503_10_gram1331_run48 : Option (Grid 11) := box17503_10_gram1331_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1331_run48_eq : (box17503_10_gram1331_run40.bind (run row17503Orientation.signs 8 0x7064605440937083706387a274a264926092608286526452)) = box17503_10_gram1331_run48 := by decide +kernel

private def box17503_10_gram1331_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1331_run48.bind (run row17503Orientation.signs 4 0x7064605440937083))).map Grid.toRows)
private def box17503_10_gram1331_run56 : Option (Grid 11) := box17503_10_gram1331_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1331_run56_eq : (box17503_10_gram1331_run48.bind (run row17503Orientation.signs 4 0x7064605440937083)) = box17503_10_gram1331_run56 := by decide +kernel

private theorem box17503_10_gram1331_run : box17503_10_gram1325_right.bind (run row17503Orientation.signs 60 0x7064605440937083706387a274a2649260926082865264529052605254a192a142a1a291a2717261a2514031652150212130321032a865985198429682a582956394619492a14351a2512130321064a995a832a8519882a554a193819081a251a941503121a0a21053a891a861a851a890a8a381a0818031) = box17503_10_gram1331_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x7064605440937083706387a274a2649260926082865264529052605254a192a142a1a291a2717261a2514031652150212130321032a865985198429682a582956394619492a14351a2512130321064a995a832a8519882a554a193819081a251a941503121a0a21053a891a861a851a890a8a381a0818031 box17503_10_gram1331_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x7064605440937083706387a274a2649260926082865264529052605254a192a142a1a291a2717261a2514031652150212130321032a865985198429682a582956394619492a14351a2512130321064a995a832a8519882a554a193819081a251a941503121a0a210 box17503_10_gram1331_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x7064605440937083706387a274a2649260926082865264529052605254a192a142a1a291a2717261a2514031652150212130321032a865985198429682a582956394619492a14351a2512130321064a995a832a8519882a5 box17503_10_gram1331_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x7064605440937083706387a274a2649260926082865264529052605254a192a142a1a291a2717261a2514031652150212130321032a865985198429682a582956394619492a14351 box17503_10_gram1331_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x7064605440937083706387a274a2649260926082865264529052605254a192a142a1a291a2717261a2514031652150212130321032a86598 box17503_10_gram1331_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x7064605440937083706387a274a2649260926082865264529052605254a192a142a1a291a2717261 box17503_10_gram1331_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x7064605440937083706387a274a264926092608286526452 box17503_10_gram1331_run48_eq (box17503_10_gram1331_run56_eq)))))))

def box17503_10_gram1331 : Tree 11 := .close 60 0x7064605440937083706387a274a2649260926082865264529052605254a192a142a1a291a2717261a2514031652150212130321032a865985198429682a582956394619492a14351a2512130321064a995a832a8519882a554a193819081a251a941503121a0a21053a891a861a851a890a8a381a0818031
private theorem box17503_10_gram1331_checked : box17503_10_gram1331.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1325_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1331_run (by decide +kernel)

def box17503_10_gram1325 : Tree 11 := .split 11 0x95a895a174a17451a251a941903175a891a851a887a1 1 8 (186794272551659) box17503_10_gram1326 box17503_10_gram1331
private theorem box17503_10_gram1325_checked : box17503_10_gram1325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1324_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1325_run box17503_10_gram1325_left_eq box17503_10_gram1325_right_eq box17503_10_gram1326_checked box17503_10_gram1331_checked

private def box17503_10_gram1332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1324_right.bind (run row17503Orientation.signs 2 0xa94153a8))).map Grid.toRows)
private def box17503_10_gram1332_run0 : Option (Grid 11) := box17503_10_gram1332_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1332_run0_eq : (box17503_10_gram1324_right.bind (run row17503Orientation.signs 2 0xa94153a8)) = box17503_10_gram1332_run0 := by decide +kernel

private theorem box17503_10_gram1332_run : box17503_10_gram1324_right.bind (run row17503Orientation.signs 2 0xa94153a8) = box17503_10_gram1332_run0 :=
  box17503_10_gram1332_run0_eq

private def box17503_10_gram1332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1332_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1332_left : Option (Grid 11) := box17503_10_gram1332_leftRows.map Grid.ofRows
private theorem box17503_10_gram1332_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1332_run0 0 0 1 8 (186794272551659) false = box17503_10_gram1332_left := by decide +kernel

private def box17503_10_gram1332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1332_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1332_right : Option (Grid 11) := box17503_10_gram1332_rightRows.map Grid.ofRows
private theorem box17503_10_gram1332_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1332_run0 0 0 1 8 (186794272551659) true = box17503_10_gram1332_right := by decide +kernel

private def box17503_10_gram1333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1332_left.bind (run row17503Orientation.signs 5 0x90319543938143818031))).map Grid.toRows)
private def box17503_10_gram1333_run0 : Option (Grid 11) := box17503_10_gram1333_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1333_run0_eq : (box17503_10_gram1332_left.bind (run row17503Orientation.signs 5 0x90319543938143818031)) = box17503_10_gram1333_run0 := by decide +kernel

private theorem box17503_10_gram1333_run : box17503_10_gram1332_left.bind (run row17503Orientation.signs 5 0x90319543938143818031) = box17503_10_gram1333_run0 :=
  box17503_10_gram1333_run0_eq

private def box17503_10_gram1333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1333_run0 0 0 8 10 (-79955673550063) false).map Grid.toRows)
private def box17503_10_gram1333_left : Option (Grid 11) := box17503_10_gram1333_leftRows.map Grid.ofRows
private theorem box17503_10_gram1333_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1333_run0 0 0 8 10 (-79955673550063) false = box17503_10_gram1333_left := by decide +kernel

private def box17503_10_gram1333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1333_run0 0 0 8 10 (-79955673550063) true).map Grid.toRows)
private def box17503_10_gram1333_right : Option (Grid 11) := box17503_10_gram1333_rightRows.map Grid.ofRows
private theorem box17503_10_gram1333_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1333_run0 0 0 8 10 (-79955673550063) true = box17503_10_gram1333_right := by decide +kernel

private def box17503_10_gram1334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1333_left.bind (run row17503Orientation.signs 8 0x215095a893a84381a941503153a891a851a884a1a381))).map Grid.toRows)
private def box17503_10_gram1334_run0 : Option (Grid 11) := box17503_10_gram1334_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1334_run0_eq : (box17503_10_gram1333_left.bind (run row17503Orientation.signs 8 0x215095a893a84381a941503153a891a851a884a1a381)) = box17503_10_gram1334_run0 := by decide +kernel

private def box17503_10_gram1334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1334_run0.bind (run row17503Orientation.signs 3 0x215095a893a8))).map Grid.toRows)
private def box17503_10_gram1334_run8 : Option (Grid 11) := box17503_10_gram1334_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1334_run8_eq : (box17503_10_gram1334_run0.bind (run row17503Orientation.signs 3 0x215095a893a8)) = box17503_10_gram1334_run8 := by decide +kernel

private theorem box17503_10_gram1334_run : box17503_10_gram1333_left.bind (run row17503Orientation.signs 11 0x215095a893a84381a941503153a891a851a884a1a381) = box17503_10_gram1334_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x215095a893a84381a941503153a891a851a884a1a381 box17503_10_gram1334_run0_eq (box17503_10_gram1334_run8_eq)

private def box17503_10_gram1334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1334_run8 0 0 1 10 (130056968752688) false).map Grid.toRows)
private def box17503_10_gram1334_left : Option (Grid 11) := box17503_10_gram1334_leftRows.map Grid.ofRows
private theorem box17503_10_gram1334_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1334_run8 0 0 1 10 (130056968752688) false = box17503_10_gram1334_left := by decide +kernel

private def box17503_10_gram1334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1334_run8 0 0 1 10 (130056968752688) true).map Grid.toRows)
private def box17503_10_gram1334_right : Option (Grid 11) := box17503_10_gram1334_rightRows.map Grid.ofRows
private theorem box17503_10_gram1334_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1334_run8 0 0 1 10 (130056968752688) true = box17503_10_gram1334_right := by decide +kernel

private def box17503_10_gram1335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1334_left.bind (run row17503Orientation.signs 8 0x6043649243926092637260729052634292a142a190a170a1726164516351a2517251a941a04165219180213061204210321093a832a84098729682a58295a28561949052605292a1a25150212130321064a995a832a882a58295a285a9439043504375a154a192a14381a25121a095a893a851a8829584a192a140a1a381a081a251a941))).map Grid.toRows)
private def box17503_10_gram1335_run0 : Option (Grid 11) := box17503_10_gram1335_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1335_run0_eq : (box17503_10_gram1334_left.bind (run row17503Orientation.signs 8 0x6043649243926092637260729052634292a142a190a170a1726164516351a2517251a941a04165219180213061204210321093a832a84098729682a58295a28561949052605292a1a25150212130321064a995a832a882a58295a285a9439043504375a154a192a14381a25121a095a893a851a8829584a192a140a1a381a081a251a941)) = box17503_10_gram1335_run0 := by decide +kernel

private def box17503_10_gram1335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1335_run0.bind (run row17503Orientation.signs 8 0x6043649243926092637260729052634292a142a190a170a1726164516351a2517251a941a04165219180213061204210321093a832a84098729682a58295a28561949052605292a1a25150212130321064a995a832a882a58295a285a9439043504375a154a192a14381a25121a095a893a851a8))).map Grid.toRows)
private def box17503_10_gram1335_run8 : Option (Grid 11) := box17503_10_gram1335_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1335_run8_eq : (box17503_10_gram1335_run0.bind (run row17503Orientation.signs 8 0x6043649243926092637260729052634292a142a190a170a1726164516351a2517251a941a04165219180213061204210321093a832a84098729682a58295a28561949052605292a1a25150212130321064a995a832a882a58295a285a9439043504375a154a192a14381a25121a095a893a851a8)) = box17503_10_gram1335_run8 := by decide +kernel

private def box17503_10_gram1335_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1335_run8.bind (run row17503Orientation.signs 8 0x6043649243926092637260729052634292a142a190a170a1726164516351a2517251a941a04165219180213061204210321093a832a84098729682a58295a28561949052605292a1a25150212130321064a995a832a882a58295a285a9439043504375a1))).map Grid.toRows)
private def box17503_10_gram1335_run16 : Option (Grid 11) := box17503_10_gram1335_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1335_run16_eq : (box17503_10_gram1335_run8.bind (run row17503Orientation.signs 8 0x6043649243926092637260729052634292a142a190a170a1726164516351a2517251a941a04165219180213061204210321093a832a84098729682a58295a28561949052605292a1a25150212130321064a995a832a882a58295a285a9439043504375a1)) = box17503_10_gram1335_run16 := by decide +kernel

private def box17503_10_gram1335_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1335_run16.bind (run row17503Orientation.signs 8 0x6043649243926092637260729052634292a142a190a170a1726164516351a2517251a941a04165219180213061204210321093a832a84098729682a58295a28561949052605292a1a25150212130321064a995a8))).map Grid.toRows)
private def box17503_10_gram1335_run24 : Option (Grid 11) := box17503_10_gram1335_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1335_run24_eq : (box17503_10_gram1335_run16.bind (run row17503Orientation.signs 8 0x6043649243926092637260729052634292a142a190a170a1726164516351a2517251a941a04165219180213061204210321093a832a84098729682a58295a28561949052605292a1a25150212130321064a995a8)) = box17503_10_gram1335_run24 := by decide +kernel

private def box17503_10_gram1335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1335_run24.bind (run row17503Orientation.signs 8 0x6043649243926092637260729052634292a142a190a170a1726164516351a2517251a941a04165219180213061204210321093a832a84098729682a58295a28561949052))).map Grid.toRows)
private def box17503_10_gram1335_run32 : Option (Grid 11) := box17503_10_gram1335_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1335_run32_eq : (box17503_10_gram1335_run24.bind (run row17503Orientation.signs 8 0x6043649243926092637260729052634292a142a190a170a1726164516351a2517251a941a04165219180213061204210321093a832a84098729682a58295a28561949052)) = box17503_10_gram1335_run32 := by decide +kernel

private def box17503_10_gram1335_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1335_run32.bind (run row17503Orientation.signs 8 0x6043649243926092637260729052634292a142a190a170a1726164516351a2517251a941a04165219180213061204210321093a8))).map Grid.toRows)
private def box17503_10_gram1335_run40 : Option (Grid 11) := box17503_10_gram1335_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1335_run40_eq : (box17503_10_gram1335_run32.bind (run row17503Orientation.signs 8 0x6043649243926092637260729052634292a142a190a170a1726164516351a2517251a941a04165219180213061204210321093a8)) = box17503_10_gram1335_run40 := by decide +kernel

private def box17503_10_gram1335_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1335_run40.bind (run row17503Orientation.signs 8 0x6043649243926092637260729052634292a142a190a170a1726164516351a2517251a941))).map Grid.toRows)
private def box17503_10_gram1335_run48 : Option (Grid 11) := box17503_10_gram1335_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1335_run48_eq : (box17503_10_gram1335_run40.bind (run row17503Orientation.signs 8 0x6043649243926092637260729052634292a142a190a170a1726164516351a2517251a941)) = box17503_10_gram1335_run48 := by decide +kernel

private def box17503_10_gram1335_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1335_run48.bind (run row17503Orientation.signs 8 0x6043649243926092637260729052634292a142a1))).map Grid.toRows)
private def box17503_10_gram1335_run56 : Option (Grid 11) := box17503_10_gram1335_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1335_run56_eq : (box17503_10_gram1335_run48.bind (run row17503Orientation.signs 8 0x6043649243926092637260729052634292a142a1)) = box17503_10_gram1335_run56 := by decide +kernel

private def box17503_10_gram1335_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1335_run56.bind (run row17503Orientation.signs 2 0x60436492))).map Grid.toRows)
private def box17503_10_gram1335_run64 : Option (Grid 11) := box17503_10_gram1335_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1335_run64_eq : (box17503_10_gram1335_run56.bind (run row17503Orientation.signs 2 0x60436492)) = box17503_10_gram1335_run64 := by decide +kernel

private theorem box17503_10_gram1335_run : box17503_10_gram1334_left.bind (run row17503Orientation.signs 66 0x6043649243926092637260729052634292a142a190a170a1726164516351a2517251a941a04165219180213061204210321093a832a84098729682a58295a28561949052605292a1a25150212130321064a995a832a882a58295a285a9439043504375a154a192a14381a25121a095a893a851a8829584a192a140a1a381a081a251a941) = box17503_10_gram1335_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0x6043649243926092637260729052634292a142a190a170a1726164516351a2517251a941a04165219180213061204210321093a832a84098729682a58295a28561949052605292a1a25150212130321064a995a832a882a58295a285a9439043504375a154a192a14381a25121a095a893a851a8829584a192a140a1a381a081a251a941 box17503_10_gram1335_run0_eq (run_from_eq row17503Orientation.signs 8 50 0x6043649243926092637260729052634292a142a190a170a1726164516351a2517251a941a04165219180213061204210321093a832a84098729682a58295a28561949052605292a1a25150212130321064a995a832a882a58295a285a9439043504375a154a192a14381a25121a095a893a851a8 box17503_10_gram1335_run8_eq (run_from_eq row17503Orientation.signs 8 42 0x6043649243926092637260729052634292a142a190a170a1726164516351a2517251a941a04165219180213061204210321093a832a84098729682a58295a28561949052605292a1a25150212130321064a995a832a882a58295a285a9439043504375a1 box17503_10_gram1335_run16_eq (run_from_eq row17503Orientation.signs 8 34 0x6043649243926092637260729052634292a142a190a170a1726164516351a2517251a941a04165219180213061204210321093a832a84098729682a58295a28561949052605292a1a25150212130321064a995a8 box17503_10_gram1335_run24_eq (run_from_eq row17503Orientation.signs 8 26 0x6043649243926092637260729052634292a142a190a170a1726164516351a2517251a941a04165219180213061204210321093a832a84098729682a58295a28561949052 box17503_10_gram1335_run32_eq (run_from_eq row17503Orientation.signs 8 18 0x6043649243926092637260729052634292a142a190a170a1726164516351a2517251a941a04165219180213061204210321093a8 box17503_10_gram1335_run40_eq (run_from_eq row17503Orientation.signs 8 10 0x6043649243926092637260729052634292a142a190a170a1726164516351a2517251a941 box17503_10_gram1335_run48_eq (run_from_eq row17503Orientation.signs 8 2 0x6043649243926092637260729052634292a142a1 box17503_10_gram1335_run56_eq (box17503_10_gram1335_run64_eq))))))))

def box17503_10_gram1335 : Tree 11 := .close 66 0x6043649243926092637260729052634292a142a190a170a1726164516351a2517251a941a04165219180213061204210321093a832a84098729682a58295a28561949052605292a1a25150212130321064a995a832a882a58295a285a9439043504375a154a192a14381a25121a095a893a851a8829584a192a140a1a381a081a251a941
private theorem box17503_10_gram1335_checked : box17503_10_gram1335.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1334_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1335_run (by decide +kernel)

private def box17503_10_gram1336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1334_right.bind (run row17503Orientation.signs 8 0x21737192976292a1a2717261a2517251a941918021306120321032a882a5829561949052605292a1a25150212130321064a995a865983295a943504375a192a190814351a251215095a893a853a891a851a850a886a791a4a94387a154a140a1a381a081a031))).map Grid.toRows)
private def box17503_10_gram1336_run0 : Option (Grid 11) := box17503_10_gram1336_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1336_run0_eq : (box17503_10_gram1334_right.bind (run row17503Orientation.signs 8 0x21737192976292a1a2717261a2517251a941918021306120321032a882a5829561949052605292a1a25150212130321064a995a865983295a943504375a192a190814351a251215095a893a853a891a851a850a886a791a4a94387a154a140a1a381a081a031)) = box17503_10_gram1336_run0 := by decide +kernel

private def box17503_10_gram1336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1336_run0.bind (run row17503Orientation.signs 8 0x21737192976292a1a2717261a2517251a941918021306120321032a882a5829561949052605292a1a25150212130321064a995a865983295a943504375a192a190814351a251215095a893a853a891a851a850a886a7))).map Grid.toRows)
private def box17503_10_gram1336_run8 : Option (Grid 11) := box17503_10_gram1336_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1336_run8_eq : (box17503_10_gram1336_run0.bind (run row17503Orientation.signs 8 0x21737192976292a1a2717261a2517251a941918021306120321032a882a5829561949052605292a1a25150212130321064a995a865983295a943504375a192a190814351a251215095a893a853a891a851a850a886a7)) = box17503_10_gram1336_run8 := by decide +kernel

private def box17503_10_gram1336_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1336_run8.bind (run row17503Orientation.signs 8 0x21737192976292a1a2717261a2517251a941918021306120321032a882a5829561949052605292a1a25150212130321064a995a865983295a943504375a192a190814351a251))).map Grid.toRows)
private def box17503_10_gram1336_run16 : Option (Grid 11) := box17503_10_gram1336_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1336_run16_eq : (box17503_10_gram1336_run8.bind (run row17503Orientation.signs 8 0x21737192976292a1a2717261a2517251a941918021306120321032a882a5829561949052605292a1a25150212130321064a995a865983295a943504375a192a190814351a251)) = box17503_10_gram1336_run16 := by decide +kernel

private def box17503_10_gram1336_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1336_run16.bind (run row17503Orientation.signs 8 0x21737192976292a1a2717261a2517251a941918021306120321032a882a5829561949052605292a1a25150212130321064a995a86598))).map Grid.toRows)
private def box17503_10_gram1336_run24 : Option (Grid 11) := box17503_10_gram1336_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1336_run24_eq : (box17503_10_gram1336_run16.bind (run row17503Orientation.signs 8 0x21737192976292a1a2717261a2517251a941918021306120321032a882a5829561949052605292a1a25150212130321064a995a86598)) = box17503_10_gram1336_run24 := by decide +kernel

private def box17503_10_gram1336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1336_run24.bind (run row17503Orientation.signs 8 0x21737192976292a1a2717261a2517251a941918021306120321032a882a58295619490526052))).map Grid.toRows)
private def box17503_10_gram1336_run32 : Option (Grid 11) := box17503_10_gram1336_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1336_run32_eq : (box17503_10_gram1336_run24.bind (run row17503Orientation.signs 8 0x21737192976292a1a2717261a2517251a941918021306120321032a882a58295619490526052)) = box17503_10_gram1336_run32 := by decide +kernel

private def box17503_10_gram1336_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1336_run32.bind (run row17503Orientation.signs 8 0x21737192976292a1a2717261a2517251a94191802130))).map Grid.toRows)
private def box17503_10_gram1336_run40 : Option (Grid 11) := box17503_10_gram1336_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1336_run40_eq : (box17503_10_gram1336_run32.bind (run row17503Orientation.signs 8 0x21737192976292a1a2717261a2517251a94191802130)) = box17503_10_gram1336_run40 := by decide +kernel

private def box17503_10_gram1336_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1336_run40.bind (run row17503Orientation.signs 3 0x217371929762))).map Grid.toRows)
private def box17503_10_gram1336_run48 : Option (Grid 11) := box17503_10_gram1336_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1336_run48_eq : (box17503_10_gram1336_run40.bind (run row17503Orientation.signs 3 0x217371929762)) = box17503_10_gram1336_run48 := by decide +kernel

private theorem box17503_10_gram1336_run : box17503_10_gram1334_right.bind (run row17503Orientation.signs 51 0x21737192976292a1a2717261a2517251a941918021306120321032a882a5829561949052605292a1a25150212130321064a995a865983295a943504375a192a190814351a251215095a893a853a891a851a850a886a791a4a94387a154a140a1a381a081a031) = box17503_10_gram1336_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x21737192976292a1a2717261a2517251a941918021306120321032a882a5829561949052605292a1a25150212130321064a995a865983295a943504375a192a190814351a251215095a893a853a891a851a850a886a791a4a94387a154a140a1a381a081a031 box17503_10_gram1336_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x21737192976292a1a2717261a2517251a941918021306120321032a882a5829561949052605292a1a25150212130321064a995a865983295a943504375a192a190814351a251215095a893a853a891a851a850a886a7 box17503_10_gram1336_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x21737192976292a1a2717261a2517251a941918021306120321032a882a5829561949052605292a1a25150212130321064a995a865983295a943504375a192a190814351a251 box17503_10_gram1336_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x21737192976292a1a2717261a2517251a941918021306120321032a882a5829561949052605292a1a25150212130321064a995a86598 box17503_10_gram1336_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x21737192976292a1a2717261a2517251a941918021306120321032a882a58295619490526052 box17503_10_gram1336_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x21737192976292a1a2717261a2517251a94191802130 box17503_10_gram1336_run40_eq (box17503_10_gram1336_run48_eq))))))

def box17503_10_gram1336 : Tree 11 := .close 51 0x21737192976292a1a2717261a2517251a941918021306120321032a882a5829561949052605292a1a25150212130321064a995a865983295a943504375a192a190814351a251215095a893a853a891a851a850a886a791a4a94387a154a140a1a381a081a031
private theorem box17503_10_gram1336_checked : box17503_10_gram1336.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1334_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1336_run (by decide +kernel)

def box17503_10_gram1334 : Tree 11 := .split 11 0x215095a893a84381a941503153a891a851a884a1a381 1 10 (130056968752688) box17503_10_gram1335 box17503_10_gram1336
private theorem box17503_10_gram1334_checked : box17503_10_gram1334.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1333_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1334_run box17503_10_gram1334_left_eq box17503_10_gram1334_right_eq box17503_10_gram1335_checked box17503_10_gram1336_checked

private def box17503_10_gram1337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1333_right.bind (run row17503Orientation.signs 8 0x93a8a285a25121a082959285a94395a893a882a5a943a251215093a850a8a9434381a08151a8a08384a1a381))).map Grid.toRows)
private def box17503_10_gram1337_run0 : Option (Grid 11) := box17503_10_gram1337_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1337_run0_eq : (box17503_10_gram1333_right.bind (run row17503Orientation.signs 8 0x93a8a285a25121a082959285a94395a893a882a5a943a251215093a850a8a9434381a08151a8a08384a1a381)) = box17503_10_gram1337_run0 := by decide +kernel

private def box17503_10_gram1337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1337_run0.bind (run row17503Orientation.signs 8 0x93a8a285a25121a082959285a94395a893a882a5a943a251215093a8))).map Grid.toRows)
private def box17503_10_gram1337_run8 : Option (Grid 11) := box17503_10_gram1337_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1337_run8_eq : (box17503_10_gram1337_run0.bind (run row17503Orientation.signs 8 0x93a8a285a25121a082959285a94395a893a882a5a943a251215093a8)) = box17503_10_gram1337_run8 := by decide +kernel

private def box17503_10_gram1337_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1337_run8.bind (run row17503Orientation.signs 6 0x93a8a285a25121a082959285))).map Grid.toRows)
private def box17503_10_gram1337_run16 : Option (Grid 11) := box17503_10_gram1337_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1337_run16_eq : (box17503_10_gram1337_run8.bind (run row17503Orientation.signs 6 0x93a8a285a25121a082959285)) = box17503_10_gram1337_run16 := by decide +kernel

private theorem box17503_10_gram1337_run : box17503_10_gram1333_right.bind (run row17503Orientation.signs 22 0x93a8a285a25121a082959285a94395a893a882a5a943a251215093a850a8a9434381a08151a8a08384a1a381) = box17503_10_gram1337_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x93a8a285a25121a082959285a94395a893a882a5a943a251215093a850a8a9434381a08151a8a08384a1a381 box17503_10_gram1337_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x93a8a285a25121a082959285a94395a893a882a5a943a251215093a8 box17503_10_gram1337_run8_eq (box17503_10_gram1337_run16_eq))

private def box17503_10_gram1337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1337_run16 0 0 1 10 (130056968752688) false).map Grid.toRows)
private def box17503_10_gram1337_left : Option (Grid 11) := box17503_10_gram1337_leftRows.map Grid.ofRows
private theorem box17503_10_gram1337_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1337_run16 0 0 1 10 (130056968752688) false = box17503_10_gram1337_left := by decide +kernel

private def box17503_10_gram1337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1337_run16 0 0 1 10 (130056968752688) true).map Grid.toRows)
private def box17503_10_gram1337_right : Option (Grid 11) := box17503_10_gram1337_rightRows.map Grid.ofRows
private theorem box17503_10_gram1337_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1337_run16 0 0 1 10 (130056968752688) true = box17503_10_gram1337_right := by decide +kernel

private def box17503_10_gram1338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1337_left.bind (run row17503Orientation.signs 8 0x80944093905292a1a251a941502191802130321093a832a892768295a94390435043905254a192a14381a251725182a021a097a895a893a853a851a887a3a94387a175a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_10_gram1338_run0 : Option (Grid 11) := box17503_10_gram1338_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1338_run0_eq : (box17503_10_gram1337_left.bind (run row17503Orientation.signs 8 0x80944093905292a1a251a941502191802130321093a832a892768295a94390435043905254a192a14381a251725182a021a097a895a893a853a851a887a3a94387a175a184a140a1a381a081a25121a0)) = box17503_10_gram1338_run0 := by decide +kernel

private def box17503_10_gram1338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1338_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a251a941502191802130321093a832a892768295a94390435043905254a192a14381a251725182a021a097a895a893a853a851a887a3a943))).map Grid.toRows)
private def box17503_10_gram1338_run8 : Option (Grid 11) := box17503_10_gram1338_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1338_run8_eq : (box17503_10_gram1338_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a251a941502191802130321093a832a892768295a94390435043905254a192a14381a251725182a021a097a895a893a853a851a887a3a943)) = box17503_10_gram1338_run8 := by decide +kernel

private def box17503_10_gram1338_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1338_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a251a941502191802130321093a832a892768295a94390435043905254a192a14381a251725182a0))).map Grid.toRows)
private def box17503_10_gram1338_run16 : Option (Grid 11) := box17503_10_gram1338_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1338_run16_eq : (box17503_10_gram1338_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a251a941502191802130321093a832a892768295a94390435043905254a192a14381a251725182a0)) = box17503_10_gram1338_run16 := by decide +kernel

private def box17503_10_gram1338_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1338_run16.bind (run row17503Orientation.signs 8 0x80944093905292a1a251a941502191802130321093a832a892768295a9439043))).map Grid.toRows)
private def box17503_10_gram1338_run24 : Option (Grid 11) := box17503_10_gram1338_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1338_run24_eq : (box17503_10_gram1338_run16.bind (run row17503Orientation.signs 8 0x80944093905292a1a251a941502191802130321093a832a892768295a9439043)) = box17503_10_gram1338_run24 := by decide +kernel

private def box17503_10_gram1338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1338_run24.bind (run row17503Orientation.signs 8 0x80944093905292a1a251a94150219180))).map Grid.toRows)
private def box17503_10_gram1338_run32 : Option (Grid 11) := box17503_10_gram1338_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1338_run32_eq : (box17503_10_gram1338_run24.bind (run row17503Orientation.signs 8 0x80944093905292a1a251a94150219180)) = box17503_10_gram1338_run32 := by decide +kernel

private theorem box17503_10_gram1338_run : box17503_10_gram1337_left.bind (run row17503Orientation.signs 40 0x80944093905292a1a251a941502191802130321093a832a892768295a94390435043905254a192a14381a251725182a021a097a895a893a853a851a887a3a94387a175a184a140a1a381a081a25121a0) = box17503_10_gram1338_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x80944093905292a1a251a941502191802130321093a832a892768295a94390435043905254a192a14381a251725182a021a097a895a893a853a851a887a3a94387a175a184a140a1a381a081a25121a0 box17503_10_gram1338_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x80944093905292a1a251a941502191802130321093a832a892768295a94390435043905254a192a14381a251725182a021a097a895a893a853a851a887a3a943 box17503_10_gram1338_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x80944093905292a1a251a941502191802130321093a832a892768295a94390435043905254a192a14381a251725182a0 box17503_10_gram1338_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x80944093905292a1a251a941502191802130321093a832a892768295a9439043 box17503_10_gram1338_run24_eq (box17503_10_gram1338_run32_eq))))

def box17503_10_gram1338 : Tree 11 := .close 40 0x80944093905292a1a251a941502191802130321093a832a892768295a94390435043905254a192a14381a251725182a021a097a895a893a853a851a887a3a94387a175a184a140a1a381a081a25121a0
private theorem box17503_10_gram1338_checked : box17503_10_gram1338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1337_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1338_run (by decide +kernel)

private def box17503_10_gram1339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1337_right.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251502191802130321093a832a882a5829590435043905254a192a1a25121a095a853a891a851a891a4a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_10_gram1339_run0 : Option (Grid 11) := box17503_10_gram1339_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1339_run0_eq : (box17503_10_gram1337_right.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251502191802130321093a832a882a5829590435043905254a192a1a25121a095a853a891a851a891a4a94384a140a1a381a081a25121a0)) = box17503_10_gram1339_run0 := by decide +kernel

private def box17503_10_gram1339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1339_run0.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251502191802130321093a832a882a5829590435043905254a192a1a25121a095a853a891a851a8))).map Grid.toRows)
private def box17503_10_gram1339_run8 : Option (Grid 11) := box17503_10_gram1339_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1339_run8_eq : (box17503_10_gram1339_run0.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251502191802130321093a832a882a5829590435043905254a192a1a25121a095a853a891a851a8)) = box17503_10_gram1339_run8 := by decide +kernel

private def box17503_10_gram1339_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1339_run8.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251502191802130321093a832a882a58295904350439052))).map Grid.toRows)
private def box17503_10_gram1339_run16 : Option (Grid 11) := box17503_10_gram1339_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1339_run16_eq : (box17503_10_gram1339_run8.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251502191802130321093a832a882a58295904350439052)) = box17503_10_gram1339_run16 := by decide +kernel

private def box17503_10_gram1339_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1339_run16.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251502191802130))).map Grid.toRows)
private def box17503_10_gram1339_run24 : Option (Grid 11) := box17503_10_gram1339_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1339_run24_eq : (box17503_10_gram1339_run16.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251502191802130)) = box17503_10_gram1339_run24 := by decide +kernel

private def box17503_10_gram1339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1339_run24.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_10_gram1339_run32 : Option (Grid 11) := box17503_10_gram1339_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1339_run32_eq : (box17503_10_gram1339_run24.bind (run row17503Orientation.signs 1 0x4098)) = box17503_10_gram1339_run32 := by decide +kernel

private theorem box17503_10_gram1339_run : box17503_10_gram1337_right.bind (run row17503Orientation.signs 33 0x409880944093905292a1a251502191802130321093a832a882a5829590435043905254a192a1a25121a095a853a891a851a891a4a94384a140a1a381a081a25121a0) = box17503_10_gram1339_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x409880944093905292a1a251502191802130321093a832a882a5829590435043905254a192a1a25121a095a853a891a851a891a4a94384a140a1a381a081a25121a0 box17503_10_gram1339_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x409880944093905292a1a251502191802130321093a832a882a5829590435043905254a192a1a25121a095a853a891a851a8 box17503_10_gram1339_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x409880944093905292a1a251502191802130321093a832a882a58295904350439052 box17503_10_gram1339_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x409880944093905292a1a251502191802130 box17503_10_gram1339_run24_eq (box17503_10_gram1339_run32_eq))))

def box17503_10_gram1339 : Tree 11 := .close 33 0x409880944093905292a1a251502191802130321093a832a882a5829590435043905254a192a1a25121a095a853a891a851a891a4a94384a140a1a381a081a25121a0
private theorem box17503_10_gram1339_checked : box17503_10_gram1339.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1337_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1339_run (by decide +kernel)

def box17503_10_gram1337 : Tree 11 := .split 22 0x93a8a285a25121a082959285a94395a893a882a5a943a251215093a850a8a9434381a08151a8a08384a1a381 1 10 (130056968752688) box17503_10_gram1338 box17503_10_gram1339
private theorem box17503_10_gram1337_checked : box17503_10_gram1337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1333_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1337_run box17503_10_gram1337_left_eq box17503_10_gram1337_right_eq box17503_10_gram1338_checked box17503_10_gram1339_checked

def box17503_10_gram1333 : Tree 11 := .split 5 0x90319543938143818031 8 10 (-79955673550063) box17503_10_gram1334 box17503_10_gram1337
private theorem box17503_10_gram1333_checked : box17503_10_gram1333.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1332_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1333_run box17503_10_gram1333_left_eq box17503_10_gram1333_right_eq box17503_10_gram1334_checked box17503_10_gram1337_checked

private def box17503_10_gram1340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1332_right.bind (run row17503Orientation.signs 8 0x54a1a941903191a851a8954350a140a193814381a08184318031))).map Grid.toRows)
private def box17503_10_gram1340_run0 : Option (Grid 11) := box17503_10_gram1340_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1340_run0_eq : (box17503_10_gram1332_right.bind (run row17503Orientation.signs 8 0x54a1a941903191a851a8954350a140a193814381a08184318031)) = box17503_10_gram1340_run0 := by decide +kernel

private def box17503_10_gram1340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1340_run0.bind (run row17503Orientation.signs 5 0x54a1a941903191a851a8))).map Grid.toRows)
private def box17503_10_gram1340_run8 : Option (Grid 11) := box17503_10_gram1340_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1340_run8_eq : (box17503_10_gram1340_run0.bind (run row17503Orientation.signs 5 0x54a1a941903191a851a8)) = box17503_10_gram1340_run8 := by decide +kernel

private theorem box17503_10_gram1340_run : box17503_10_gram1332_right.bind (run row17503Orientation.signs 13 0x54a1a941903191a851a8954350a140a193814381a08184318031) = box17503_10_gram1340_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x54a1a941903191a851a8954350a140a193814381a08184318031 box17503_10_gram1340_run0_eq (box17503_10_gram1340_run8_eq)

private def box17503_10_gram1340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1340_run8 0 0 8 10 (-79955673550063) false).map Grid.toRows)
private def box17503_10_gram1340_left : Option (Grid 11) := box17503_10_gram1340_leftRows.map Grid.ofRows
private theorem box17503_10_gram1340_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1340_run8 0 0 8 10 (-79955673550063) false = box17503_10_gram1340_left := by decide +kernel

private def box17503_10_gram1340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1340_run8 0 0 8 10 (-79955673550063) true).map Grid.toRows)
private def box17503_10_gram1340_right : Option (Grid 11) := box17503_10_gram1340_rightRows.map Grid.ofRows
private theorem box17503_10_gram1340_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1340_run8 0 0 8 10 (-79955673550063) true = box17503_10_gram1340_right := by decide +kernel

private def box17503_10_gram1341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1340_left.bind (run row17503Orientation.signs 8 0x107371927092976292a1a2919081a27192717261a2517251a9419180976021306120321032a882a5829561949052605292a1a251502164802130321064a997a895a865983295a285a9439243504360524351425140312150321095a893a86598829575a154a192a190814351a251a9415031215095a853a891a851a850a886a7708387a184a170a1a381a081))).map Grid.toRows)
private def box17503_10_gram1341_run0 : Option (Grid 11) := box17503_10_gram1341_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1341_run0_eq : (box17503_10_gram1340_left.bind (run row17503Orientation.signs 8 0x107371927092976292a1a2919081a27192717261a2517251a9419180976021306120321032a882a5829561949052605292a1a251502164802130321064a997a895a865983295a285a9439243504360524351425140312150321095a893a86598829575a154a192a190814351a251a9415031215095a853a891a851a850a886a7708387a184a170a1a381a081)) = box17503_10_gram1341_run0 := by decide +kernel

private def box17503_10_gram1341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1341_run0.bind (run row17503Orientation.signs 8 0x107371927092976292a1a2919081a27192717261a2517251a9419180976021306120321032a882a5829561949052605292a1a251502164802130321064a997a895a865983295a285a9439243504360524351425140312150321095a893a86598829575a154a192a190814351a251a9415031215095a853a891a851a8))).map Grid.toRows)
private def box17503_10_gram1341_run8 : Option (Grid 11) := box17503_10_gram1341_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1341_run8_eq : (box17503_10_gram1341_run0.bind (run row17503Orientation.signs 8 0x107371927092976292a1a2919081a27192717261a2517251a9419180976021306120321032a882a5829561949052605292a1a251502164802130321064a997a895a865983295a285a9439243504360524351425140312150321095a893a86598829575a154a192a190814351a251a9415031215095a853a891a851a8)) = box17503_10_gram1341_run8 := by decide +kernel

private def box17503_10_gram1341_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1341_run8.bind (run row17503Orientation.signs 8 0x107371927092976292a1a2919081a27192717261a2517251a9419180976021306120321032a882a5829561949052605292a1a251502164802130321064a997a895a865983295a285a9439243504360524351425140312150321095a893a86598829575a154a192a190814351))).map Grid.toRows)
private def box17503_10_gram1341_run16 : Option (Grid 11) := box17503_10_gram1341_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1341_run16_eq : (box17503_10_gram1341_run8.bind (run row17503Orientation.signs 8 0x107371927092976292a1a2919081a27192717261a2517251a9419180976021306120321032a882a5829561949052605292a1a251502164802130321064a997a895a865983295a285a9439243504360524351425140312150321095a893a86598829575a154a192a190814351)) = box17503_10_gram1341_run16 := by decide +kernel

private def box17503_10_gram1341_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1341_run16.bind (run row17503Orientation.signs 8 0x107371927092976292a1a2919081a27192717261a2517251a9419180976021306120321032a882a5829561949052605292a1a251502164802130321064a997a895a865983295a285a9439243504360524351425140312150321095a8))).map Grid.toRows)
private def box17503_10_gram1341_run24 : Option (Grid 11) := box17503_10_gram1341_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1341_run24_eq : (box17503_10_gram1341_run16.bind (run row17503Orientation.signs 8 0x107371927092976292a1a2919081a27192717261a2517251a9419180976021306120321032a882a5829561949052605292a1a251502164802130321064a997a895a865983295a285a9439243504360524351425140312150321095a8)) = box17503_10_gram1341_run24 := by decide +kernel

private def box17503_10_gram1341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1341_run24.bind (run row17503Orientation.signs 8 0x107371927092976292a1a2919081a27192717261a2517251a9419180976021306120321032a882a5829561949052605292a1a251502164802130321064a997a895a865983295a285a9439243))).map Grid.toRows)
private def box17503_10_gram1341_run32 : Option (Grid 11) := box17503_10_gram1341_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1341_run32_eq : (box17503_10_gram1341_run24.bind (run row17503Orientation.signs 8 0x107371927092976292a1a2919081a27192717261a2517251a9419180976021306120321032a882a5829561949052605292a1a251502164802130321064a997a895a865983295a285a9439243)) = box17503_10_gram1341_run32 := by decide +kernel

private def box17503_10_gram1341_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1341_run32.bind (run row17503Orientation.signs 8 0x107371927092976292a1a2919081a27192717261a2517251a9419180976021306120321032a882a5829561949052605292a1a2515021648021303210))).map Grid.toRows)
private def box17503_10_gram1341_run40 : Option (Grid 11) := box17503_10_gram1341_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1341_run40_eq : (box17503_10_gram1341_run32.bind (run row17503Orientation.signs 8 0x107371927092976292a1a2919081a27192717261a2517251a9419180976021306120321032a882a5829561949052605292a1a2515021648021303210)) = box17503_10_gram1341_run40 := by decide +kernel

private def box17503_10_gram1341_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1341_run40.bind (run row17503Orientation.signs 8 0x107371927092976292a1a2919081a27192717261a2517251a9419180976021306120321032a882a582956194))).map Grid.toRows)
private def box17503_10_gram1341_run48 : Option (Grid 11) := box17503_10_gram1341_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1341_run48_eq : (box17503_10_gram1341_run40.bind (run row17503Orientation.signs 8 0x107371927092976292a1a2919081a27192717261a2517251a9419180976021306120321032a882a582956194)) = box17503_10_gram1341_run48 := by decide +kernel

private def box17503_10_gram1341_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1341_run48.bind (run row17503Orientation.signs 8 0x107371927092976292a1a2919081a27192717261a2517251a9419180))).map Grid.toRows)
private def box17503_10_gram1341_run56 : Option (Grid 11) := box17503_10_gram1341_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1341_run56_eq : (box17503_10_gram1341_run48.bind (run row17503Orientation.signs 8 0x107371927092976292a1a2919081a27192717261a2517251a9419180)) = box17503_10_gram1341_run56 := by decide +kernel

private def box17503_10_gram1341_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1341_run56.bind (run row17503Orientation.signs 6 0x107371927092976292a1a291))).map Grid.toRows)
private def box17503_10_gram1341_run64 : Option (Grid 11) := box17503_10_gram1341_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1341_run64_eq : (box17503_10_gram1341_run56.bind (run row17503Orientation.signs 6 0x107371927092976292a1a291)) = box17503_10_gram1341_run64 := by decide +kernel

private theorem box17503_10_gram1341_run : box17503_10_gram1340_left.bind (run row17503Orientation.signs 70 0x107371927092976292a1a2919081a27192717261a2517251a9419180976021306120321032a882a5829561949052605292a1a251502164802130321064a997a895a865983295a285a9439243504360524351425140312150321095a893a86598829575a154a192a190814351a251a9415031215095a853a891a851a850a886a7708387a184a170a1a381a081) = box17503_10_gram1341_run64 :=
  run_from_eq row17503Orientation.signs 8 62 0x107371927092976292a1a2919081a27192717261a2517251a9419180976021306120321032a882a5829561949052605292a1a251502164802130321064a997a895a865983295a285a9439243504360524351425140312150321095a893a86598829575a154a192a190814351a251a9415031215095a853a891a851a850a886a7708387a184a170a1a381a081 box17503_10_gram1341_run0_eq (run_from_eq row17503Orientation.signs 8 54 0x107371927092976292a1a2919081a27192717261a2517251a9419180976021306120321032a882a5829561949052605292a1a251502164802130321064a997a895a865983295a285a9439243504360524351425140312150321095a893a86598829575a154a192a190814351a251a9415031215095a853a891a851a8 box17503_10_gram1341_run8_eq (run_from_eq row17503Orientation.signs 8 46 0x107371927092976292a1a2919081a27192717261a2517251a9419180976021306120321032a882a5829561949052605292a1a251502164802130321064a997a895a865983295a285a9439243504360524351425140312150321095a893a86598829575a154a192a190814351 box17503_10_gram1341_run16_eq (run_from_eq row17503Orientation.signs 8 38 0x107371927092976292a1a2919081a27192717261a2517251a9419180976021306120321032a882a5829561949052605292a1a251502164802130321064a997a895a865983295a285a9439243504360524351425140312150321095a8 box17503_10_gram1341_run24_eq (run_from_eq row17503Orientation.signs 8 30 0x107371927092976292a1a2919081a27192717261a2517251a9419180976021306120321032a882a5829561949052605292a1a251502164802130321064a997a895a865983295a285a9439243 box17503_10_gram1341_run32_eq (run_from_eq row17503Orientation.signs 8 22 0x107371927092976292a1a2919081a27192717261a2517251a9419180976021306120321032a882a5829561949052605292a1a2515021648021303210 box17503_10_gram1341_run40_eq (run_from_eq row17503Orientation.signs 8 14 0x107371927092976292a1a2919081a27192717261a2517251a9419180976021306120321032a882a582956194 box17503_10_gram1341_run48_eq (run_from_eq row17503Orientation.signs 8 6 0x107371927092976292a1a2919081a27192717261a2517251a9419180 box17503_10_gram1341_run56_eq (box17503_10_gram1341_run64_eq))))))))

def box17503_10_gram1341 : Tree 11 := .close 70 0x107371927092976292a1a2919081a27192717261a2517251a9419180976021306120321032a882a5829561949052605292a1a251502164802130321064a997a895a865983295a285a9439243504360524351425140312150321095a893a86598829575a154a192a190814351a251a9415031215095a853a891a851a850a886a7708387a184a170a1a381a081
private theorem box17503_10_gram1341_checked : box17503_10_gram1341.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1340_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1341_run (by decide +kernel)

private def box17503_10_gram1342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1340_right.bind (run row17503Orientation.signs 8 0xa285215095a88295a943924350434251403195a893a8a9434351321093a854a192a1a251a941215053a891a851a850a8a381))).map Grid.toRows)
private def box17503_10_gram1342_run0 : Option (Grid 11) := box17503_10_gram1342_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1342_run0_eq : (box17503_10_gram1340_right.bind (run row17503Orientation.signs 8 0xa285215095a88295a943924350434251403195a893a8a9434351321093a854a192a1a251a941215053a891a851a850a8a381)) = box17503_10_gram1342_run0 := by decide +kernel

private def box17503_10_gram1342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1342_run0.bind (run row17503Orientation.signs 8 0xa285215095a88295a943924350434251403195a893a8a9434351321093a854a192a1))).map Grid.toRows)
private def box17503_10_gram1342_run8 : Option (Grid 11) := box17503_10_gram1342_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1342_run8_eq : (box17503_10_gram1342_run0.bind (run row17503Orientation.signs 8 0xa285215095a88295a943924350434251403195a893a8a9434351321093a854a192a1)) = box17503_10_gram1342_run8 := by decide +kernel

private def box17503_10_gram1342_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1342_run8.bind (run row17503Orientation.signs 8 0xa285215095a88295a9439243504342514031))).map Grid.toRows)
private def box17503_10_gram1342_run16 : Option (Grid 11) := box17503_10_gram1342_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1342_run16_eq : (box17503_10_gram1342_run8.bind (run row17503Orientation.signs 8 0xa285215095a88295a9439243504342514031)) = box17503_10_gram1342_run16 := by decide +kernel

private def box17503_10_gram1342_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1342_run16.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_10_gram1342_run24 : Option (Grid 11) := box17503_10_gram1342_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1342_run24_eq : (box17503_10_gram1342_run16.bind (run row17503Orientation.signs 1 0xa285)) = box17503_10_gram1342_run24 := by decide +kernel

private theorem box17503_10_gram1342_run : box17503_10_gram1340_right.bind (run row17503Orientation.signs 25 0xa285215095a88295a943924350434251403195a893a8a9434351321093a854a192a1a251a941215053a891a851a850a8a381) = box17503_10_gram1342_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa285215095a88295a943924350434251403195a893a8a9434351321093a854a192a1a251a941215053a891a851a850a8a381 box17503_10_gram1342_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa285215095a88295a943924350434251403195a893a8a9434351321093a854a192a1 box17503_10_gram1342_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa285215095a88295a9439243504342514031 box17503_10_gram1342_run16_eq (box17503_10_gram1342_run24_eq)))

private def box17503_10_gram1342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1342_run24 0 0 1 10 (130056968752688) false).map Grid.toRows)
private def box17503_10_gram1342_left : Option (Grid 11) := box17503_10_gram1342_leftRows.map Grid.ofRows
private theorem box17503_10_gram1342_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1342_run24 0 0 1 10 (130056968752688) false = box17503_10_gram1342_left := by decide +kernel

private def box17503_10_gram1342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1342_run24 0 0 1 10 (130056968752688) true).map Grid.toRows)
private def box17503_10_gram1342_right : Option (Grid 11) := box17503_10_gram1342_rightRows.map Grid.ofRows
private theorem box17503_10_gram1342_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1342_run24 0 0 1 10 (130056968752688) true = box17503_10_gram1342_right := by decide +kernel

private def box17503_10_gram1343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1342_left.bind (run row17503Orientation.signs 8 0x21a44293a25192512130321093a832a8429682a58295a94392a14351a251213064a995a893a853a832a851a882a5829554a192a1a381a251a941))).map Grid.toRows)
private def box17503_10_gram1343_run0 : Option (Grid 11) := box17503_10_gram1343_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1343_run0_eq : (box17503_10_gram1342_left.bind (run row17503Orientation.signs 8 0x21a44293a25192512130321093a832a8429682a58295a94392a14351a251213064a995a893a853a832a851a882a5829554a192a1a381a251a941)) = box17503_10_gram1343_run0 := by decide +kernel

private def box17503_10_gram1343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1343_run0.bind (run row17503Orientation.signs 8 0x21a44293a25192512130321093a832a8429682a58295a94392a14351a251213064a995a893a853a832a8))).map Grid.toRows)
private def box17503_10_gram1343_run8 : Option (Grid 11) := box17503_10_gram1343_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1343_run8_eq : (box17503_10_gram1343_run0.bind (run row17503Orientation.signs 8 0x21a44293a25192512130321093a832a8429682a58295a94392a14351a251213064a995a893a853a832a8)) = box17503_10_gram1343_run8 := by decide +kernel

private def box17503_10_gram1343_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1343_run8.bind (run row17503Orientation.signs 8 0x21a44293a25192512130321093a832a8429682a58295a94392a1))).map Grid.toRows)
private def box17503_10_gram1343_run16 : Option (Grid 11) := box17503_10_gram1343_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1343_run16_eq : (box17503_10_gram1343_run8.bind (run row17503Orientation.signs 8 0x21a44293a25192512130321093a832a8429682a58295a94392a1)) = box17503_10_gram1343_run16 := by decide +kernel

private def box17503_10_gram1343_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1343_run16.bind (run row17503Orientation.signs 5 0x21a44293a25192512130))).map Grid.toRows)
private def box17503_10_gram1343_run24 : Option (Grid 11) := box17503_10_gram1343_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1343_run24_eq : (box17503_10_gram1343_run16.bind (run row17503Orientation.signs 5 0x21a44293a25192512130)) = box17503_10_gram1343_run24 := by decide +kernel

private theorem box17503_10_gram1343_run : box17503_10_gram1342_left.bind (run row17503Orientation.signs 29 0x21a44293a25192512130321093a832a8429682a58295a94392a14351a251213064a995a893a853a832a851a882a5829554a192a1a381a251a941) = box17503_10_gram1343_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x21a44293a25192512130321093a832a8429682a58295a94392a14351a251213064a995a893a853a832a851a882a5829554a192a1a381a251a941 box17503_10_gram1343_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x21a44293a25192512130321093a832a8429682a58295a94392a14351a251213064a995a893a853a832a8 box17503_10_gram1343_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x21a44293a25192512130321093a832a8429682a58295a94392a1 box17503_10_gram1343_run16_eq (box17503_10_gram1343_run24_eq)))

def box17503_10_gram1343 : Tree 11 := .close 29 0x21a44293a25192512130321093a832a8429682a58295a94392a14351a251213064a995a893a853a832a851a882a5829554a192a1a381a251a941
private theorem box17503_10_gram1343_checked : box17503_10_gram1343.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1342_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1343_run (by decide +kernel)

private def box17503_10_gram1344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1342_right.bind (run row17503Orientation.signs 8 0xa291a251925191302130321093a832a882a58295a943905292a190814351a2515021213095a893a853a832a851a8829591a451a4a94392a1a381))).map Grid.toRows)
private def box17503_10_gram1344_run0 : Option (Grid 11) := box17503_10_gram1344_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1344_run0_eq : (box17503_10_gram1342_right.bind (run row17503Orientation.signs 8 0xa291a251925191302130321093a832a882a58295a943905292a190814351a2515021213095a893a853a832a851a8829591a451a4a94392a1a381)) = box17503_10_gram1344_run0 := by decide +kernel

private def box17503_10_gram1344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1344_run0.bind (run row17503Orientation.signs 8 0xa291a251925191302130321093a832a882a58295a943905292a190814351a2515021213095a893a853a8))).map Grid.toRows)
private def box17503_10_gram1344_run8 : Option (Grid 11) := box17503_10_gram1344_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1344_run8_eq : (box17503_10_gram1344_run0.bind (run row17503Orientation.signs 8 0xa291a251925191302130321093a832a882a58295a943905292a190814351a2515021213095a893a853a8)) = box17503_10_gram1344_run8 := by decide +kernel

private def box17503_10_gram1344_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1344_run8.bind (run row17503Orientation.signs 8 0xa291a251925191302130321093a832a882a58295a943905292a1))).map Grid.toRows)
private def box17503_10_gram1344_run16 : Option (Grid 11) := box17503_10_gram1344_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1344_run16_eq : (box17503_10_gram1344_run8.bind (run row17503Orientation.signs 8 0xa291a251925191302130321093a832a882a58295a943905292a1)) = box17503_10_gram1344_run16 := by decide +kernel

private def box17503_10_gram1344_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1344_run16.bind (run row17503Orientation.signs 5 0xa291a251925191302130))).map Grid.toRows)
private def box17503_10_gram1344_run24 : Option (Grid 11) := box17503_10_gram1344_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1344_run24_eq : (box17503_10_gram1344_run16.bind (run row17503Orientation.signs 5 0xa291a251925191302130)) = box17503_10_gram1344_run24 := by decide +kernel

private theorem box17503_10_gram1344_run : box17503_10_gram1342_right.bind (run row17503Orientation.signs 29 0xa291a251925191302130321093a832a882a58295a943905292a190814351a2515021213095a893a853a832a851a8829591a451a4a94392a1a381) = box17503_10_gram1344_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa291a251925191302130321093a832a882a58295a943905292a190814351a2515021213095a893a853a832a851a8829591a451a4a94392a1a381 box17503_10_gram1344_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa291a251925191302130321093a832a882a58295a943905292a190814351a2515021213095a893a853a8 box17503_10_gram1344_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa291a251925191302130321093a832a882a58295a943905292a1 box17503_10_gram1344_run16_eq (box17503_10_gram1344_run24_eq)))

def box17503_10_gram1344 : Tree 11 := .close 29 0xa291a251925191302130321093a832a882a58295a943905292a190814351a2515021213095a893a853a832a851a8829591a451a4a94392a1a381
private theorem box17503_10_gram1344_checked : box17503_10_gram1344.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1342_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1344_run (by decide +kernel)

def box17503_10_gram1342 : Tree 11 := .split 25 0xa285215095a88295a943924350434251403195a893a8a9434351321093a854a192a1a251a941215053a891a851a850a8a381 1 10 (130056968752688) box17503_10_gram1343 box17503_10_gram1344
private theorem box17503_10_gram1342_checked : box17503_10_gram1342.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1340_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1342_run box17503_10_gram1342_left_eq box17503_10_gram1342_right_eq box17503_10_gram1343_checked box17503_10_gram1344_checked

def box17503_10_gram1340 : Tree 11 := .split 13 0x54a1a941903191a851a8954350a140a193814381a08184318031 8 10 (-79955673550063) box17503_10_gram1341 box17503_10_gram1342
private theorem box17503_10_gram1340_checked : box17503_10_gram1340.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1332_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1340_run box17503_10_gram1340_left_eq box17503_10_gram1340_right_eq box17503_10_gram1341_checked box17503_10_gram1342_checked

def box17503_10_gram1332 : Tree 11 := .split 2 0xa94153a8 1 8 (186794272551659) box17503_10_gram1333 box17503_10_gram1340
private theorem box17503_10_gram1332_checked : box17503_10_gram1332.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1324_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1332_run box17503_10_gram1332_left_eq box17503_10_gram1332_right_eq box17503_10_gram1333_checked box17503_10_gram1340_checked

def box17503_10_gram1324 : Tree 11 := .split 2 0x54a1a371 8 10 (-86218335450391) box17503_10_gram1325 box17503_10_gram1332
theorem box17503_10_gram1324_checked : box17503_10_gram1324.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1323_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1324_run box17503_10_gram1324_left_eq box17503_10_gram1324_right_eq box17503_10_gram1325_checked box17503_10_gram1332_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
