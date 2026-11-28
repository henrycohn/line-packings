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
private def box17503_13_gram2126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2102_right.bind (run row17503Orientation.signs 8 0x93a853a8519851a493814381a941a31091a891a484a1a08184318031))).map Grid.toRows)
private def box17503_13_gram2126_run0 : Option (Grid 11) := box17503_13_gram2126_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2126_run0_eq : (box17503_13_gram2102_right.bind (run row17503Orientation.signs 8 0x93a853a8519851a493814381a941a31091a891a484a1a08184318031)) = box17503_13_gram2126_run0 := by decide +kernel

private def box17503_13_gram2126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2126_run0.bind (run row17503Orientation.signs 6 0x93a853a8519851a493814381))).map Grid.toRows)
private def box17503_13_gram2126_run8 : Option (Grid 11) := box17503_13_gram2126_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2126_run8_eq : (box17503_13_gram2126_run0.bind (run row17503Orientation.signs 6 0x93a853a8519851a493814381)) = box17503_13_gram2126_run8 := by decide +kernel

private theorem box17503_13_gram2126_run : box17503_13_gram2102_right.bind (run row17503Orientation.signs 14 0x93a853a8519851a493814381a941a31091a891a484a1a08184318031) = box17503_13_gram2126_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x93a853a8519851a493814381a941a31091a891a484a1a08184318031 box17503_13_gram2126_run0_eq (box17503_13_gram2126_run8_eq)

private def box17503_13_gram2126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2126_run8 0 0 1 10 (163102426405524) false).map Grid.toRows)
private def box17503_13_gram2126_left : Option (Grid 11) := box17503_13_gram2126_leftRows.map Grid.ofRows
private theorem box17503_13_gram2126_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2126_run8 0 0 1 10 (163102426405524) false = box17503_13_gram2126_left := by decide +kernel

private def box17503_13_gram2126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2126_run8 0 0 1 10 (163102426405524) true).map Grid.toRows)
private def box17503_13_gram2126_right : Option (Grid 11) := box17503_13_gram2126_rightRows.map Grid.ofRows
private theorem box17503_13_gram2126_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2126_run8 0 0 1 10 (163102426405524) true = box17503_13_gram2126_right := by decide +kernel

private def box17503_13_gram2127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2126_left.bind (run row17503Orientation.signs 8 0x91a451a4a94191a4954384a154a150a140a1a031))).map Grid.toRows)
private def box17503_13_gram2127_run0 : Option (Grid 11) := box17503_13_gram2127_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2127_run0_eq : (box17503_13_gram2126_left.bind (run row17503Orientation.signs 8 0x91a451a4a94191a4954384a154a150a140a1a031)) = box17503_13_gram2127_run0 := by decide +kernel

private def box17503_13_gram2127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2127_run0.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_13_gram2127_run8 : Option (Grid 11) := box17503_13_gram2127_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2127_run8_eq : (box17503_13_gram2127_run0.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_13_gram2127_run8 := by decide +kernel

private theorem box17503_13_gram2127_run : box17503_13_gram2126_left.bind (run row17503Orientation.signs 10 0x91a451a4a94191a4954384a154a150a140a1a031) = box17503_13_gram2127_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x91a451a4a94191a4954384a154a150a140a1a031 box17503_13_gram2127_run0_eq (box17503_13_gram2127_run8_eq)

private def box17503_13_gram2127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2127_run8 0 0 8 10 (-64079977208828) false).map Grid.toRows)
private def box17503_13_gram2127_left : Option (Grid 11) := box17503_13_gram2127_leftRows.map Grid.ofRows
private theorem box17503_13_gram2127_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2127_run8 0 0 8 10 (-64079977208828) false = box17503_13_gram2127_left := by decide +kernel

private def box17503_13_gram2127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2127_run8 0 0 8 10 (-64079977208828) true).map Grid.toRows)
private def box17503_13_gram2127_right : Option (Grid 11) := box17503_13_gram2127_rightRows.map Grid.ofRows
private theorem box17503_13_gram2127_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2127_run8 0 0 8 10 (-64079977208828) true = box17503_13_gram2127_right := by decide +kernel

private def box17503_13_gram2128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2127_left.bind (run row17503Orientation.signs 8 0x914242512130321032a8429682a5829592a16451a25165212130321095a832a882a58295a285619492a354a16571a251a941215064a995a893a8829591a451a492a375a154a1a251a9412150a31095a893a891a861a851a850a8a081))).map Grid.toRows)
private def box17503_13_gram2128_run0 : Option (Grid 11) := box17503_13_gram2128_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2128_run0_eq : (box17503_13_gram2127_left.bind (run row17503Orientation.signs 8 0x914242512130321032a8429682a5829592a16451a25165212130321095a832a882a58295a285619492a354a16571a251a941215064a995a893a8829591a451a492a375a154a1a251a9412150a31095a893a891a861a851a850a8a081)) = box17503_13_gram2128_run0 := by decide +kernel

private def box17503_13_gram2128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2128_run0.bind (run row17503Orientation.signs 8 0x914242512130321032a8429682a5829592a16451a25165212130321095a832a882a58295a285619492a354a16571a251a941215064a995a893a8829591a451a492a375a154a1a251a9412150))).map Grid.toRows)
private def box17503_13_gram2128_run8 : Option (Grid 11) := box17503_13_gram2128_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2128_run8_eq : (box17503_13_gram2128_run0.bind (run row17503Orientation.signs 8 0x914242512130321032a8429682a5829592a16451a25165212130321095a832a882a58295a285619492a354a16571a251a941215064a995a893a8829591a451a492a375a154a1a251a9412150)) = box17503_13_gram2128_run8 := by decide +kernel

private def box17503_13_gram2128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2128_run8.bind (run row17503Orientation.signs 8 0x914242512130321032a8429682a5829592a16451a25165212130321095a832a882a58295a285619492a354a16571a251a941215064a995a893a88295))).map Grid.toRows)
private def box17503_13_gram2128_run16 : Option (Grid 11) := box17503_13_gram2128_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2128_run16_eq : (box17503_13_gram2128_run8.bind (run row17503Orientation.signs 8 0x914242512130321032a8429682a5829592a16451a25165212130321095a832a882a58295a285619492a354a16571a251a941215064a995a893a88295)) = box17503_13_gram2128_run16 := by decide +kernel

private def box17503_13_gram2128_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2128_run16.bind (run row17503Orientation.signs 8 0x914242512130321032a8429682a5829592a16451a25165212130321095a832a882a58295a285619492a354a1))).map Grid.toRows)
private def box17503_13_gram2128_run24 : Option (Grid 11) := box17503_13_gram2128_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2128_run24_eq : (box17503_13_gram2128_run16.bind (run row17503Orientation.signs 8 0x914242512130321032a8429682a5829592a16451a25165212130321095a832a882a58295a285619492a354a1)) = box17503_13_gram2128_run24 := by decide +kernel

private def box17503_13_gram2128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2128_run24.bind (run row17503Orientation.signs 8 0x914242512130321032a8429682a5829592a16451a251652121303210))).map Grid.toRows)
private def box17503_13_gram2128_run32 : Option (Grid 11) := box17503_13_gram2128_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2128_run32_eq : (box17503_13_gram2128_run24.bind (run row17503Orientation.signs 8 0x914242512130321032a8429682a5829592a16451a251652121303210)) = box17503_13_gram2128_run32 := by decide +kernel

private def box17503_13_gram2128_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2128_run32.bind (run row17503Orientation.signs 6 0x914242512130321032a84296))).map Grid.toRows)
private def box17503_13_gram2128_run40 : Option (Grid 11) := box17503_13_gram2128_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2128_run40_eq : (box17503_13_gram2128_run32.bind (run row17503Orientation.signs 6 0x914242512130321032a84296)) = box17503_13_gram2128_run40 := by decide +kernel

private theorem box17503_13_gram2128_run : box17503_13_gram2127_left.bind (run row17503Orientation.signs 46 0x914242512130321032a8429682a5829592a16451a25165212130321095a832a882a58295a285619492a354a16571a251a941215064a995a893a8829591a451a492a375a154a1a251a9412150a31095a893a891a861a851a850a8a081) = box17503_13_gram2128_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x914242512130321032a8429682a5829592a16451a25165212130321095a832a882a58295a285619492a354a16571a251a941215064a995a893a8829591a451a492a375a154a1a251a9412150a31095a893a891a861a851a850a8a081 box17503_13_gram2128_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x914242512130321032a8429682a5829592a16451a25165212130321095a832a882a58295a285619492a354a16571a251a941215064a995a893a8829591a451a492a375a154a1a251a9412150 box17503_13_gram2128_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x914242512130321032a8429682a5829592a16451a25165212130321095a832a882a58295a285619492a354a16571a251a941215064a995a893a88295 box17503_13_gram2128_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x914242512130321032a8429682a5829592a16451a25165212130321095a832a882a58295a285619492a354a1 box17503_13_gram2128_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x914242512130321032a8429682a5829592a16451a251652121303210 box17503_13_gram2128_run32_eq (box17503_13_gram2128_run40_eq)))))

def box17503_13_gram2128 : Tree 11 := .close 46 0x914242512130321032a8429682a5829592a16451a25165212130321095a832a882a58295a285619492a354a16571a251a941215064a995a893a8829591a451a492a375a154a1a251a9412150a31095a893a891a861a851a850a8a081
private theorem box17503_13_gram2128_checked : box17503_13_gram2128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2127_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2128_run (by decide +kernel)

private def box17503_13_gram2129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2127_right.bind (run row17503Orientation.signs 5 0x93a851a454a1a94151a8))).map Grid.toRows)
private def box17503_13_gram2129_run0 : Option (Grid 11) := box17503_13_gram2129_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2129_run0_eq : (box17503_13_gram2127_right.bind (run row17503Orientation.signs 5 0x93a851a454a1a94151a8)) = box17503_13_gram2129_run0 := by decide +kernel

private theorem box17503_13_gram2129_run : box17503_13_gram2127_right.bind (run row17503Orientation.signs 5 0x93a851a454a1a94151a8) = box17503_13_gram2129_run0 :=
  box17503_13_gram2129_run0_eq

private def box17503_13_gram2129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2129_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram2129_left : Option (Grid 11) := box17503_13_gram2129_leftRows.map Grid.ofRows
private theorem box17503_13_gram2129_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2129_run0 0 0 1 8 (188213684013902) false = box17503_13_gram2129_left := by decide +kernel

private def box17503_13_gram2129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2129_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram2129_right : Option (Grid 11) := box17503_13_gram2129_rightRows.map Grid.ofRows
private theorem box17503_13_gram2129_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2129_run0 0 0 1 8 (188213684013902) true = box17503_13_gram2129_right := by decide +kernel

private def box17503_13_gram2130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2129_left.bind (run row17503Orientation.signs 8 0x82959285438195a893a884a582a5a94354a14381a25193a884a551a884a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram2130_run0 : Option (Grid 11) := box17503_13_gram2130_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2130_run0_eq : (box17503_13_gram2129_left.bind (run row17503Orientation.signs 8 0x82959285438195a893a884a582a5a94354a14381a25193a884a551a884a1a381a0818031)) = box17503_13_gram2130_run0 := by decide +kernel

private def box17503_13_gram2130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2130_run0.bind (run row17503Orientation.signs 8 0x82959285438195a893a884a582a5a94354a14381))).map Grid.toRows)
private def box17503_13_gram2130_run8 : Option (Grid 11) := box17503_13_gram2130_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2130_run8_eq : (box17503_13_gram2130_run0.bind (run row17503Orientation.signs 8 0x82959285438195a893a884a582a5a94354a14381)) = box17503_13_gram2130_run8 := by decide +kernel

private def box17503_13_gram2130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2130_run8.bind (run row17503Orientation.signs 2 0x82959285))).map Grid.toRows)
private def box17503_13_gram2130_run16 : Option (Grid 11) := box17503_13_gram2130_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2130_run16_eq : (box17503_13_gram2130_run8.bind (run row17503Orientation.signs 2 0x82959285)) = box17503_13_gram2130_run16 := by decide +kernel

private theorem box17503_13_gram2130_run : box17503_13_gram2129_left.bind (run row17503Orientation.signs 18 0x82959285438195a893a884a582a5a94354a14381a25193a884a551a884a1a381a0818031) = box17503_13_gram2130_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x82959285438195a893a884a582a5a94354a14381a25193a884a551a884a1a381a0818031 box17503_13_gram2130_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x82959285438195a893a884a582a5a94354a14381 box17503_13_gram2130_run8_eq (box17503_13_gram2130_run16_eq))

private def box17503_13_gram2130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2130_run16 0 0 8 10 (-57891074134034) false).map Grid.toRows)
private def box17503_13_gram2130_left : Option (Grid 11) := box17503_13_gram2130_leftRows.map Grid.ofRows
private theorem box17503_13_gram2130_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2130_run16 0 0 8 10 (-57891074134034) false = box17503_13_gram2130_left := by decide +kernel

private def box17503_13_gram2130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2130_run16 0 0 8 10 (-57891074134034) true).map Grid.toRows)
private def box17503_13_gram2130_right : Option (Grid 11) := box17503_13_gram2130_rightRows.map Grid.ofRows
private theorem box17503_13_gram2130_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2130_run16 0 0 8 10 (-57891074134034) true = box17503_13_gram2130_right := by decide +kernel

private def box17503_13_gram2131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2130_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29882a5a2512130321032a882a5829591a492a3a9434351a251215095a893a853a851a850a8a943a381a081))).map Grid.toRows)
private def box17503_13_gram2131_run0 : Option (Grid 11) := box17503_13_gram2131_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2131_run0_eq : (box17503_13_gram2130_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29882a5a2512130321032a882a5829591a492a3a9434351a251215095a893a853a851a850a8a943a381a081)) = box17503_13_gram2131_run0 := by decide +kernel

private def box17503_13_gram2131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2131_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29882a5a2512130321032a882a5829591a492a3a9434351a2512150))).map Grid.toRows)
private def box17503_13_gram2131_run8 : Option (Grid 11) := box17503_13_gram2131_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2131_run8_eq : (box17503_13_gram2131_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29882a5a2512130321032a882a5829591a492a3a9434351a2512150)) = box17503_13_gram2131_run8 := by decide +kernel

private def box17503_13_gram2131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2131_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29882a5a2512130321032a8))).map Grid.toRows)
private def box17503_13_gram2131_run16 : Option (Grid 11) := box17503_13_gram2131_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2131_run16_eq : (box17503_13_gram2131_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29882a5a2512130321032a8)) = box17503_13_gram2131_run16 := by decide +kernel

private def box17503_13_gram2131_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2131_run16.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_13_gram2131_run24 : Option (Grid 11) := box17503_13_gram2131_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2131_run24_eq : (box17503_13_gram2131_run16.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_13_gram2131_run24 := by decide +kernel

private theorem box17503_13_gram2131_run : box17503_13_gram2130_left.bind (run row17503Orientation.signs 26 0x312032a921a993a8a29882a5a2512130321032a882a5829591a492a3a9434351a251215095a893a853a851a850a8a943a381a081) = box17503_13_gram2131_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x312032a921a993a8a29882a5a2512130321032a882a5829591a492a3a9434351a251215095a893a853a851a850a8a943a381a081 box17503_13_gram2131_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x312032a921a993a8a29882a5a2512130321032a882a5829591a492a3a9434351a2512150 box17503_13_gram2131_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a993a8a29882a5a2512130321032a8 box17503_13_gram2131_run16_eq (box17503_13_gram2131_run24_eq)))

def box17503_13_gram2131 : Tree 11 := .close 26 0x312032a921a993a8a29882a5a2512130321032a882a5829591a492a3a9434351a251215095a893a853a851a850a8a943a381a081
private theorem box17503_13_gram2131_checked : box17503_13_gram2131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2130_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2131_run (by decide +kernel)

private def box17503_13_gram2132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2130_right.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a14351a25182514251903165215021849091802130321032a865985098429684a582a58295a28591a46194a943905254a192a1a2512130321064a995a893a832a882a58295928591a451a4a94354a14351a25190315031215095a893a853a861a851a850a8a285a943a381))).map Grid.toRows)
private def box17503_13_gram2132_run0 : Option (Grid 11) := box17503_13_gram2132_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2132_run0_eq : (box17503_13_gram2130_right.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a14351a25182514251903165215021849091802130321032a865985098429684a582a58295a28591a46194a943905254a192a1a2512130321064a995a893a832a882a58295928591a451a4a94354a14351a25190315031215095a893a853a861a851a850a8a285a943a381)) = box17503_13_gram2132_run0 := by decide +kernel

private def box17503_13_gram2132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2132_run0.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a14351a25182514251903165215021849091802130321032a865985098429684a582a58295a28591a46194a943905254a192a1a2512130321064a995a893a832a882a58295928591a451a4a94354a14351a25190315031215095a8))).map Grid.toRows)
private def box17503_13_gram2132_run8 : Option (Grid 11) := box17503_13_gram2132_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2132_run8_eq : (box17503_13_gram2132_run0.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a14351a25182514251903165215021849091802130321032a865985098429684a582a58295a28591a46194a943905254a192a1a2512130321064a995a893a832a882a58295928591a451a4a94354a14351a25190315031215095a8)) = box17503_13_gram2132_run8 := by decide +kernel

private def box17503_13_gram2132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2132_run8.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a14351a25182514251903165215021849091802130321032a865985098429684a582a58295a28591a46194a943905254a192a1a2512130321064a995a893a832a882a58295928591a451a4))).map Grid.toRows)
private def box17503_13_gram2132_run16 : Option (Grid 11) := box17503_13_gram2132_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2132_run16_eq : (box17503_13_gram2132_run8.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a14351a25182514251903165215021849091802130321032a865985098429684a582a58295a28591a46194a943905254a192a1a2512130321064a995a893a832a882a58295928591a451a4)) = box17503_13_gram2132_run16 := by decide +kernel

private def box17503_13_gram2132_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2132_run16.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a14351a25182514251903165215021849091802130321032a865985098429684a582a58295a28591a46194a943905254a192a1a2512130321064a9))).map Grid.toRows)
private def box17503_13_gram2132_run24 : Option (Grid 11) := box17503_13_gram2132_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2132_run24_eq : (box17503_13_gram2132_run16.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a14351a25182514251903165215021849091802130321032a865985098429684a582a58295a28591a46194a943905254a192a1a2512130321064a9)) = box17503_13_gram2132_run24 := by decide +kernel

private def box17503_13_gram2132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2132_run24.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a14351a25182514251903165215021849091802130321032a865985098429684a582a58295a28591a46194))).map Grid.toRows)
private def box17503_13_gram2132_run32 : Option (Grid 11) := box17503_13_gram2132_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2132_run32_eq : (box17503_13_gram2132_run24.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a14351a25182514251903165215021849091802130321032a865985098429684a582a58295a28591a46194)) = box17503_13_gram2132_run32 := by decide +kernel

private def box17503_13_gram2132_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2132_run32.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a14351a25182514251903165215021849091802130321032a86598))).map Grid.toRows)
private def box17503_13_gram2132_run40 : Option (Grid 11) := box17503_13_gram2132_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2132_run40_eq : (box17503_13_gram2132_run32.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a14351a25182514251903165215021849091802130321032a86598)) = box17503_13_gram2132_run40 := by decide +kernel

private def box17503_13_gram2132_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2132_run40.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a14351a251825142519031))).map Grid.toRows)
private def box17503_13_gram2132_run48 : Option (Grid 11) := box17503_13_gram2132_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2132_run48_eq : (box17503_13_gram2132_run40.bind (run row17503Orientation.signs 8 0x806440938692609264529052605292a14351a251825142519031)) = box17503_13_gram2132_run48 := by decide +kernel

private def box17503_13_gram2132_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2132_run48.bind (run row17503Orientation.signs 5 0x80644093869260926452))).map Grid.toRows)
private def box17503_13_gram2132_run56 : Option (Grid 11) := box17503_13_gram2132_run56Rows.map Grid.ofRows
private theorem box17503_13_gram2132_run56_eq : (box17503_13_gram2132_run48.bind (run row17503Orientation.signs 5 0x80644093869260926452)) = box17503_13_gram2132_run56 := by decide +kernel

private theorem box17503_13_gram2132_run : box17503_13_gram2130_right.bind (run row17503Orientation.signs 61 0x806440938692609264529052605292a14351a25182514251903165215021849091802130321032a865985098429684a582a58295a28591a46194a943905254a192a1a2512130321064a995a893a832a882a58295928591a451a4a94354a14351a25190315031215095a893a853a861a851a850a8a285a943a381) = box17503_13_gram2132_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x806440938692609264529052605292a14351a25182514251903165215021849091802130321032a865985098429684a582a58295a28591a46194a943905254a192a1a2512130321064a995a893a832a882a58295928591a451a4a94354a14351a25190315031215095a893a853a861a851a850a8a285a943a381 box17503_13_gram2132_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x806440938692609264529052605292a14351a25182514251903165215021849091802130321032a865985098429684a582a58295a28591a46194a943905254a192a1a2512130321064a995a893a832a882a58295928591a451a4a94354a14351a25190315031215095a8 box17503_13_gram2132_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x806440938692609264529052605292a14351a25182514251903165215021849091802130321032a865985098429684a582a58295a28591a46194a943905254a192a1a2512130321064a995a893a832a882a58295928591a451a4 box17503_13_gram2132_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x806440938692609264529052605292a14351a25182514251903165215021849091802130321032a865985098429684a582a58295a28591a46194a943905254a192a1a2512130321064a9 box17503_13_gram2132_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x806440938692609264529052605292a14351a25182514251903165215021849091802130321032a865985098429684a582a58295a28591a46194 box17503_13_gram2132_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x806440938692609264529052605292a14351a25182514251903165215021849091802130321032a86598 box17503_13_gram2132_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x806440938692609264529052605292a14351a251825142519031 box17503_13_gram2132_run48_eq (box17503_13_gram2132_run56_eq)))))))

def box17503_13_gram2132 : Tree 11 := .close 61 0x806440938692609264529052605292a14351a25182514251903165215021849091802130321032a865985098429684a582a58295a28591a46194a943905254a192a1a2512130321064a995a893a832a882a58295928591a451a4a94354a14351a25190315031215095a893a853a861a851a850a8a285a943a381
private theorem box17503_13_gram2132_checked : box17503_13_gram2132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2130_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2132_run (by decide +kernel)

def box17503_13_gram2130 : Tree 11 := .split 18 0x82959285438195a893a884a582a5a94354a14381a25193a884a551a884a1a381a0818031 8 10 (-57891074134034) box17503_13_gram2131 box17503_13_gram2132
private theorem box17503_13_gram2130_checked : box17503_13_gram2130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2129_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2130_run box17503_13_gram2130_left_eq box17503_13_gram2130_right_eq box17503_13_gram2131_checked box17503_13_gram2132_checked

private def box17503_13_gram2133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2129_right.bind (run row17503Orientation.signs 8 0x906260529251605190315031652150212130321032a995a893a853a86598519886a7a69791a451a4619487a392a3a94354a14351a2512150a31064a997a895a893a853a891a861a851a850a891a4a94387a1a3814381a08184518031))).map Grid.toRows)
private def box17503_13_gram2133_run0 : Option (Grid 11) := box17503_13_gram2133_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2133_run0_eq : (box17503_13_gram2129_right.bind (run row17503Orientation.signs 8 0x906260529251605190315031652150212130321032a995a893a853a86598519886a7a69791a451a4619487a392a3a94354a14351a2512150a31064a997a895a893a853a891a861a851a850a891a4a94387a1a3814381a08184518031)) = box17503_13_gram2133_run0 := by decide +kernel

private def box17503_13_gram2133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2133_run0.bind (run row17503Orientation.signs 8 0x906260529251605190315031652150212130321032a995a893a853a86598519886a7a69791a451a4619487a392a3a94354a14351a2512150a31064a997a895a893a853a891a861a851a850a8))).map Grid.toRows)
private def box17503_13_gram2133_run8 : Option (Grid 11) := box17503_13_gram2133_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2133_run8_eq : (box17503_13_gram2133_run0.bind (run row17503Orientation.signs 8 0x906260529251605190315031652150212130321032a995a893a853a86598519886a7a69791a451a4619487a392a3a94354a14351a2512150a31064a997a895a893a853a891a861a851a850a8)) = box17503_13_gram2133_run8 := by decide +kernel

private def box17503_13_gram2133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2133_run8.bind (run row17503Orientation.signs 8 0x906260529251605190315031652150212130321032a995a893a853a86598519886a7a69791a451a4619487a392a3a94354a14351a2512150a31064a9))).map Grid.toRows)
private def box17503_13_gram2133_run16 : Option (Grid 11) := box17503_13_gram2133_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2133_run16_eq : (box17503_13_gram2133_run8.bind (run row17503Orientation.signs 8 0x906260529251605190315031652150212130321032a995a893a853a86598519886a7a69791a451a4619487a392a3a94354a14351a2512150a31064a9)) = box17503_13_gram2133_run16 := by decide +kernel

private def box17503_13_gram2133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2133_run16.bind (run row17503Orientation.signs 8 0x906260529251605190315031652150212130321032a995a893a853a86598519886a7a69791a451a4619487a3))).map Grid.toRows)
private def box17503_13_gram2133_run24 : Option (Grid 11) := box17503_13_gram2133_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2133_run24_eq : (box17503_13_gram2133_run16.bind (run row17503Orientation.signs 8 0x906260529251605190315031652150212130321032a995a893a853a86598519886a7a69791a451a4619487a3)) = box17503_13_gram2133_run24 := by decide +kernel

private def box17503_13_gram2133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2133_run24.bind (run row17503Orientation.signs 8 0x906260529251605190315031652150212130321032a995a893a853a8))).map Grid.toRows)
private def box17503_13_gram2133_run32 : Option (Grid 11) := box17503_13_gram2133_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2133_run32_eq : (box17503_13_gram2133_run24.bind (run row17503Orientation.signs 8 0x906260529251605190315031652150212130321032a995a893a853a8)) = box17503_13_gram2133_run32 := by decide +kernel

private def box17503_13_gram2133_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2133_run32.bind (run row17503Orientation.signs 6 0x906260529251605190315031))).map Grid.toRows)
private def box17503_13_gram2133_run40 : Option (Grid 11) := box17503_13_gram2133_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2133_run40_eq : (box17503_13_gram2133_run32.bind (run row17503Orientation.signs 6 0x906260529251605190315031)) = box17503_13_gram2133_run40 := by decide +kernel

private theorem box17503_13_gram2133_run : box17503_13_gram2129_right.bind (run row17503Orientation.signs 46 0x906260529251605190315031652150212130321032a995a893a853a86598519886a7a69791a451a4619487a392a3a94354a14351a2512150a31064a997a895a893a853a891a861a851a850a891a4a94387a1a3814381a08184518031) = box17503_13_gram2133_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x906260529251605190315031652150212130321032a995a893a853a86598519886a7a69791a451a4619487a392a3a94354a14351a2512150a31064a997a895a893a853a891a861a851a850a891a4a94387a1a3814381a08184518031 box17503_13_gram2133_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x906260529251605190315031652150212130321032a995a893a853a86598519886a7a69791a451a4619487a392a3a94354a14351a2512150a31064a997a895a893a853a891a861a851a850a8 box17503_13_gram2133_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x906260529251605190315031652150212130321032a995a893a853a86598519886a7a69791a451a4619487a392a3a94354a14351a2512150a31064a9 box17503_13_gram2133_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x906260529251605190315031652150212130321032a995a893a853a86598519886a7a69791a451a4619487a3 box17503_13_gram2133_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x906260529251605190315031652150212130321032a995a893a853a8 box17503_13_gram2133_run32_eq (box17503_13_gram2133_run40_eq)))))

def box17503_13_gram2133 : Tree 11 := .close 46 0x906260529251605190315031652150212130321032a995a893a853a86598519886a7a69791a451a4619487a392a3a94354a14351a2512150a31064a997a895a893a853a891a861a851a850a891a4a94387a1a3814381a08184518031
private theorem box17503_13_gram2133_checked : box17503_13_gram2133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2129_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2133_run (by decide +kernel)

def box17503_13_gram2129 : Tree 11 := .split 5 0x93a851a454a1a94151a8 1 8 (188213684013902) box17503_13_gram2130 box17503_13_gram2133
private theorem box17503_13_gram2129_checked : box17503_13_gram2129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2127_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2129_run box17503_13_gram2129_left_eq box17503_13_gram2129_right_eq box17503_13_gram2130_checked box17503_13_gram2133_checked

def box17503_13_gram2127 : Tree 11 := .split 10 0x91a451a4a94191a4954384a154a150a140a1a031 8 10 (-64079977208828) box17503_13_gram2128 box17503_13_gram2129
private theorem box17503_13_gram2127_checked : box17503_13_gram2127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2126_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2127_run box17503_13_gram2127_left_eq box17503_13_gram2127_right_eq box17503_13_gram2128_checked box17503_13_gram2129_checked

private def box17503_13_gram2134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2126_right.bind (run row17503Orientation.signs 8 0x3210325421544293924342513240429692a354a14351a2514251215064a993a853a8519851a4a941a31091a850a891a454a150a140a1a081a941a031))).map Grid.toRows)
private def box17503_13_gram2134_run0 : Option (Grid 11) := box17503_13_gram2134_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2134_run0_eq : (box17503_13_gram2126_right.bind (run row17503Orientation.signs 8 0x3210325421544293924342513240429692a354a14351a2514251215064a993a853a8519851a4a941a31091a850a891a454a150a140a1a081a941a031)) = box17503_13_gram2134_run0 := by decide +kernel

private def box17503_13_gram2134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2134_run0.bind (run row17503Orientation.signs 8 0x3210325421544293924342513240429692a354a14351a2514251215064a993a853a8519851a4a941a31091a8))).map Grid.toRows)
private def box17503_13_gram2134_run8 : Option (Grid 11) := box17503_13_gram2134_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2134_run8_eq : (box17503_13_gram2134_run0.bind (run row17503Orientation.signs 8 0x3210325421544293924342513240429692a354a14351a2514251215064a993a853a8519851a4a941a31091a8)) = box17503_13_gram2134_run8 := by decide +kernel

private def box17503_13_gram2134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2134_run8.bind (run row17503Orientation.signs 8 0x3210325421544293924342513240429692a354a14351a25142512150))).map Grid.toRows)
private def box17503_13_gram2134_run16 : Option (Grid 11) := box17503_13_gram2134_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2134_run16_eq : (box17503_13_gram2134_run8.bind (run row17503Orientation.signs 8 0x3210325421544293924342513240429692a354a14351a25142512150)) = box17503_13_gram2134_run16 := by decide +kernel

private def box17503_13_gram2134_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2134_run16.bind (run row17503Orientation.signs 6 0x321032542154429392434251))).map Grid.toRows)
private def box17503_13_gram2134_run24 : Option (Grid 11) := box17503_13_gram2134_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2134_run24_eq : (box17503_13_gram2134_run16.bind (run row17503Orientation.signs 6 0x321032542154429392434251)) = box17503_13_gram2134_run24 := by decide +kernel

private theorem box17503_13_gram2134_run : box17503_13_gram2126_right.bind (run row17503Orientation.signs 30 0x3210325421544293924342513240429692a354a14351a2514251215064a993a853a8519851a4a941a31091a850a891a454a150a140a1a081a941a031) = box17503_13_gram2134_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x3210325421544293924342513240429692a354a14351a2514251215064a993a853a8519851a4a941a31091a850a891a454a150a140a1a081a941a031 box17503_13_gram2134_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x3210325421544293924342513240429692a354a14351a2514251215064a993a853a8519851a4a941a31091a8 box17503_13_gram2134_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x3210325421544293924342513240429692a354a14351a25142512150 box17503_13_gram2134_run16_eq (box17503_13_gram2134_run24_eq)))

def box17503_13_gram2134 : Tree 11 := .close 30 0x3210325421544293924342513240429692a354a14351a2514251215064a993a853a8519851a4a941a31091a850a891a454a150a140a1a081a941a031
private theorem box17503_13_gram2134_checked : box17503_13_gram2134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2126_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2134_run (by decide +kernel)

def box17503_13_gram2126 : Tree 11 := .split 14 0x93a853a8519851a493814381a941a31091a891a484a1a08184318031 1 10 (163102426405524) box17503_13_gram2127 box17503_13_gram2134
theorem box17503_13_gram2126_checked : box17503_13_gram2126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2102_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2126_run box17503_13_gram2126_left_eq box17503_13_gram2126_right_eq box17503_13_gram2127_checked box17503_13_gram2134_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
