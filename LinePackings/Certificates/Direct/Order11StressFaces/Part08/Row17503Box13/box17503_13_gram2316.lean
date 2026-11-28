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
private def box17503_13_gram2316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2236_right.bind (run row17503Orientation.signs 4 0x87a140a1a041a031))).map Grid.toRows)
private def box17503_13_gram2316_run0 : Option (Grid 11) := box17503_13_gram2316_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2316_run0_eq : (box17503_13_gram2236_right.bind (run row17503Orientation.signs 4 0x87a140a1a041a031)) = box17503_13_gram2316_run0 := by decide +kernel

private theorem box17503_13_gram2316_run : box17503_13_gram2236_right.bind (run row17503Orientation.signs 4 0x87a140a1a041a031) = box17503_13_gram2316_run0 :=
  box17503_13_gram2316_run0_eq

private def box17503_13_gram2316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2316_run0 0 0 8 10 (-26946558760065) false).map Grid.toRows)
private def box17503_13_gram2316_left : Option (Grid 11) := box17503_13_gram2316_leftRows.map Grid.ofRows
private theorem box17503_13_gram2316_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2316_run0 0 0 8 10 (-26946558760065) false = box17503_13_gram2316_left := by decide +kernel

private def box17503_13_gram2316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2316_run0 0 0 8 10 (-26946558760065) true).map Grid.toRows)
private def box17503_13_gram2316_right : Option (Grid 11) := box17503_13_gram2316_rightRows.map Grid.ofRows
private theorem box17503_13_gram2316_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2316_run0 0 0 8 10 (-26946558760065) true = box17503_13_gram2316_right := by decide +kernel

private def box17503_13_gram2317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2316_left.bind (run row17503Orientation.signs 8 0xa94191a451a454a151a454a1a94191a451a4a94191a851a887a1))).map Grid.toRows)
private def box17503_13_gram2317_run0 : Option (Grid 11) := box17503_13_gram2317_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2317_run0_eq : (box17503_13_gram2316_left.bind (run row17503Orientation.signs 8 0xa94191a451a454a151a454a1a94191a451a4a94191a851a887a1)) = box17503_13_gram2317_run0 := by decide +kernel

private def box17503_13_gram2317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2317_run0.bind (run row17503Orientation.signs 5 0xa94191a451a454a151a4))).map Grid.toRows)
private def box17503_13_gram2317_run8 : Option (Grid 11) := box17503_13_gram2317_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2317_run8_eq : (box17503_13_gram2317_run0.bind (run row17503Orientation.signs 5 0xa94191a451a454a151a4)) = box17503_13_gram2317_run8 := by decide +kernel

private theorem box17503_13_gram2317_run : box17503_13_gram2316_left.bind (run row17503Orientation.signs 13 0xa94191a451a454a151a454a1a94191a451a4a94191a851a887a1) = box17503_13_gram2317_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa94191a451a454a151a454a1a94191a451a4a94191a851a887a1 box17503_13_gram2317_run0_eq (box17503_13_gram2317_run8_eq)

private def box17503_13_gram2317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2317_run8 0 0 1 8 (176191523173517) false).map Grid.toRows)
private def box17503_13_gram2317_left : Option (Grid 11) := box17503_13_gram2317_leftRows.map Grid.ofRows
private theorem box17503_13_gram2317_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2317_run8 0 0 1 8 (176191523173517) false = box17503_13_gram2317_left := by decide +kernel

private def box17503_13_gram2317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2317_run8 0 0 1 8 (176191523173517) true).map Grid.toRows)
private def box17503_13_gram2317_right : Option (Grid 11) := box17503_13_gram2317_rightRows.map Grid.ofRows
private theorem box17503_13_gram2317_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2317_run8 0 0 1 8 (176191523173517) true = box17503_13_gram2317_right := by decide +kernel

private def box17503_13_gram2318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2317_left.bind (run row17503Orientation.signs 8 0x93a851a487a3a371718354a187a34381a37184a05198718393818031))).map Grid.toRows)
private def box17503_13_gram2318_run0 : Option (Grid 11) := box17503_13_gram2318_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2318_run0_eq : (box17503_13_gram2317_left.bind (run row17503Orientation.signs 8 0x93a851a487a3a371718354a187a34381a37184a05198718393818031)) = box17503_13_gram2318_run0 := by decide +kernel

private def box17503_13_gram2318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2318_run0.bind (run row17503Orientation.signs 6 0x93a851a487a3a371718354a1))).map Grid.toRows)
private def box17503_13_gram2318_run8 : Option (Grid 11) := box17503_13_gram2318_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2318_run8_eq : (box17503_13_gram2318_run0.bind (run row17503Orientation.signs 6 0x93a851a487a3a371718354a1)) = box17503_13_gram2318_run8 := by decide +kernel

private theorem box17503_13_gram2318_run : box17503_13_gram2317_left.bind (run row17503Orientation.signs 14 0x93a851a487a3a371718354a187a34381a37184a05198718393818031) = box17503_13_gram2318_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x93a851a487a3a371718354a187a34381a37184a05198718393818031 box17503_13_gram2318_run0_eq (box17503_13_gram2318_run8_eq)

private def box17503_13_gram2318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2318_run8 0 0 1 10 (187858038704699) false).map Grid.toRows)
private def box17503_13_gram2318_left : Option (Grid 11) := box17503_13_gram2318_leftRows.map Grid.ofRows
private theorem box17503_13_gram2318_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2318_run8 0 0 1 10 (187858038704699) false = box17503_13_gram2318_left := by decide +kernel

private def box17503_13_gram2318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2318_run8 0 0 1 10 (187858038704699) true).map Grid.toRows)
private def box17503_13_gram2318_right : Option (Grid 11) := box17503_13_gram2318_rightRows.map Grid.ofRows
private theorem box17503_13_gram2318_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2318_run8 0 0 1 10 (187858038704699) true = box17503_13_gram2318_right := by decide +kernel

private def box17503_13_gram2319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2318_left.bind (run row17503Orientation.signs 8 0x51a4a94354a1438193a851a884a554a1a941a031))).map Grid.toRows)
private def box17503_13_gram2319_run0 : Option (Grid 11) := box17503_13_gram2319_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2319_run0_eq : (box17503_13_gram2318_left.bind (run row17503Orientation.signs 8 0x51a4a94354a1438193a851a884a554a1a941a031)) = box17503_13_gram2319_run0 := by decide +kernel

private def box17503_13_gram2319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2319_run0.bind (run row17503Orientation.signs 2 0x51a4a943))).map Grid.toRows)
private def box17503_13_gram2319_run8 : Option (Grid 11) := box17503_13_gram2319_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2319_run8_eq : (box17503_13_gram2319_run0.bind (run row17503Orientation.signs 2 0x51a4a943)) = box17503_13_gram2319_run8 := by decide +kernel

private theorem box17503_13_gram2319_run : box17503_13_gram2318_left.bind (run row17503Orientation.signs 10 0x51a4a94354a1438193a851a884a554a1a941a031) = box17503_13_gram2319_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x51a4a94354a1438193a851a884a554a1a941a031 box17503_13_gram2319_run0_eq (box17503_13_gram2319_run8_eq)

private def box17503_13_gram2319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2319_run8 0 0 8 10 (-39324364909653) false).map Grid.toRows)
private def box17503_13_gram2319_left : Option (Grid 11) := box17503_13_gram2319_leftRows.map Grid.ofRows
private theorem box17503_13_gram2319_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2319_run8 0 0 8 10 (-39324364909653) false = box17503_13_gram2319_left := by decide +kernel

private def box17503_13_gram2319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2319_run8 0 0 8 10 (-39324364909653) true).map Grid.toRows)
private def box17503_13_gram2319_right : Option (Grid 11) := box17503_13_gram2319_rightRows.map Grid.ofRows
private theorem box17503_13_gram2319_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2319_run8 0 0 8 10 (-39324364909653) true = box17503_13_gram2319_right := by decide +kernel

private def box17503_13_gram2320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2319_left.bind (run row17503Orientation.signs 8 0x93a851a4a943954354a143817251503175a893a853a851a8718387a184a1))).map Grid.toRows)
private def box17503_13_gram2320_run0 : Option (Grid 11) := box17503_13_gram2320_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2320_run0_eq : (box17503_13_gram2319_left.bind (run row17503Orientation.signs 8 0x93a851a4a943954354a143817251503175a893a853a851a8718387a184a1)) = box17503_13_gram2320_run0 := by decide +kernel

private def box17503_13_gram2320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2320_run0.bind (run row17503Orientation.signs 7 0x93a851a4a943954354a143817251))).map Grid.toRows)
private def box17503_13_gram2320_run8 : Option (Grid 11) := box17503_13_gram2320_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2320_run8_eq : (box17503_13_gram2320_run0.bind (run row17503Orientation.signs 7 0x93a851a4a943954354a143817251)) = box17503_13_gram2320_run8 := by decide +kernel

private theorem box17503_13_gram2320_run : box17503_13_gram2319_left.bind (run row17503Orientation.signs 15 0x93a851a4a943954354a143817251503175a893a853a851a8718387a184a1) = box17503_13_gram2320_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x93a851a4a943954354a143817251503175a893a853a851a8718387a184a1 box17503_13_gram2320_run0_eq (box17503_13_gram2320_run8_eq)

private def box17503_13_gram2320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2320_run8 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram2320_left : Option (Grid 11) := box17503_13_gram2320_leftRows.map Grid.ofRows
private theorem box17503_13_gram2320_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2320_run8 0 0 1 8 (164169362333132) false = box17503_13_gram2320_left := by decide +kernel

private def box17503_13_gram2320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2320_run8 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram2320_right : Option (Grid 11) := box17503_13_gram2320_rightRows.map Grid.ofRows
private theorem box17503_13_gram2320_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2320_run8 0 0 1 8 (164169362333132) true = box17503_13_gram2320_right := by decide +kernel

private def box17503_13_gram2321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2320_left.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a285928591a4a293a9434381a37182a0849091809130321093a8a2937183a943905243819271a251725190315031215097a895a893a851a850a891a4a94384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_13_gram2321_run0 : Option (Grid 11) := box17503_13_gram2321_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2321_run0_eq : (box17503_13_gram2320_left.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a285928591a4a293a9434381a37182a0849091809130321093a8a2937183a943905243819271a251725190315031215097a895a893a851a850a891a4a94384a140a1a3814381a0818031)) = box17503_13_gram2321_run0 := by decide +kernel

private def box17503_13_gram2321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2321_run0.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a285928591a4a293a9434381a37182a0849091809130321093a8a2937183a943905243819271a251725190315031215097a895a893a851a850a8))).map Grid.toRows)
private def box17503_13_gram2321_run8 : Option (Grid 11) := box17503_13_gram2321_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2321_run8_eq : (box17503_13_gram2321_run0.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a285928591a4a293a9434381a37182a0849091809130321093a8a2937183a943905243819271a251725190315031215097a895a893a851a850a8)) = box17503_13_gram2321_run8 := by decide +kernel

private def box17503_13_gram2321_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2321_run8.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a285928591a4a293a9434381a37182a0849091809130321093a8a2937183a943905243819271a2517251))).map Grid.toRows)
private def box17503_13_gram2321_run16 : Option (Grid 11) := box17503_13_gram2321_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2321_run16_eq : (box17503_13_gram2321_run8.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a285928591a4a293a9434381a37182a0849091809130321093a8a2937183a943905243819271a2517251)) = box17503_13_gram2321_run16 := by decide +kernel

private def box17503_13_gram2321_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2321_run16.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a285928591a4a293a9434381a37182a0849091809130321093a8))).map Grid.toRows)
private def box17503_13_gram2321_run24 : Option (Grid 11) := box17503_13_gram2321_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2321_run24_eq : (box17503_13_gram2321_run16.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a285928591a4a293a9434381a37182a0849091809130321093a8)) = box17503_13_gram2321_run24 := by decide +kernel

private def box17503_13_gram2321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2321_run24.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a285928591a4a293a943))).map Grid.toRows)
private def box17503_13_gram2321_run32 : Option (Grid 11) := box17503_13_gram2321_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2321_run32_eq : (box17503_13_gram2321_run24.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a285928591a4a293a943)) = box17503_13_gram2321_run32 := by decide +kernel

private def box17503_13_gram2321_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2321_run32.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_13_gram2321_run40 : Option (Grid 11) := box17503_13_gram2321_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2321_run40_eq : (box17503_13_gram2321_run32.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_13_gram2321_run40 := by decide +kernel

private theorem box17503_13_gram2321_run : box17503_13_gram2320_left.bind (run row17503Orientation.signs 42 0x312032a993a8219882a5a285928591a4a293a9434381a37182a0849091809130321093a8a2937183a943905243819271a251725190315031215097a895a893a851a850a891a4a94384a140a1a3814381a0818031) = box17503_13_gram2321_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x312032a993a8219882a5a285928591a4a293a9434381a37182a0849091809130321093a8a2937183a943905243819271a251725190315031215097a895a893a851a850a891a4a94384a140a1a3814381a0818031 box17503_13_gram2321_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x312032a993a8219882a5a285928591a4a293a9434381a37182a0849091809130321093a8a2937183a943905243819271a251725190315031215097a895a893a851a850a8 box17503_13_gram2321_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x312032a993a8219882a5a285928591a4a293a9434381a37182a0849091809130321093a8a2937183a943905243819271a2517251 box17503_13_gram2321_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x312032a993a8219882a5a285928591a4a293a9434381a37182a0849091809130321093a8 box17503_13_gram2321_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a993a8219882a5a285928591a4a293a943 box17503_13_gram2321_run32_eq (box17503_13_gram2321_run40_eq)))))

def box17503_13_gram2321 : Tree 11 := .close 42 0x312032a993a8219882a5a285928591a4a293a9434381a37182a0849091809130321093a8a2937183a943905243819271a251725190315031215097a895a893a851a850a891a4a94384a140a1a3814381a0818031
private theorem box17503_13_gram2321_checked : box17503_13_gram2321.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2320_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2321_run (by decide +kernel)

private def box17503_13_gram2322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2320_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298829591a492a3a9434381a25182512170a31095a893a891a851a884a37083a94387a184a170a1a3814381a0818031))).map Grid.toRows)
private def box17503_13_gram2322_run0 : Option (Grid 11) := box17503_13_gram2322_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2322_run0_eq : (box17503_13_gram2320_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298829591a492a3a9434381a25182512170a31095a893a891a851a884a37083a94387a184a170a1a3814381a0818031)) = box17503_13_gram2322_run0 := by decide +kernel

private def box17503_13_gram2322_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2322_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298829591a492a3a9434381a25182512170a31095a893a891a851a884a37083))).map Grid.toRows)
private def box17503_13_gram2322_run8 : Option (Grid 11) := box17503_13_gram2322_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2322_run8_eq : (box17503_13_gram2322_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298829591a492a3a9434381a25182512170a31095a893a891a851a884a37083)) = box17503_13_gram2322_run8 := by decide +kernel

private def box17503_13_gram2322_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2322_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298829591a492a3a9434381a2518251))).map Grid.toRows)
private def box17503_13_gram2322_run16 : Option (Grid 11) := box17503_13_gram2322_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2322_run16_eq : (box17503_13_gram2322_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298829591a492a3a9434381a2518251)) = box17503_13_gram2322_run16 := by decide +kernel

private def box17503_13_gram2322_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2322_run16.bind (run row17503Orientation.signs 4 0x321032a921a993a8))).map Grid.toRows)
private def box17503_13_gram2322_run24 : Option (Grid 11) := box17503_13_gram2322_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2322_run24_eq : (box17503_13_gram2322_run16.bind (run row17503Orientation.signs 4 0x321032a921a993a8)) = box17503_13_gram2322_run24 := by decide +kernel

private theorem box17503_13_gram2322_run : box17503_13_gram2320_right.bind (run row17503Orientation.signs 28 0x321032a921a993a8a298829591a492a3a9434381a25182512170a31095a893a891a851a884a37083a94387a184a170a1a3814381a0818031) = box17503_13_gram2322_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x321032a921a993a8a298829591a492a3a9434381a25182512170a31095a893a891a851a884a37083a94387a184a170a1a3814381a0818031 box17503_13_gram2322_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a921a993a8a298829591a492a3a9434381a25182512170a31095a893a891a851a884a37083 box17503_13_gram2322_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a993a8a298829591a492a3a9434381a2518251 box17503_13_gram2322_run16_eq (box17503_13_gram2322_run24_eq)))

def box17503_13_gram2322 : Tree 11 := .close 28 0x321032a921a993a8a298829591a492a3a9434381a25182512170a31095a893a891a851a884a37083a94387a184a170a1a3814381a0818031
private theorem box17503_13_gram2322_checked : box17503_13_gram2322.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2320_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2322_run (by decide +kernel)

def box17503_13_gram2320 : Tree 11 := .split 15 0x93a851a4a943954354a143817251503175a893a853a851a8718387a184a1 1 8 (164169362333132) box17503_13_gram2321 box17503_13_gram2322
private theorem box17503_13_gram2320_checked : box17503_13_gram2320.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2319_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2320_run box17503_13_gram2320_left_eq box17503_13_gram2320_right_eq box17503_13_gram2321_checked box17503_13_gram2322_checked

private def box17503_13_gram2323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2319_right.bind (run row17503Orientation.signs 8 0x9031503193a853a884a551a487a3a94354a151a454a1a25195a893a851a884a1))).map Grid.toRows)
private def box17503_13_gram2323_run0 : Option (Grid 11) := box17503_13_gram2323_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2323_run0_eq : (box17503_13_gram2319_right.bind (run row17503Orientation.signs 8 0x9031503193a853a884a551a487a3a94354a151a454a1a25195a893a851a884a1)) = box17503_13_gram2323_run0 := by decide +kernel

private def box17503_13_gram2323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2323_run0.bind (run row17503Orientation.signs 8 0x9031503193a853a884a551a487a3a943))).map Grid.toRows)
private def box17503_13_gram2323_run8 : Option (Grid 11) := box17503_13_gram2323_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2323_run8_eq : (box17503_13_gram2323_run0.bind (run row17503Orientation.signs 8 0x9031503193a853a884a551a487a3a943)) = box17503_13_gram2323_run8 := by decide +kernel

private theorem box17503_13_gram2323_run : box17503_13_gram2319_right.bind (run row17503Orientation.signs 16 0x9031503193a853a884a551a487a3a94354a151a454a1a25195a893a851a884a1) = box17503_13_gram2323_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x9031503193a853a884a551a487a3a94354a151a454a1a25195a893a851a884a1 box17503_13_gram2323_run0_eq (box17503_13_gram2323_run8_eq)

private def box17503_13_gram2323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2323_run8 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram2323_left : Option (Grid 11) := box17503_13_gram2323_leftRows.map Grid.ofRows
private theorem box17503_13_gram2323_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2323_run8 0 0 1 8 (164169362333132) false = box17503_13_gram2323_left := by decide +kernel

private def box17503_13_gram2323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2323_run8 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram2323_right : Option (Grid 11) := box17503_13_gram2323_rightRows.map Grid.ofRows
private theorem box17503_13_gram2323_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2323_run8 0 0 1 8 (164169362333132) true = box17503_13_gram2323_right := by decide +kernel

private def box17503_13_gram2324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2323_left.bind (run row17503Orientation.signs 8 0xa25121a0a290a980a25090a850a8a098a293a9435043905243814081849092859052503182a095a8928551a495a3a94354a140a14381a25182a0215093a853a851a850a8a083a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_13_gram2324_run0 : Option (Grid 11) := box17503_13_gram2324_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2324_run0_eq : (box17503_13_gram2323_left.bind (run row17503Orientation.signs 8 0xa25121a0a290a980a25090a850a8a098a293a9435043905243814081849092859052503182a095a8928551a495a3a94354a140a14381a25182a0215093a853a851a850a8a083a94384a1a3814381a08150818031)) = box17503_13_gram2324_run0 := by decide +kernel

private def box17503_13_gram2324_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2324_run0.bind (run row17503Orientation.signs 8 0xa25121a0a290a980a25090a850a8a098a293a9435043905243814081849092859052503182a095a8928551a495a3a94354a140a14381a25182a0215093a853a851a850a8))).map Grid.toRows)
private def box17503_13_gram2324_run8 : Option (Grid 11) := box17503_13_gram2324_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2324_run8_eq : (box17503_13_gram2324_run0.bind (run row17503Orientation.signs 8 0xa25121a0a290a980a25090a850a8a098a293a9435043905243814081849092859052503182a095a8928551a495a3a94354a140a14381a25182a0215093a853a851a850a8)) = box17503_13_gram2324_run8 := by decide +kernel

private def box17503_13_gram2324_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2324_run8.bind (run row17503Orientation.signs 8 0xa25121a0a290a980a25090a850a8a098a293a9435043905243814081849092859052503182a095a8928551a495a3a94354a140a1))).map Grid.toRows)
private def box17503_13_gram2324_run16 : Option (Grid 11) := box17503_13_gram2324_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2324_run16_eq : (box17503_13_gram2324_run8.bind (run row17503Orientation.signs 8 0xa25121a0a290a980a25090a850a8a098a293a9435043905243814081849092859052503182a095a8928551a495a3a94354a140a1)) = box17503_13_gram2324_run16 := by decide +kernel

private def box17503_13_gram2324_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2324_run16.bind (run row17503Orientation.signs 8 0xa25121a0a290a980a25090a850a8a098a293a94350439052438140818490928590525031))).map Grid.toRows)
private def box17503_13_gram2324_run24 : Option (Grid 11) := box17503_13_gram2324_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2324_run24_eq : (box17503_13_gram2324_run16.bind (run row17503Orientation.signs 8 0xa25121a0a290a980a25090a850a8a098a293a94350439052438140818490928590525031)) = box17503_13_gram2324_run24 := by decide +kernel

private def box17503_13_gram2324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2324_run24.bind (run row17503Orientation.signs 8 0xa25121a0a290a980a25090a850a8a098a293a943))).map Grid.toRows)
private def box17503_13_gram2324_run32 : Option (Grid 11) := box17503_13_gram2324_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2324_run32_eq : (box17503_13_gram2324_run24.bind (run row17503Orientation.signs 8 0xa25121a0a290a980a25090a850a8a098a293a943)) = box17503_13_gram2324_run32 := by decide +kernel

private def box17503_13_gram2324_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2324_run32.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_13_gram2324_run40 : Option (Grid 11) := box17503_13_gram2324_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2324_run40_eq : (box17503_13_gram2324_run32.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_13_gram2324_run40 := by decide +kernel

private theorem box17503_13_gram2324_run : box17503_13_gram2323_left.bind (run row17503Orientation.signs 42 0xa25121a0a290a980a25090a850a8a098a293a9435043905243814081849092859052503182a095a8928551a495a3a94354a140a14381a25182a0215093a853a851a850a8a083a94384a1a3814381a08150818031) = box17503_13_gram2324_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0xa25121a0a290a980a25090a850a8a098a293a9435043905243814081849092859052503182a095a8928551a495a3a94354a140a14381a25182a0215093a853a851a850a8a083a94384a1a3814381a08150818031 box17503_13_gram2324_run0_eq (run_from_eq row17503Orientation.signs 8 26 0xa25121a0a290a980a25090a850a8a098a293a9435043905243814081849092859052503182a095a8928551a495a3a94354a140a14381a25182a0215093a853a851a850a8 box17503_13_gram2324_run8_eq (run_from_eq row17503Orientation.signs 8 18 0xa25121a0a290a980a25090a850a8a098a293a9435043905243814081849092859052503182a095a8928551a495a3a94354a140a1 box17503_13_gram2324_run16_eq (run_from_eq row17503Orientation.signs 8 10 0xa25121a0a290a980a25090a850a8a098a293a94350439052438140818490928590525031 box17503_13_gram2324_run24_eq (run_from_eq row17503Orientation.signs 8 2 0xa25121a0a290a980a25090a850a8a098a293a943 box17503_13_gram2324_run32_eq (box17503_13_gram2324_run40_eq)))))

def box17503_13_gram2324 : Tree 11 := .close 42 0xa25121a0a290a980a25090a850a8a098a293a9435043905243814081849092859052503182a095a8928551a495a3a94354a140a14381a25182a0215093a853a851a850a8a083a94384a1a3814381a08150818031
private theorem box17503_13_gram2324_checked : box17503_13_gram2324.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2323_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2324_run (by decide +kernel)

private def box17503_13_gram2325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2323_right.bind (run row17503Orientation.signs 8 0xa932a251a941a32132909180923091302130321032a993a890a891a4a943905243819271a25172515031215097a875a893a851a891a47183a943954387a184a1a381438150818031))).map Grid.toRows)
private def box17503_13_gram2325_run0 : Option (Grid 11) := box17503_13_gram2325_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2325_run0_eq : (box17503_13_gram2323_right.bind (run row17503Orientation.signs 8 0xa932a251a941a32132909180923091302130321032a993a890a891a4a943905243819271a25172515031215097a875a893a851a891a47183a943954387a184a1a381438150818031)) = box17503_13_gram2325_run0 := by decide +kernel

private def box17503_13_gram2325_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2325_run0.bind (run row17503Orientation.signs 8 0xa932a251a941a32132909180923091302130321032a993a890a891a4a943905243819271a25172515031215097a875a893a851a891a47183))).map Grid.toRows)
private def box17503_13_gram2325_run8 : Option (Grid 11) := box17503_13_gram2325_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2325_run8_eq : (box17503_13_gram2325_run0.bind (run row17503Orientation.signs 8 0xa932a251a941a32132909180923091302130321032a993a890a891a4a943905243819271a25172515031215097a875a893a851a891a47183)) = box17503_13_gram2325_run8 := by decide +kernel

private def box17503_13_gram2325_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2325_run8.bind (run row17503Orientation.signs 8 0xa932a251a941a32132909180923091302130321032a993a890a891a4a943905243819271a2517251))).map Grid.toRows)
private def box17503_13_gram2325_run16 : Option (Grid 11) := box17503_13_gram2325_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2325_run16_eq : (box17503_13_gram2325_run8.bind (run row17503Orientation.signs 8 0xa932a251a941a32132909180923091302130321032a993a890a891a4a943905243819271a2517251)) = box17503_13_gram2325_run16 := by decide +kernel

private def box17503_13_gram2325_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2325_run16.bind (run row17503Orientation.signs 8 0xa932a251a941a32132909180923091302130321032a993a8))).map Grid.toRows)
private def box17503_13_gram2325_run24 : Option (Grid 11) := box17503_13_gram2325_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2325_run24_eq : (box17503_13_gram2325_run16.bind (run row17503Orientation.signs 8 0xa932a251a941a32132909180923091302130321032a993a8)) = box17503_13_gram2325_run24 := by decide +kernel

private def box17503_13_gram2325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2325_run24.bind (run row17503Orientation.signs 4 0xa932a251a941a321))).map Grid.toRows)
private def box17503_13_gram2325_run32 : Option (Grid 11) := box17503_13_gram2325_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2325_run32_eq : (box17503_13_gram2325_run24.bind (run row17503Orientation.signs 4 0xa932a251a941a321)) = box17503_13_gram2325_run32 := by decide +kernel

private theorem box17503_13_gram2325_run : box17503_13_gram2323_right.bind (run row17503Orientation.signs 36 0xa932a251a941a32132909180923091302130321032a993a890a891a4a943905243819271a25172515031215097a875a893a851a891a47183a943954387a184a1a381438150818031) = box17503_13_gram2325_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa932a251a941a32132909180923091302130321032a993a890a891a4a943905243819271a25172515031215097a875a893a851a891a47183a943954387a184a1a381438150818031 box17503_13_gram2325_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa932a251a941a32132909180923091302130321032a993a890a891a4a943905243819271a25172515031215097a875a893a851a891a47183 box17503_13_gram2325_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa932a251a941a32132909180923091302130321032a993a890a891a4a943905243819271a2517251 box17503_13_gram2325_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa932a251a941a32132909180923091302130321032a993a8 box17503_13_gram2325_run24_eq (box17503_13_gram2325_run32_eq))))

def box17503_13_gram2325 : Tree 11 := .close 36 0xa932a251a941a32132909180923091302130321032a993a890a891a4a943905243819271a25172515031215097a875a893a851a891a47183a943954387a184a1a381438150818031
private theorem box17503_13_gram2325_checked : box17503_13_gram2325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2323_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2325_run (by decide +kernel)

def box17503_13_gram2323 : Tree 11 := .split 16 0x9031503193a853a884a551a487a3a94354a151a454a1a25195a893a851a884a1 1 8 (164169362333132) box17503_13_gram2324 box17503_13_gram2325
private theorem box17503_13_gram2323_checked : box17503_13_gram2323.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2319_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2323_run box17503_13_gram2323_left_eq box17503_13_gram2323_right_eq box17503_13_gram2324_checked box17503_13_gram2325_checked

def box17503_13_gram2319 : Tree 11 := .split 10 0x51a4a94354a1438193a851a884a554a1a941a031 8 10 (-39324364909653) box17503_13_gram2320 box17503_13_gram2323
private theorem box17503_13_gram2319_checked : box17503_13_gram2319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2318_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2319_run box17503_13_gram2319_left_eq box17503_13_gram2319_right_eq box17503_13_gram2320_checked box17503_13_gram2323_checked

private def box17503_13_gram2326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2318_right.bind (run row17503Orientation.signs 8 0x312032a993a821a5a28551a4a293a94354a14381a37182a032a0849093a8a285a2937183a943905240a143815081a37192717251a0319031503182a097a895a875a893a851a8a28591a451a487a395a3a1837183a94384a154a143a14381a371a03184a082a093a853a851a851a487a3a1837183a94387a184a154a1a081a371a271a031))).map Grid.toRows)
private def box17503_13_gram2326_run0 : Option (Grid 11) := box17503_13_gram2326_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2326_run0_eq : (box17503_13_gram2318_right.bind (run row17503Orientation.signs 8 0x312032a993a821a5a28551a4a293a94354a14381a37182a032a0849093a8a285a2937183a943905240a143815081a37192717251a0319031503182a097a895a875a893a851a8a28591a451a487a395a3a1837183a94384a154a143a14381a371a03184a082a093a853a851a851a487a3a1837183a94387a184a154a1a081a371a271a031)) = box17503_13_gram2326_run0 := by decide +kernel

private def box17503_13_gram2326_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2326_run0.bind (run row17503Orientation.signs 8 0x312032a993a821a5a28551a4a293a94354a14381a37182a032a0849093a8a285a2937183a943905240a143815081a37192717251a0319031503182a097a895a875a893a851a8a28591a451a487a395a3a1837183a94384a154a143a14381a371a03184a082a093a853a851a851a487a3a1837183))).map Grid.toRows)
private def box17503_13_gram2326_run8 : Option (Grid 11) := box17503_13_gram2326_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2326_run8_eq : (box17503_13_gram2326_run0.bind (run row17503Orientation.signs 8 0x312032a993a821a5a28551a4a293a94354a14381a37182a032a0849093a8a285a2937183a943905240a143815081a37192717251a0319031503182a097a895a875a893a851a8a28591a451a487a395a3a1837183a94384a154a143a14381a371a03184a082a093a853a851a851a487a3a1837183)) = box17503_13_gram2326_run8 := by decide +kernel

private def box17503_13_gram2326_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2326_run8.bind (run row17503Orientation.signs 8 0x312032a993a821a5a28551a4a293a94354a14381a37182a032a0849093a8a285a2937183a943905240a143815081a37192717251a0319031503182a097a895a875a893a851a8a28591a451a487a395a3a1837183a94384a154a143a14381a371a03184a0))).map Grid.toRows)
private def box17503_13_gram2326_run16 : Option (Grid 11) := box17503_13_gram2326_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2326_run16_eq : (box17503_13_gram2326_run8.bind (run row17503Orientation.signs 8 0x312032a993a821a5a28551a4a293a94354a14381a37182a032a0849093a8a285a2937183a943905240a143815081a37192717251a0319031503182a097a895a875a893a851a8a28591a451a487a395a3a1837183a94384a154a143a14381a371a03184a0)) = box17503_13_gram2326_run16 := by decide +kernel

private def box17503_13_gram2326_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2326_run16.bind (run row17503Orientation.signs 8 0x312032a993a821a5a28551a4a293a94354a14381a37182a032a0849093a8a285a2937183a943905240a143815081a37192717251a0319031503182a097a895a875a893a851a8a28591a451a487a395a3a1837183))).map Grid.toRows)
private def box17503_13_gram2326_run24 : Option (Grid 11) := box17503_13_gram2326_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2326_run24_eq : (box17503_13_gram2326_run16.bind (run row17503Orientation.signs 8 0x312032a993a821a5a28551a4a293a94354a14381a37182a032a0849093a8a285a2937183a943905240a143815081a37192717251a0319031503182a097a895a875a893a851a8a28591a451a487a395a3a1837183)) = box17503_13_gram2326_run24 := by decide +kernel

private def box17503_13_gram2326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2326_run24.bind (run row17503Orientation.signs 8 0x312032a993a821a5a28551a4a293a94354a14381a37182a032a0849093a8a285a2937183a943905240a143815081a37192717251a0319031503182a097a895a875a893a8))).map Grid.toRows)
private def box17503_13_gram2326_run32 : Option (Grid 11) := box17503_13_gram2326_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2326_run32_eq : (box17503_13_gram2326_run24.bind (run row17503Orientation.signs 8 0x312032a993a821a5a28551a4a293a94354a14381a37182a032a0849093a8a285a2937183a943905240a143815081a37192717251a0319031503182a097a895a875a893a8)) = box17503_13_gram2326_run32 := by decide +kernel

private def box17503_13_gram2326_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2326_run32.bind (run row17503Orientation.signs 8 0x312032a993a821a5a28551a4a293a94354a14381a37182a032a0849093a8a285a2937183a943905240a143815081a37192717251))).map Grid.toRows)
private def box17503_13_gram2326_run40 : Option (Grid 11) := box17503_13_gram2326_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2326_run40_eq : (box17503_13_gram2326_run32.bind (run row17503Orientation.signs 8 0x312032a993a821a5a28551a4a293a94354a14381a37182a032a0849093a8a285a2937183a943905240a143815081a37192717251)) = box17503_13_gram2326_run40 := by decide +kernel

private def box17503_13_gram2326_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2326_run40.bind (run row17503Orientation.signs 8 0x312032a993a821a5a28551a4a293a94354a14381a37182a032a0849093a8a285a2937183))).map Grid.toRows)
private def box17503_13_gram2326_run48 : Option (Grid 11) := box17503_13_gram2326_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2326_run48_eq : (box17503_13_gram2326_run40.bind (run row17503Orientation.signs 8 0x312032a993a821a5a28551a4a293a94354a14381a37182a032a0849093a8a285a2937183)) = box17503_13_gram2326_run48 := by decide +kernel

private def box17503_13_gram2326_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2326_run48.bind (run row17503Orientation.signs 8 0x312032a993a821a5a28551a4a293a94354a14381))).map Grid.toRows)
private def box17503_13_gram2326_run56 : Option (Grid 11) := box17503_13_gram2326_run56Rows.map Grid.ofRows
private theorem box17503_13_gram2326_run56_eq : (box17503_13_gram2326_run48.bind (run row17503Orientation.signs 8 0x312032a993a821a5a28551a4a293a94354a14381)) = box17503_13_gram2326_run56 := by decide +kernel

private def box17503_13_gram2326_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2326_run56.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_13_gram2326_run64 : Option (Grid 11) := box17503_13_gram2326_run64Rows.map Grid.ofRows
private theorem box17503_13_gram2326_run64_eq : (box17503_13_gram2326_run56.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_13_gram2326_run64 := by decide +kernel

private theorem box17503_13_gram2326_run : box17503_13_gram2318_right.bind (run row17503Orientation.signs 66 0x312032a993a821a5a28551a4a293a94354a14381a37182a032a0849093a8a285a2937183a943905240a143815081a37192717251a0319031503182a097a895a875a893a851a8a28591a451a487a395a3a1837183a94384a154a143a14381a371a03184a082a093a853a851a851a487a3a1837183a94387a184a154a1a081a371a271a031) = box17503_13_gram2326_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0x312032a993a821a5a28551a4a293a94354a14381a37182a032a0849093a8a285a2937183a943905240a143815081a37192717251a0319031503182a097a895a875a893a851a8a28591a451a487a395a3a1837183a94384a154a143a14381a371a03184a082a093a853a851a851a487a3a1837183a94387a184a154a1a081a371a271a031 box17503_13_gram2326_run0_eq (run_from_eq row17503Orientation.signs 8 50 0x312032a993a821a5a28551a4a293a94354a14381a37182a032a0849093a8a285a2937183a943905240a143815081a37192717251a0319031503182a097a895a875a893a851a8a28591a451a487a395a3a1837183a94384a154a143a14381a371a03184a082a093a853a851a851a487a3a1837183 box17503_13_gram2326_run8_eq (run_from_eq row17503Orientation.signs 8 42 0x312032a993a821a5a28551a4a293a94354a14381a37182a032a0849093a8a285a2937183a943905240a143815081a37192717251a0319031503182a097a895a875a893a851a8a28591a451a487a395a3a1837183a94384a154a143a14381a371a03184a0 box17503_13_gram2326_run16_eq (run_from_eq row17503Orientation.signs 8 34 0x312032a993a821a5a28551a4a293a94354a14381a37182a032a0849093a8a285a2937183a943905240a143815081a37192717251a0319031503182a097a895a875a893a851a8a28591a451a487a395a3a1837183 box17503_13_gram2326_run24_eq (run_from_eq row17503Orientation.signs 8 26 0x312032a993a821a5a28551a4a293a94354a14381a37182a032a0849093a8a285a2937183a943905240a143815081a37192717251a0319031503182a097a895a875a893a8 box17503_13_gram2326_run32_eq (run_from_eq row17503Orientation.signs 8 18 0x312032a993a821a5a28551a4a293a94354a14381a37182a032a0849093a8a285a2937183a943905240a143815081a37192717251 box17503_13_gram2326_run40_eq (run_from_eq row17503Orientation.signs 8 10 0x312032a993a821a5a28551a4a293a94354a14381a37182a032a0849093a8a285a2937183 box17503_13_gram2326_run48_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a993a821a5a28551a4a293a94354a14381 box17503_13_gram2326_run56_eq (box17503_13_gram2326_run64_eq))))))))

def box17503_13_gram2326 : Tree 11 := .close 66 0x312032a993a821a5a28551a4a293a94354a14381a37182a032a0849093a8a285a2937183a943905240a143815081a37192717251a0319031503182a097a895a875a893a851a8a28591a451a487a395a3a1837183a94384a154a143a14381a371a03184a082a093a853a851a851a487a3a1837183a94387a184a154a1a081a371a271a031
private theorem box17503_13_gram2326_checked : box17503_13_gram2326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2318_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2326_run (by decide +kernel)

def box17503_13_gram2318 : Tree 11 := .split 14 0x93a851a487a3a371718354a187a34381a37184a05198718393818031 1 10 (187858038704699) box17503_13_gram2319 box17503_13_gram2326
private theorem box17503_13_gram2318_checked : box17503_13_gram2318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2317_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2318_run box17503_13_gram2318_left_eq box17503_13_gram2318_right_eq box17503_13_gram2319_checked box17503_13_gram2326_checked

private def box17503_13_gram2327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2317_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_13_gram2327_run0 : Option (Grid 11) := box17503_13_gram2327_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2327_run0_eq : (box17503_13_gram2317_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_13_gram2327_run0 := by decide +kernel

private theorem box17503_13_gram2327_run : box17503_13_gram2317_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_13_gram2327_run0 :=
  box17503_13_gram2327_run0_eq

def box17503_13_gram2327 : Tree 11 := .close 1 0x8051
private theorem box17503_13_gram2327_checked : box17503_13_gram2327.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2317_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2327_run (by decide +kernel)

def box17503_13_gram2317 : Tree 11 := .split 13 0xa94191a451a454a151a454a1a94191a451a4a94191a851a887a1 1 8 (176191523173517) box17503_13_gram2318 box17503_13_gram2327
private theorem box17503_13_gram2317_checked : box17503_13_gram2317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2316_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2317_run box17503_13_gram2317_left_eq box17503_13_gram2317_right_eq box17503_13_gram2318_checked box17503_13_gram2327_checked

private def box17503_13_gram2328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2316_right.bind (run row17503Orientation.signs 8 0x84a551a454a151a454a151a4518395a853a8))).map Grid.toRows)
private def box17503_13_gram2328_run0 : Option (Grid 11) := box17503_13_gram2328_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2328_run0_eq : (box17503_13_gram2316_right.bind (run row17503Orientation.signs 8 0x84a551a454a151a454a151a4518395a853a8)) = box17503_13_gram2328_run0 := by decide +kernel

private def box17503_13_gram2328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2328_run0.bind (run row17503Orientation.signs 1 0x84a5))).map Grid.toRows)
private def box17503_13_gram2328_run8 : Option (Grid 11) := box17503_13_gram2328_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2328_run8_eq : (box17503_13_gram2328_run0.bind (run row17503Orientation.signs 1 0x84a5)) = box17503_13_gram2328_run8 := by decide +kernel

private theorem box17503_13_gram2328_run : box17503_13_gram2316_right.bind (run row17503Orientation.signs 9 0x84a551a454a151a454a151a4518395a853a8) = box17503_13_gram2328_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x84a551a454a151a454a151a4518395a853a8 box17503_13_gram2328_run0_eq (box17503_13_gram2328_run8_eq)

private def box17503_13_gram2328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2328_run8 0 0 1 8 (176191523173517) false).map Grid.toRows)
private def box17503_13_gram2328_left : Option (Grid 11) := box17503_13_gram2328_leftRows.map Grid.ofRows
private theorem box17503_13_gram2328_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2328_run8 0 0 1 8 (176191523173517) false = box17503_13_gram2328_left := by decide +kernel

private def box17503_13_gram2328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2328_run8 0 0 1 8 (176191523173517) true).map Grid.toRows)
private def box17503_13_gram2328_right : Option (Grid 11) := box17503_13_gram2328_rightRows.map Grid.ofRows
private theorem box17503_13_gram2328_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2328_run8 0 0 1 8 (176191523173517) true = box17503_13_gram2328_right := by decide +kernel

private def box17503_13_gram2329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2328_left.bind (run row17503Orientation.signs 8 0x91a451a49183518354a193815381a94191a451a49183518354a193815381a94191a451a487a39183518354a193815381a310918343818031))).map Grid.toRows)
private def box17503_13_gram2329_run0 : Option (Grid 11) := box17503_13_gram2329_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2329_run0_eq : (box17503_13_gram2328_left.bind (run row17503Orientation.signs 8 0x91a451a49183518354a193815381a94191a451a49183518354a193815381a94191a451a487a39183518354a193815381a310918343818031)) = box17503_13_gram2329_run0 := by decide +kernel

private def box17503_13_gram2329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2329_run0.bind (run row17503Orientation.signs 8 0x91a451a49183518354a193815381a94191a451a49183518354a193815381a94191a451a487a39183))).map Grid.toRows)
private def box17503_13_gram2329_run8 : Option (Grid 11) := box17503_13_gram2329_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2329_run8_eq : (box17503_13_gram2329_run0.bind (run row17503Orientation.signs 8 0x91a451a49183518354a193815381a94191a451a49183518354a193815381a94191a451a487a39183)) = box17503_13_gram2329_run8 := by decide +kernel

private def box17503_13_gram2329_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2329_run8.bind (run row17503Orientation.signs 8 0x91a451a49183518354a193815381a94191a451a491835183))).map Grid.toRows)
private def box17503_13_gram2329_run16 : Option (Grid 11) := box17503_13_gram2329_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2329_run16_eq : (box17503_13_gram2329_run8.bind (run row17503Orientation.signs 8 0x91a451a49183518354a193815381a94191a451a491835183)) = box17503_13_gram2329_run16 := by decide +kernel

private def box17503_13_gram2329_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2329_run16.bind (run row17503Orientation.signs 4 0x91a451a491835183))).map Grid.toRows)
private def box17503_13_gram2329_run24 : Option (Grid 11) := box17503_13_gram2329_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2329_run24_eq : (box17503_13_gram2329_run16.bind (run row17503Orientation.signs 4 0x91a451a491835183)) = box17503_13_gram2329_run24 := by decide +kernel

private theorem box17503_13_gram2329_run : box17503_13_gram2328_left.bind (run row17503Orientation.signs 28 0x91a451a49183518354a193815381a94191a451a49183518354a193815381a94191a451a487a39183518354a193815381a310918343818031) = box17503_13_gram2329_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x91a451a49183518354a193815381a94191a451a49183518354a193815381a94191a451a487a39183518354a193815381a310918343818031 box17503_13_gram2329_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x91a451a49183518354a193815381a94191a451a49183518354a193815381a94191a451a487a39183 box17503_13_gram2329_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x91a451a49183518354a193815381a94191a451a491835183 box17503_13_gram2329_run16_eq (box17503_13_gram2329_run24_eq)))

private def box17503_13_gram2329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2329_run24 0 0 1 10 (187858038704699) false).map Grid.toRows)
private def box17503_13_gram2329_left : Option (Grid 11) := box17503_13_gram2329_leftRows.map Grid.ofRows
private theorem box17503_13_gram2329_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2329_run24 0 0 1 10 (187858038704699) false = box17503_13_gram2329_left := by decide +kernel

private def box17503_13_gram2329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2329_run24 0 0 1 10 (187858038704699) true).map Grid.toRows)
private def box17503_13_gram2329_right : Option (Grid 11) := box17503_13_gram2329_rightRows.map Grid.ofRows
private theorem box17503_13_gram2329_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2329_run24 0 0 1 10 (187858038704699) true = box17503_13_gram2329_right := by decide +kernel

private def box17503_13_gram2330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2329_left.bind (run row17503Orientation.signs 8 0x91a4a94191a451a4918354a193815081a94191a451a454a1))).map Grid.toRows)
private def box17503_13_gram2330_run0 : Option (Grid 11) := box17503_13_gram2330_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2330_run0_eq : (box17503_13_gram2329_left.bind (run row17503Orientation.signs 8 0x91a4a94191a451a4918354a193815081a94191a451a454a1)) = box17503_13_gram2330_run0 := by decide +kernel

private def box17503_13_gram2330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2330_run0.bind (run row17503Orientation.signs 4 0x91a4a94191a451a4))).map Grid.toRows)
private def box17503_13_gram2330_run8 : Option (Grid 11) := box17503_13_gram2330_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2330_run8_eq : (box17503_13_gram2330_run0.bind (run row17503Orientation.signs 4 0x91a4a94191a451a4)) = box17503_13_gram2330_run8 := by decide +kernel

private theorem box17503_13_gram2330_run : box17503_13_gram2329_left.bind (run row17503Orientation.signs 12 0x91a4a94191a451a4918354a193815081a94191a451a454a1) = box17503_13_gram2330_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x91a4a94191a451a4918354a193815081a94191a451a454a1 box17503_13_gram2330_run0_eq (box17503_13_gram2330_run8_eq)

private def box17503_13_gram2330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2330_run8 0 0 8 10 (-14568752610478) false).map Grid.toRows)
private def box17503_13_gram2330_left : Option (Grid 11) := box17503_13_gram2330_leftRows.map Grid.ofRows
private theorem box17503_13_gram2330_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2330_run8 0 0 8 10 (-14568752610478) false = box17503_13_gram2330_left := by decide +kernel

private def box17503_13_gram2330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2330_run8 0 0 8 10 (-14568752610478) true).map Grid.toRows)
private def box17503_13_gram2330_right : Option (Grid 11) := box17503_13_gram2330_rightRows.map Grid.ofRows
private theorem box17503_13_gram2330_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2330_run8 0 0 8 10 (-14568752610478) true = box17503_13_gram2330_right := by decide +kernel

private def box17503_13_gram2331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2330_left.bind (run row17503Orientation.signs 8 0x93a851a454a1a371a94191a451a4718354a1a9419041503195a891a851a887a19381))).map Grid.toRows)
private def box17503_13_gram2331_run0 : Option (Grid 11) := box17503_13_gram2331_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2331_run0_eq : (box17503_13_gram2330_left.bind (run row17503Orientation.signs 8 0x93a851a454a1a371a94191a451a4718354a1a9419041503195a891a851a887a19381)) = box17503_13_gram2331_run0 := by decide +kernel

private def box17503_13_gram2331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2331_run0.bind (run row17503Orientation.signs 8 0x93a851a454a1a371a94191a451a4718354a1))).map Grid.toRows)
private def box17503_13_gram2331_run8 : Option (Grid 11) := box17503_13_gram2331_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2331_run8_eq : (box17503_13_gram2331_run0.bind (run row17503Orientation.signs 8 0x93a851a454a1a371a94191a451a4718354a1)) = box17503_13_gram2331_run8 := by decide +kernel

private def box17503_13_gram2331_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2331_run8.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_13_gram2331_run16 : Option (Grid 11) := box17503_13_gram2331_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2331_run16_eq : (box17503_13_gram2331_run8.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_13_gram2331_run16 := by decide +kernel

private theorem box17503_13_gram2331_run : box17503_13_gram2330_left.bind (run row17503Orientation.signs 17 0x93a851a454a1a371a94191a451a4718354a1a9419041503195a891a851a887a19381) = box17503_13_gram2331_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x93a851a454a1a371a94191a451a4718354a1a9419041503195a891a851a887a19381 box17503_13_gram2331_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x93a851a454a1a371a94191a451a4718354a1 box17503_13_gram2331_run8_eq (box17503_13_gram2331_run16_eq))

private def box17503_13_gram2331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2331_run16 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram2331_left : Option (Grid 11) := box17503_13_gram2331_leftRows.map Grid.ofRows
private theorem box17503_13_gram2331_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2331_run16 0 0 1 8 (164169362333132) false = box17503_13_gram2331_left := by decide +kernel

private def box17503_13_gram2331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2331_run16 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram2331_right : Option (Grid 11) := box17503_13_gram2331_rightRows.map Grid.ofRows
private theorem box17503_13_gram2331_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2331_run16 0 0 1 8 (164169362333132) true = box17503_13_gram2331_right := by decide +kernel

private def box17503_13_gram2332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2331_left.bind (run row17503Orientation.signs 2 0x43818031))).map Grid.toRows)
private def box17503_13_gram2332_run0 : Option (Grid 11) := box17503_13_gram2332_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2332_run0_eq : (box17503_13_gram2331_left.bind (run row17503Orientation.signs 2 0x43818031)) = box17503_13_gram2332_run0 := by decide +kernel

private theorem box17503_13_gram2332_run : box17503_13_gram2331_left.bind (run row17503Orientation.signs 2 0x43818031) = box17503_13_gram2332_run0 :=
  box17503_13_gram2332_run0_eq

private def box17503_13_gram2332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2332_run0 0 0 1 10 (181669135629905) false).map Grid.toRows)
private def box17503_13_gram2332_left : Option (Grid 11) := box17503_13_gram2332_leftRows.map Grid.ofRows
private theorem box17503_13_gram2332_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2332_run0 0 0 1 10 (181669135629905) false = box17503_13_gram2332_left := by decide +kernel

private def box17503_13_gram2332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2332_run0 0 0 1 10 (181669135629905) true).map Grid.toRows)
private def box17503_13_gram2332_right : Option (Grid 11) := box17503_13_gram2332_rightRows.map Grid.ofRows
private theorem box17503_13_gram2332_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2332_run0 0 0 1 10 (181669135629905) true = box17503_13_gram2332_right := by decide +kernel

private def box17503_13_gram2333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2332_left.bind (run row17503Orientation.signs 8 0x84104098905250819285954354a1438182a093a853a851a851a4a94384a154a140a1a381a081a251))).map Grid.toRows)
private def box17503_13_gram2333_run0 : Option (Grid 11) := box17503_13_gram2333_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2333_run0_eq : (box17503_13_gram2332_left.bind (run row17503Orientation.signs 8 0x84104098905250819285954354a1438182a093a853a851a851a4a94384a154a140a1a381a081a251)) = box17503_13_gram2333_run0 := by decide +kernel

private def box17503_13_gram2333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2333_run0.bind (run row17503Orientation.signs 8 0x84104098905250819285954354a1438182a093a853a851a8))).map Grid.toRows)
private def box17503_13_gram2333_run8 : Option (Grid 11) := box17503_13_gram2333_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2333_run8_eq : (box17503_13_gram2333_run0.bind (run row17503Orientation.signs 8 0x84104098905250819285954354a1438182a093a853a851a8)) = box17503_13_gram2333_run8 := by decide +kernel

private def box17503_13_gram2333_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2333_run8.bind (run row17503Orientation.signs 4 0x8410409890525081))).map Grid.toRows)
private def box17503_13_gram2333_run16 : Option (Grid 11) := box17503_13_gram2333_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2333_run16_eq : (box17503_13_gram2333_run8.bind (run row17503Orientation.signs 4 0x8410409890525081)) = box17503_13_gram2333_run16 := by decide +kernel

private theorem box17503_13_gram2333_run : box17503_13_gram2332_left.bind (run row17503Orientation.signs 20 0x84104098905250819285954354a1438182a093a853a851a851a4a94384a154a140a1a381a081a251) = box17503_13_gram2333_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x84104098905250819285954354a1438182a093a853a851a851a4a94384a154a140a1a381a081a251 box17503_13_gram2333_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x84104098905250819285954354a1438182a093a853a851a8 box17503_13_gram2333_run8_eq (box17503_13_gram2333_run16_eq))

def box17503_13_gram2333 : Tree 11 := .close 20 0x84104098905250819285954354a1438182a093a853a851a851a4a94384a154a140a1a381a081a251
private theorem box17503_13_gram2333_checked : box17503_13_gram2333.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2332_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2333_run (by decide +kernel)

private def box17503_13_gram2334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2332_right.bind (run row17503Orientation.signs 8 0x905292717251215097a875a891a890a87183a943954354a1538143815081503193a851a4a94387a184a154a1a381a081))).map Grid.toRows)
private def box17503_13_gram2334_run0 : Option (Grid 11) := box17503_13_gram2334_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2334_run0_eq : (box17503_13_gram2332_right.bind (run row17503Orientation.signs 8 0x905292717251215097a875a891a890a87183a943954354a1538143815081503193a851a4a94387a184a154a1a381a081)) = box17503_13_gram2334_run0 := by decide +kernel

private def box17503_13_gram2334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2334_run0.bind (run row17503Orientation.signs 8 0x905292717251215097a875a891a890a87183a943954354a15381438150815031))).map Grid.toRows)
private def box17503_13_gram2334_run8 : Option (Grid 11) := box17503_13_gram2334_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2334_run8_eq : (box17503_13_gram2334_run0.bind (run row17503Orientation.signs 8 0x905292717251215097a875a891a890a87183a943954354a15381438150815031)) = box17503_13_gram2334_run8 := by decide +kernel

private def box17503_13_gram2334_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2334_run8.bind (run row17503Orientation.signs 8 0x905292717251215097a875a891a890a8))).map Grid.toRows)
private def box17503_13_gram2334_run16 : Option (Grid 11) := box17503_13_gram2334_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2334_run16_eq : (box17503_13_gram2334_run8.bind (run row17503Orientation.signs 8 0x905292717251215097a875a891a890a8)) = box17503_13_gram2334_run16 := by decide +kernel

private theorem box17503_13_gram2334_run : box17503_13_gram2332_right.bind (run row17503Orientation.signs 24 0x905292717251215097a875a891a890a87183a943954354a1538143815081503193a851a4a94387a184a154a1a381a081) = box17503_13_gram2334_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x905292717251215097a875a891a890a87183a943954354a1538143815081503193a851a4a94387a184a154a1a381a081 box17503_13_gram2334_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x905292717251215097a875a891a890a87183a943954354a15381438150815031 box17503_13_gram2334_run8_eq (box17503_13_gram2334_run16_eq))

def box17503_13_gram2334 : Tree 11 := .close 24 0x905292717251215097a875a891a890a87183a943954354a1538143815081503193a851a4a94387a184a154a1a381a081
private theorem box17503_13_gram2334_checked : box17503_13_gram2334.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2332_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2334_run (by decide +kernel)

def box17503_13_gram2332 : Tree 11 := .split 2 0x43818031 1 10 (181669135629905) box17503_13_gram2333 box17503_13_gram2334
private theorem box17503_13_gram2332_checked : box17503_13_gram2332.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2331_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2332_run box17503_13_gram2332_left_eq box17503_13_gram2332_right_eq box17503_13_gram2333_checked box17503_13_gram2334_checked

private def box17503_13_gram2335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2331_right.bind (run row17503Orientation.signs 8 0x409884a5809440939043905254a195814381927184514351725140515031215097a875a893a851a891a47183a94387a184a1a3814381508184518031))).map Grid.toRows)
private def box17503_13_gram2335_run0 : Option (Grid 11) := box17503_13_gram2335_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2335_run0_eq : (box17503_13_gram2331_right.bind (run row17503Orientation.signs 8 0x409884a5809440939043905254a195814381927184514351725140515031215097a875a893a851a891a47183a94387a184a1a3814381508184518031)) = box17503_13_gram2335_run0 := by decide +kernel

private def box17503_13_gram2335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2335_run0.bind (run row17503Orientation.signs 8 0x409884a5809440939043905254a195814381927184514351725140515031215097a875a893a851a891a47183))).map Grid.toRows)
private def box17503_13_gram2335_run8 : Option (Grid 11) := box17503_13_gram2335_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2335_run8_eq : (box17503_13_gram2335_run0.bind (run row17503Orientation.signs 8 0x409884a5809440939043905254a195814381927184514351725140515031215097a875a893a851a891a47183)) = box17503_13_gram2335_run8 := by decide +kernel

private def box17503_13_gram2335_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2335_run8.bind (run row17503Orientation.signs 8 0x409884a5809440939043905254a19581438192718451435172514051))).map Grid.toRows)
private def box17503_13_gram2335_run16 : Option (Grid 11) := box17503_13_gram2335_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2335_run16_eq : (box17503_13_gram2335_run8.bind (run row17503Orientation.signs 8 0x409884a5809440939043905254a19581438192718451435172514051)) = box17503_13_gram2335_run16 := by decide +kernel

private def box17503_13_gram2335_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2335_run16.bind (run row17503Orientation.signs 6 0x409884a58094409390439052))).map Grid.toRows)
private def box17503_13_gram2335_run24 : Option (Grid 11) := box17503_13_gram2335_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2335_run24_eq : (box17503_13_gram2335_run16.bind (run row17503Orientation.signs 6 0x409884a58094409390439052)) = box17503_13_gram2335_run24 := by decide +kernel

private theorem box17503_13_gram2335_run : box17503_13_gram2331_right.bind (run row17503Orientation.signs 30 0x409884a5809440939043905254a195814381927184514351725140515031215097a875a893a851a891a47183a94387a184a1a3814381508184518031) = box17503_13_gram2335_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x409884a5809440939043905254a195814381927184514351725140515031215097a875a893a851a891a47183a94387a184a1a3814381508184518031 box17503_13_gram2335_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x409884a5809440939043905254a195814381927184514351725140515031215097a875a893a851a891a47183 box17503_13_gram2335_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x409884a5809440939043905254a19581438192718451435172514051 box17503_13_gram2335_run16_eq (box17503_13_gram2335_run24_eq)))

def box17503_13_gram2335 : Tree 11 := .close 30 0x409884a5809440939043905254a195814381927184514351725140515031215097a875a893a851a891a47183a94387a184a1a3814381508184518031
private theorem box17503_13_gram2335_checked : box17503_13_gram2335.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2331_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2335_run (by decide +kernel)

def box17503_13_gram2331 : Tree 11 := .split 17 0x93a851a454a1a371a94191a451a4718354a1a9419041503195a891a851a887a19381 1 8 (164169362333132) box17503_13_gram2332 box17503_13_gram2335
private theorem box17503_13_gram2331_checked : box17503_13_gram2331.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2330_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2331_run box17503_13_gram2331_left_eq box17503_13_gram2331_right_eq box17503_13_gram2332_checked box17503_13_gram2335_checked

private def box17503_13_gram2336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2330_right.bind (run row17503Orientation.signs 8 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051a941a34192315031645021503240431051a84296928551a491843254a1549183954354a15381508143514051503182a06450431093a851a884a551a4a154605454a19381538150816571a2514251a0514051a94150312130a31051a891a451a43254a15454a14251a051a941503175a853a851a887a5a28591a491839381a941))).map Grid.toRows)
private def box17503_13_gram2336_run0 : Option (Grid 11) := box17503_13_gram2336_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2336_run0_eq : (box17503_13_gram2330_right.bind (run row17503Orientation.signs 8 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051a941a34192315031645021503240431051a84296928551a491843254a1549183954354a15381508143514051503182a06450431093a851a884a551a4a154605454a19381538150816571a2514251a0514051a94150312130a31051a891a451a43254a15454a14251a051a941503175a853a851a887a5a28591a491839381a941)) = box17503_13_gram2336_run0 := by decide +kernel

private def box17503_13_gram2336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2336_run0.bind (run row17503Orientation.signs 8 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051a941a34192315031645021503240431051a84296928551a491843254a1549183954354a15381508143514051503182a06450431093a851a884a551a4a154605454a19381538150816571a2514251a0514051a94150312130a31051a891a451a43254a15454a14251a051a941503175a8))).map Grid.toRows)
private def box17503_13_gram2336_run8 : Option (Grid 11) := box17503_13_gram2336_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2336_run8_eq : (box17503_13_gram2336_run0.bind (run row17503Orientation.signs 8 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051a941a34192315031645021503240431051a84296928551a491843254a1549183954354a15381508143514051503182a06450431093a851a884a551a4a154605454a19381538150816571a2514251a0514051a94150312130a31051a891a451a43254a15454a14251a051a941503175a8)) = box17503_13_gram2336_run8 := by decide +kernel

private def box17503_13_gram2336_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2336_run8.bind (run row17503Orientation.signs 8 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051a941a34192315031645021503240431051a84296928551a491843254a1549183954354a15381508143514051503182a06450431093a851a884a551a4a154605454a19381538150816571a2514251a0514051a94150312130a31051a891a451a4))).map Grid.toRows)
private def box17503_13_gram2336_run16 : Option (Grid 11) := box17503_13_gram2336_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2336_run16_eq : (box17503_13_gram2336_run8.bind (run row17503Orientation.signs 8 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051a941a34192315031645021503240431051a84296928551a491843254a1549183954354a15381508143514051503182a06450431093a851a884a551a4a154605454a19381538150816571a2514251a0514051a94150312130a31051a891a451a4)) = box17503_13_gram2336_run16 := by decide +kernel

private def box17503_13_gram2336_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2336_run16.bind (run row17503Orientation.signs 8 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051a941a34192315031645021503240431051a84296928551a491843254a1549183954354a15381508143514051503182a06450431093a851a884a551a4a154605454a19381538150816571a2514251a051))).map Grid.toRows)
private def box17503_13_gram2336_run24 : Option (Grid 11) := box17503_13_gram2336_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2336_run24_eq : (box17503_13_gram2336_run16.bind (run row17503Orientation.signs 8 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051a941a34192315031645021503240431051a84296928551a491843254a1549183954354a15381508143514051503182a06450431093a851a884a551a4a154605454a19381538150816571a2514251a051)) = box17503_13_gram2336_run24 := by decide +kernel

private def box17503_13_gram2336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2336_run24.bind (run row17503Orientation.signs 8 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051a941a34192315031645021503240431051a84296928551a491843254a1549183954354a15381508143514051503182a06450431093a851a884a551a4a1546054))).map Grid.toRows)
private def box17503_13_gram2336_run32 : Option (Grid 11) := box17503_13_gram2336_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2336_run32_eq : (box17503_13_gram2336_run24.bind (run row17503Orientation.signs 8 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051a941a34192315031645021503240431051a84296928551a491843254a1549183954354a15381508143514051503182a06450431093a851a884a551a4a1546054)) = box17503_13_gram2336_run32 := by decide +kernel

private def box17503_13_gram2336_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2336_run32.bind (run row17503Orientation.signs 8 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051a941a34192315031645021503240431051a84296928551a491843254a1549183954354a15381508143514051503182a0))).map Grid.toRows)
private def box17503_13_gram2336_run40 : Option (Grid 11) := box17503_13_gram2336_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2336_run40_eq : (box17503_13_gram2336_run32.bind (run row17503Orientation.signs 8 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051a941a34192315031645021503240431051a84296928551a491843254a1549183954354a15381508143514051503182a0)) = box17503_13_gram2336_run40 := by decide +kernel

private def box17503_13_gram2336_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2336_run40.bind (run row17503Orientation.signs 8 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051a941a34192315031645021503240431051a84296928551a491843254a1549183))).map Grid.toRows)
private def box17503_13_gram2336_run48 : Option (Grid 11) := box17503_13_gram2336_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2336_run48_eq : (box17503_13_gram2336_run40.bind (run row17503Orientation.signs 8 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051a941a34192315031645021503240431051a84296928551a491843254a1549183)) = box17503_13_gram2336_run48 := by decide +kernel

private def box17503_13_gram2336_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2336_run48.bind (run row17503Orientation.signs 8 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051a941a341923150316450215032404310))).map Grid.toRows)
private def box17503_13_gram2336_run56 : Option (Grid 11) := box17503_13_gram2336_run56Rows.map Grid.ofRows
private theorem box17503_13_gram2336_run56_eq : (box17503_13_gram2336_run48.bind (run row17503Orientation.signs 8 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051a941a341923150316450215032404310)) = box17503_13_gram2336_run56 := by decide +kernel

private def box17503_13_gram2336_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2336_run56.bind (run row17503Orientation.signs 8 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051))).map Grid.toRows)
private def box17503_13_gram2336_run64 : Option (Grid 11) := box17503_13_gram2336_run64Rows.map Grid.ofRows
private theorem box17503_13_gram2336_run64_eq : (box17503_13_gram2336_run56.bind (run row17503Orientation.signs 8 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051)) = box17503_13_gram2336_run64 := by decide +kernel

private def box17503_13_gram2336_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2336_run64.bind (run row17503Orientation.signs 8 0x3210329421544293924343514251324021304310))).map Grid.toRows)
private def box17503_13_gram2336_run72 : Option (Grid 11) := box17503_13_gram2336_run72Rows.map Grid.ofRows
private theorem box17503_13_gram2336_run72_eq : (box17503_13_gram2336_run64.bind (run row17503Orientation.signs 8 0x3210329421544293924343514251324021304310)) = box17503_13_gram2336_run72 := by decide +kernel

private def box17503_13_gram2336_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2336_run72.bind (run row17503Orientation.signs 2 0x32103294))).map Grid.toRows)
private def box17503_13_gram2336_run80 : Option (Grid 11) := box17503_13_gram2336_run80Rows.map Grid.ofRows
private theorem box17503_13_gram2336_run80_eq : (box17503_13_gram2336_run72.bind (run row17503Orientation.signs 2 0x32103294)) = box17503_13_gram2336_run80 := by decide +kernel

private theorem box17503_13_gram2336_run : box17503_13_gram2330_right.bind (run row17503Orientation.signs 82 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051a941a34192315031645021503240431051a84296928551a491843254a1549183954354a15381508143514051503182a06450431093a851a884a551a4a154605454a19381538150816571a2514251a0514051a94150312130a31051a891a451a43254a15454a14251a051a941503175a853a851a887a5a28591a491839381a941) = box17503_13_gram2336_run80 :=
  run_from_eq row17503Orientation.signs 8 74 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051a941a34192315031645021503240431051a84296928551a491843254a1549183954354a15381508143514051503182a06450431093a851a884a551a4a154605454a19381538150816571a2514251a0514051a94150312130a31051a891a451a43254a15454a14251a051a941503175a853a851a887a5a28591a491839381a941 box17503_13_gram2336_run0_eq (run_from_eq row17503Orientation.signs 8 66 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051a941a34192315031645021503240431051a84296928551a491843254a1549183954354a15381508143514051503182a06450431093a851a884a551a4a154605454a19381538150816571a2514251a0514051a94150312130a31051a891a451a43254a15454a14251a051a941503175a8 box17503_13_gram2336_run8_eq (run_from_eq row17503Orientation.signs 8 58 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051a941a34192315031645021503240431051a84296928551a491843254a1549183954354a15381508143514051503182a06450431093a851a884a551a4a154605454a19381538150816571a2514251a0514051a94150312130a31051a891a451a4 box17503_13_gram2336_run16_eq (run_from_eq row17503Orientation.signs 8 50 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051a941a34192315031645021503240431051a84296928551a491843254a1549183954354a15381508143514051503182a06450431093a851a884a551a4a154605454a19381538150816571a2514251a051 box17503_13_gram2336_run24_eq (run_from_eq row17503Orientation.signs 8 42 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051a941a34192315031645021503240431051a84296928551a491843254a1549183954354a15381508143514051503182a06450431093a851a884a551a4a1546054 box17503_13_gram2336_run32_eq (run_from_eq row17503Orientation.signs 8 34 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051a941a34192315031645021503240431051a84296928551a491843254a1549183954354a15381508143514051503182a0 box17503_13_gram2336_run40_eq (run_from_eq row17503Orientation.signs 8 26 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051a941a34192315031645021503240431051a84296928551a491843254a1549183 box17503_13_gram2336_run48_eq (run_from_eq row17503Orientation.signs 8 18 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051a941a341923150316450215032404310 box17503_13_gram2336_run56_eq (run_from_eq row17503Orientation.signs 8 10 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051 box17503_13_gram2336_run64_eq (run_from_eq row17503Orientation.signs 8 2 0x3210329421544293924343514251324021304310 box17503_13_gram2336_run72_eq (box17503_13_gram2336_run80_eq))))))))))

def box17503_13_gram2336 : Tree 11 := .close 82 0x321032942154429392434351425132402130431093a851a8429651a4a154a94354a14051a941a34192315031645021503240431051a84296928551a491843254a1549183954354a15381508143514051503182a06450431093a851a884a551a4a154605454a19381538150816571a2514251a0514051a94150312130a31051a891a451a43254a15454a14251a051a941503175a853a851a887a5a28591a491839381a941
private theorem box17503_13_gram2336_checked : box17503_13_gram2336.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2330_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2336_run (by decide +kernel)

def box17503_13_gram2330 : Tree 11 := .split 12 0x91a4a94191a451a4918354a193815081a94191a451a454a1 8 10 (-14568752610478) box17503_13_gram2331 box17503_13_gram2336
private theorem box17503_13_gram2330_checked : box17503_13_gram2330.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2329_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2330_run box17503_13_gram2330_left_eq box17503_13_gram2330_right_eq box17503_13_gram2331_checked box17503_13_gram2336_checked

private def box17503_13_gram2337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2329_right.bind (run row17503Orientation.signs 8 0x943232914251923143903290934091302130431093a890a84098429684a591a451a4329492a342a3a293a9436452905254a1958150816571a37192714351a2517251425132514051a0315031215097a893a891a451a490a4a15471835183a94375a154a153815081a3714351a941503193a891a451a487a37183518354a15381a371a94191a891a451a487a3718387a154a1a941a341))).map Grid.toRows)
private def box17503_13_gram2337_run0 : Option (Grid 11) := box17503_13_gram2337_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2337_run0_eq : (box17503_13_gram2329_right.bind (run row17503Orientation.signs 8 0x943232914251923143903290934091302130431093a890a84098429684a591a451a4329492a342a3a293a9436452905254a1958150816571a37192714351a2517251425132514051a0315031215097a893a891a451a490a4a15471835183a94375a154a153815081a3714351a941503193a891a451a487a37183518354a15381a371a94191a891a451a487a3718387a154a1a941a341)) = box17503_13_gram2337_run0 := by decide +kernel

private def box17503_13_gram2337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2337_run0.bind (run row17503Orientation.signs 8 0x943232914251923143903290934091302130431093a890a84098429684a591a451a4329492a342a3a293a9436452905254a1958150816571a37192714351a2517251425132514051a0315031215097a893a891a451a490a4a15471835183a94375a154a153815081a3714351a941503193a891a451a487a37183518354a15381a371a94191a8))).map Grid.toRows)
private def box17503_13_gram2337_run8 : Option (Grid 11) := box17503_13_gram2337_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2337_run8_eq : (box17503_13_gram2337_run0.bind (run row17503Orientation.signs 8 0x943232914251923143903290934091302130431093a890a84098429684a591a451a4329492a342a3a293a9436452905254a1958150816571a37192714351a2517251425132514051a0315031215097a893a891a451a490a4a15471835183a94375a154a153815081a3714351a941503193a891a451a487a37183518354a15381a371a94191a8)) = box17503_13_gram2337_run8 := by decide +kernel

private def box17503_13_gram2337_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2337_run8.bind (run row17503Orientation.signs 8 0x943232914251923143903290934091302130431093a890a84098429684a591a451a4329492a342a3a293a9436452905254a1958150816571a37192714351a2517251425132514051a0315031215097a893a891a451a490a4a15471835183a94375a154a153815081a3714351a941503193a891a451a4))).map Grid.toRows)
private def box17503_13_gram2337_run16 : Option (Grid 11) := box17503_13_gram2337_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2337_run16_eq : (box17503_13_gram2337_run8.bind (run row17503Orientation.signs 8 0x943232914251923143903290934091302130431093a890a84098429684a591a451a4329492a342a3a293a9436452905254a1958150816571a37192714351a2517251425132514051a0315031215097a893a891a451a490a4a15471835183a94375a154a153815081a3714351a941503193a891a451a4)) = box17503_13_gram2337_run16 := by decide +kernel

private def box17503_13_gram2337_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2337_run16.bind (run row17503Orientation.signs 8 0x943232914251923143903290934091302130431093a890a84098429684a591a451a4329492a342a3a293a9436452905254a1958150816571a37192714351a2517251425132514051a0315031215097a893a891a451a490a4a15471835183a94375a154a15381))).map Grid.toRows)
private def box17503_13_gram2337_run24 : Option (Grid 11) := box17503_13_gram2337_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2337_run24_eq : (box17503_13_gram2337_run16.bind (run row17503Orientation.signs 8 0x943232914251923143903290934091302130431093a890a84098429684a591a451a4329492a342a3a293a9436452905254a1958150816571a37192714351a2517251425132514051a0315031215097a893a891a451a490a4a15471835183a94375a154a15381)) = box17503_13_gram2337_run24 := by decide +kernel

private def box17503_13_gram2337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2337_run24.bind (run row17503Orientation.signs 8 0x943232914251923143903290934091302130431093a890a84098429684a591a451a4329492a342a3a293a9436452905254a1958150816571a37192714351a2517251425132514051a0315031215097a893a891a451a4))).map Grid.toRows)
private def box17503_13_gram2337_run32 : Option (Grid 11) := box17503_13_gram2337_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2337_run32_eq : (box17503_13_gram2337_run24.bind (run row17503Orientation.signs 8 0x943232914251923143903290934091302130431093a890a84098429684a591a451a4329492a342a3a293a9436452905254a1958150816571a37192714351a2517251425132514051a0315031215097a893a891a451a4)) = box17503_13_gram2337_run32 := by decide +kernel

private def box17503_13_gram2337_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2337_run32.bind (run row17503Orientation.signs 8 0x943232914251923143903290934091302130431093a890a84098429684a591a451a4329492a342a3a293a9436452905254a1958150816571a37192714351a251725142513251))).map Grid.toRows)
private def box17503_13_gram2337_run40 : Option (Grid 11) := box17503_13_gram2337_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2337_run40_eq : (box17503_13_gram2337_run32.bind (run row17503Orientation.signs 8 0x943232914251923143903290934091302130431093a890a84098429684a591a451a4329492a342a3a293a9436452905254a1958150816571a37192714351a251725142513251)) = box17503_13_gram2337_run40 := by decide +kernel

private def box17503_13_gram2337_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2337_run40.bind (run row17503Orientation.signs 8 0x943232914251923143903290934091302130431093a890a84098429684a591a451a4329492a342a3a293a9436452905254a195815081))).map Grid.toRows)
private def box17503_13_gram2337_run48 : Option (Grid 11) := box17503_13_gram2337_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2337_run48_eq : (box17503_13_gram2337_run40.bind (run row17503Orientation.signs 8 0x943232914251923143903290934091302130431093a890a84098429684a591a451a4329492a342a3a293a9436452905254a195815081)) = box17503_13_gram2337_run48 := by decide +kernel

private def box17503_13_gram2337_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2337_run48.bind (run row17503Orientation.signs 8 0x943232914251923143903290934091302130431093a890a84098429684a591a451a4329492a3))).map Grid.toRows)
private def box17503_13_gram2337_run56 : Option (Grid 11) := box17503_13_gram2337_run56Rows.map Grid.ofRows
private theorem box17503_13_gram2337_run56_eq : (box17503_13_gram2337_run48.bind (run row17503Orientation.signs 8 0x943232914251923143903290934091302130431093a890a84098429684a591a451a4329492a3)) = box17503_13_gram2337_run56 := by decide +kernel

private def box17503_13_gram2337_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2337_run56.bind (run row17503Orientation.signs 8 0x943232914251923143903290934091302130431093a8))).map Grid.toRows)
private def box17503_13_gram2337_run64 : Option (Grid 11) := box17503_13_gram2337_run64Rows.map Grid.ofRows
private theorem box17503_13_gram2337_run64_eq : (box17503_13_gram2337_run56.bind (run row17503Orientation.signs 8 0x943232914251923143903290934091302130431093a8)) = box17503_13_gram2337_run64 := by decide +kernel

private def box17503_13_gram2337_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2337_run64.bind (run row17503Orientation.signs 3 0x943232914251))).map Grid.toRows)
private def box17503_13_gram2337_run72 : Option (Grid 11) := box17503_13_gram2337_run72Rows.map Grid.ofRows
private theorem box17503_13_gram2337_run72_eq : (box17503_13_gram2337_run64.bind (run row17503Orientation.signs 3 0x943232914251)) = box17503_13_gram2337_run72 := by decide +kernel

private theorem box17503_13_gram2337_run : box17503_13_gram2329_right.bind (run row17503Orientation.signs 75 0x943232914251923143903290934091302130431093a890a84098429684a591a451a4329492a342a3a293a9436452905254a1958150816571a37192714351a2517251425132514051a0315031215097a893a891a451a490a4a15471835183a94375a154a153815081a3714351a941503193a891a451a487a37183518354a15381a371a94191a891a451a487a3718387a154a1a941a341) = box17503_13_gram2337_run72 :=
  run_from_eq row17503Orientation.signs 8 67 0x943232914251923143903290934091302130431093a890a84098429684a591a451a4329492a342a3a293a9436452905254a1958150816571a37192714351a2517251425132514051a0315031215097a893a891a451a490a4a15471835183a94375a154a153815081a3714351a941503193a891a451a487a37183518354a15381a371a94191a891a451a487a3718387a154a1a941a341 box17503_13_gram2337_run0_eq (run_from_eq row17503Orientation.signs 8 59 0x943232914251923143903290934091302130431093a890a84098429684a591a451a4329492a342a3a293a9436452905254a1958150816571a37192714351a2517251425132514051a0315031215097a893a891a451a490a4a15471835183a94375a154a153815081a3714351a941503193a891a451a487a37183518354a15381a371a94191a8 box17503_13_gram2337_run8_eq (run_from_eq row17503Orientation.signs 8 51 0x943232914251923143903290934091302130431093a890a84098429684a591a451a4329492a342a3a293a9436452905254a1958150816571a37192714351a2517251425132514051a0315031215097a893a891a451a490a4a15471835183a94375a154a153815081a3714351a941503193a891a451a4 box17503_13_gram2337_run16_eq (run_from_eq row17503Orientation.signs 8 43 0x943232914251923143903290934091302130431093a890a84098429684a591a451a4329492a342a3a293a9436452905254a1958150816571a37192714351a2517251425132514051a0315031215097a893a891a451a490a4a15471835183a94375a154a15381 box17503_13_gram2337_run24_eq (run_from_eq row17503Orientation.signs 8 35 0x943232914251923143903290934091302130431093a890a84098429684a591a451a4329492a342a3a293a9436452905254a1958150816571a37192714351a2517251425132514051a0315031215097a893a891a451a4 box17503_13_gram2337_run32_eq (run_from_eq row17503Orientation.signs 8 27 0x943232914251923143903290934091302130431093a890a84098429684a591a451a4329492a342a3a293a9436452905254a1958150816571a37192714351a251725142513251 box17503_13_gram2337_run40_eq (run_from_eq row17503Orientation.signs 8 19 0x943232914251923143903290934091302130431093a890a84098429684a591a451a4329492a342a3a293a9436452905254a195815081 box17503_13_gram2337_run48_eq (run_from_eq row17503Orientation.signs 8 11 0x943232914251923143903290934091302130431093a890a84098429684a591a451a4329492a3 box17503_13_gram2337_run56_eq (run_from_eq row17503Orientation.signs 8 3 0x943232914251923143903290934091302130431093a8 box17503_13_gram2337_run64_eq (box17503_13_gram2337_run72_eq)))))))))

def box17503_13_gram2337 : Tree 11 := .close 75 0x943232914251923143903290934091302130431093a890a84098429684a591a451a4329492a342a3a293a9436452905254a1958150816571a37192714351a2517251425132514051a0315031215097a893a891a451a490a4a15471835183a94375a154a153815081a3714351a941503193a891a451a487a37183518354a15381a371a94191a891a451a487a3718387a154a1a941a341
private theorem box17503_13_gram2337_checked : box17503_13_gram2337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2329_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2337_run (by decide +kernel)

def box17503_13_gram2329 : Tree 11 := .split 28 0x91a451a49183518354a193815381a94191a451a49183518354a193815381a94191a451a487a39183518354a193815381a310918343818031 1 10 (187858038704699) box17503_13_gram2330 box17503_13_gram2337
private theorem box17503_13_gram2329_checked : box17503_13_gram2329.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2328_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2329_run box17503_13_gram2329_left_eq box17503_13_gram2329_right_eq box17503_13_gram2330_checked box17503_13_gram2337_checked

private def box17503_13_gram2338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2328_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_13_gram2338_run0 : Option (Grid 11) := box17503_13_gram2338_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2338_run0_eq : (box17503_13_gram2328_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_13_gram2338_run0 := by decide +kernel

private theorem box17503_13_gram2338_run : box17503_13_gram2328_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_13_gram2338_run0 :=
  box17503_13_gram2338_run0_eq

def box17503_13_gram2338 : Tree 11 := .close 1 0x8051
private theorem box17503_13_gram2338_checked : box17503_13_gram2338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2328_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2338_run (by decide +kernel)

def box17503_13_gram2328 : Tree 11 := .split 9 0x84a551a454a151a454a151a4518395a853a8 1 8 (176191523173517) box17503_13_gram2329 box17503_13_gram2338
private theorem box17503_13_gram2328_checked : box17503_13_gram2328.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2316_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2328_run box17503_13_gram2328_left_eq box17503_13_gram2328_right_eq box17503_13_gram2329_checked box17503_13_gram2338_checked

def box17503_13_gram2316 : Tree 11 := .split 4 0x87a140a1a041a031 8 10 (-26946558760065) box17503_13_gram2317 box17503_13_gram2328
theorem box17503_13_gram2316_checked : box17503_13_gram2316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2236_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2316_run box17503_13_gram2316_left_eq box17503_13_gram2316_right_eq box17503_13_gram2317_checked box17503_13_gram2328_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
