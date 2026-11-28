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
private def box17503_12_gram1968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1948_right.bind (run row17503Orientation.signs 8 0x53a85198a31091a891a487a1a981a08184318031))).map Grid.toRows)
private def box17503_12_gram1968_run0 : Option (Grid 11) := box17503_12_gram1968_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1968_run0_eq : (box17503_12_gram1948_right.bind (run row17503Orientation.signs 8 0x53a85198a31091a891a487a1a981a08184318031)) = box17503_12_gram1968_run0 := by decide +kernel

private def box17503_12_gram1968_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1968_run0.bind (run row17503Orientation.signs 2 0x53a85198))).map Grid.toRows)
private def box17503_12_gram1968_run8 : Option (Grid 11) := box17503_12_gram1968_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1968_run8_eq : (box17503_12_gram1968_run0.bind (run row17503Orientation.signs 2 0x53a85198)) = box17503_12_gram1968_run8 := by decide +kernel

private theorem box17503_12_gram1968_run : box17503_12_gram1948_right.bind (run row17503Orientation.signs 10 0x53a85198a31091a891a487a1a981a08184318031) = box17503_12_gram1968_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x53a85198a31091a891a487a1a981a08184318031 box17503_12_gram1968_run0_eq (box17503_12_gram1968_run8_eq)

private def box17503_12_gram1968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1968_run8 0 0 1 10 (162524551325042) false).map Grid.toRows)
private def box17503_12_gram1968_left : Option (Grid 11) := box17503_12_gram1968_leftRows.map Grid.ofRows
private theorem box17503_12_gram1968_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1968_run8 0 0 1 10 (162524551325042) false = box17503_12_gram1968_left := by decide +kernel

private def box17503_12_gram1968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1968_run8 0 0 1 10 (162524551325042) true).map Grid.toRows)
private def box17503_12_gram1968_right : Option (Grid 11) := box17503_12_gram1968_rightRows.map Grid.ofRows
private theorem box17503_12_gram1968_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1968_run8 0 0 1 10 (162524551325042) true = box17503_12_gram1968_right := by decide +kernel

private def box17503_12_gram1969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1968_left.bind (run row17503Orientation.signs 8 0x91a451a4954354a150a1438193a851a484a140a1a941a031))).map Grid.toRows)
private def box17503_12_gram1969_run0 : Option (Grid 11) := box17503_12_gram1969_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1969_run0_eq : (box17503_12_gram1968_left.bind (run row17503Orientation.signs 8 0x91a451a4954354a150a1438193a851a484a140a1a941a031)) = box17503_12_gram1969_run0 := by decide +kernel

private def box17503_12_gram1969_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1969_run0.bind (run row17503Orientation.signs 4 0x91a451a4954354a1))).map Grid.toRows)
private def box17503_12_gram1969_run8 : Option (Grid 11) := box17503_12_gram1969_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1969_run8_eq : (box17503_12_gram1969_run0.bind (run row17503Orientation.signs 4 0x91a451a4954354a1)) = box17503_12_gram1969_run8 := by decide +kernel

private theorem box17503_12_gram1969_run : box17503_12_gram1968_left.bind (run row17503Orientation.signs 12 0x91a451a4954354a150a1438193a851a484a140a1a941a031) = box17503_12_gram1969_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x91a451a4954354a150a1438193a851a484a140a1a941a031 box17503_12_gram1969_run0_eq (box17503_12_gram1969_run8_eq)

private def box17503_12_gram1969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1969_run8 0 0 8 10 (-63107408756384) false).map Grid.toRows)
private def box17503_12_gram1969_left : Option (Grid 11) := box17503_12_gram1969_leftRows.map Grid.ofRows
private theorem box17503_12_gram1969_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1969_run8 0 0 8 10 (-63107408756384) false = box17503_12_gram1969_left := by decide +kernel

private def box17503_12_gram1969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1969_run8 0 0 8 10 (-63107408756384) true).map Grid.toRows)
private def box17503_12_gram1969_right : Option (Grid 11) := box17503_12_gram1969_rightRows.map Grid.ofRows
private theorem box17503_12_gram1969_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1969_run8 0 0 8 10 (-63107408756384) true = box17503_12_gram1969_right := by decide +kernel

private def box17503_12_gram1970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1969_left.bind (run row17503Orientation.signs 8 0x50929052504254a192a1a2514251a24190312130321093a832a8429692a16451a2516521213032a882a58295619492a36571a251a9412150321064a995a893a891a451a475a154a1a9412150a31091a861a851a850a8a081))).map Grid.toRows)
private def box17503_12_gram1970_run0 : Option (Grid 11) := box17503_12_gram1970_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1970_run0_eq : (box17503_12_gram1969_left.bind (run row17503Orientation.signs 8 0x50929052504254a192a1a2514251a24190312130321093a832a8429692a16451a2516521213032a882a58295619492a36571a251a9412150321064a995a893a891a451a475a154a1a9412150a31091a861a851a850a8a081)) = box17503_12_gram1970_run0 := by decide +kernel

private def box17503_12_gram1970_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1970_run0.bind (run row17503Orientation.signs 8 0x50929052504254a192a1a2514251a24190312130321093a832a8429692a16451a2516521213032a882a58295619492a36571a251a9412150321064a995a893a891a451a475a154a1))).map Grid.toRows)
private def box17503_12_gram1970_run8 : Option (Grid 11) := box17503_12_gram1970_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1970_run8_eq : (box17503_12_gram1970_run0.bind (run row17503Orientation.signs 8 0x50929052504254a192a1a2514251a24190312130321093a832a8429692a16451a2516521213032a882a58295619492a36571a251a9412150321064a995a893a891a451a475a154a1)) = box17503_12_gram1970_run8 := by decide +kernel

private def box17503_12_gram1970_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1970_run8.bind (run row17503Orientation.signs 8 0x50929052504254a192a1a2514251a24190312130321093a832a8429692a16451a2516521213032a882a58295619492a36571a251a9412150))).map Grid.toRows)
private def box17503_12_gram1970_run16 : Option (Grid 11) := box17503_12_gram1970_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1970_run16_eq : (box17503_12_gram1970_run8.bind (run row17503Orientation.signs 8 0x50929052504254a192a1a2514251a24190312130321093a832a8429692a16451a2516521213032a882a58295619492a36571a251a9412150)) = box17503_12_gram1970_run16 := by decide +kernel

private def box17503_12_gram1970_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1970_run16.bind (run row17503Orientation.signs 8 0x50929052504254a192a1a2514251a24190312130321093a832a8429692a16451a2516521213032a8))).map Grid.toRows)
private def box17503_12_gram1970_run24 : Option (Grid 11) := box17503_12_gram1970_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1970_run24_eq : (box17503_12_gram1970_run16.bind (run row17503Orientation.signs 8 0x50929052504254a192a1a2514251a24190312130321093a832a8429692a16451a2516521213032a8)) = box17503_12_gram1970_run24 := by decide +kernel

private def box17503_12_gram1970_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1970_run24.bind (run row17503Orientation.signs 8 0x50929052504254a192a1a2514251a24190312130321093a8))).map Grid.toRows)
private def box17503_12_gram1970_run32 : Option (Grid 11) := box17503_12_gram1970_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1970_run32_eq : (box17503_12_gram1970_run24.bind (run row17503Orientation.signs 8 0x50929052504254a192a1a2514251a24190312130321093a8)) = box17503_12_gram1970_run32 := by decide +kernel

private def box17503_12_gram1970_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1970_run32.bind (run row17503Orientation.signs 4 0x50929052504254a1))).map Grid.toRows)
private def box17503_12_gram1970_run40 : Option (Grid 11) := box17503_12_gram1970_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1970_run40_eq : (box17503_12_gram1970_run32.bind (run row17503Orientation.signs 4 0x50929052504254a1)) = box17503_12_gram1970_run40 := by decide +kernel

private theorem box17503_12_gram1970_run : box17503_12_gram1969_left.bind (run row17503Orientation.signs 44 0x50929052504254a192a1a2514251a24190312130321093a832a8429692a16451a2516521213032a882a58295619492a36571a251a9412150321064a995a893a891a451a475a154a1a9412150a31091a861a851a850a8a081) = box17503_12_gram1970_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x50929052504254a192a1a2514251a24190312130321093a832a8429692a16451a2516521213032a882a58295619492a36571a251a9412150321064a995a893a891a451a475a154a1a9412150a31091a861a851a850a8a081 box17503_12_gram1970_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x50929052504254a192a1a2514251a24190312130321093a832a8429692a16451a2516521213032a882a58295619492a36571a251a9412150321064a995a893a891a451a475a154a1 box17503_12_gram1970_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x50929052504254a192a1a2514251a24190312130321093a832a8429692a16451a2516521213032a882a58295619492a36571a251a9412150 box17503_12_gram1970_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x50929052504254a192a1a2514251a24190312130321093a832a8429692a16451a2516521213032a8 box17503_12_gram1970_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x50929052504254a192a1a2514251a24190312130321093a8 box17503_12_gram1970_run32_eq (box17503_12_gram1970_run40_eq)))))

def box17503_12_gram1970 : Tree 11 := .close 44 0x50929052504254a192a1a2514251a24190312130321093a832a8429692a16451a2516521213032a882a58295619492a36571a251a9412150321064a995a893a891a451a475a154a1a9412150a31091a861a851a850a8a081
private theorem box17503_12_gram1970_checked : box17503_12_gram1970.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1969_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1970_run (by decide +kernel)

private def box17503_12_gram1971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1969_right.bind (run row17503Orientation.signs 3 0x51a454a151a8))).map Grid.toRows)
private def box17503_12_gram1971_run0 : Option (Grid 11) := box17503_12_gram1971_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1971_run0_eq : (box17503_12_gram1969_right.bind (run row17503Orientation.signs 3 0x51a454a151a8)) = box17503_12_gram1971_run0 := by decide +kernel

private theorem box17503_12_gram1971_run : box17503_12_gram1969_right.bind (run row17503Orientation.signs 3 0x51a454a151a8) = box17503_12_gram1971_run0 :=
  box17503_12_gram1971_run0_eq

private def box17503_12_gram1971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1971_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1971_left : Option (Grid 11) := box17503_12_gram1971_leftRows.map Grid.ofRows
private theorem box17503_12_gram1971_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1971_run0 0 0 1 8 (187740317091245) false = box17503_12_gram1971_left := by decide +kernel

private def box17503_12_gram1971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1971_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1971_right : Option (Grid 11) := box17503_12_gram1971_rightRows.map Grid.ofRows
private theorem box17503_12_gram1971_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1971_run0 0 0 1 8 (187740317091245) true = box17503_12_gram1971_right := by decide +kernel

private def box17503_12_gram1972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1971_left.bind (run row17503Orientation.signs 8 0x438193a884a582959285a94354a1438195a893a884a582a551a4a94354a14351a251215093a853a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram1972_run0 : Option (Grid 11) := box17503_12_gram1972_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1972_run0_eq : (box17503_12_gram1971_left.bind (run row17503Orientation.signs 8 0x438193a884a582959285a94354a1438195a893a884a582a551a4a94354a14351a251215093a853a851a850a884a1a381a0818031)) = box17503_12_gram1972_run0 := by decide +kernel

private def box17503_12_gram1972_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1972_run0.bind (run row17503Orientation.signs 8 0x438193a884a582959285a94354a1438195a893a884a582a551a4a94354a14351a2512150))).map Grid.toRows)
private def box17503_12_gram1972_run8 : Option (Grid 11) := box17503_12_gram1972_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1972_run8_eq : (box17503_12_gram1972_run0.bind (run row17503Orientation.signs 8 0x438193a884a582959285a94354a1438195a893a884a582a551a4a94354a14351a2512150)) = box17503_12_gram1972_run8 := by decide +kernel

private def box17503_12_gram1972_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1972_run8.bind (run row17503Orientation.signs 8 0x438193a884a582959285a94354a1438195a893a8))).map Grid.toRows)
private def box17503_12_gram1972_run16 : Option (Grid 11) := box17503_12_gram1972_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1972_run16_eq : (box17503_12_gram1972_run8.bind (run row17503Orientation.signs 8 0x438193a884a582959285a94354a1438195a893a8)) = box17503_12_gram1972_run16 := by decide +kernel

private def box17503_12_gram1972_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1972_run16.bind (run row17503Orientation.signs 2 0x438193a8))).map Grid.toRows)
private def box17503_12_gram1972_run24 : Option (Grid 11) := box17503_12_gram1972_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1972_run24_eq : (box17503_12_gram1972_run16.bind (run row17503Orientation.signs 2 0x438193a8)) = box17503_12_gram1972_run24 := by decide +kernel

private theorem box17503_12_gram1972_run : box17503_12_gram1971_left.bind (run row17503Orientation.signs 26 0x438193a884a582959285a94354a1438195a893a884a582a551a4a94354a14351a251215093a853a851a850a884a1a381a0818031) = box17503_12_gram1972_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x438193a884a582959285a94354a1438195a893a884a582a551a4a94354a14351a251215093a853a851a850a884a1a381a0818031 box17503_12_gram1972_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x438193a884a582959285a94354a1438195a893a884a582a551a4a94354a14351a2512150 box17503_12_gram1972_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x438193a884a582959285a94354a1438195a893a8 box17503_12_gram1972_run16_eq (box17503_12_gram1972_run24_eq)))

private def box17503_12_gram1972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1972_run24 0 0 8 10 (-56893837345843) false).map Grid.toRows)
private def box17503_12_gram1972_left : Option (Grid 11) := box17503_12_gram1972_leftRows.map Grid.ofRows
private theorem box17503_12_gram1972_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1972_run24 0 0 8 10 (-56893837345843) false = box17503_12_gram1972_left := by decide +kernel

private def box17503_12_gram1972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1972_run24 0 0 8 10 (-56893837345843) true).map Grid.toRows)
private def box17503_12_gram1972_right : Option (Grid 11) := box17503_12_gram1972_rightRows.map Grid.ofRows
private theorem box17503_12_gram1972_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1972_run24 0 0 8 10 (-56893837345843) true = box17503_12_gram1972_right := by decide +kernel

private def box17503_12_gram1973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1972_left.bind (run row17503Orientation.signs 8 0x312021a9a29882a591a43294a943a25142512130321093a892a832a8429682a5829592a34351a251215064a995a853a851a850a8a943a381a081))).map Grid.toRows)
private def box17503_12_gram1973_run0 : Option (Grid 11) := box17503_12_gram1973_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1973_run0_eq : (box17503_12_gram1972_left.bind (run row17503Orientation.signs 8 0x312021a9a29882a591a43294a943a25142512130321093a892a832a8429682a5829592a34351a251215064a995a853a851a850a8a943a381a081)) = box17503_12_gram1973_run0 := by decide +kernel

private def box17503_12_gram1973_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1973_run0.bind (run row17503Orientation.signs 8 0x312021a9a29882a591a43294a943a25142512130321093a892a832a8429682a5829592a34351a2512150))).map Grid.toRows)
private def box17503_12_gram1973_run8 : Option (Grid 11) := box17503_12_gram1973_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1973_run8_eq : (box17503_12_gram1973_run0.bind (run row17503Orientation.signs 8 0x312021a9a29882a591a43294a943a25142512130321093a892a832a8429682a5829592a34351a2512150)) = box17503_12_gram1973_run8 := by decide +kernel

private def box17503_12_gram1973_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1973_run8.bind (run row17503Orientation.signs 8 0x312021a9a29882a591a43294a943a25142512130321093a892a8))).map Grid.toRows)
private def box17503_12_gram1973_run16 : Option (Grid 11) := box17503_12_gram1973_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1973_run16_eq : (box17503_12_gram1973_run8.bind (run row17503Orientation.signs 8 0x312021a9a29882a591a43294a943a25142512130321093a892a8)) = box17503_12_gram1973_run16 := by decide +kernel

private def box17503_12_gram1973_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1973_run16.bind (run row17503Orientation.signs 5 0x312021a9a29882a591a4))).map Grid.toRows)
private def box17503_12_gram1973_run24 : Option (Grid 11) := box17503_12_gram1973_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1973_run24_eq : (box17503_12_gram1973_run16.bind (run row17503Orientation.signs 5 0x312021a9a29882a591a4)) = box17503_12_gram1973_run24 := by decide +kernel

private theorem box17503_12_gram1973_run : box17503_12_gram1972_left.bind (run row17503Orientation.signs 29 0x312021a9a29882a591a43294a943a25142512130321093a892a832a8429682a5829592a34351a251215064a995a853a851a850a8a943a381a081) = box17503_12_gram1973_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x312021a9a29882a591a43294a943a25142512130321093a892a832a8429682a5829592a34351a251215064a995a853a851a850a8a943a381a081 box17503_12_gram1973_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x312021a9a29882a591a43294a943a25142512130321093a892a832a8429682a5829592a34351a2512150 box17503_12_gram1973_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x312021a9a29882a591a43294a943a25142512130321093a892a8 box17503_12_gram1973_run16_eq (box17503_12_gram1973_run24_eq)))

def box17503_12_gram1973 : Tree 11 := .close 29 0x312021a9a29882a591a43294a943a25142512130321093a892a832a8429682a5829592a34351a251215064a995a853a851a850a8a943a381a081
private theorem box17503_12_gram1973_checked : box17503_12_gram1973.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1972_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1973_run (by decide +kernel)

private def box17503_12_gram1974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1972_right.bind (run row17503Orientation.signs 8 0x605464926092509264529052605292a1a2514251a941903165215021918021306120321093a832a865985098429682a58295a28591a46194a9439052605254a192a14351a251903191802130321064a995a832a86598509886a7a69782a5829591a451a4a943905254a140a14351a25190315031215097a895a893a853a892a851a850a882a5a28587a3a083a943a381))).map Grid.toRows)
private def box17503_12_gram1974_run0 : Option (Grid 11) := box17503_12_gram1974_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1974_run0_eq : (box17503_12_gram1972_right.bind (run row17503Orientation.signs 8 0x605464926092509264529052605292a1a2514251a941903165215021918021306120321093a832a865985098429682a58295a28591a46194a9439052605254a192a14351a251903191802130321064a995a832a86598509886a7a69782a5829591a451a4a943905254a140a14351a25190315031215097a895a893a853a892a851a850a882a5a28587a3a083a943a381)) = box17503_12_gram1974_run0 := by decide +kernel

private def box17503_12_gram1974_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1974_run0.bind (run row17503Orientation.signs 8 0x605464926092509264529052605292a1a2514251a941903165215021918021306120321093a832a865985098429682a58295a28591a46194a9439052605254a192a14351a251903191802130321064a995a832a86598509886a7a69782a5829591a451a4a943905254a140a14351a25190315031215097a895a893a853a892a8))).map Grid.toRows)
private def box17503_12_gram1974_run8 : Option (Grid 11) := box17503_12_gram1974_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1974_run8_eq : (box17503_12_gram1974_run0.bind (run row17503Orientation.signs 8 0x605464926092509264529052605292a1a2514251a941903165215021918021306120321093a832a865985098429682a58295a28591a46194a9439052605254a192a14351a251903191802130321064a995a832a86598509886a7a69782a5829591a451a4a943905254a140a14351a25190315031215097a895a893a853a892a8)) = box17503_12_gram1974_run8 := by decide +kernel

private def box17503_12_gram1974_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1974_run8.bind (run row17503Orientation.signs 8 0x605464926092509264529052605292a1a2514251a941903165215021918021306120321093a832a865985098429682a58295a28591a46194a9439052605254a192a14351a251903191802130321064a995a832a86598509886a7a69782a5829591a451a4a943905254a140a14351a251))).map Grid.toRows)
private def box17503_12_gram1974_run16 : Option (Grid 11) := box17503_12_gram1974_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1974_run16_eq : (box17503_12_gram1974_run8.bind (run row17503Orientation.signs 8 0x605464926092509264529052605292a1a2514251a941903165215021918021306120321093a832a865985098429682a58295a28591a46194a9439052605254a192a14351a251903191802130321064a995a832a86598509886a7a69782a5829591a451a4a943905254a140a14351a251)) = box17503_12_gram1974_run16 := by decide +kernel

private def box17503_12_gram1974_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1974_run16.bind (run row17503Orientation.signs 8 0x605464926092509264529052605292a1a2514251a941903165215021918021306120321093a832a865985098429682a58295a28591a46194a9439052605254a192a14351a251903191802130321064a995a832a86598509886a7a69782a58295))).map Grid.toRows)
private def box17503_12_gram1974_run24 : Option (Grid 11) := box17503_12_gram1974_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1974_run24_eq : (box17503_12_gram1974_run16.bind (run row17503Orientation.signs 8 0x605464926092509264529052605292a1a2514251a941903165215021918021306120321093a832a865985098429682a58295a28591a46194a9439052605254a192a14351a251903191802130321064a995a832a86598509886a7a69782a58295)) = box17503_12_gram1974_run24 := by decide +kernel

private def box17503_12_gram1974_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1974_run24.bind (run row17503Orientation.signs 8 0x605464926092509264529052605292a1a2514251a941903165215021918021306120321093a832a865985098429682a58295a28591a46194a9439052605254a192a14351a251903191802130321064a9))).map Grid.toRows)
private def box17503_12_gram1974_run32 : Option (Grid 11) := box17503_12_gram1974_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1974_run32_eq : (box17503_12_gram1974_run24.bind (run row17503Orientation.signs 8 0x605464926092509264529052605292a1a2514251a941903165215021918021306120321093a832a865985098429682a58295a28591a46194a9439052605254a192a14351a251903191802130321064a9)) = box17503_12_gram1974_run32 := by decide +kernel

private def box17503_12_gram1974_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1974_run32.bind (run row17503Orientation.signs 8 0x605464926092509264529052605292a1a2514251a941903165215021918021306120321093a832a865985098429682a58295a28591a46194a9439052605254a1))).map Grid.toRows)
private def box17503_12_gram1974_run40 : Option (Grid 11) := box17503_12_gram1974_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1974_run40_eq : (box17503_12_gram1974_run32.bind (run row17503Orientation.signs 8 0x605464926092509264529052605292a1a2514251a941903165215021918021306120321093a832a865985098429682a58295a28591a46194a9439052605254a1)) = box17503_12_gram1974_run40 := by decide +kernel

private def box17503_12_gram1974_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1974_run40.bind (run row17503Orientation.signs 8 0x605464926092509264529052605292a1a2514251a941903165215021918021306120321093a832a865985098429682a5))).map Grid.toRows)
private def box17503_12_gram1974_run48 : Option (Grid 11) := box17503_12_gram1974_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1974_run48_eq : (box17503_12_gram1974_run40.bind (run row17503Orientation.signs 8 0x605464926092509264529052605292a1a2514251a941903165215021918021306120321093a832a865985098429682a5)) = box17503_12_gram1974_run48 := by decide +kernel

private def box17503_12_gram1974_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1974_run48.bind (run row17503Orientation.signs 8 0x605464926092509264529052605292a1a2514251a94190316521502191802130))).map Grid.toRows)
private def box17503_12_gram1974_run56 : Option (Grid 11) := box17503_12_gram1974_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1974_run56_eq : (box17503_12_gram1974_run48.bind (run row17503Orientation.signs 8 0x605464926092509264529052605292a1a2514251a94190316521502191802130)) = box17503_12_gram1974_run56 := by decide +kernel

private def box17503_12_gram1974_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1974_run56.bind (run row17503Orientation.signs 8 0x605464926092509264529052605292a1))).map Grid.toRows)
private def box17503_12_gram1974_run64 : Option (Grid 11) := box17503_12_gram1974_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1974_run64_eq : (box17503_12_gram1974_run56.bind (run row17503Orientation.signs 8 0x605464926092509264529052605292a1)) = box17503_12_gram1974_run64 := by decide +kernel

private theorem box17503_12_gram1974_run : box17503_12_gram1972_right.bind (run row17503Orientation.signs 72 0x605464926092509264529052605292a1a2514251a941903165215021918021306120321093a832a865985098429682a58295a28591a46194a9439052605254a192a14351a251903191802130321064a995a832a86598509886a7a69782a5829591a451a4a943905254a140a14351a25190315031215097a895a893a853a892a851a850a882a5a28587a3a083a943a381) = box17503_12_gram1974_run64 :=
  run_from_eq row17503Orientation.signs 8 64 0x605464926092509264529052605292a1a2514251a941903165215021918021306120321093a832a865985098429682a58295a28591a46194a9439052605254a192a14351a251903191802130321064a995a832a86598509886a7a69782a5829591a451a4a943905254a140a14351a25190315031215097a895a893a853a892a851a850a882a5a28587a3a083a943a381 box17503_12_gram1974_run0_eq (run_from_eq row17503Orientation.signs 8 56 0x605464926092509264529052605292a1a2514251a941903165215021918021306120321093a832a865985098429682a58295a28591a46194a9439052605254a192a14351a251903191802130321064a995a832a86598509886a7a69782a5829591a451a4a943905254a140a14351a25190315031215097a895a893a853a892a8 box17503_12_gram1974_run8_eq (run_from_eq row17503Orientation.signs 8 48 0x605464926092509264529052605292a1a2514251a941903165215021918021306120321093a832a865985098429682a58295a28591a46194a9439052605254a192a14351a251903191802130321064a995a832a86598509886a7a69782a5829591a451a4a943905254a140a14351a251 box17503_12_gram1974_run16_eq (run_from_eq row17503Orientation.signs 8 40 0x605464926092509264529052605292a1a2514251a941903165215021918021306120321093a832a865985098429682a58295a28591a46194a9439052605254a192a14351a251903191802130321064a995a832a86598509886a7a69782a58295 box17503_12_gram1974_run24_eq (run_from_eq row17503Orientation.signs 8 32 0x605464926092509264529052605292a1a2514251a941903165215021918021306120321093a832a865985098429682a58295a28591a46194a9439052605254a192a14351a251903191802130321064a9 box17503_12_gram1974_run32_eq (run_from_eq row17503Orientation.signs 8 24 0x605464926092509264529052605292a1a2514251a941903165215021918021306120321093a832a865985098429682a58295a28591a46194a9439052605254a1 box17503_12_gram1974_run40_eq (run_from_eq row17503Orientation.signs 8 16 0x605464926092509264529052605292a1a2514251a941903165215021918021306120321093a832a865985098429682a5 box17503_12_gram1974_run48_eq (run_from_eq row17503Orientation.signs 8 8 0x605464926092509264529052605292a1a2514251a94190316521502191802130 box17503_12_gram1974_run56_eq (box17503_12_gram1974_run64_eq))))))))

def box17503_12_gram1974 : Tree 11 := .close 72 0x605464926092509264529052605292a1a2514251a941903165215021918021306120321093a832a865985098429682a58295a28591a46194a9439052605254a192a14351a251903191802130321064a995a832a86598509886a7a69782a5829591a451a4a943905254a140a14351a25190315031215097a895a893a853a892a851a850a882a5a28587a3a083a943a381
private theorem box17503_12_gram1974_checked : box17503_12_gram1974.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1972_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1974_run (by decide +kernel)

def box17503_12_gram1972 : Tree 11 := .split 26 0x438193a884a582959285a94354a1438195a893a884a582a551a4a94354a14351a251215093a853a851a850a884a1a381a0818031 8 10 (-56893837345843) box17503_12_gram1973 box17503_12_gram1974
private theorem box17503_12_gram1972_checked : box17503_12_gram1972.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1971_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1972_run box17503_12_gram1972_left_eq box17503_12_gram1972_right_eq box17503_12_gram1973_checked box17503_12_gram1974_checked

private def box17503_12_gram1975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1971_right.bind (run row17503Orientation.signs 8 0x2054429350929052925142514051903150212130321032a995a893a891a451a492a3a94354a14351a2512150a31093a853a891a851a850a8a943a3814381a08184318031))).map Grid.toRows)
private def box17503_12_gram1975_run0 : Option (Grid 11) := box17503_12_gram1975_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1975_run0_eq : (box17503_12_gram1971_right.bind (run row17503Orientation.signs 8 0x2054429350929052925142514051903150212130321032a995a893a891a451a492a3a94354a14351a2512150a31093a853a891a851a850a8a943a3814381a08184318031)) = box17503_12_gram1975_run0 := by decide +kernel

private def box17503_12_gram1975_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1975_run0.bind (run row17503Orientation.signs 8 0x2054429350929052925142514051903150212130321032a995a893a891a451a492a3a94354a14351a2512150a31093a853a891a8))).map Grid.toRows)
private def box17503_12_gram1975_run8 : Option (Grid 11) := box17503_12_gram1975_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1975_run8_eq : (box17503_12_gram1975_run0.bind (run row17503Orientation.signs 8 0x2054429350929052925142514051903150212130321032a995a893a891a451a492a3a94354a14351a2512150a31093a853a891a8)) = box17503_12_gram1975_run8 := by decide +kernel

private def box17503_12_gram1975_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1975_run8.bind (run row17503Orientation.signs 8 0x2054429350929052925142514051903150212130321032a995a893a891a451a492a3a943))).map Grid.toRows)
private def box17503_12_gram1975_run16 : Option (Grid 11) := box17503_12_gram1975_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1975_run16_eq : (box17503_12_gram1975_run8.bind (run row17503Orientation.signs 8 0x2054429350929052925142514051903150212130321032a995a893a891a451a492a3a943)) = box17503_12_gram1975_run16 := by decide +kernel

private def box17503_12_gram1975_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1975_run16.bind (run row17503Orientation.signs 8 0x2054429350929052925142514051903150212130))).map Grid.toRows)
private def box17503_12_gram1975_run24 : Option (Grid 11) := box17503_12_gram1975_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1975_run24_eq : (box17503_12_gram1975_run16.bind (run row17503Orientation.signs 8 0x2054429350929052925142514051903150212130)) = box17503_12_gram1975_run24 := by decide +kernel

private def box17503_12_gram1975_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1975_run24.bind (run row17503Orientation.signs 2 0x20544293))).map Grid.toRows)
private def box17503_12_gram1975_run32 : Option (Grid 11) := box17503_12_gram1975_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1975_run32_eq : (box17503_12_gram1975_run24.bind (run row17503Orientation.signs 2 0x20544293)) = box17503_12_gram1975_run32 := by decide +kernel

private theorem box17503_12_gram1975_run : box17503_12_gram1971_right.bind (run row17503Orientation.signs 34 0x2054429350929052925142514051903150212130321032a995a893a891a451a492a3a94354a14351a2512150a31093a853a891a851a850a8a943a3814381a08184318031) = box17503_12_gram1975_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x2054429350929052925142514051903150212130321032a995a893a891a451a492a3a94354a14351a2512150a31093a853a891a851a850a8a943a3814381a08184318031 box17503_12_gram1975_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x2054429350929052925142514051903150212130321032a995a893a891a451a492a3a94354a14351a2512150a31093a853a891a8 box17503_12_gram1975_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x2054429350929052925142514051903150212130321032a995a893a891a451a492a3a943 box17503_12_gram1975_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x2054429350929052925142514051903150212130 box17503_12_gram1975_run24_eq (box17503_12_gram1975_run32_eq))))

def box17503_12_gram1975 : Tree 11 := .close 34 0x2054429350929052925142514051903150212130321032a995a893a891a451a492a3a94354a14351a2512150a31093a853a891a851a850a8a943a3814381a08184318031
private theorem box17503_12_gram1975_checked : box17503_12_gram1975.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1971_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1975_run (by decide +kernel)

def box17503_12_gram1971 : Tree 11 := .split 3 0x51a454a151a8 1 8 (187740317091245) box17503_12_gram1972 box17503_12_gram1975
private theorem box17503_12_gram1971_checked : box17503_12_gram1971.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1969_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1971_run box17503_12_gram1971_left_eq box17503_12_gram1971_right_eq box17503_12_gram1972_checked box17503_12_gram1975_checked

def box17503_12_gram1969 : Tree 11 := .split 12 0x91a451a4954354a150a1438193a851a484a140a1a941a031 8 10 (-63107408756384) box17503_12_gram1970 box17503_12_gram1971
private theorem box17503_12_gram1969_checked : box17503_12_gram1969.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1968_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1969_run box17503_12_gram1969_left_eq box17503_12_gram1969_right_eq box17503_12_gram1970_checked box17503_12_gram1971_checked

private def box17503_12_gram1976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1968_right.bind (run row17503Orientation.signs 8 0x3210325421544293924342513240213032a84296829592434351a25182514251215064a995a893a8429692a354a1a251a941503164a993a853a8519891a451a495a354a1a941a31093a891a891a451a440a1a081a941a031))).map Grid.toRows)
private def box17503_12_gram1976_run0 : Option (Grid 11) := box17503_12_gram1976_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1976_run0_eq : (box17503_12_gram1968_right.bind (run row17503Orientation.signs 8 0x3210325421544293924342513240213032a84296829592434351a25182514251215064a995a893a8429692a354a1a251a941503164a993a853a8519891a451a495a354a1a941a31093a891a891a451a440a1a081a941a031)) = box17503_12_gram1976_run0 := by decide +kernel

private def box17503_12_gram1976_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1976_run0.bind (run row17503Orientation.signs 8 0x3210325421544293924342513240213032a84296829592434351a25182514251215064a995a893a8429692a354a1a251a941503164a993a853a8519891a451a495a354a1a941a310))).map Grid.toRows)
private def box17503_12_gram1976_run8 : Option (Grid 11) := box17503_12_gram1976_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1976_run8_eq : (box17503_12_gram1976_run0.bind (run row17503Orientation.signs 8 0x3210325421544293924342513240213032a84296829592434351a25182514251215064a995a893a8429692a354a1a251a941503164a993a853a8519891a451a495a354a1a941a310)) = box17503_12_gram1976_run8 := by decide +kernel

private def box17503_12_gram1976_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1976_run8.bind (run row17503Orientation.signs 8 0x3210325421544293924342513240213032a84296829592434351a25182514251215064a995a893a8429692a354a1a251a941503164a993a8))).map Grid.toRows)
private def box17503_12_gram1976_run16 : Option (Grid 11) := box17503_12_gram1976_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1976_run16_eq : (box17503_12_gram1976_run8.bind (run row17503Orientation.signs 8 0x3210325421544293924342513240213032a84296829592434351a25182514251215064a995a893a8429692a354a1a251a941503164a993a8)) = box17503_12_gram1976_run16 := by decide +kernel

private def box17503_12_gram1976_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1976_run16.bind (run row17503Orientation.signs 8 0x3210325421544293924342513240213032a84296829592434351a25182514251215064a995a893a8))).map Grid.toRows)
private def box17503_12_gram1976_run24 : Option (Grid 11) := box17503_12_gram1976_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1976_run24_eq : (box17503_12_gram1976_run16.bind (run row17503Orientation.signs 8 0x3210325421544293924342513240213032a84296829592434351a25182514251215064a995a893a8)) = box17503_12_gram1976_run24 := by decide +kernel

private def box17503_12_gram1976_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1976_run24.bind (run row17503Orientation.signs 8 0x3210325421544293924342513240213032a8429682959243))).map Grid.toRows)
private def box17503_12_gram1976_run32 : Option (Grid 11) := box17503_12_gram1976_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1976_run32_eq : (box17503_12_gram1976_run24.bind (run row17503Orientation.signs 8 0x3210325421544293924342513240213032a8429682959243)) = box17503_12_gram1976_run32 := by decide +kernel

private def box17503_12_gram1976_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1976_run32.bind (run row17503Orientation.signs 4 0x3210325421544293))).map Grid.toRows)
private def box17503_12_gram1976_run40 : Option (Grid 11) := box17503_12_gram1976_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1976_run40_eq : (box17503_12_gram1976_run32.bind (run row17503Orientation.signs 4 0x3210325421544293)) = box17503_12_gram1976_run40 := by decide +kernel

private theorem box17503_12_gram1976_run : box17503_12_gram1968_right.bind (run row17503Orientation.signs 44 0x3210325421544293924342513240213032a84296829592434351a25182514251215064a995a893a8429692a354a1a251a941503164a993a853a8519891a451a495a354a1a941a31093a891a891a451a440a1a081a941a031) = box17503_12_gram1976_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x3210325421544293924342513240213032a84296829592434351a25182514251215064a995a893a8429692a354a1a251a941503164a993a853a8519891a451a495a354a1a941a31093a891a891a451a440a1a081a941a031 box17503_12_gram1976_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x3210325421544293924342513240213032a84296829592434351a25182514251215064a995a893a8429692a354a1a251a941503164a993a853a8519891a451a495a354a1a941a310 box17503_12_gram1976_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x3210325421544293924342513240213032a84296829592434351a25182514251215064a995a893a8429692a354a1a251a941503164a993a8 box17503_12_gram1976_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x3210325421544293924342513240213032a84296829592434351a25182514251215064a995a893a8 box17503_12_gram1976_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x3210325421544293924342513240213032a8429682959243 box17503_12_gram1976_run32_eq (box17503_12_gram1976_run40_eq)))))

def box17503_12_gram1976 : Tree 11 := .close 44 0x3210325421544293924342513240213032a84296829592434351a25182514251215064a995a893a8429692a354a1a251a941503164a993a853a8519891a451a495a354a1a941a31093a891a891a451a440a1a081a941a031
private theorem box17503_12_gram1976_checked : box17503_12_gram1976.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1968_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1976_run (by decide +kernel)

def box17503_12_gram1968 : Tree 11 := .split 10 0x53a85198a31091a891a487a1a981a08184318031 1 10 (162524551325042) box17503_12_gram1969 box17503_12_gram1976
theorem box17503_12_gram1968_checked : box17503_12_gram1968.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1948_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1968_run box17503_12_gram1968_left_eq box17503_12_gram1968_right_eq box17503_12_gram1969_checked box17503_12_gram1976_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
