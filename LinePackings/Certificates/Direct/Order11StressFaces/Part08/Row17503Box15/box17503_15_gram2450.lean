module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_15_gram2450_run : box17503_15_gram2438_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2438_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2438_right

private def box17503_15_gram2450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2438_right 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram2450_left : Option (Grid 11) := box17503_15_gram2450_leftRows.map Grid.ofRows
private theorem box17503_15_gram2450_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2438_right 0 0 1 8 (129488755795221) false = box17503_15_gram2450_left := by decide +kernel

private def box17503_15_gram2450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2438_right 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram2450_right : Option (Grid 11) := box17503_15_gram2450_rightRows.map Grid.ofRows
private theorem box17503_15_gram2450_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2438_right 0 0 1 8 (129488755795221) true = box17503_15_gram2450_right := by decide +kernel

private def box17503_15_gram2451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2450_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a487a3a3818031))).map Grid.toRows)
private def box17503_15_gram2451_run0 : Option (Grid 11) := box17503_15_gram2451_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2451_run0_eq : (box17503_15_gram2450_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a487a3a3818031)) = box17503_15_gram2451_run0 := by decide +kernel

private theorem box17503_15_gram2451_run : box17503_15_gram2450_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a487a3a3818031) = box17503_15_gram2451_run0 :=
  box17503_15_gram2451_run0_eq

private def box17503_15_gram2451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2451_run0 0 0 1 10 (188816934543098) false).map Grid.toRows)
private def box17503_15_gram2451_left : Option (Grid 11) := box17503_15_gram2451_leftRows.map Grid.ofRows
private theorem box17503_15_gram2451_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2451_run0 0 0 1 10 (188816934543098) false = box17503_15_gram2451_left := by decide +kernel

private def box17503_15_gram2451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2451_run0 0 0 1 10 (188816934543098) true).map Grid.toRows)
private def box17503_15_gram2451_right : Option (Grid 11) := box17503_15_gram2451_rightRows.map Grid.ofRows
private theorem box17503_15_gram2451_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2451_run0 0 0 1 10 (188816934543098) true = box17503_15_gram2451_right := by decide +kernel

private def box17503_15_gram2452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2451_left.bind (run row17503Orientation.signs 6 0x91a451a454a1a98191a451a4))).map Grid.toRows)
private def box17503_15_gram2452_run0 : Option (Grid 11) := box17503_15_gram2452_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2452_run0_eq : (box17503_15_gram2451_left.bind (run row17503Orientation.signs 6 0x91a451a454a1a98191a451a4)) = box17503_15_gram2452_run0 := by decide +kernel

private theorem box17503_15_gram2452_run : box17503_15_gram2451_left.bind (run row17503Orientation.signs 6 0x91a451a454a1a98191a451a4) = box17503_15_gram2452_run0 :=
  box17503_15_gram2452_run0_eq

private def box17503_15_gram2452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2452_run0 0 0 8 10 (-66030530111298) false).map Grid.toRows)
private def box17503_15_gram2452_left : Option (Grid 11) := box17503_15_gram2452_leftRows.map Grid.ofRows
private theorem box17503_15_gram2452_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2452_run0 0 0 8 10 (-66030530111298) false = box17503_15_gram2452_left := by decide +kernel

private def box17503_15_gram2452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2452_run0 0 0 8 10 (-66030530111298) true).map Grid.toRows)
private def box17503_15_gram2452_right : Option (Grid 11) := box17503_15_gram2452_rightRows.map Grid.ofRows
private theorem box17503_15_gram2452_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2452_run0 0 0 8 10 (-66030530111298) true = box17503_15_gram2452_right := by decide +kernel

private def box17503_15_gram2453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2452_left.bind (run row17503Orientation.signs 6 0x91a453a887a184a1a981a381))).map Grid.toRows)
private def box17503_15_gram2453_run0 : Option (Grid 11) := box17503_15_gram2453_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2453_run0_eq : (box17503_15_gram2452_left.bind (run row17503Orientation.signs 6 0x91a453a887a184a1a981a381)) = box17503_15_gram2453_run0 := by decide +kernel

private theorem box17503_15_gram2453_run : box17503_15_gram2452_left.bind (run row17503Orientation.signs 6 0x91a453a887a184a1a981a381) = box17503_15_gram2453_run0 :=
  box17503_15_gram2453_run0_eq

private def box17503_15_gram2453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2453_run0 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram2453_left : Option (Grid 11) := box17503_15_gram2453_leftRows.map Grid.ofRows
private theorem box17503_15_gram2453_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2453_run0 0 0 1 8 (117554285930045) false = box17503_15_gram2453_left := by decide +kernel

private def box17503_15_gram2453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2453_run0 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram2453_right : Option (Grid 11) := box17503_15_gram2453_rightRows.map Grid.ofRows
private theorem box17503_15_gram2453_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2453_run0 0 0 1 8 (117554285930045) true = box17503_15_gram2453_right := by decide +kernel

private def box17503_15_gram2454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2453_left.bind (run row17503Orientation.signs 8 0xa14242a021a0a2404296a2859285954382a06480a285605254a193814381408182a0a25051a850a886a784a1a0818031))).map Grid.toRows)
private def box17503_15_gram2454_run0 : Option (Grid 11) := box17503_15_gram2454_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2454_run0_eq : (box17503_15_gram2453_left.bind (run row17503Orientation.signs 8 0xa14242a021a0a2404296a2859285954382a06480a285605254a193814381408182a0a25051a850a886a784a1a0818031)) = box17503_15_gram2454_run0 := by decide +kernel

private def box17503_15_gram2454_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2454_run0.bind (run row17503Orientation.signs 8 0xa14242a021a0a2404296a2859285954382a06480a285605254a1938143814081))).map Grid.toRows)
private def box17503_15_gram2454_run8 : Option (Grid 11) := box17503_15_gram2454_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2454_run8_eq : (box17503_15_gram2454_run0.bind (run row17503Orientation.signs 8 0xa14242a021a0a2404296a2859285954382a06480a285605254a1938143814081)) = box17503_15_gram2454_run8 := by decide +kernel

private def box17503_15_gram2454_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2454_run8.bind (run row17503Orientation.signs 8 0xa14242a021a0a2404296a28592859543))).map Grid.toRows)
private def box17503_15_gram2454_run16 : Option (Grid 11) := box17503_15_gram2454_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2454_run16_eq : (box17503_15_gram2454_run8.bind (run row17503Orientation.signs 8 0xa14242a021a0a2404296a28592859543)) = box17503_15_gram2454_run16 := by decide +kernel

private theorem box17503_15_gram2454_run : box17503_15_gram2453_left.bind (run row17503Orientation.signs 24 0xa14242a021a0a2404296a2859285954382a06480a285605254a193814381408182a0a25051a850a886a784a1a0818031) = box17503_15_gram2454_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa14242a021a0a2404296a2859285954382a06480a285605254a193814381408182a0a25051a850a886a784a1a0818031 box17503_15_gram2454_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa14242a021a0a2404296a2859285954382a06480a285605254a1938143814081 box17503_15_gram2454_run8_eq (box17503_15_gram2454_run16_eq))

def box17503_15_gram2454 : Tree 11 := .close 24 0xa14242a021a0a2404296a2859285954382a06480a285605254a193814381408182a0a25051a850a886a784a1a0818031
private theorem box17503_15_gram2454_checked : box17503_15_gram2454.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2453_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2454_run (by decide +kernel)

private def box17503_15_gram2455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2453_right.bind (run row17503Orientation.signs 8 0x90525042953290819180324095a893a84296928591a4a94390629271725182a06480425095a893a891a4608495a37183a943605254a197819381438190814081a251425190316480215075a853a891a851a850a886a791a487a354a37183a94387a184a1a38193814381a08140818031))).map Grid.toRows)
private def box17503_15_gram2455_run0 : Option (Grid 11) := box17503_15_gram2455_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2455_run0_eq : (box17503_15_gram2453_right.bind (run row17503Orientation.signs 8 0x90525042953290819180324095a893a84296928591a4a94390629271725182a06480425095a893a891a4608495a37183a943605254a197819381438190814081a251425190316480215075a853a891a851a850a886a791a487a354a37183a94387a184a1a38193814381a08140818031)) = box17503_15_gram2455_run0 := by decide +kernel

private def box17503_15_gram2455_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2455_run0.bind (run row17503Orientation.signs 8 0x90525042953290819180324095a893a84296928591a4a94390629271725182a06480425095a893a891a4608495a37183a943605254a197819381438190814081a251425190316480215075a853a891a851a850a886a791a487a354a37183a943))).map Grid.toRows)
private def box17503_15_gram2455_run8 : Option (Grid 11) := box17503_15_gram2455_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2455_run8_eq : (box17503_15_gram2455_run0.bind (run row17503Orientation.signs 8 0x90525042953290819180324095a893a84296928591a4a94390629271725182a06480425095a893a891a4608495a37183a943605254a197819381438190814081a251425190316480215075a853a891a851a850a886a791a487a354a37183a943)) = box17503_15_gram2455_run8 := by decide +kernel

private def box17503_15_gram2455_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2455_run8.bind (run row17503Orientation.signs 8 0x90525042953290819180324095a893a84296928591a4a94390629271725182a06480425095a893a891a4608495a37183a943605254a197819381438190814081a251425190316480215075a853a891a8))).map Grid.toRows)
private def box17503_15_gram2455_run16 : Option (Grid 11) := box17503_15_gram2455_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2455_run16_eq : (box17503_15_gram2455_run8.bind (run row17503Orientation.signs 8 0x90525042953290819180324095a893a84296928591a4a94390629271725182a06480425095a893a891a4608495a37183a943605254a197819381438190814081a251425190316480215075a853a891a8)) = box17503_15_gram2455_run16 := by decide +kernel

private def box17503_15_gram2455_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2455_run16.bind (run row17503Orientation.signs 8 0x90525042953290819180324095a893a84296928591a4a94390629271725182a06480425095a893a891a4608495a37183a943605254a197819381438190814081))).map Grid.toRows)
private def box17503_15_gram2455_run24 : Option (Grid 11) := box17503_15_gram2455_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2455_run24_eq : (box17503_15_gram2455_run16.bind (run row17503Orientation.signs 8 0x90525042953290819180324095a893a84296928591a4a94390629271725182a06480425095a893a891a4608495a37183a943605254a197819381438190814081)) = box17503_15_gram2455_run24 := by decide +kernel

private def box17503_15_gram2455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2455_run24.bind (run row17503Orientation.signs 8 0x90525042953290819180324095a893a84296928591a4a94390629271725182a06480425095a893a891a4608495a37183))).map Grid.toRows)
private def box17503_15_gram2455_run32 : Option (Grid 11) := box17503_15_gram2455_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2455_run32_eq : (box17503_15_gram2455_run24.bind (run row17503Orientation.signs 8 0x90525042953290819180324095a893a84296928591a4a94390629271725182a06480425095a893a891a4608495a37183)) = box17503_15_gram2455_run32 := by decide +kernel

private def box17503_15_gram2455_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2455_run32.bind (run row17503Orientation.signs 8 0x90525042953290819180324095a893a84296928591a4a94390629271725182a0))).map Grid.toRows)
private def box17503_15_gram2455_run40 : Option (Grid 11) := box17503_15_gram2455_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2455_run40_eq : (box17503_15_gram2455_run32.bind (run row17503Orientation.signs 8 0x90525042953290819180324095a893a84296928591a4a94390629271725182a0)) = box17503_15_gram2455_run40 := by decide +kernel

private def box17503_15_gram2455_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2455_run40.bind (run row17503Orientation.signs 8 0x90525042953290819180324095a893a8))).map Grid.toRows)
private def box17503_15_gram2455_run48 : Option (Grid 11) := box17503_15_gram2455_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2455_run48_eq : (box17503_15_gram2455_run40.bind (run row17503Orientation.signs 8 0x90525042953290819180324095a893a8)) = box17503_15_gram2455_run48 := by decide +kernel

private theorem box17503_15_gram2455_run : box17503_15_gram2453_right.bind (run row17503Orientation.signs 56 0x90525042953290819180324095a893a84296928591a4a94390629271725182a06480425095a893a891a4608495a37183a943605254a197819381438190814081a251425190316480215075a853a891a851a850a886a791a487a354a37183a94387a184a1a38193814381a08140818031) = box17503_15_gram2455_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x90525042953290819180324095a893a84296928591a4a94390629271725182a06480425095a893a891a4608495a37183a943605254a197819381438190814081a251425190316480215075a853a891a851a850a886a791a487a354a37183a94387a184a1a38193814381a08140818031 box17503_15_gram2455_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x90525042953290819180324095a893a84296928591a4a94390629271725182a06480425095a893a891a4608495a37183a943605254a197819381438190814081a251425190316480215075a853a891a851a850a886a791a487a354a37183a943 box17503_15_gram2455_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x90525042953290819180324095a893a84296928591a4a94390629271725182a06480425095a893a891a4608495a37183a943605254a197819381438190814081a251425190316480215075a853a891a8 box17503_15_gram2455_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x90525042953290819180324095a893a84296928591a4a94390629271725182a06480425095a893a891a4608495a37183a943605254a197819381438190814081 box17503_15_gram2455_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x90525042953290819180324095a893a84296928591a4a94390629271725182a06480425095a893a891a4608495a37183 box17503_15_gram2455_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x90525042953290819180324095a893a84296928591a4a94390629271725182a0 box17503_15_gram2455_run40_eq (box17503_15_gram2455_run48_eq))))))

def box17503_15_gram2455 : Tree 11 := .close 56 0x90525042953290819180324095a893a84296928591a4a94390629271725182a06480425095a893a891a4608495a37183a943605254a197819381438190814081a251425190316480215075a853a891a851a850a886a791a487a354a37183a94387a184a1a38193814381a08140818031
private theorem box17503_15_gram2455_checked : box17503_15_gram2455.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2453_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2455_run (by decide +kernel)

def box17503_15_gram2453 : Tree 11 := .split 6 0x91a453a887a184a1a981a381 1 8 (117554285930045) box17503_15_gram2454 box17503_15_gram2455
private theorem box17503_15_gram2453_checked : box17503_15_gram2453.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2452_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2453_run box17503_15_gram2453_left_eq box17503_15_gram2453_right_eq box17503_15_gram2454_checked box17503_15_gram2455_checked

private def box17503_15_gram2456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2452_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a251904151a891a484a140a1a981a081))).map Grid.toRows)
private def box17503_15_gram2456_run0 : Option (Grid 11) := box17503_15_gram2456_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2456_run0_eq : (box17503_15_gram2452_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a251904151a891a484a140a1a981a081)) = box17503_15_gram2456_run0 := by decide +kernel

private def box17503_15_gram2456_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2456_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram2456_run8 : Option (Grid 11) := box17503_15_gram2456_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2456_run8_eq : (box17503_15_gram2456_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_15_gram2456_run8 := by decide +kernel

private theorem box17503_15_gram2456_run : box17503_15_gram2452_right.bind (run row17503Orientation.signs 12 0xa28582a0a28582a0a251904151a891a484a140a1a981a081) = box17503_15_gram2456_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a251904151a891a484a140a1a981a081 box17503_15_gram2456_run0_eq (box17503_15_gram2456_run8_eq)

private def box17503_15_gram2456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2456_run8 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram2456_left : Option (Grid 11) := box17503_15_gram2456_leftRows.map Grid.ofRows
private theorem box17503_15_gram2456_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2456_run8 0 0 1 8 (117554285930045) false = box17503_15_gram2456_left := by decide +kernel

private def box17503_15_gram2456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2456_run8 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram2456_right : Option (Grid 11) := box17503_15_gram2456_rightRows.map Grid.ofRows
private theorem box17503_15_gram2456_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2456_run8 0 0 1 8 (117554285930045) true = box17503_15_gram2456_right := by decide +kernel

private def box17503_15_gram2457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2456_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981938182a0431053a851a850a8918484a140a1a3814381a081))).map Grid.toRows)
private def box17503_15_gram2457_run0 : Option (Grid 11) := box17503_15_gram2457_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2457_run0_eq : (box17503_15_gram2456_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981938182a0431053a851a850a8918484a140a1a3814381a081)) = box17503_15_gram2457_run0 := by decide +kernel

private def box17503_15_gram2457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2457_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981938182a0431053a8))).map Grid.toRows)
private def box17503_15_gram2457_run8 : Option (Grid 11) := box17503_15_gram2457_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2457_run8_eq : (box17503_15_gram2457_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981938182a0431053a8)) = box17503_15_gram2457_run8 := by decide +kernel

private def box17503_15_gram2457_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2457_run8.bind (run row17503Orientation.signs 5 0x8094905292a8a2859285))).map Grid.toRows)
private def box17503_15_gram2457_run16 : Option (Grid 11) := box17503_15_gram2457_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2457_run16_eq : (box17503_15_gram2457_run8.bind (run row17503Orientation.signs 5 0x8094905292a8a2859285)) = box17503_15_gram2457_run16 := by decide +kernel

private theorem box17503_15_gram2457_run : box17503_15_gram2456_left.bind (run row17503Orientation.signs 21 0x8094905292a8a2859285a943954354a1a981938182a0431053a851a850a8918484a140a1a3814381a081) = box17503_15_gram2457_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8094905292a8a2859285a943954354a1a981938182a0431053a851a850a8918484a140a1a3814381a081 box17503_15_gram2457_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905292a8a2859285a943954354a1a981938182a0431053a8 box17503_15_gram2457_run8_eq (box17503_15_gram2457_run16_eq))

def box17503_15_gram2457 : Tree 11 := .close 21 0x8094905292a8a2859285a943954354a1a981938182a0431053a851a850a8918484a140a1a3814381a081
private theorem box17503_15_gram2457_checked : box17503_15_gram2457.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2456_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2457_run (by decide +kernel)

private def box17503_15_gram2458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2456_right.bind (run row17503Orientation.signs 8 0x9084409390a2a0929052438190814081a9418490a980918092a891a4a943905293a892a8a2859285a943954354a1a9819381438182a053a891a851a850a89184908484a1a381a08140818031))).map Grid.toRows)
private def box17503_15_gram2458_run0 : Option (Grid 11) := box17503_15_gram2458_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2458_run0_eq : (box17503_15_gram2456_right.bind (run row17503Orientation.signs 8 0x9084409390a2a0929052438190814081a9418490a980918092a891a4a943905293a892a8a2859285a943954354a1a9819381438182a053a891a851a850a89184908484a1a381a08140818031)) = box17503_15_gram2458_run0 := by decide +kernel

private def box17503_15_gram2458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2458_run0.bind (run row17503Orientation.signs 8 0x9084409390a2a0929052438190814081a9418490a980918092a891a4a943905293a892a8a2859285a943954354a1a9819381438182a053a891a851a8))).map Grid.toRows)
private def box17503_15_gram2458_run8 : Option (Grid 11) := box17503_15_gram2458_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2458_run8_eq : (box17503_15_gram2458_run0.bind (run row17503Orientation.signs 8 0x9084409390a2a0929052438190814081a9418490a980918092a891a4a943905293a892a8a2859285a943954354a1a9819381438182a053a891a851a8)) = box17503_15_gram2458_run8 := by decide +kernel

private def box17503_15_gram2458_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2458_run8.bind (run row17503Orientation.signs 8 0x9084409390a2a0929052438190814081a9418490a980918092a891a4a943905293a892a8a2859285a9439543))).map Grid.toRows)
private def box17503_15_gram2458_run16 : Option (Grid 11) := box17503_15_gram2458_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2458_run16_eq : (box17503_15_gram2458_run8.bind (run row17503Orientation.signs 8 0x9084409390a2a0929052438190814081a9418490a980918092a891a4a943905293a892a8a2859285a9439543)) = box17503_15_gram2458_run16 := by decide +kernel

private def box17503_15_gram2458_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2458_run16.bind (run row17503Orientation.signs 8 0x9084409390a2a0929052438190814081a9418490a980918092a891a4))).map Grid.toRows)
private def box17503_15_gram2458_run24 : Option (Grid 11) := box17503_15_gram2458_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2458_run24_eq : (box17503_15_gram2458_run16.bind (run row17503Orientation.signs 8 0x9084409390a2a0929052438190814081a9418490a980918092a891a4)) = box17503_15_gram2458_run24 := by decide +kernel

private def box17503_15_gram2458_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2458_run24.bind (run row17503Orientation.signs 6 0x9084409390a2a09290524381))).map Grid.toRows)
private def box17503_15_gram2458_run32 : Option (Grid 11) := box17503_15_gram2458_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2458_run32_eq : (box17503_15_gram2458_run24.bind (run row17503Orientation.signs 6 0x9084409390a2a09290524381)) = box17503_15_gram2458_run32 := by decide +kernel

private theorem box17503_15_gram2458_run : box17503_15_gram2456_right.bind (run row17503Orientation.signs 38 0x9084409390a2a0929052438190814081a9418490a980918092a891a4a943905293a892a8a2859285a943954354a1a9819381438182a053a891a851a850a89184908484a1a381a08140818031) = box17503_15_gram2458_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x9084409390a2a0929052438190814081a9418490a980918092a891a4a943905293a892a8a2859285a943954354a1a9819381438182a053a891a851a850a89184908484a1a381a08140818031 box17503_15_gram2458_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x9084409390a2a0929052438190814081a9418490a980918092a891a4a943905293a892a8a2859285a943954354a1a9819381438182a053a891a851a8 box17503_15_gram2458_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x9084409390a2a0929052438190814081a9418490a980918092a891a4a943905293a892a8a2859285a9439543 box17503_15_gram2458_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x9084409390a2a0929052438190814081a9418490a980918092a891a4 box17503_15_gram2458_run24_eq (box17503_15_gram2458_run32_eq))))

def box17503_15_gram2458 : Tree 11 := .close 38 0x9084409390a2a0929052438190814081a9418490a980918092a891a4a943905293a892a8a2859285a943954354a1a9819381438182a053a891a851a850a89184908484a1a381a08140818031
private theorem box17503_15_gram2458_checked : box17503_15_gram2458.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2456_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2458_run (by decide +kernel)

def box17503_15_gram2456 : Tree 11 := .split 12 0xa28582a0a28582a0a251904151a891a484a140a1a981a081 1 8 (117554285930045) box17503_15_gram2457 box17503_15_gram2458
private theorem box17503_15_gram2456_checked : box17503_15_gram2456.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2452_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2456_run box17503_15_gram2456_left_eq box17503_15_gram2456_right_eq box17503_15_gram2457_checked box17503_15_gram2458_checked

def box17503_15_gram2452 : Tree 11 := .split 6 0x91a451a454a1a98191a451a4 8 10 (-66030530111298) box17503_15_gram2453 box17503_15_gram2456
private theorem box17503_15_gram2452_checked : box17503_15_gram2452.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2451_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2452_run box17503_15_gram2452_left_eq box17503_15_gram2452_right_eq box17503_15_gram2453_checked box17503_15_gram2456_checked

private def box17503_15_gram2459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2451_right.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a021a0a2403240429682a5a28582a372a3a253927121a0a2403240429691a472a343a1a9819781a371927121a032404296a28591a472a3718343a1a9819781a371927182a042a032a021a0648053a886a7a28591a487a372a371836052a9819781a37184a082a0431050a891a487a3718387a184a140a1a981a371a271a041a031))).map Grid.toRows)
private def box17503_15_gram2459_run0 : Option (Grid 11) := box17503_15_gram2459_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2459_run0_eq : (box17503_15_gram2451_right.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a021a0a2403240429682a5a28582a372a3a253927121a0a2403240429691a472a343a1a9819781a371927121a032404296a28591a472a3718343a1a9819781a371927182a042a032a021a0648053a886a7a28591a487a372a371836052a9819781a37184a082a0431050a891a487a3718387a184a140a1a981a371a271a041a031)) = box17503_15_gram2459_run0 := by decide +kernel

private def box17503_15_gram2459_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2459_run0.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a021a0a2403240429682a5a28582a372a3a253927121a0a2403240429691a472a343a1a9819781a371927121a032404296a28591a472a3718343a1a9819781a371927182a042a032a021a0648053a886a7a28591a487a372a371836052a9819781a37184a082a0431050a891a487a37183))).map Grid.toRows)
private def box17503_15_gram2459_run8 : Option (Grid 11) := box17503_15_gram2459_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2459_run8_eq : (box17503_15_gram2459_run0.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a021a0a2403240429682a5a28582a372a3a253927121a0a2403240429691a472a343a1a9819781a371927121a032404296a28591a472a3718343a1a9819781a371927182a042a032a021a0648053a886a7a28591a487a372a371836052a9819781a37184a082a0431050a891a487a37183)) = box17503_15_gram2459_run8 := by decide +kernel

private def box17503_15_gram2459_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2459_run8.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a021a0a2403240429682a5a28582a372a3a253927121a0a2403240429691a472a343a1a9819781a371927121a032404296a28591a472a3718343a1a9819781a371927182a042a032a021a0648053a886a7a28591a487a372a371836052a9819781))).map Grid.toRows)
private def box17503_15_gram2459_run16 : Option (Grid 11) := box17503_15_gram2459_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2459_run16_eq : (box17503_15_gram2459_run8.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a021a0a2403240429682a5a28582a372a3a253927121a0a2403240429691a472a343a1a9819781a371927121a032404296a28591a472a3718343a1a9819781a371927182a042a032a021a0648053a886a7a28591a487a372a371836052a9819781)) = box17503_15_gram2459_run16 := by decide +kernel

private def box17503_15_gram2459_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2459_run16.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a021a0a2403240429682a5a28582a372a3a253927121a0a2403240429691a472a343a1a9819781a371927121a032404296a28591a472a3718343a1a9819781a371927182a042a032a021a0648053a886a7))).map Grid.toRows)
private def box17503_15_gram2459_run24 : Option (Grid 11) := box17503_15_gram2459_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2459_run24_eq : (box17503_15_gram2459_run16.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a021a0a2403240429682a5a28582a372a3a253927121a0a2403240429691a472a343a1a9819781a371927121a032404296a28591a472a3718343a1a9819781a371927182a042a032a021a0648053a886a7)) = box17503_15_gram2459_run24 := by decide +kernel

private def box17503_15_gram2459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2459_run24.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a021a0a2403240429682a5a28582a372a3a253927121a0a2403240429691a472a343a1a9819781a371927121a032404296a28591a472a3718343a1a9819781a371))).map Grid.toRows)
private def box17503_15_gram2459_run32 : Option (Grid 11) := box17503_15_gram2459_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2459_run32_eq : (box17503_15_gram2459_run24.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a021a0a2403240429682a5a28582a372a3a253927121a0a2403240429691a472a343a1a9819781a371927121a032404296a28591a472a3718343a1a9819781a371)) = box17503_15_gram2459_run32 := by decide +kernel

private def box17503_15_gram2459_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2459_run32.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a021a0a2403240429682a5a28582a372a3a253927121a0a2403240429691a472a343a1a9819781a371927121a032404296))).map Grid.toRows)
private def box17503_15_gram2459_run40 : Option (Grid 11) := box17503_15_gram2459_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2459_run40_eq : (box17503_15_gram2459_run32.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a021a0a2403240429682a5a28582a372a3a253927121a0a2403240429691a472a343a1a9819781a371927121a032404296)) = box17503_15_gram2459_run40 := by decide +kernel

private def box17503_15_gram2459_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2459_run40.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a021a0a2403240429682a5a28582a372a3a253927121a0a2403240429691a472a3))).map Grid.toRows)
private def box17503_15_gram2459_run48 : Option (Grid 11) := box17503_15_gram2459_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2459_run48_eq : (box17503_15_gram2459_run40.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a021a0a2403240429682a5a28582a372a3a253927121a0a2403240429691a472a3)) = box17503_15_gram2459_run48 := by decide +kernel

private def box17503_15_gram2459_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2459_run48.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a021a0a2403240429682a5a28582a372a3))).map Grid.toRows)
private def box17503_15_gram2459_run56 : Option (Grid 11) := box17503_15_gram2459_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2459_run56_eq : (box17503_15_gram2459_run48.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a021a0a2403240429682a5a28582a372a3)) = box17503_15_gram2459_run56 := by decide +kernel

private def box17503_15_gram2459_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2459_run56.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a0))).map Grid.toRows)
private def box17503_15_gram2459_run64 : Option (Grid 11) := box17503_15_gram2459_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2459_run64_eq : (box17503_15_gram2459_run56.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a0)) = box17503_15_gram2459_run64 := by decide +kernel

private def box17503_15_gram2459_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2459_run64.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a25342a021a0a240321053a8))).map Grid.toRows)
private def box17503_15_gram2459_run72 : Option (Grid 11) := box17503_15_gram2459_run72Rows.map Grid.ofRows
private theorem box17503_15_gram2459_run72_eq : (box17503_15_gram2459_run64.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a25342a021a0a240321053a8)) = box17503_15_gram2459_run72 := by decide +kernel

private def box17503_15_gram2459_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2459_run72.bind (run row17503Orientation.signs 4 0x321032a882a5a285))).map Grid.toRows)
private def box17503_15_gram2459_run80 : Option (Grid 11) := box17503_15_gram2459_run80Rows.map Grid.ofRows
private theorem box17503_15_gram2459_run80_eq : (box17503_15_gram2459_run72.bind (run row17503Orientation.signs 4 0x321032a882a5a285)) = box17503_15_gram2459_run80 := by decide +kernel

private theorem box17503_15_gram2459_run : box17503_15_gram2451_right.bind (run row17503Orientation.signs 84 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a021a0a2403240429682a5a28582a372a3a253927121a0a2403240429691a472a343a1a9819781a371927121a032404296a28591a472a3718343a1a9819781a371927182a042a032a021a0648053a886a7a28591a487a372a371836052a9819781a37184a082a0431050a891a487a3718387a184a140a1a981a371a271a041a031) = box17503_15_gram2459_run80 :=
  run_from_eq row17503Orientation.signs 8 76 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a021a0a2403240429682a5a28582a372a3a253927121a0a2403240429691a472a343a1a9819781a371927121a032404296a28591a472a3718343a1a9819781a371927182a042a032a021a0648053a886a7a28591a487a372a371836052a9819781a37184a082a0431050a891a487a3718387a184a140a1a981a371a271a041a031 box17503_15_gram2459_run0_eq (run_from_eq row17503Orientation.signs 8 68 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a021a0a2403240429682a5a28582a372a3a253927121a0a2403240429691a472a343a1a9819781a371927121a032404296a28591a472a3718343a1a9819781a371927182a042a032a021a0648053a886a7a28591a487a372a371836052a9819781a37184a082a0431050a891a487a37183 box17503_15_gram2459_run8_eq (run_from_eq row17503Orientation.signs 8 60 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a021a0a2403240429682a5a28582a372a3a253927121a0a2403240429691a472a343a1a9819781a371927121a032404296a28591a472a3718343a1a9819781a371927182a042a032a021a0648053a886a7a28591a487a372a371836052a9819781 box17503_15_gram2459_run16_eq (run_from_eq row17503Orientation.signs 8 52 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a021a0a2403240429682a5a28582a372a3a253927121a0a2403240429691a472a343a1a9819781a371927121a032404296a28591a472a3718343a1a9819781a371927182a042a032a021a0648053a886a7 box17503_15_gram2459_run24_eq (run_from_eq row17503Orientation.signs 8 44 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a021a0a2403240429682a5a28582a372a3a253927121a0a2403240429691a472a343a1a9819781a371927121a032404296a28591a472a3718343a1a9819781a371 box17503_15_gram2459_run32_eq (run_from_eq row17503Orientation.signs 8 36 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a021a0a2403240429682a5a28582a372a3a253927121a0a2403240429691a472a343a1a9819781a371927121a032404296 box17503_15_gram2459_run40_eq (run_from_eq row17503Orientation.signs 8 28 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a021a0a2403240429682a5a28582a372a3a253927121a0a2403240429691a472a3 box17503_15_gram2459_run48_eq (run_from_eq row17503Orientation.signs 8 20 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a021a0a2403240429682a5a28582a372a3 box17503_15_gram2459_run56_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a0 box17503_15_gram2459_run64_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a882a5a28521a482a3a25342a021a0a240321053a8 box17503_15_gram2459_run72_eq (box17503_15_gram2459_run80_eq))))))))))

def box17503_15_gram2459 : Tree 11 := .close 84 0x321032a882a5a28521a482a3a25342a021a0a240321053a8429682a5a28521a482a3a042927142a021a0a2403240429682a5a28582a372a3a253927121a0a2403240429691a472a343a1a9819781a371927121a032404296a28591a472a3718343a1a9819781a371927182a042a032a021a0648053a886a7a28591a487a372a371836052a9819781a37184a082a0431050a891a487a3718387a184a140a1a981a371a271a041a031
private theorem box17503_15_gram2459_checked : box17503_15_gram2459.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2451_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2459_run (by decide +kernel)

def box17503_15_gram2451 : Tree 11 := .split 8 0x91a4a98191a4a98191a487a3a3818031 1 10 (188816934543098) box17503_15_gram2452 box17503_15_gram2459
private theorem box17503_15_gram2451_checked : box17503_15_gram2451.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2450_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2451_run box17503_15_gram2451_left_eq box17503_15_gram2451_right_eq box17503_15_gram2452_checked box17503_15_gram2459_checked

private def box17503_15_gram2460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2450_right.bind (run row17503Orientation.signs 8 0xa94191a454a393814381a94153a884a154a1a37191a851a4a1837183518387a18031))).map Grid.toRows)
private def box17503_15_gram2460_run0 : Option (Grid 11) := box17503_15_gram2460_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2460_run0_eq : (box17503_15_gram2450_right.bind (run row17503Orientation.signs 8 0xa94191a454a393814381a94153a884a154a1a37191a851a4a1837183518387a18031)) = box17503_15_gram2460_run0 := by decide +kernel

private def box17503_15_gram2460_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2460_run0.bind (run row17503Orientation.signs 8 0xa94191a454a393814381a94153a884a154a1))).map Grid.toRows)
private def box17503_15_gram2460_run8 : Option (Grid 11) := box17503_15_gram2460_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2460_run8_eq : (box17503_15_gram2460_run0.bind (run row17503Orientation.signs 8 0xa94191a454a393814381a94153a884a154a1)) = box17503_15_gram2460_run8 := by decide +kernel

private def box17503_15_gram2460_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2460_run8.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_15_gram2460_run16 : Option (Grid 11) := box17503_15_gram2460_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2460_run16_eq : (box17503_15_gram2460_run8.bind (run row17503Orientation.signs 1 0xa941)) = box17503_15_gram2460_run16 := by decide +kernel

private theorem box17503_15_gram2460_run : box17503_15_gram2450_right.bind (run row17503Orientation.signs 17 0xa94191a454a393814381a94153a884a154a1a37191a851a4a1837183518387a18031) = box17503_15_gram2460_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa94191a454a393814381a94153a884a154a1a37191a851a4a1837183518387a18031 box17503_15_gram2460_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa94191a454a393814381a94153a884a154a1 box17503_15_gram2460_run8_eq (box17503_15_gram2460_run16_eq))

private def box17503_15_gram2460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2460_run16 0 0 8 10 (-66030530111298) false).map Grid.toRows)
private def box17503_15_gram2460_left : Option (Grid 11) := box17503_15_gram2460_leftRows.map Grid.ofRows
private theorem box17503_15_gram2460_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2460_run16 0 0 8 10 (-66030530111298) false = box17503_15_gram2460_left := by decide +kernel

private def box17503_15_gram2460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2460_run16 0 0 8 10 (-66030530111298) true).map Grid.toRows)
private def box17503_15_gram2460_right : Option (Grid 11) := box17503_15_gram2460_rightRows.map Grid.ofRows
private theorem box17503_15_gram2460_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2460_run16 0 0 8 10 (-66030530111298) true = box17503_15_gram2460_right := by decide +kernel

private def box17503_15_gram2461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2460_left.bind (run row17503Orientation.signs 8 0xa37161947183648075a8605253a850a886a791a487a395a384a3a94384a140a193814381a371a031903184a091a861a891a4a1837183504387a184a140a1a981a081))).map Grid.toRows)
private def box17503_15_gram2461_run0 : Option (Grid 11) := box17503_15_gram2461_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2461_run0_eq : (box17503_15_gram2460_left.bind (run row17503Orientation.signs 8 0xa37161947183648075a8605253a850a886a791a487a395a384a3a94384a140a193814381a371a031903184a091a861a891a4a1837183504387a184a140a1a981a081)) = box17503_15_gram2461_run0 := by decide +kernel

private def box17503_15_gram2461_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2461_run0.bind (run row17503Orientation.signs 8 0xa37161947183648075a8605253a850a886a791a487a395a384a3a94384a140a193814381a371a031903184a091a861a891a4))).map Grid.toRows)
private def box17503_15_gram2461_run8 : Option (Grid 11) := box17503_15_gram2461_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2461_run8_eq : (box17503_15_gram2461_run0.bind (run row17503Orientation.signs 8 0xa37161947183648075a8605253a850a886a791a487a395a384a3a94384a140a193814381a371a031903184a091a861a891a4)) = box17503_15_gram2461_run8 := by decide +kernel

private def box17503_15_gram2461_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2461_run8.bind (run row17503Orientation.signs 8 0xa37161947183648075a8605253a850a886a791a487a395a384a3a94384a140a19381))).map Grid.toRows)
private def box17503_15_gram2461_run16 : Option (Grid 11) := box17503_15_gram2461_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2461_run16_eq : (box17503_15_gram2461_run8.bind (run row17503Orientation.signs 8 0xa37161947183648075a8605253a850a886a791a487a395a384a3a94384a140a19381)) = box17503_15_gram2461_run16 := by decide +kernel

private def box17503_15_gram2461_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2461_run16.bind (run row17503Orientation.signs 8 0xa37161947183648075a8605253a850a886a7))).map Grid.toRows)
private def box17503_15_gram2461_run24 : Option (Grid 11) := box17503_15_gram2461_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2461_run24_eq : (box17503_15_gram2461_run16.bind (run row17503Orientation.signs 8 0xa37161947183648075a8605253a850a886a7)) = box17503_15_gram2461_run24 := by decide +kernel

private def box17503_15_gram2461_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2461_run24.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_15_gram2461_run32 : Option (Grid 11) := box17503_15_gram2461_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2461_run32_eq : (box17503_15_gram2461_run24.bind (run row17503Orientation.signs 1 0xa371)) = box17503_15_gram2461_run32 := by decide +kernel

private theorem box17503_15_gram2461_run : box17503_15_gram2460_left.bind (run row17503Orientation.signs 33 0xa37161947183648075a8605253a850a886a791a487a395a384a3a94384a140a193814381a371a031903184a091a861a891a4a1837183504387a184a140a1a981a081) = box17503_15_gram2461_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa37161947183648075a8605253a850a886a791a487a395a384a3a94384a140a193814381a371a031903184a091a861a891a4a1837183504387a184a140a1a981a081 box17503_15_gram2461_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa37161947183648075a8605253a850a886a791a487a395a384a3a94384a140a193814381a371a031903184a091a861a891a4 box17503_15_gram2461_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa37161947183648075a8605253a850a886a791a487a395a384a3a94384a140a19381 box17503_15_gram2461_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa37161947183648075a8605253a850a886a7 box17503_15_gram2461_run24_eq (box17503_15_gram2461_run32_eq))))

private def box17503_15_gram2461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2461_run32 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2461_left : Option (Grid 11) := box17503_15_gram2461_leftRows.map Grid.ofRows
private theorem box17503_15_gram2461_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2461_run32 0 0 1 8 (141423225660397) false = box17503_15_gram2461_left := by decide +kernel

private def box17503_15_gram2461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2461_run32 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2461_right : Option (Grid 11) := box17503_15_gram2461_rightRows.map Grid.ofRows
private theorem box17503_15_gram2461_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2461_run32 0 0 1 8 (141423225660397) true = box17503_15_gram2461_right := by decide +kernel

private def box17503_15_gram2462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2461_left.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a28591a492a382a3a293a253a9439180324093a853a84296a9439062605243819081a371a2719271725142516480215093a850a8519891a451a4608484a354a37183a94384a140a1978193814381a08186718031))).map Grid.toRows)
private def box17503_15_gram2462_run0 : Option (Grid 11) := box17503_15_gram2462_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2462_run0_eq : (box17503_15_gram2461_left.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a28591a492a382a3a293a253a9439180324093a853a84296a9439062605243819081a371a2719271725142516480215093a850a8519891a451a4608484a354a37183a94384a140a1978193814381a08186718031)) = box17503_15_gram2462_run0 := by decide +kernel

private def box17503_15_gram2462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2462_run0.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a28591a492a382a3a293a253a9439180324093a853a84296a9439062605243819081a371a2719271725142516480215093a850a8519891a451a4608484a354a37183a943))).map Grid.toRows)
private def box17503_15_gram2462_run8 : Option (Grid 11) := box17503_15_gram2462_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2462_run8_eq : (box17503_15_gram2462_run0.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a28591a492a382a3a293a253a9439180324093a853a84296a9439062605243819081a371a2719271725142516480215093a850a8519891a451a4608484a354a37183a943)) = box17503_15_gram2462_run8 := by decide +kernel

private def box17503_15_gram2462_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2462_run8.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a28591a492a382a3a293a253a9439180324093a853a84296a9439062605243819081a371a2719271725142516480215093a850a8))).map Grid.toRows)
private def box17503_15_gram2462_run16 : Option (Grid 11) := box17503_15_gram2462_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2462_run16_eq : (box17503_15_gram2462_run8.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a28591a492a382a3a293a253a9439180324093a853a84296a9439062605243819081a371a2719271725142516480215093a850a8)) = box17503_15_gram2462_run16 := by decide +kernel

private def box17503_15_gram2462_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2462_run16.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a28591a492a382a3a293a253a9439180324093a853a84296a9439062605243819081a371))).map Grid.toRows)
private def box17503_15_gram2462_run24 : Option (Grid 11) := box17503_15_gram2462_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2462_run24_eq : (box17503_15_gram2462_run16.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a28591a492a382a3a293a253a9439180324093a853a84296a9439062605243819081a371)) = box17503_15_gram2462_run24 := by decide +kernel

private def box17503_15_gram2462_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2462_run24.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a28591a492a382a3a293a253a9439180324093a8))).map Grid.toRows)
private def box17503_15_gram2462_run32 : Option (Grid 11) := box17503_15_gram2462_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2462_run32_eq : (box17503_15_gram2462_run24.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a28591a492a382a3a293a253a9439180324093a8)) = box17503_15_gram2462_run32 := by decide +kernel

private def box17503_15_gram2462_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2462_run32.bind (run row17503Orientation.signs 7 0x312032a993a8219882a5a28591a4))).map Grid.toRows)
private def box17503_15_gram2462_run40 : Option (Grid 11) := box17503_15_gram2462_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2462_run40_eq : (box17503_15_gram2462_run32.bind (run row17503Orientation.signs 7 0x312032a993a8219882a5a28591a4)) = box17503_15_gram2462_run40 := by decide +kernel

private theorem box17503_15_gram2462_run : box17503_15_gram2461_left.bind (run row17503Orientation.signs 47 0x312032a993a8219882a5a28591a492a382a3a293a253a9439180324093a853a84296a9439062605243819081a371a2719271725142516480215093a850a8519891a451a4608484a354a37183a94384a140a1978193814381a08186718031) = box17503_15_gram2462_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x312032a993a8219882a5a28591a492a382a3a293a253a9439180324093a853a84296a9439062605243819081a371a2719271725142516480215093a850a8519891a451a4608484a354a37183a94384a140a1978193814381a08186718031 box17503_15_gram2462_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x312032a993a8219882a5a28591a492a382a3a293a253a9439180324093a853a84296a9439062605243819081a371a2719271725142516480215093a850a8519891a451a4608484a354a37183a943 box17503_15_gram2462_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x312032a993a8219882a5a28591a492a382a3a293a253a9439180324093a853a84296a9439062605243819081a371a2719271725142516480215093a850a8 box17503_15_gram2462_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x312032a993a8219882a5a28591a492a382a3a293a253a9439180324093a853a84296a9439062605243819081a371 box17503_15_gram2462_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x312032a993a8219882a5a28591a492a382a3a293a253a9439180324093a8 box17503_15_gram2462_run32_eq (box17503_15_gram2462_run40_eq)))))

def box17503_15_gram2462 : Tree 11 := .close 47 0x312032a993a8219882a5a28591a492a382a3a293a253a9439180324093a853a84296a9439062605243819081a371a2719271725142516480215093a850a8519891a451a4608484a354a37183a94384a140a1978193814381a08186718031
private theorem box17503_15_gram2462_checked : box17503_15_gram2462.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2461_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2462_run (by decide +kernel)

private def box17503_15_gram2463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2461_right.bind (run row17503Orientation.signs 8 0x31909130931093a891a4a943906260529381438190816571927172512150a31075a891a851a850a891a451a4608484a387a184a140a1a98197814381a08186718031))).map Grid.toRows)
private def box17503_15_gram2463_run0 : Option (Grid 11) := box17503_15_gram2463_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2463_run0_eq : (box17503_15_gram2461_right.bind (run row17503Orientation.signs 8 0x31909130931093a891a4a943906260529381438190816571927172512150a31075a891a851a850a891a451a4608484a387a184a140a1a98197814381a08186718031)) = box17503_15_gram2463_run0 := by decide +kernel

private def box17503_15_gram2463_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2463_run0.bind (run row17503Orientation.signs 8 0x31909130931093a891a4a943906260529381438190816571927172512150a31075a891a851a850a891a451a4608484a387a1))).map Grid.toRows)
private def box17503_15_gram2463_run8 : Option (Grid 11) := box17503_15_gram2463_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2463_run8_eq : (box17503_15_gram2463_run0.bind (run row17503Orientation.signs 8 0x31909130931093a891a4a943906260529381438190816571927172512150a31075a891a851a850a891a451a4608484a387a1)) = box17503_15_gram2463_run8 := by decide +kernel

private def box17503_15_gram2463_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2463_run8.bind (run row17503Orientation.signs 8 0x31909130931093a891a4a943906260529381438190816571927172512150a31075a8))).map Grid.toRows)
private def box17503_15_gram2463_run16 : Option (Grid 11) := box17503_15_gram2463_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2463_run16_eq : (box17503_15_gram2463_run8.bind (run row17503Orientation.signs 8 0x31909130931093a891a4a943906260529381438190816571927172512150a31075a8)) = box17503_15_gram2463_run16 := by decide +kernel

private def box17503_15_gram2463_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2463_run16.bind (run row17503Orientation.signs 8 0x31909130931093a891a4a943906260529381))).map Grid.toRows)
private def box17503_15_gram2463_run24 : Option (Grid 11) := box17503_15_gram2463_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2463_run24_eq : (box17503_15_gram2463_run16.bind (run row17503Orientation.signs 8 0x31909130931093a891a4a943906260529381)) = box17503_15_gram2463_run24 := by decide +kernel

private def box17503_15_gram2463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2463_run24.bind (run row17503Orientation.signs 1 0x3190))).map Grid.toRows)
private def box17503_15_gram2463_run32 : Option (Grid 11) := box17503_15_gram2463_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2463_run32_eq : (box17503_15_gram2463_run24.bind (run row17503Orientation.signs 1 0x3190)) = box17503_15_gram2463_run32 := by decide +kernel

private theorem box17503_15_gram2463_run : box17503_15_gram2461_right.bind (run row17503Orientation.signs 33 0x31909130931093a891a4a943906260529381438190816571927172512150a31075a891a851a850a891a451a4608484a387a184a140a1a98197814381a08186718031) = box17503_15_gram2463_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x31909130931093a891a4a943906260529381438190816571927172512150a31075a891a851a850a891a451a4608484a387a184a140a1a98197814381a08186718031 box17503_15_gram2463_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x31909130931093a891a4a943906260529381438190816571927172512150a31075a891a851a850a891a451a4608484a387a1 box17503_15_gram2463_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x31909130931093a891a4a943906260529381438190816571927172512150a31075a8 box17503_15_gram2463_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x31909130931093a891a4a943906260529381 box17503_15_gram2463_run24_eq (box17503_15_gram2463_run32_eq))))

def box17503_15_gram2463 : Tree 11 := .close 33 0x31909130931093a891a4a943906260529381438190816571927172512150a31075a891a851a850a891a451a4608484a387a184a140a1a98197814381a08186718031
private theorem box17503_15_gram2463_checked : box17503_15_gram2463.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2461_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2463_run (by decide +kernel)

def box17503_15_gram2461 : Tree 11 := .split 33 0xa37161947183648075a8605253a850a886a791a487a395a384a3a94384a140a193814381a371a031903184a091a861a891a4a1837183504387a184a140a1a981a081 1 8 (141423225660397) box17503_15_gram2462 box17503_15_gram2463
private theorem box17503_15_gram2461_checked : box17503_15_gram2461.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2460_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2461_run box17503_15_gram2461_left_eq box17503_15_gram2461_right_eq box17503_15_gram2462_checked box17503_15_gram2463_checked

private def box17503_15_gram2464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2460_right.bind (run row17503Orientation.signs 8 0x9381a37191a47183a0319031503153a851a887a3a183))).map Grid.toRows)
private def box17503_15_gram2464_run0 : Option (Grid 11) := box17503_15_gram2464_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2464_run0_eq : (box17503_15_gram2460_right.bind (run row17503Orientation.signs 8 0x9381a37191a47183a0319031503153a851a887a3a183)) = box17503_15_gram2464_run0 := by decide +kernel

private def box17503_15_gram2464_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2464_run0.bind (run row17503Orientation.signs 3 0x9381a37191a4))).map Grid.toRows)
private def box17503_15_gram2464_run8 : Option (Grid 11) := box17503_15_gram2464_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2464_run8_eq : (box17503_15_gram2464_run0.bind (run row17503Orientation.signs 3 0x9381a37191a4)) = box17503_15_gram2464_run8 := by decide +kernel

private theorem box17503_15_gram2464_run : box17503_15_gram2460_right.bind (run row17503Orientation.signs 11 0x9381a37191a47183a0319031503153a851a887a3a183) = box17503_15_gram2464_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x9381a37191a47183a0319031503153a851a887a3a183 box17503_15_gram2464_run0_eq (box17503_15_gram2464_run8_eq)

private def box17503_15_gram2464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2464_run8 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2464_left : Option (Grid 11) := box17503_15_gram2464_leftRows.map Grid.ofRows
private theorem box17503_15_gram2464_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2464_run8 0 0 1 8 (141423225660397) false = box17503_15_gram2464_left := by decide +kernel

private def box17503_15_gram2464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2464_run8 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2464_right : Option (Grid 11) := box17503_15_gram2464_rightRows.map Grid.ofRows
private theorem box17503_15_gram2464_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2464_run8 0 0 1 8 (141423225660397) true = box17503_15_gram2464_right := by decide +kernel

private def box17503_15_gram2465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2464_left.bind (run row17503Orientation.signs 8 0x9052a285928582a0a28582a095a8a285a94382a093a895a3a94360524381a27193a890a850a8a083a94384a14381a0818031))).map Grid.toRows)
private def box17503_15_gram2465_run0 : Option (Grid 11) := box17503_15_gram2465_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2465_run0_eq : (box17503_15_gram2464_left.bind (run row17503Orientation.signs 8 0x9052a285928582a0a28582a095a8a285a94382a093a895a3a94360524381a27193a890a850a8a083a94384a14381a0818031)) = box17503_15_gram2465_run0 := by decide +kernel

private def box17503_15_gram2465_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2465_run0.bind (run row17503Orientation.signs 8 0x9052a285928582a0a28582a095a8a285a94382a093a895a3a94360524381a27193a8))).map Grid.toRows)
private def box17503_15_gram2465_run8 : Option (Grid 11) := box17503_15_gram2465_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2465_run8_eq : (box17503_15_gram2465_run0.bind (run row17503Orientation.signs 8 0x9052a285928582a0a28582a095a8a285a94382a093a895a3a94360524381a27193a8)) = box17503_15_gram2465_run8 := by decide +kernel

private def box17503_15_gram2465_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2465_run8.bind (run row17503Orientation.signs 8 0x9052a285928582a0a28582a095a8a285a943))).map Grid.toRows)
private def box17503_15_gram2465_run16 : Option (Grid 11) := box17503_15_gram2465_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2465_run16_eq : (box17503_15_gram2465_run8.bind (run row17503Orientation.signs 8 0x9052a285928582a0a28582a095a8a285a943)) = box17503_15_gram2465_run16 := by decide +kernel

private def box17503_15_gram2465_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2465_run16.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_15_gram2465_run24 : Option (Grid 11) := box17503_15_gram2465_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2465_run24_eq : (box17503_15_gram2465_run16.bind (run row17503Orientation.signs 1 0x9052)) = box17503_15_gram2465_run24 := by decide +kernel

private theorem box17503_15_gram2465_run : box17503_15_gram2464_left.bind (run row17503Orientation.signs 25 0x9052a285928582a0a28582a095a8a285a94382a093a895a3a94360524381a27193a890a850a8a083a94384a14381a0818031) = box17503_15_gram2465_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x9052a285928582a0a28582a095a8a285a94382a093a895a3a94360524381a27193a890a850a8a083a94384a14381a0818031 box17503_15_gram2465_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x9052a285928582a0a28582a095a8a285a94382a093a895a3a94360524381a27193a8 box17503_15_gram2465_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x9052a285928582a0a28582a095a8a285a943 box17503_15_gram2465_run16_eq (box17503_15_gram2465_run24_eq)))

private def box17503_15_gram2465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2465_run24 0 0 1 10 (187145065157491) false).map Grid.toRows)
private def box17503_15_gram2465_left : Option (Grid 11) := box17503_15_gram2465_leftRows.map Grid.ofRows
private theorem box17503_15_gram2465_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2465_run24 0 0 1 10 (187145065157491) false = box17503_15_gram2465_left := by decide +kernel

private def box17503_15_gram2465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2465_run24 0 0 1 10 (187145065157491) true).map Grid.toRows)
private def box17503_15_gram2465_right : Option (Grid 11) := box17503_15_gram2465_rightRows.map Grid.ofRows
private theorem box17503_15_gram2465_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2465_run24 0 0 1 10 (187145065157491) true = box17503_15_gram2465_right := by decide +kernel

private def box17503_15_gram2466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2465_left.bind (run row17503Orientation.signs 8 0x953292319180324021304320321032a995a893a84296a28591a4a94343819081408182a042a06480215093a853a851a850a886a791a484a140a1a081a371))).map Grid.toRows)
private def box17503_15_gram2466_run0 : Option (Grid 11) := box17503_15_gram2466_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2466_run0_eq : (box17503_15_gram2465_left.bind (run row17503Orientation.signs 8 0x953292319180324021304320321032a995a893a84296a28591a4a94343819081408182a042a06480215093a853a851a850a886a791a484a140a1a081a371)) = box17503_15_gram2466_run0 := by decide +kernel

private def box17503_15_gram2466_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2466_run0.bind (run row17503Orientation.signs 8 0x953292319180324021304320321032a995a893a84296a28591a4a94343819081408182a042a06480215093a853a8))).map Grid.toRows)
private def box17503_15_gram2466_run8 : Option (Grid 11) := box17503_15_gram2466_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2466_run8_eq : (box17503_15_gram2466_run0.bind (run row17503Orientation.signs 8 0x953292319180324021304320321032a995a893a84296a28591a4a94343819081408182a042a06480215093a853a8)) = box17503_15_gram2466_run8 := by decide +kernel

private def box17503_15_gram2466_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2466_run8.bind (run row17503Orientation.signs 8 0x953292319180324021304320321032a995a893a84296a28591a4a9434381))).map Grid.toRows)
private def box17503_15_gram2466_run16 : Option (Grid 11) := box17503_15_gram2466_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2466_run16_eq : (box17503_15_gram2466_run8.bind (run row17503Orientation.signs 8 0x953292319180324021304320321032a995a893a84296a28591a4a9434381)) = box17503_15_gram2466_run16 := by decide +kernel

private def box17503_15_gram2466_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2466_run16.bind (run row17503Orientation.signs 7 0x9532923191803240213043203210))).map Grid.toRows)
private def box17503_15_gram2466_run24 : Option (Grid 11) := box17503_15_gram2466_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2466_run24_eq : (box17503_15_gram2466_run16.bind (run row17503Orientation.signs 7 0x9532923191803240213043203210)) = box17503_15_gram2466_run24 := by decide +kernel

private theorem box17503_15_gram2466_run : box17503_15_gram2465_left.bind (run row17503Orientation.signs 31 0x953292319180324021304320321032a995a893a84296a28591a4a94343819081408182a042a06480215093a853a851a850a886a791a484a140a1a081a371) = box17503_15_gram2466_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x953292319180324021304320321032a995a893a84296a28591a4a94343819081408182a042a06480215093a853a851a850a886a791a484a140a1a081a371 box17503_15_gram2466_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x953292319180324021304320321032a995a893a84296a28591a4a94343819081408182a042a06480215093a853a8 box17503_15_gram2466_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x953292319180324021304320321032a995a893a84296a28591a4a9434381 box17503_15_gram2466_run16_eq (box17503_15_gram2466_run24_eq)))

def box17503_15_gram2466 : Tree 11 := .close 31 0x953292319180324021304320321032a995a893a84296a28591a4a94343819081408182a042a06480215093a853a851a850a886a791a484a140a1a081a371
private theorem box17503_15_gram2466_checked : box17503_15_gram2466.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2465_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2466_run (by decide +kernel)

private def box17503_15_gram2467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2465_right.bind (run row17503Orientation.signs 8 0x209660949062605240a190819271725164809180215097a875a890a850a891a451a4608484a354a3a1838673a94387a184a143a140a1a081a371a031))).map Grid.toRows)
private def box17503_15_gram2467_run0 : Option (Grid 11) := box17503_15_gram2467_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2467_run0_eq : (box17503_15_gram2465_right.bind (run row17503Orientation.signs 8 0x209660949062605240a190819271725164809180215097a875a890a850a891a451a4608484a354a3a1838673a94387a184a143a140a1a081a371a031)) = box17503_15_gram2467_run0 := by decide +kernel

private def box17503_15_gram2467_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2467_run0.bind (run row17503Orientation.signs 8 0x209660949062605240a190819271725164809180215097a875a890a850a891a451a4608484a354a3a1838673))).map Grid.toRows)
private def box17503_15_gram2467_run8 : Option (Grid 11) := box17503_15_gram2467_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2467_run8_eq : (box17503_15_gram2467_run0.bind (run row17503Orientation.signs 8 0x209660949062605240a190819271725164809180215097a875a890a850a891a451a4608484a354a3a1838673)) = box17503_15_gram2467_run8 := by decide +kernel

private def box17503_15_gram2467_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2467_run8.bind (run row17503Orientation.signs 8 0x209660949062605240a190819271725164809180215097a875a890a8))).map Grid.toRows)
private def box17503_15_gram2467_run16 : Option (Grid 11) := box17503_15_gram2467_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2467_run16_eq : (box17503_15_gram2467_run8.bind (run row17503Orientation.signs 8 0x209660949062605240a190819271725164809180215097a875a890a8)) = box17503_15_gram2467_run16 := by decide +kernel

private def box17503_15_gram2467_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2467_run16.bind (run row17503Orientation.signs 6 0x209660949062605240a19081))).map Grid.toRows)
private def box17503_15_gram2467_run24 : Option (Grid 11) := box17503_15_gram2467_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2467_run24_eq : (box17503_15_gram2467_run16.bind (run row17503Orientation.signs 6 0x209660949062605240a19081)) = box17503_15_gram2467_run24 := by decide +kernel

private theorem box17503_15_gram2467_run : box17503_15_gram2465_right.bind (run row17503Orientation.signs 30 0x209660949062605240a190819271725164809180215097a875a890a850a891a451a4608484a354a3a1838673a94387a184a143a140a1a081a371a031) = box17503_15_gram2467_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x209660949062605240a190819271725164809180215097a875a890a850a891a451a4608484a354a3a1838673a94387a184a143a140a1a081a371a031 box17503_15_gram2467_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x209660949062605240a190819271725164809180215097a875a890a850a891a451a4608484a354a3a1838673 box17503_15_gram2467_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x209660949062605240a190819271725164809180215097a875a890a8 box17503_15_gram2467_run16_eq (box17503_15_gram2467_run24_eq)))

def box17503_15_gram2467 : Tree 11 := .close 30 0x209660949062605240a190819271725164809180215097a875a890a850a891a451a4608484a354a3a1838673a94387a184a143a140a1a081a371a031
private theorem box17503_15_gram2467_checked : box17503_15_gram2467.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2465_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2467_run (by decide +kernel)

def box17503_15_gram2465 : Tree 11 := .split 25 0x9052a285928582a0a28582a095a8a285a94382a093a895a3a94360524381a27193a890a850a8a083a94384a14381a0818031 1 10 (187145065157491) box17503_15_gram2466 box17503_15_gram2467
private theorem box17503_15_gram2465_checked : box17503_15_gram2465.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2464_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2465_run box17503_15_gram2465_left_eq box17503_15_gram2465_right_eq box17503_15_gram2466_checked box17503_15_gram2467_checked

private def box17503_15_gram2468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2464_right.bind (run row17503Orientation.signs 8 0x9052504295a84296a943438190819271725142516480215075a893a886a791a451a495a354a3a943605284a140a197814381a37193a891a851a890a850a884a3a1837183a94387a184a14381a0818031))).map Grid.toRows)
private def box17503_15_gram2468_run0 : Option (Grid 11) := box17503_15_gram2468_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2468_run0_eq : (box17503_15_gram2464_right.bind (run row17503Orientation.signs 8 0x9052504295a84296a943438190819271725142516480215075a893a886a791a451a495a354a3a943605284a140a197814381a37193a891a851a890a850a884a3a1837183a94387a184a14381a0818031)) = box17503_15_gram2468_run0 := by decide +kernel

private def box17503_15_gram2468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2468_run0.bind (run row17503Orientation.signs 8 0x9052504295a84296a943438190819271725142516480215075a893a886a791a451a495a354a3a943605284a140a197814381a37193a891a851a890a850a884a3))).map Grid.toRows)
private def box17503_15_gram2468_run8 : Option (Grid 11) := box17503_15_gram2468_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2468_run8_eq : (box17503_15_gram2468_run0.bind (run row17503Orientation.signs 8 0x9052504295a84296a943438190819271725142516480215075a893a886a791a451a495a354a3a943605284a140a197814381a37193a891a851a890a850a884a3)) = box17503_15_gram2468_run8 := by decide +kernel

private def box17503_15_gram2468_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2468_run8.bind (run row17503Orientation.signs 8 0x9052504295a84296a943438190819271725142516480215075a893a886a791a451a495a354a3a943605284a140a19781))).map Grid.toRows)
private def box17503_15_gram2468_run16 : Option (Grid 11) := box17503_15_gram2468_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2468_run16_eq : (box17503_15_gram2468_run8.bind (run row17503Orientation.signs 8 0x9052504295a84296a943438190819271725142516480215075a893a886a791a451a495a354a3a943605284a140a19781)) = box17503_15_gram2468_run16 := by decide +kernel

private def box17503_15_gram2468_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2468_run16.bind (run row17503Orientation.signs 8 0x9052504295a84296a943438190819271725142516480215075a893a886a791a4))).map Grid.toRows)
private def box17503_15_gram2468_run24 : Option (Grid 11) := box17503_15_gram2468_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2468_run24_eq : (box17503_15_gram2468_run16.bind (run row17503Orientation.signs 8 0x9052504295a84296a943438190819271725142516480215075a893a886a791a4)) = box17503_15_gram2468_run24 := by decide +kernel

private def box17503_15_gram2468_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2468_run24.bind (run row17503Orientation.signs 8 0x9052504295a84296a943438190819271))).map Grid.toRows)
private def box17503_15_gram2468_run32 : Option (Grid 11) := box17503_15_gram2468_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2468_run32_eq : (box17503_15_gram2468_run24.bind (run row17503Orientation.signs 8 0x9052504295a84296a943438190819271)) = box17503_15_gram2468_run32 := by decide +kernel

private theorem box17503_15_gram2468_run : box17503_15_gram2464_right.bind (run row17503Orientation.signs 40 0x9052504295a84296a943438190819271725142516480215075a893a886a791a451a495a354a3a943605284a140a197814381a37193a891a851a890a850a884a3a1837183a94387a184a14381a0818031) = box17503_15_gram2468_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x9052504295a84296a943438190819271725142516480215075a893a886a791a451a495a354a3a943605284a140a197814381a37193a891a851a890a850a884a3a1837183a94387a184a14381a0818031 box17503_15_gram2468_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x9052504295a84296a943438190819271725142516480215075a893a886a791a451a495a354a3a943605284a140a197814381a37193a891a851a890a850a884a3 box17503_15_gram2468_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x9052504295a84296a943438190819271725142516480215075a893a886a791a451a495a354a3a943605284a140a19781 box17503_15_gram2468_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x9052504295a84296a943438190819271725142516480215075a893a886a791a4 box17503_15_gram2468_run24_eq (box17503_15_gram2468_run32_eq))))

def box17503_15_gram2468 : Tree 11 := .close 40 0x9052504295a84296a943438190819271725142516480215075a893a886a791a451a495a354a3a943605284a140a197814381a37193a891a851a890a850a884a3a1837183a94387a184a14381a0818031
private theorem box17503_15_gram2468_checked : box17503_15_gram2468.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2464_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2468_run (by decide +kernel)

def box17503_15_gram2464 : Tree 11 := .split 11 0x9381a37191a47183a0319031503153a851a887a3a183 1 8 (141423225660397) box17503_15_gram2465 box17503_15_gram2468
private theorem box17503_15_gram2464_checked : box17503_15_gram2464.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2460_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2464_run box17503_15_gram2464_left_eq box17503_15_gram2464_right_eq box17503_15_gram2465_checked box17503_15_gram2468_checked

def box17503_15_gram2460 : Tree 11 := .split 17 0xa94191a454a393814381a94153a884a154a1a37191a851a4a1837183518387a18031 8 10 (-66030530111298) box17503_15_gram2461 box17503_15_gram2464
private theorem box17503_15_gram2460_checked : box17503_15_gram2460.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2450_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2460_run box17503_15_gram2460_left_eq box17503_15_gram2460_right_eq box17503_15_gram2461_checked box17503_15_gram2464_checked

def box17503_15_gram2450 : Tree 11 := .split 0 0x0 1 8 (129488755795221) box17503_15_gram2451 box17503_15_gram2460
theorem box17503_15_gram2450_checked : box17503_15_gram2450.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2438_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2450_run box17503_15_gram2450_left_eq box17503_15_gram2450_right_eq box17503_15_gram2451_checked box17503_15_gram2460_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
