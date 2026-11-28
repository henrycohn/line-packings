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
private def box17503_15_gram2514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2482_right.bind (run row17503Orientation.signs 8 0x51a495a354a193a853a8519851a4a941a31091a891a487a1a981a0818031))).map Grid.toRows)
private def box17503_15_gram2514_run0 : Option (Grid 11) := box17503_15_gram2514_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2514_run0_eq : (box17503_15_gram2482_right.bind (run row17503Orientation.signs 8 0x51a495a354a193a853a8519851a4a941a31091a891a487a1a981a0818031)) = box17503_15_gram2514_run0 := by decide +kernel

private def box17503_15_gram2514_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2514_run0.bind (run row17503Orientation.signs 7 0x51a495a354a193a853a8519851a4))).map Grid.toRows)
private def box17503_15_gram2514_run8 : Option (Grid 11) := box17503_15_gram2514_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2514_run8_eq : (box17503_15_gram2514_run0.bind (run row17503Orientation.signs 7 0x51a495a354a193a853a8519851a4)) = box17503_15_gram2514_run8 := by decide +kernel

private theorem box17503_15_gram2514_run : box17503_15_gram2482_right.bind (run row17503Orientation.signs 15 0x51a495a354a193a853a8519851a4a941a31091a891a487a1a981a0818031) = box17503_15_gram2514_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x51a495a354a193a853a8519851a4a941a31091a891a487a1a981a0818031 box17503_15_gram2514_run0_eq (box17503_15_gram2514_run8_eq)

private def box17503_15_gram2514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2514_run8 0 0 1 10 (164259653656738) false).map Grid.toRows)
private def box17503_15_gram2514_left : Option (Grid 11) := box17503_15_gram2514_leftRows.map Grid.ofRows
private theorem box17503_15_gram2514_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2514_run8 0 0 1 10 (164259653656738) false = box17503_15_gram2514_left := by decide +kernel

private def box17503_15_gram2514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2514_run8 0 0 1 10 (164259653656738) true).map Grid.toRows)
private def box17503_15_gram2514_right : Option (Grid 11) := box17503_15_gram2514_rightRows.map Grid.ofRows
private theorem box17503_15_gram2514_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2514_run8 0 0 1 10 (164259653656738) true = box17503_15_gram2514_right := by decide +kernel

private def box17503_15_gram2515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2514_left.bind (run row17503Orientation.signs 2 0x91a4a941))).map Grid.toRows)
private def box17503_15_gram2515_run0 : Option (Grid 11) := box17503_15_gram2515_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2515_run0_eq : (box17503_15_gram2514_left.bind (run row17503Orientation.signs 2 0x91a4a941)) = box17503_15_gram2515_run0 := by decide +kernel

private theorem box17503_15_gram2515_run : box17503_15_gram2514_left.bind (run row17503Orientation.signs 2 0x91a4a941) = box17503_15_gram2515_run0 :=
  box17503_15_gram2515_run0_eq

private def box17503_15_gram2515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2515_run0 0 0 8 10 (-66030530111298) false).map Grid.toRows)
private def box17503_15_gram2515_left : Option (Grid 11) := box17503_15_gram2515_leftRows.map Grid.ofRows
private theorem box17503_15_gram2515_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2515_run0 0 0 8 10 (-66030530111298) false = box17503_15_gram2515_left := by decide +kernel

private def box17503_15_gram2515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2515_run0 0 0 8 10 (-66030530111298) true).map Grid.toRows)
private def box17503_15_gram2515_right : Option (Grid 11) := box17503_15_gram2515_rightRows.map Grid.ofRows
private theorem box17503_15_gram2515_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2515_run0 0 0 8 10 (-66030530111298) true = box17503_15_gram2515_right := by decide +kernel

private def box17503_15_gram2516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2515_left.bind (run row17503Orientation.signs 8 0x90626052605190315031652150212130321093a832a86598519882a5829551a46194608492a354a1a251a9412170321086a964a995a893a853a8519886a7a69791a451a454a17251a9412150a31097a875a891a861a851a850a8708387a184a170a150a140a1a081))).map Grid.toRows)
private def box17503_15_gram2516_run0 : Option (Grid 11) := box17503_15_gram2516_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2516_run0_eq : (box17503_15_gram2515_left.bind (run row17503Orientation.signs 8 0x90626052605190315031652150212130321093a832a86598519882a5829551a46194608492a354a1a251a9412170321086a964a995a893a853a8519886a7a69791a451a454a17251a9412150a31097a875a891a861a851a850a8708387a184a170a150a140a1a081)) = box17503_15_gram2516_run0 := by decide +kernel

private def box17503_15_gram2516_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2516_run0.bind (run row17503Orientation.signs 8 0x90626052605190315031652150212130321093a832a86598519882a5829551a46194608492a354a1a251a9412170321086a964a995a893a853a8519886a7a69791a451a454a17251a9412150a31097a875a891a861a851a8))).map Grid.toRows)
private def box17503_15_gram2516_run8 : Option (Grid 11) := box17503_15_gram2516_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2516_run8_eq : (box17503_15_gram2516_run0.bind (run row17503Orientation.signs 8 0x90626052605190315031652150212130321093a832a86598519882a5829551a46194608492a354a1a251a9412170321086a964a995a893a853a8519886a7a69791a451a454a17251a9412150a31097a875a891a861a851a8)) = box17503_15_gram2516_run8 := by decide +kernel

private def box17503_15_gram2516_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2516_run8.bind (run row17503Orientation.signs 8 0x90626052605190315031652150212130321093a832a86598519882a5829551a46194608492a354a1a251a9412170321086a964a995a893a853a8519886a7a69791a451a454a17251))).map Grid.toRows)
private def box17503_15_gram2516_run16 : Option (Grid 11) := box17503_15_gram2516_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2516_run16_eq : (box17503_15_gram2516_run8.bind (run row17503Orientation.signs 8 0x90626052605190315031652150212130321093a832a86598519882a5829551a46194608492a354a1a251a9412170321086a964a995a893a853a8519886a7a69791a451a454a17251)) = box17503_15_gram2516_run16 := by decide +kernel

private def box17503_15_gram2516_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2516_run16.bind (run row17503Orientation.signs 8 0x90626052605190315031652150212130321093a832a86598519882a5829551a46194608492a354a1a251a9412170321086a964a995a893a8))).map Grid.toRows)
private def box17503_15_gram2516_run24 : Option (Grid 11) := box17503_15_gram2516_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2516_run24_eq : (box17503_15_gram2516_run16.bind (run row17503Orientation.signs 8 0x90626052605190315031652150212130321093a832a86598519882a5829551a46194608492a354a1a251a9412170321086a964a995a893a8)) = box17503_15_gram2516_run24 := by decide +kernel

private def box17503_15_gram2516_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2516_run24.bind (run row17503Orientation.signs 8 0x90626052605190315031652150212130321093a832a86598519882a5829551a46194608492a354a1))).map Grid.toRows)
private def box17503_15_gram2516_run32 : Option (Grid 11) := box17503_15_gram2516_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2516_run32_eq : (box17503_15_gram2516_run24.bind (run row17503Orientation.signs 8 0x90626052605190315031652150212130321093a832a86598519882a5829551a46194608492a354a1)) = box17503_15_gram2516_run32 := by decide +kernel

private def box17503_15_gram2516_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2516_run32.bind (run row17503Orientation.signs 8 0x90626052605190315031652150212130321093a832a86598))).map Grid.toRows)
private def box17503_15_gram2516_run40 : Option (Grid 11) := box17503_15_gram2516_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2516_run40_eq : (box17503_15_gram2516_run32.bind (run row17503Orientation.signs 8 0x90626052605190315031652150212130321093a832a86598)) = box17503_15_gram2516_run40 := by decide +kernel

private def box17503_15_gram2516_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2516_run40.bind (run row17503Orientation.signs 4 0x9062605260519031))).map Grid.toRows)
private def box17503_15_gram2516_run48 : Option (Grid 11) := box17503_15_gram2516_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2516_run48_eq : (box17503_15_gram2516_run40.bind (run row17503Orientation.signs 4 0x9062605260519031)) = box17503_15_gram2516_run48 := by decide +kernel

private theorem box17503_15_gram2516_run : box17503_15_gram2515_left.bind (run row17503Orientation.signs 52 0x90626052605190315031652150212130321093a832a86598519882a5829551a46194608492a354a1a251a9412170321086a964a995a893a853a8519886a7a69791a451a454a17251a9412150a31097a875a891a861a851a850a8708387a184a170a150a140a1a081) = box17503_15_gram2516_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x90626052605190315031652150212130321093a832a86598519882a5829551a46194608492a354a1a251a9412170321086a964a995a893a853a8519886a7a69791a451a454a17251a9412150a31097a875a891a861a851a850a8708387a184a170a150a140a1a081 box17503_15_gram2516_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x90626052605190315031652150212130321093a832a86598519882a5829551a46194608492a354a1a251a9412170321086a964a995a893a853a8519886a7a69791a451a454a17251a9412150a31097a875a891a861a851a8 box17503_15_gram2516_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x90626052605190315031652150212130321093a832a86598519882a5829551a46194608492a354a1a251a9412170321086a964a995a893a853a8519886a7a69791a451a454a17251 box17503_15_gram2516_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x90626052605190315031652150212130321093a832a86598519882a5829551a46194608492a354a1a251a9412170321086a964a995a893a8 box17503_15_gram2516_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x90626052605190315031652150212130321093a832a86598519882a5829551a46194608492a354a1 box17503_15_gram2516_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x90626052605190315031652150212130321093a832a86598 box17503_15_gram2516_run40_eq (box17503_15_gram2516_run48_eq))))))

def box17503_15_gram2516 : Tree 11 := .close 52 0x90626052605190315031652150212130321093a832a86598519882a5829551a46194608492a354a1a251a9412170321086a964a995a893a853a8519886a7a69791a451a454a17251a9412150a31097a875a891a861a851a850a8708387a184a170a150a140a1a081
private theorem box17503_15_gram2516_checked : box17503_15_gram2516.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2515_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2516_run (by decide +kernel)

private def box17503_15_gram2517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2515_right.bind (run row17503Orientation.signs 4 0x91a861a870a887a3))).map Grid.toRows)
private def box17503_15_gram2517_run0 : Option (Grid 11) := box17503_15_gram2517_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2517_run0_eq : (box17503_15_gram2515_right.bind (run row17503Orientation.signs 4 0x91a861a870a887a3)) = box17503_15_gram2517_run0 := by decide +kernel

private theorem box17503_15_gram2517_run : box17503_15_gram2515_right.bind (run row17503Orientation.signs 4 0x91a861a870a887a3) = box17503_15_gram2517_run0 :=
  box17503_15_gram2517_run0_eq

private def box17503_15_gram2517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2517_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram2517_left : Option (Grid 11) := box17503_15_gram2517_leftRows.map Grid.ofRows
private theorem box17503_15_gram2517_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2517_run0 0 0 1 8 (189161105121101) false = box17503_15_gram2517_left := by decide +kernel

private def box17503_15_gram2517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2517_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram2517_right : Option (Grid 11) := box17503_15_gram2517_rightRows.map Grid.ofRows
private theorem box17503_15_gram2517_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2517_run0 0 0 1 8 (189161105121101) true = box17503_15_gram2517_right := by decide +kernel

private def box17503_15_gram2518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2517_left.bind (run row17503Orientation.signs 8 0x7251217091a451a46194a94354a1657164517251217093a851a46194a94375a1657143517251215064a993a8718375a154a1503153a851a887a371837083a3818031))).map Grid.toRows)
private def box17503_15_gram2518_run0 : Option (Grid 11) := box17503_15_gram2518_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2518_run0_eq : (box17503_15_gram2517_left.bind (run row17503Orientation.signs 8 0x7251217091a451a46194a94354a1657164517251217093a851a46194a94375a1657143517251215064a993a8718375a154a1503153a851a887a371837083a3818031)) = box17503_15_gram2518_run0 := by decide +kernel

private def box17503_15_gram2518_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2518_run0.bind (run row17503Orientation.signs 8 0x7251217091a451a46194a94354a1657164517251217093a851a46194a94375a1657143517251215064a993a8718375a154a1))).map Grid.toRows)
private def box17503_15_gram2518_run8 : Option (Grid 11) := box17503_15_gram2518_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2518_run8_eq : (box17503_15_gram2518_run0.bind (run row17503Orientation.signs 8 0x7251217091a451a46194a94354a1657164517251217093a851a46194a94375a1657143517251215064a993a8718375a154a1)) = box17503_15_gram2518_run8 := by decide +kernel

private def box17503_15_gram2518_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2518_run8.bind (run row17503Orientation.signs 8 0x7251217091a451a46194a94354a1657164517251217093a851a46194a94375a16571))).map Grid.toRows)
private def box17503_15_gram2518_run16 : Option (Grid 11) := box17503_15_gram2518_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2518_run16_eq : (box17503_15_gram2518_run8.bind (run row17503Orientation.signs 8 0x7251217091a451a46194a94354a1657164517251217093a851a46194a94375a16571)) = box17503_15_gram2518_run16 := by decide +kernel

private def box17503_15_gram2518_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2518_run16.bind (run row17503Orientation.signs 8 0x7251217091a451a46194a94354a165716451))).map Grid.toRows)
private def box17503_15_gram2518_run24 : Option (Grid 11) := box17503_15_gram2518_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2518_run24_eq : (box17503_15_gram2518_run16.bind (run row17503Orientation.signs 8 0x7251217091a451a46194a94354a165716451)) = box17503_15_gram2518_run24 := by decide +kernel

private def box17503_15_gram2518_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2518_run24.bind (run row17503Orientation.signs 1 0x7251))).map Grid.toRows)
private def box17503_15_gram2518_run32 : Option (Grid 11) := box17503_15_gram2518_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2518_run32_eq : (box17503_15_gram2518_run24.bind (run row17503Orientation.signs 1 0x7251)) = box17503_15_gram2518_run32 := by decide +kernel

private theorem box17503_15_gram2518_run : box17503_15_gram2517_left.bind (run row17503Orientation.signs 33 0x7251217091a451a46194a94354a1657164517251217093a851a46194a94375a1657143517251215064a993a8718375a154a1503153a851a887a371837083a3818031) = box17503_15_gram2518_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x7251217091a451a46194a94354a1657164517251217093a851a46194a94375a1657143517251215064a993a8718375a154a1503153a851a887a371837083a3818031 box17503_15_gram2518_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x7251217091a451a46194a94354a1657164517251217093a851a46194a94375a1657143517251215064a993a8718375a154a1 box17503_15_gram2518_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x7251217091a451a46194a94354a1657164517251217093a851a46194a94375a16571 box17503_15_gram2518_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x7251217091a451a46194a94354a165716451 box17503_15_gram2518_run24_eq (box17503_15_gram2518_run32_eq))))

private def box17503_15_gram2518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2518_run32 0 0 1 10 (158120333435148) false).map Grid.toRows)
private def box17503_15_gram2518_left : Option (Grid 11) := box17503_15_gram2518_leftRows.map Grid.ofRows
private theorem box17503_15_gram2518_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2518_run32 0 0 1 10 (158120333435148) false = box17503_15_gram2518_left := by decide +kernel

private def box17503_15_gram2518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2518_run32 0 0 1 10 (158120333435148) true).map Grid.toRows)
private def box17503_15_gram2518_right : Option (Grid 11) := box17503_15_gram2518_rightRows.map Grid.ofRows
private theorem box17503_15_gram2518_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2518_run32 0 0 1 10 (158120333435148) true = box17503_15_gram2518_right := by decide +kernel

private def box17503_15_gram2519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2518_left.bind (run row17503Orientation.signs 8 0x3120325421544293924343514251213093a832a8429682a5829551a4a94354a164514351a25195a893a853a851a851a492a354a1a381a251a94121703210))).map Grid.toRows)
private def box17503_15_gram2519_run0 : Option (Grid 11) := box17503_15_gram2519_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2519_run0_eq : (box17503_15_gram2518_left.bind (run row17503Orientation.signs 8 0x3120325421544293924343514251213093a832a8429682a5829551a4a94354a164514351a25195a893a853a851a851a492a354a1a381a251a94121703210)) = box17503_15_gram2519_run0 := by decide +kernel

private def box17503_15_gram2519_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2519_run0.bind (run row17503Orientation.signs 8 0x3120325421544293924343514251213093a832a8429682a5829551a4a94354a164514351a25195a893a853a851a8))).map Grid.toRows)
private def box17503_15_gram2519_run8 : Option (Grid 11) := box17503_15_gram2519_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2519_run8_eq : (box17503_15_gram2519_run0.bind (run row17503Orientation.signs 8 0x3120325421544293924343514251213093a832a8429682a5829551a4a94354a164514351a25195a893a853a851a8)) = box17503_15_gram2519_run8 := by decide +kernel

private def box17503_15_gram2519_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2519_run8.bind (run row17503Orientation.signs 8 0x3120325421544293924343514251213093a832a8429682a5829551a4a943))).map Grid.toRows)
private def box17503_15_gram2519_run16 : Option (Grid 11) := box17503_15_gram2519_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2519_run16_eq : (box17503_15_gram2519_run8.bind (run row17503Orientation.signs 8 0x3120325421544293924343514251213093a832a8429682a5829551a4a943)) = box17503_15_gram2519_run16 := by decide +kernel

private def box17503_15_gram2519_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2519_run16.bind (run row17503Orientation.signs 7 0x3120325421544293924343514251))).map Grid.toRows)
private def box17503_15_gram2519_run24 : Option (Grid 11) := box17503_15_gram2519_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2519_run24_eq : (box17503_15_gram2519_run16.bind (run row17503Orientation.signs 7 0x3120325421544293924343514251)) = box17503_15_gram2519_run24 := by decide +kernel

private theorem box17503_15_gram2519_run : box17503_15_gram2518_left.bind (run row17503Orientation.signs 31 0x3120325421544293924343514251213093a832a8429682a5829551a4a94354a164514351a25195a893a853a851a851a492a354a1a381a251a94121703210) = box17503_15_gram2519_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x3120325421544293924343514251213093a832a8429682a5829551a4a94354a164514351a25195a893a853a851a851a492a354a1a381a251a94121703210 box17503_15_gram2519_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x3120325421544293924343514251213093a832a8429682a5829551a4a94354a164514351a25195a893a853a851a8 box17503_15_gram2519_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x3120325421544293924343514251213093a832a8429682a5829551a4a943 box17503_15_gram2519_run16_eq (box17503_15_gram2519_run24_eq)))

def box17503_15_gram2519 : Tree 11 := .close 31 0x3120325421544293924343514251213093a832a8429682a5829551a4a94354a164514351a25195a893a853a851a851a492a354a1a381a251a94121703210
private theorem box17503_15_gram2519_checked : box17503_15_gram2519.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2518_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2519_run (by decide +kernel)

private def box17503_15_gram2520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2518_right.bind (run row17503Orientation.signs 8 0x312032a921a993a892a3a293a9434351a251217093a853a851a891a451a471837083a94387a154a1a3813210))).map Grid.toRows)
private def box17503_15_gram2520_run0 : Option (Grid 11) := box17503_15_gram2520_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2520_run0_eq : (box17503_15_gram2518_right.bind (run row17503Orientation.signs 8 0x312032a921a993a892a3a293a9434351a251217093a853a851a891a451a471837083a94387a154a1a3813210)) = box17503_15_gram2520_run0 := by decide +kernel

private def box17503_15_gram2520_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2520_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a892a3a293a9434351a251217093a853a851a891a4))).map Grid.toRows)
private def box17503_15_gram2520_run8 : Option (Grid 11) := box17503_15_gram2520_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2520_run8_eq : (box17503_15_gram2520_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a892a3a293a9434351a251217093a853a851a891a4)) = box17503_15_gram2520_run8 := by decide +kernel

private def box17503_15_gram2520_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2520_run8.bind (run row17503Orientation.signs 6 0x312032a921a993a892a3a293))).map Grid.toRows)
private def box17503_15_gram2520_run16 : Option (Grid 11) := box17503_15_gram2520_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2520_run16_eq : (box17503_15_gram2520_run8.bind (run row17503Orientation.signs 6 0x312032a921a993a892a3a293)) = box17503_15_gram2520_run16 := by decide +kernel

private theorem box17503_15_gram2520_run : box17503_15_gram2518_right.bind (run row17503Orientation.signs 22 0x312032a921a993a892a3a293a9434351a251217093a853a851a891a451a471837083a94387a154a1a3813210) = box17503_15_gram2520_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x312032a921a993a892a3a293a9434351a251217093a853a851a891a451a471837083a94387a154a1a3813210 box17503_15_gram2520_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a921a993a892a3a293a9434351a251217093a853a851a891a4 box17503_15_gram2520_run8_eq (box17503_15_gram2520_run16_eq))

def box17503_15_gram2520 : Tree 11 := .close 22 0x312032a921a993a892a3a293a9434351a251217093a853a851a891a451a471837083a94387a154a1a3813210
private theorem box17503_15_gram2520_checked : box17503_15_gram2520.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2518_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2520_run (by decide +kernel)

def box17503_15_gram2518 : Tree 11 := .split 33 0x7251217091a451a46194a94354a1657164517251217093a851a46194a94375a1657143517251215064a993a8718375a154a1503153a851a887a371837083a3818031 1 10 (158120333435148) box17503_15_gram2519 box17503_15_gram2520
private theorem box17503_15_gram2518_checked : box17503_15_gram2518.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2517_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2518_run box17503_15_gram2518_left_eq box17503_15_gram2518_right_eq box17503_15_gram2519_checked box17503_15_gram2520_checked

private def box17503_15_gram2521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2517_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_15_gram2521_run0 : Option (Grid 11) := box17503_15_gram2521_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2521_run0_eq : (box17503_15_gram2517_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_15_gram2521_run0 := by decide +kernel

private theorem box17503_15_gram2521_run : box17503_15_gram2517_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_15_gram2521_run0 :=
  box17503_15_gram2521_run0_eq

def box17503_15_gram2521 : Tree 11 := .close 1 0x8051
private theorem box17503_15_gram2521_checked : box17503_15_gram2521.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2517_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2521_run (by decide +kernel)

def box17503_15_gram2517 : Tree 11 := .split 4 0x91a861a870a887a3 1 8 (189161105121101) box17503_15_gram2518 box17503_15_gram2521
private theorem box17503_15_gram2517_checked : box17503_15_gram2517.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2515_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2517_run box17503_15_gram2517_left_eq box17503_15_gram2517_right_eq box17503_15_gram2518_checked box17503_15_gram2521_checked

def box17503_15_gram2515 : Tree 11 := .split 2 0x91a4a941 8 10 (-66030530111298) box17503_15_gram2516 box17503_15_gram2517
private theorem box17503_15_gram2515_checked : box17503_15_gram2515.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2514_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2515_run box17503_15_gram2515_left_eq box17503_15_gram2515_right_eq box17503_15_gram2516_checked box17503_15_gram2517_checked

private def box17503_15_gram2522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2514_right.bind (run row17503Orientation.signs 3 0x108551a454a1))).map Grid.toRows)
private def box17503_15_gram2522_run0 : Option (Grid 11) := box17503_15_gram2522_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2522_run0_eq : (box17503_15_gram2514_right.bind (run row17503Orientation.signs 3 0x108551a454a1)) = box17503_15_gram2522_run0 := by decide +kernel

private theorem box17503_15_gram2522_run : box17503_15_gram2514_right.bind (run row17503Orientation.signs 3 0x108551a454a1) = box17503_15_gram2522_run0 :=
  box17503_15_gram2522_run0_eq

def box17503_15_gram2522 : Tree 11 := .close 3 0x108551a454a1
private theorem box17503_15_gram2522_checked : box17503_15_gram2522.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2514_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2522_run (by decide +kernel)

def box17503_15_gram2514 : Tree 11 := .split 15 0x51a495a354a193a853a8519851a4a941a31091a891a487a1a981a0818031 1 10 (164259653656738) box17503_15_gram2515 box17503_15_gram2522
theorem box17503_15_gram2514_checked : box17503_15_gram2514.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2482_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2514_run box17503_15_gram2514_left_eq box17503_15_gram2514_right_eq box17503_15_gram2515_checked box17503_15_gram2522_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
