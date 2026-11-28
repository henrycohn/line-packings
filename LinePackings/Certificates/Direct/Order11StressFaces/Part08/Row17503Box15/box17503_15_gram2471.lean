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
private def box17503_15_gram2471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2470_left.bind (run row17503Orientation.signs 8 0x91a451a454a1a94151a491a891a487a1a981))).map Grid.toRows)
private def box17503_15_gram2471_run0 : Option (Grid 11) := box17503_15_gram2471_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2471_run0_eq : (box17503_15_gram2470_left.bind (run row17503Orientation.signs 8 0x91a451a454a1a94151a491a891a487a1a981)) = box17503_15_gram2471_run0 := by decide +kernel

private def box17503_15_gram2471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2471_run0.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_15_gram2471_run8 : Option (Grid 11) := box17503_15_gram2471_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2471_run8_eq : (box17503_15_gram2471_run0.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_15_gram2471_run8 := by decide +kernel

private theorem box17503_15_gram2471_run : box17503_15_gram2470_left.bind (run row17503Orientation.signs 9 0x91a451a454a1a94151a491a891a487a1a981) = box17503_15_gram2471_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91a451a454a1a94151a491a891a487a1a981 box17503_15_gram2471_run0_eq (box17503_15_gram2471_run8_eq)

private def box17503_15_gram2471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2471_run8 0 0 1 8 (177226635255925) false).map Grid.toRows)
private def box17503_15_gram2471_left : Option (Grid 11) := box17503_15_gram2471_leftRows.map Grid.ofRows
private theorem box17503_15_gram2471_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2471_run8 0 0 1 8 (177226635255925) false = box17503_15_gram2471_left := by decide +kernel

private def box17503_15_gram2471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2471_run8 0 0 1 8 (177226635255925) true).map Grid.toRows)
private def box17503_15_gram2471_right : Option (Grid 11) := box17503_15_gram2471_rightRows.map Grid.ofRows
private theorem box17503_15_gram2471_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2471_run8 0 0 1 8 (177226635255925) true = box17503_15_gram2471_right := by decide +kernel

private def box17503_15_gram2472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2471_left.bind (run row17503Orientation.signs 8 0x503153a851987183a3819381a0818031))).map Grid.toRows)
private def box17503_15_gram2472_run0 : Option (Grid 11) := box17503_15_gram2472_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2472_run0_eq : (box17503_15_gram2471_left.bind (run row17503Orientation.signs 8 0x503153a851987183a3819381a0818031)) = box17503_15_gram2472_run0 := by decide +kernel

private theorem box17503_15_gram2472_run : box17503_15_gram2471_left.bind (run row17503Orientation.signs 8 0x503153a851987183a3819381a0818031) = box17503_15_gram2472_run0 :=
  box17503_15_gram2472_run0_eq

private def box17503_15_gram2472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2472_run0 0 0 1 10 (164259653656738) false).map Grid.toRows)
private def box17503_15_gram2472_left : Option (Grid 11) := box17503_15_gram2472_leftRows.map Grid.ofRows
private theorem box17503_15_gram2472_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2472_run0 0 0 1 10 (164259653656738) false = box17503_15_gram2472_left := by decide +kernel

private def box17503_15_gram2472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2472_run0 0 0 1 10 (164259653656738) true).map Grid.toRows)
private def box17503_15_gram2472_right : Option (Grid 11) := box17503_15_gram2472_rightRows.map Grid.ofRows
private theorem box17503_15_gram2472_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2472_run0 0 0 1 10 (164259653656738) true = box17503_15_gram2472_right := by decide +kernel

private def box17503_15_gram2473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2472_left.bind (run row17503Orientation.signs 4 0x95a340a1a941a031))).map Grid.toRows)
private def box17503_15_gram2473_run0 : Option (Grid 11) := box17503_15_gram2473_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2473_run0_eq : (box17503_15_gram2472_left.bind (run row17503Orientation.signs 4 0x95a340a1a941a031)) = box17503_15_gram2473_run0 := by decide +kernel

private theorem box17503_15_gram2473_run : box17503_15_gram2472_left.bind (run row17503Orientation.signs 4 0x95a340a1a941a031) = box17503_15_gram2473_run0 :=
  box17503_15_gram2473_run0_eq

private def box17503_15_gram2473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2473_run0 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram2473_left : Option (Grid 11) := box17503_15_gram2473_leftRows.map Grid.ofRows
private theorem box17503_15_gram2473_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2473_run0 0 0 8 10 (-90587810997658) false = box17503_15_gram2473_left := by decide +kernel

private def box17503_15_gram2473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2473_run0 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram2473_right : Option (Grid 11) := box17503_15_gram2473_rightRows.map Grid.ofRows
private theorem box17503_15_gram2473_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2473_run0 0 0 8 10 (-90587810997658) true = box17503_15_gram2473_right := by decide +kernel

private def box17503_15_gram2474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2473_left.bind (run row17503Orientation.signs 8 0x93109062605292717261725121305098608432549062605275a154a1324086a9429651a460849243a6819381867143514251659851984296619454a192717251903164802150321097a895a8519891a451a46084605275a154a18491a9412150659895a853a8519886a7a69791a451a497a154a1a941a31095a891a861a851a850a891a487a184a1a981a081))).map Grid.toRows)
private def box17503_15_gram2474_run0 : Option (Grid 11) := box17503_15_gram2474_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2474_run0_eq : (box17503_15_gram2473_left.bind (run row17503Orientation.signs 8 0x93109062605292717261725121305098608432549062605275a154a1324086a9429651a460849243a6819381867143514251659851984296619454a192717251903164802150321097a895a8519891a451a46084605275a154a18491a9412150659895a853a8519886a7a69791a451a497a154a1a941a31095a891a861a851a850a891a487a184a1a981a081)) = box17503_15_gram2474_run0 := by decide +kernel

private def box17503_15_gram2474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2474_run0.bind (run row17503Orientation.signs 8 0x93109062605292717261725121305098608432549062605275a154a1324086a9429651a460849243a6819381867143514251659851984296619454a192717251903164802150321097a895a8519891a451a46084605275a154a18491a9412150659895a853a8519886a7a69791a451a497a154a1a941a31095a891a8))).map Grid.toRows)
private def box17503_15_gram2474_run8 : Option (Grid 11) := box17503_15_gram2474_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2474_run8_eq : (box17503_15_gram2474_run0.bind (run row17503Orientation.signs 8 0x93109062605292717261725121305098608432549062605275a154a1324086a9429651a460849243a6819381867143514251659851984296619454a192717251903164802150321097a895a8519891a451a46084605275a154a18491a9412150659895a853a8519886a7a69791a451a497a154a1a941a31095a891a8)) = box17503_15_gram2474_run8 := by decide +kernel

private def box17503_15_gram2474_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2474_run8.bind (run row17503Orientation.signs 8 0x93109062605292717261725121305098608432549062605275a154a1324086a9429651a460849243a6819381867143514251659851984296619454a192717251903164802150321097a895a8519891a451a46084605275a154a18491a9412150659895a853a8519886a7a697))).map Grid.toRows)
private def box17503_15_gram2474_run16 : Option (Grid 11) := box17503_15_gram2474_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2474_run16_eq : (box17503_15_gram2474_run8.bind (run row17503Orientation.signs 8 0x93109062605292717261725121305098608432549062605275a154a1324086a9429651a460849243a6819381867143514251659851984296619454a192717251903164802150321097a895a8519891a451a46084605275a154a18491a9412150659895a853a8519886a7a697)) = box17503_15_gram2474_run16 := by decide +kernel

private def box17503_15_gram2474_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2474_run16.bind (run row17503Orientation.signs 8 0x93109062605292717261725121305098608432549062605275a154a1324086a9429651a460849243a6819381867143514251659851984296619454a192717251903164802150321097a895a8519891a451a46084605275a154a18491))).map Grid.toRows)
private def box17503_15_gram2474_run24 : Option (Grid 11) := box17503_15_gram2474_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2474_run24_eq : (box17503_15_gram2474_run16.bind (run row17503Orientation.signs 8 0x93109062605292717261725121305098608432549062605275a154a1324086a9429651a460849243a6819381867143514251659851984296619454a192717251903164802150321097a895a8519891a451a46084605275a154a18491)) = box17503_15_gram2474_run24 := by decide +kernel

private def box17503_15_gram2474_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2474_run24.bind (run row17503Orientation.signs 8 0x93109062605292717261725121305098608432549062605275a154a1324086a9429651a460849243a6819381867143514251659851984296619454a192717251903164802150321097a895a8))).map Grid.toRows)
private def box17503_15_gram2474_run32 : Option (Grid 11) := box17503_15_gram2474_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2474_run32_eq : (box17503_15_gram2474_run24.bind (run row17503Orientation.signs 8 0x93109062605292717261725121305098608432549062605275a154a1324086a9429651a460849243a6819381867143514251659851984296619454a192717251903164802150321097a895a8)) = box17503_15_gram2474_run32 := by decide +kernel

private def box17503_15_gram2474_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2474_run32.bind (run row17503Orientation.signs 8 0x93109062605292717261725121305098608432549062605275a154a1324086a9429651a460849243a6819381867143514251659851984296619454a1))).map Grid.toRows)
private def box17503_15_gram2474_run40 : Option (Grid 11) := box17503_15_gram2474_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2474_run40_eq : (box17503_15_gram2474_run32.bind (run row17503Orientation.signs 8 0x93109062605292717261725121305098608432549062605275a154a1324086a9429651a460849243a6819381867143514251659851984296619454a1)) = box17503_15_gram2474_run40 := by decide +kernel

private def box17503_15_gram2474_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2474_run40.bind (run row17503Orientation.signs 8 0x93109062605292717261725121305098608432549062605275a154a1324086a9429651a460849243a6819381))).map Grid.toRows)
private def box17503_15_gram2474_run48 : Option (Grid 11) := box17503_15_gram2474_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2474_run48_eq : (box17503_15_gram2474_run40.bind (run row17503Orientation.signs 8 0x93109062605292717261725121305098608432549062605275a154a1324086a9429651a460849243a6819381)) = box17503_15_gram2474_run48 := by decide +kernel

private def box17503_15_gram2474_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2474_run48.bind (run row17503Orientation.signs 8 0x93109062605292717261725121305098608432549062605275a154a1))).map Grid.toRows)
private def box17503_15_gram2474_run56 : Option (Grid 11) := box17503_15_gram2474_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2474_run56_eq : (box17503_15_gram2474_run48.bind (run row17503Orientation.signs 8 0x93109062605292717261725121305098608432549062605275a154a1)) = box17503_15_gram2474_run56 := by decide +kernel

private def box17503_15_gram2474_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2474_run56.bind (run row17503Orientation.signs 6 0x931090626052927172617251))).map Grid.toRows)
private def box17503_15_gram2474_run64 : Option (Grid 11) := box17503_15_gram2474_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2474_run64_eq : (box17503_15_gram2474_run56.bind (run row17503Orientation.signs 6 0x931090626052927172617251)) = box17503_15_gram2474_run64 := by decide +kernel

private theorem box17503_15_gram2474_run : box17503_15_gram2473_left.bind (run row17503Orientation.signs 70 0x93109062605292717261725121305098608432549062605275a154a1324086a9429651a460849243a6819381867143514251659851984296619454a192717251903164802150321097a895a8519891a451a46084605275a154a18491a9412150659895a853a8519886a7a69791a451a497a154a1a941a31095a891a861a851a850a891a487a184a1a981a081) = box17503_15_gram2474_run64 :=
  run_from_eq row17503Orientation.signs 8 62 0x93109062605292717261725121305098608432549062605275a154a1324086a9429651a460849243a6819381867143514251659851984296619454a192717251903164802150321097a895a8519891a451a46084605275a154a18491a9412150659895a853a8519886a7a69791a451a497a154a1a941a31095a891a861a851a850a891a487a184a1a981a081 box17503_15_gram2474_run0_eq (run_from_eq row17503Orientation.signs 8 54 0x93109062605292717261725121305098608432549062605275a154a1324086a9429651a460849243a6819381867143514251659851984296619454a192717251903164802150321097a895a8519891a451a46084605275a154a18491a9412150659895a853a8519886a7a69791a451a497a154a1a941a31095a891a8 box17503_15_gram2474_run8_eq (run_from_eq row17503Orientation.signs 8 46 0x93109062605292717261725121305098608432549062605275a154a1324086a9429651a460849243a6819381867143514251659851984296619454a192717251903164802150321097a895a8519891a451a46084605275a154a18491a9412150659895a853a8519886a7a697 box17503_15_gram2474_run16_eq (run_from_eq row17503Orientation.signs 8 38 0x93109062605292717261725121305098608432549062605275a154a1324086a9429651a460849243a6819381867143514251659851984296619454a192717251903164802150321097a895a8519891a451a46084605275a154a18491 box17503_15_gram2474_run24_eq (run_from_eq row17503Orientation.signs 8 30 0x93109062605292717261725121305098608432549062605275a154a1324086a9429651a460849243a6819381867143514251659851984296619454a192717251903164802150321097a895a8 box17503_15_gram2474_run32_eq (run_from_eq row17503Orientation.signs 8 22 0x93109062605292717261725121305098608432549062605275a154a1324086a9429651a460849243a6819381867143514251659851984296619454a1 box17503_15_gram2474_run40_eq (run_from_eq row17503Orientation.signs 8 14 0x93109062605292717261725121305098608432549062605275a154a1324086a9429651a460849243a6819381 box17503_15_gram2474_run48_eq (run_from_eq row17503Orientation.signs 8 6 0x93109062605292717261725121305098608432549062605275a154a1 box17503_15_gram2474_run56_eq (box17503_15_gram2474_run64_eq))))))))

def box17503_15_gram2474 : Tree 11 := .close 70 0x93109062605292717261725121305098608432549062605275a154a1324086a9429651a460849243a6819381867143514251659851984296619454a192717251903164802150321097a895a8519891a451a46084605275a154a18491a9412150659895a853a8519886a7a69791a451a497a154a1a941a31095a891a861a851a850a891a487a184a1a981a081
private theorem box17503_15_gram2474_checked : box17503_15_gram2474.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2473_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2474_run (by decide +kernel)

private def box17503_15_gram2475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2473_right.bind (run row17503Orientation.signs 7 0x91a454a1903191a861a851a886a7))).map Grid.toRows)
private def box17503_15_gram2475_run0 : Option (Grid 11) := box17503_15_gram2475_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2475_run0_eq : (box17503_15_gram2473_right.bind (run row17503Orientation.signs 7 0x91a454a1903191a861a851a886a7)) = box17503_15_gram2475_run0 := by decide +kernel

private theorem box17503_15_gram2475_run : box17503_15_gram2473_right.bind (run row17503Orientation.signs 7 0x91a454a1903191a861a851a886a7) = box17503_15_gram2475_run0 :=
  box17503_15_gram2475_run0_eq

private def box17503_15_gram2475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2475_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2475_left : Option (Grid 11) := box17503_15_gram2475_leftRows.map Grid.ofRows
private theorem box17503_15_gram2475_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2475_run0 0 0 1 8 (165292165390749) false = box17503_15_gram2475_left := by decide +kernel

private def box17503_15_gram2475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2475_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2475_right : Option (Grid 11) := box17503_15_gram2475_rightRows.map Grid.ofRows
private theorem box17503_15_gram2475_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2475_run0 0 0 1 8 (165292165390749) true = box17503_15_gram2475_right := by decide +kernel

private def box17503_15_gram2476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2475_left.bind (run row17503Orientation.signs 8 0x619464806084867161946480867161946480867161946480867151a461946480605250a85198718384a18491a0818031))).map Grid.toRows)
private def box17503_15_gram2476_run0 : Option (Grid 11) := box17503_15_gram2476_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2476_run0_eq : (box17503_15_gram2475_left.bind (run row17503Orientation.signs 8 0x619464806084867161946480867161946480867161946480867151a461946480605250a85198718384a18491a0818031)) = box17503_15_gram2476_run0 := by decide +kernel

private def box17503_15_gram2476_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2476_run0.bind (run row17503Orientation.signs 8 0x619464806084867161946480867161946480867161946480867151a461946480))).map Grid.toRows)
private def box17503_15_gram2476_run8 : Option (Grid 11) := box17503_15_gram2476_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2476_run8_eq : (box17503_15_gram2476_run0.bind (run row17503Orientation.signs 8 0x619464806084867161946480867161946480867161946480867151a461946480)) = box17503_15_gram2476_run8 := by decide +kernel

private def box17503_15_gram2476_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2476_run8.bind (run row17503Orientation.signs 8 0x61946480608486716194648086716194))).map Grid.toRows)
private def box17503_15_gram2476_run16 : Option (Grid 11) := box17503_15_gram2476_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2476_run16_eq : (box17503_15_gram2476_run8.bind (run row17503Orientation.signs 8 0x61946480608486716194648086716194)) = box17503_15_gram2476_run16 := by decide +kernel

private theorem box17503_15_gram2476_run : box17503_15_gram2475_left.bind (run row17503Orientation.signs 24 0x619464806084867161946480867161946480867161946480867151a461946480605250a85198718384a18491a0818031) = box17503_15_gram2476_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x619464806084867161946480867161946480867161946480867151a461946480605250a85198718384a18491a0818031 box17503_15_gram2476_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x619464806084867161946480867161946480867161946480867151a461946480 box17503_15_gram2476_run8_eq (box17503_15_gram2476_run16_eq))

private def box17503_15_gram2476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2476_run16 0 0 1 10 (158120333435148) false).map Grid.toRows)
private def box17503_15_gram2476_left : Option (Grid 11) := box17503_15_gram2476_leftRows.map Grid.ofRows
private theorem box17503_15_gram2476_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2476_run16 0 0 1 10 (158120333435148) false = box17503_15_gram2476_left := by decide +kernel

private def box17503_15_gram2476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2476_run16 0 0 1 10 (158120333435148) true).map Grid.toRows)
private def box17503_15_gram2476_right : Option (Grid 11) := box17503_15_gram2476_rightRows.map Grid.ofRows
private theorem box17503_15_gram2476_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2476_run16 0 0 1 10 (158120333435148) true = box17503_15_gram2476_right := by decide +kernel

private def box17503_15_gram2477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2476_left.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a2934293a2534253a94332404296928532546480824042966084924393818671425164802150321095a8429691a451a461946084a943605254a192a193814381a2516480215053a851a850a891a451a4608484a154a140a1a3818671a941a031))).map Grid.toRows)
private def box17503_15_gram2477_run0 : Option (Grid 11) := box17503_15_gram2477_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2477_run0_eq : (box17503_15_gram2476_left.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a2934293a2534253a94332404296928532546480824042966084924393818671425164802150321095a8429691a451a461946084a943605254a192a193814381a2516480215053a851a850a891a451a4608484a154a140a1a3818671a941a031)) = box17503_15_gram2477_run0 := by decide +kernel

private def box17503_15_gram2477_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2477_run0.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a2934293a2534253a94332404296928532546480824042966084924393818671425164802150321095a8429691a451a461946084a943605254a192a193814381a2516480215053a851a850a891a451a4))).map Grid.toRows)
private def box17503_15_gram2477_run8 : Option (Grid 11) := box17503_15_gram2477_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2477_run8_eq : (box17503_15_gram2477_run0.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a2934293a2534253a94332404296928532546480824042966084924393818671425164802150321095a8429691a451a461946084a943605254a192a193814381a2516480215053a851a850a891a451a4)) = box17503_15_gram2477_run8 := by decide +kernel

private def box17503_15_gram2477_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2477_run8.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a2934293a2534253a94332404296928532546480824042966084924393818671425164802150321095a8429691a451a461946084a943605254a192a193814381))).map Grid.toRows)
private def box17503_15_gram2477_run16 : Option (Grid 11) := box17503_15_gram2477_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2477_run16_eq : (box17503_15_gram2477_run8.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a2934293a2534253a94332404296928532546480824042966084924393818671425164802150321095a8429691a451a461946084a943605254a192a193814381)) = box17503_15_gram2477_run16 := by decide +kernel

private def box17503_15_gram2477_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2477_run16.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a2934293a2534253a94332404296928532546480824042966084924393818671425164802150321095a8429691a451a4))).map Grid.toRows)
private def box17503_15_gram2477_run24 : Option (Grid 11) := box17503_15_gram2477_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2477_run24_eq : (box17503_15_gram2477_run16.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a2934293a2534253a94332404296928532546480824042966084924393818671425164802150321095a8429691a451a4)) = box17503_15_gram2477_run24 := by decide +kernel

private def box17503_15_gram2477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2477_run24.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a2934293a2534253a94332404296928532546480824042966084924393818671))).map Grid.toRows)
private def box17503_15_gram2477_run32 : Option (Grid 11) := box17503_15_gram2477_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2477_run32_eq : (box17503_15_gram2477_run24.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a2934293a2534253a94332404296928532546480824042966084924393818671)) = box17503_15_gram2477_run32 := by decide +kernel

private def box17503_15_gram2477_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2477_run32.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a2934293a2534253a943324042969285))).map Grid.toRows)
private def box17503_15_gram2477_run40 : Option (Grid 11) := box17503_15_gram2477_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2477_run40_eq : (box17503_15_gram2477_run32.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a2934293a2534253a943324042969285)) = box17503_15_gram2477_run40 := by decide +kernel

private def box17503_15_gram2477_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2477_run40.bind (run row17503Orientation.signs 5 0x312032a9a28521a482a3))).map Grid.toRows)
private def box17503_15_gram2477_run48 : Option (Grid 11) := box17503_15_gram2477_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2477_run48_eq : (box17503_15_gram2477_run40.bind (run row17503Orientation.signs 5 0x312032a9a28521a482a3)) = box17503_15_gram2477_run48 := by decide +kernel

private theorem box17503_15_gram2477_run : box17503_15_gram2476_left.bind (run row17503Orientation.signs 53 0x312032a9a28521a482a3a2934293a2534253a94332404296928532546480824042966084924393818671425164802150321095a8429691a451a461946084a943605254a192a193814381a2516480215053a851a850a891a451a4608484a154a140a1a3818671a941a031) = box17503_15_gram2477_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x312032a9a28521a482a3a2934293a2534253a94332404296928532546480824042966084924393818671425164802150321095a8429691a451a461946084a943605254a192a193814381a2516480215053a851a850a891a451a4608484a154a140a1a3818671a941a031 box17503_15_gram2477_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x312032a9a28521a482a3a2934293a2534253a94332404296928532546480824042966084924393818671425164802150321095a8429691a451a461946084a943605254a192a193814381a2516480215053a851a850a891a451a4 box17503_15_gram2477_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x312032a9a28521a482a3a2934293a2534253a94332404296928532546480824042966084924393818671425164802150321095a8429691a451a461946084a943605254a192a193814381 box17503_15_gram2477_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x312032a9a28521a482a3a2934293a2534253a94332404296928532546480824042966084924393818671425164802150321095a8429691a451a4 box17503_15_gram2477_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x312032a9a28521a482a3a2934293a2534253a94332404296928532546480824042966084924393818671 box17503_15_gram2477_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a9a28521a482a3a2934293a2534253a943324042969285 box17503_15_gram2477_run40_eq (box17503_15_gram2477_run48_eq))))))

def box17503_15_gram2477 : Tree 11 := .close 53 0x312032a9a28521a482a3a2934293a2534253a94332404296928532546480824042966084924393818671425164802150321095a8429691a451a461946084a943605254a192a193814381a2516480215053a851a850a891a451a4608484a154a140a1a3818671a941a031
private theorem box17503_15_gram2477_checked : box17503_15_gram2477.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2476_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2477_run (by decide +kernel)

private def box17503_15_gram2478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2476_right.bind (run row17503Orientation.signs 8 0x9052504290814251918095a8429691a492a39062605254a192a19381a251a9416480215091a851a850a886a791a451a4608487a184a154a140a1a681a381a081a941a031))).map Grid.toRows)
private def box17503_15_gram2478_run0 : Option (Grid 11) := box17503_15_gram2478_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2478_run0_eq : (box17503_15_gram2476_right.bind (run row17503Orientation.signs 8 0x9052504290814251918095a8429691a492a39062605254a192a19381a251a9416480215091a851a850a886a791a451a4608487a184a154a140a1a681a381a081a941a031)) = box17503_15_gram2478_run0 := by decide +kernel

private def box17503_15_gram2478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2478_run0.bind (run row17503Orientation.signs 8 0x9052504290814251918095a8429691a492a39062605254a192a19381a251a9416480215091a851a850a886a791a451a4608487a1))).map Grid.toRows)
private def box17503_15_gram2478_run8 : Option (Grid 11) := box17503_15_gram2478_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2478_run8_eq : (box17503_15_gram2478_run0.bind (run row17503Orientation.signs 8 0x9052504290814251918095a8429691a492a39062605254a192a19381a251a9416480215091a851a850a886a791a451a4608487a1)) = box17503_15_gram2478_run8 := by decide +kernel

private def box17503_15_gram2478_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2478_run8.bind (run row17503Orientation.signs 8 0x9052504290814251918095a8429691a492a39062605254a192a19381a251a94164802150))).map Grid.toRows)
private def box17503_15_gram2478_run16 : Option (Grid 11) := box17503_15_gram2478_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2478_run16_eq : (box17503_15_gram2478_run8.bind (run row17503Orientation.signs 8 0x9052504290814251918095a8429691a492a39062605254a192a19381a251a94164802150)) = box17503_15_gram2478_run16 := by decide +kernel

private def box17503_15_gram2478_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2478_run16.bind (run row17503Orientation.signs 8 0x9052504290814251918095a8429691a492a39062))).map Grid.toRows)
private def box17503_15_gram2478_run24 : Option (Grid 11) := box17503_15_gram2478_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2478_run24_eq : (box17503_15_gram2478_run16.bind (run row17503Orientation.signs 8 0x9052504290814251918095a8429691a492a39062)) = box17503_15_gram2478_run24 := by decide +kernel

private def box17503_15_gram2478_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2478_run24.bind (run row17503Orientation.signs 2 0x90525042))).map Grid.toRows)
private def box17503_15_gram2478_run32 : Option (Grid 11) := box17503_15_gram2478_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2478_run32_eq : (box17503_15_gram2478_run24.bind (run row17503Orientation.signs 2 0x90525042)) = box17503_15_gram2478_run32 := by decide +kernel

private theorem box17503_15_gram2478_run : box17503_15_gram2476_right.bind (run row17503Orientation.signs 34 0x9052504290814251918095a8429691a492a39062605254a192a19381a251a9416480215091a851a850a886a791a451a4608487a184a154a140a1a681a381a081a941a031) = box17503_15_gram2478_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x9052504290814251918095a8429691a492a39062605254a192a19381a251a9416480215091a851a850a886a791a451a4608487a184a154a140a1a681a381a081a941a031 box17503_15_gram2478_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x9052504290814251918095a8429691a492a39062605254a192a19381a251a9416480215091a851a850a886a791a451a4608487a1 box17503_15_gram2478_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x9052504290814251918095a8429691a492a39062605254a192a19381a251a94164802150 box17503_15_gram2478_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x9052504290814251918095a8429691a492a39062 box17503_15_gram2478_run24_eq (box17503_15_gram2478_run32_eq))))

def box17503_15_gram2478 : Tree 11 := .close 34 0x9052504290814251918095a8429691a492a39062605254a192a19381a251a9416480215091a851a850a886a791a451a4608487a184a154a140a1a681a381a081a941a031
private theorem box17503_15_gram2478_checked : box17503_15_gram2478.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2476_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2478_run (by decide +kernel)

def box17503_15_gram2476 : Tree 11 := .split 24 0x619464806084867161946480867161946480867161946480867151a461946480605250a85198718384a18491a0818031 1 10 (158120333435148) box17503_15_gram2477 box17503_15_gram2478
private theorem box17503_15_gram2476_checked : box17503_15_gram2476.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2475_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2476_run box17503_15_gram2476_left_eq box17503_15_gram2476_right_eq box17503_15_gram2477_checked box17503_15_gram2478_checked

private def box17503_15_gram2479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2475_right.bind (run row17503Orientation.signs 8 0x9052504292a19081a251a2412180824021304296829554a19271726172514251325164802130321086a995a8519886a7a69791a46194605275a13251a9416480215097a895a853a891a861a851a850a886a7a69751a487a184a18491a9819781a381a0818031))).map Grid.toRows)
private def box17503_15_gram2479_run0 : Option (Grid 11) := box17503_15_gram2479_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2479_run0_eq : (box17503_15_gram2475_right.bind (run row17503Orientation.signs 8 0x9052504292a19081a251a2412180824021304296829554a19271726172514251325164802130321086a995a8519886a7a69791a46194605275a13251a9416480215097a895a853a891a861a851a850a886a7a69751a487a184a18491a9819781a381a0818031)) = box17503_15_gram2479_run0 := by decide +kernel

private def box17503_15_gram2479_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2479_run0.bind (run row17503Orientation.signs 8 0x9052504292a19081a251a2412180824021304296829554a19271726172514251325164802130321086a995a8519886a7a69791a46194605275a13251a9416480215097a895a853a891a861a851a850a886a7a69751a4))).map Grid.toRows)
private def box17503_15_gram2479_run8 : Option (Grid 11) := box17503_15_gram2479_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2479_run8_eq : (box17503_15_gram2479_run0.bind (run row17503Orientation.signs 8 0x9052504292a19081a251a2412180824021304296829554a19271726172514251325164802130321086a995a8519886a7a69791a46194605275a13251a9416480215097a895a853a891a861a851a850a886a7a69751a4)) = box17503_15_gram2479_run8 := by decide +kernel

private def box17503_15_gram2479_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2479_run8.bind (run row17503Orientation.signs 8 0x9052504292a19081a251a2412180824021304296829554a19271726172514251325164802130321086a995a8519886a7a69791a46194605275a13251a9416480215097a895a8))).map Grid.toRows)
private def box17503_15_gram2479_run16 : Option (Grid 11) := box17503_15_gram2479_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2479_run16_eq : (box17503_15_gram2479_run8.bind (run row17503Orientation.signs 8 0x9052504292a19081a251a2412180824021304296829554a19271726172514251325164802130321086a995a8519886a7a69791a46194605275a13251a9416480215097a895a8)) = box17503_15_gram2479_run16 := by decide +kernel

private def box17503_15_gram2479_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2479_run16.bind (run row17503Orientation.signs 8 0x9052504292a19081a251a2412180824021304296829554a19271726172514251325164802130321086a995a8519886a7a69791a46194))).map Grid.toRows)
private def box17503_15_gram2479_run24 : Option (Grid 11) := box17503_15_gram2479_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2479_run24_eq : (box17503_15_gram2479_run16.bind (run row17503Orientation.signs 8 0x9052504292a19081a251a2412180824021304296829554a19271726172514251325164802130321086a995a8519886a7a69791a46194)) = box17503_15_gram2479_run24 := by decide +kernel

private def box17503_15_gram2479_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2479_run24.bind (run row17503Orientation.signs 8 0x9052504292a19081a251a2412180824021304296829554a19271726172514251325164802130))).map Grid.toRows)
private def box17503_15_gram2479_run32 : Option (Grid 11) := box17503_15_gram2479_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2479_run32_eq : (box17503_15_gram2479_run24.bind (run row17503Orientation.signs 8 0x9052504292a19081a251a2412180824021304296829554a19271726172514251325164802130)) = box17503_15_gram2479_run32 := by decide +kernel

private def box17503_15_gram2479_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2479_run32.bind (run row17503Orientation.signs 8 0x9052504292a19081a251a24121808240213042968295))).map Grid.toRows)
private def box17503_15_gram2479_run40 : Option (Grid 11) := box17503_15_gram2479_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2479_run40_eq : (box17503_15_gram2479_run32.bind (run row17503Orientation.signs 8 0x9052504292a19081a251a24121808240213042968295)) = box17503_15_gram2479_run40 := by decide +kernel

private def box17503_15_gram2479_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2479_run40.bind (run row17503Orientation.signs 3 0x9052504292a1))).map Grid.toRows)
private def box17503_15_gram2479_run48 : Option (Grid 11) := box17503_15_gram2479_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2479_run48_eq : (box17503_15_gram2479_run40.bind (run row17503Orientation.signs 3 0x9052504292a1)) = box17503_15_gram2479_run48 := by decide +kernel

private theorem box17503_15_gram2479_run : box17503_15_gram2475_right.bind (run row17503Orientation.signs 51 0x9052504292a19081a251a2412180824021304296829554a19271726172514251325164802130321086a995a8519886a7a69791a46194605275a13251a9416480215097a895a853a891a861a851a850a886a7a69751a487a184a18491a9819781a381a0818031) = box17503_15_gram2479_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x9052504292a19081a251a2412180824021304296829554a19271726172514251325164802130321086a995a8519886a7a69791a46194605275a13251a9416480215097a895a853a891a861a851a850a886a7a69751a487a184a18491a9819781a381a0818031 box17503_15_gram2479_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x9052504292a19081a251a2412180824021304296829554a19271726172514251325164802130321086a995a8519886a7a69791a46194605275a13251a9416480215097a895a853a891a861a851a850a886a7a69751a4 box17503_15_gram2479_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x9052504292a19081a251a2412180824021304296829554a19271726172514251325164802130321086a995a8519886a7a69791a46194605275a13251a9416480215097a895a8 box17503_15_gram2479_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x9052504292a19081a251a2412180824021304296829554a19271726172514251325164802130321086a995a8519886a7a69791a46194 box17503_15_gram2479_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x9052504292a19081a251a2412180824021304296829554a19271726172514251325164802130 box17503_15_gram2479_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x9052504292a19081a251a24121808240213042968295 box17503_15_gram2479_run40_eq (box17503_15_gram2479_run48_eq))))))

def box17503_15_gram2479 : Tree 11 := .close 51 0x9052504292a19081a251a2412180824021304296829554a19271726172514251325164802130321086a995a8519886a7a69791a46194605275a13251a9416480215097a895a853a891a861a851a850a886a7a69751a487a184a18491a9819781a381a0818031
private theorem box17503_15_gram2479_checked : box17503_15_gram2479.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2475_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2479_run (by decide +kernel)

def box17503_15_gram2475 : Tree 11 := .split 7 0x91a454a1903191a861a851a886a7 1 8 (165292165390749) box17503_15_gram2476 box17503_15_gram2479
private theorem box17503_15_gram2475_checked : box17503_15_gram2475.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2473_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2475_run box17503_15_gram2475_left_eq box17503_15_gram2475_right_eq box17503_15_gram2476_checked box17503_15_gram2479_checked

def box17503_15_gram2473 : Tree 11 := .split 4 0x95a340a1a941a031 8 10 (-90587810997658) box17503_15_gram2474 box17503_15_gram2475
private theorem box17503_15_gram2473_checked : box17503_15_gram2473.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2472_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2473_run box17503_15_gram2473_left_eq box17503_15_gram2473_right_eq box17503_15_gram2474_checked box17503_15_gram2475_checked

private def box17503_15_gram2480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2472_right.bind (run row17503Orientation.signs 8 0x321032a882a521a482a3a2934293a253425392434251a94121503240429651a454a1938192714351a2517251425150316480215097a853a8519886a7a69791a451a495a3605297a154a18491a941a31091a850a891a487a175a184a140a1a081a941a031))).map Grid.toRows)
private def box17503_15_gram2480_run0 : Option (Grid 11) := box17503_15_gram2480_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2480_run0_eq : (box17503_15_gram2472_right.bind (run row17503Orientation.signs 8 0x321032a882a521a482a3a2934293a253425392434251a94121503240429651a454a1938192714351a2517251425150316480215097a853a8519886a7a69791a451a495a3605297a154a18491a941a31091a850a891a487a175a184a140a1a081a941a031)) = box17503_15_gram2480_run0 := by decide +kernel

private def box17503_15_gram2480_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2480_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a482a3a2934293a253425392434251a94121503240429651a454a1938192714351a2517251425150316480215097a853a8519886a7a69791a451a495a3605297a154a18491a941a31091a850a8))).map Grid.toRows)
private def box17503_15_gram2480_run8 : Option (Grid 11) := box17503_15_gram2480_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2480_run8_eq : (box17503_15_gram2480_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a482a3a2934293a253425392434251a94121503240429651a454a1938192714351a2517251425150316480215097a853a8519886a7a69791a451a495a3605297a154a18491a941a31091a850a8)) = box17503_15_gram2480_run8 := by decide +kernel

private def box17503_15_gram2480_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2480_run8.bind (run row17503Orientation.signs 8 0x321032a882a521a482a3a2934293a253425392434251a94121503240429651a454a1938192714351a2517251425150316480215097a853a8519886a7a69791a451a495a3))).map Grid.toRows)
private def box17503_15_gram2480_run16 : Option (Grid 11) := box17503_15_gram2480_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2480_run16_eq : (box17503_15_gram2480_run8.bind (run row17503Orientation.signs 8 0x321032a882a521a482a3a2934293a253425392434251a94121503240429651a454a1938192714351a2517251425150316480215097a853a8519886a7a69791a451a495a3)) = box17503_15_gram2480_run16 := by decide +kernel

private def box17503_15_gram2480_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2480_run16.bind (run row17503Orientation.signs 8 0x321032a882a521a482a3a2934293a253425392434251a94121503240429651a454a1938192714351a25172514251503164802150))).map Grid.toRows)
private def box17503_15_gram2480_run24 : Option (Grid 11) := box17503_15_gram2480_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2480_run24_eq : (box17503_15_gram2480_run16.bind (run row17503Orientation.signs 8 0x321032a882a521a482a3a2934293a253425392434251a94121503240429651a454a1938192714351a25172514251503164802150)) = box17503_15_gram2480_run24 := by decide +kernel

private def box17503_15_gram2480_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2480_run24.bind (run row17503Orientation.signs 8 0x321032a882a521a482a3a2934293a253425392434251a94121503240429651a454a19381))).map Grid.toRows)
private def box17503_15_gram2480_run32 : Option (Grid 11) := box17503_15_gram2480_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2480_run32_eq : (box17503_15_gram2480_run24.bind (run row17503Orientation.signs 8 0x321032a882a521a482a3a2934293a253425392434251a94121503240429651a454a19381)) = box17503_15_gram2480_run32 := by decide +kernel

private def box17503_15_gram2480_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2480_run32.bind (run row17503Orientation.signs 8 0x321032a882a521a482a3a2934293a25342539243))).map Grid.toRows)
private def box17503_15_gram2480_run40 : Option (Grid 11) := box17503_15_gram2480_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2480_run40_eq : (box17503_15_gram2480_run32.bind (run row17503Orientation.signs 8 0x321032a882a521a482a3a2934293a25342539243)) = box17503_15_gram2480_run40 := by decide +kernel

private def box17503_15_gram2480_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2480_run40.bind (run row17503Orientation.signs 2 0x321032a8))).map Grid.toRows)
private def box17503_15_gram2480_run48 : Option (Grid 11) := box17503_15_gram2480_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2480_run48_eq : (box17503_15_gram2480_run40.bind (run row17503Orientation.signs 2 0x321032a8)) = box17503_15_gram2480_run48 := by decide +kernel

private theorem box17503_15_gram2480_run : box17503_15_gram2472_right.bind (run row17503Orientation.signs 50 0x321032a882a521a482a3a2934293a253425392434251a94121503240429651a454a1938192714351a2517251425150316480215097a853a8519886a7a69791a451a495a3605297a154a18491a941a31091a850a891a487a175a184a140a1a081a941a031) = box17503_15_gram2480_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x321032a882a521a482a3a2934293a253425392434251a94121503240429651a454a1938192714351a2517251425150316480215097a853a8519886a7a69791a451a495a3605297a154a18491a941a31091a850a891a487a175a184a140a1a081a941a031 box17503_15_gram2480_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x321032a882a521a482a3a2934293a253425392434251a94121503240429651a454a1938192714351a2517251425150316480215097a853a8519886a7a69791a451a495a3605297a154a18491a941a31091a850a8 box17503_15_gram2480_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x321032a882a521a482a3a2934293a253425392434251a94121503240429651a454a1938192714351a2517251425150316480215097a853a8519886a7a69791a451a495a3 box17503_15_gram2480_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x321032a882a521a482a3a2934293a253425392434251a94121503240429651a454a1938192714351a25172514251503164802150 box17503_15_gram2480_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a882a521a482a3a2934293a253425392434251a94121503240429651a454a19381 box17503_15_gram2480_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a882a521a482a3a2934293a25342539243 box17503_15_gram2480_run40_eq (box17503_15_gram2480_run48_eq))))))

def box17503_15_gram2480 : Tree 11 := .close 50 0x321032a882a521a482a3a2934293a253425392434251a94121503240429651a454a1938192714351a2517251425150316480215097a853a8519886a7a69791a451a495a3605297a154a18491a941a31091a850a891a487a175a184a140a1a081a941a031
private theorem box17503_15_gram2480_checked : box17503_15_gram2480.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2472_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2480_run (by decide +kernel)

def box17503_15_gram2472 : Tree 11 := .split 8 0x503153a851987183a3819381a0818031 1 10 (164259653656738) box17503_15_gram2473 box17503_15_gram2480
private theorem box17503_15_gram2472_checked : box17503_15_gram2472.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2471_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2472_run box17503_15_gram2472_left_eq box17503_15_gram2472_right_eq box17503_15_gram2473_checked box17503_15_gram2480_checked

private def box17503_15_gram2481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2471_right.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a19492a3a293a891a3919381a251a94121a0a21081a991a851a8a19891a4a981a081))).map Grid.toRows)
private def box17503_15_gram2481_run0 : Option (Grid 11) := box17503_15_gram2481_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2481_run0_eq : (box17503_15_gram2471_right.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a19492a3a293a891a3919381a251a94121a0a21081a991a851a8a19891a4a981a081)) = box17503_15_gram2481_run0 := by decide +kernel

private def box17503_15_gram2481_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2481_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a19492a3a293a891a3919381a251a94121a0))).map Grid.toRows)
private def box17503_15_gram2481_run8 : Option (Grid 11) := box17503_15_gram2481_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2481_run8_eq : (box17503_15_gram2481_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a19492a3a293a891a3919381a251a94121a0)) = box17503_15_gram2481_run8 := by decide +kernel

private def box17503_15_gram2481_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2481_run8.bind (run row17503Orientation.signs 6 0x312032a921a993a891a4a194))).map Grid.toRows)
private def box17503_15_gram2481_run16 : Option (Grid 11) := box17503_15_gram2481_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2481_run16_eq : (box17503_15_gram2481_run8.bind (run row17503Orientation.signs 6 0x312032a921a993a891a4a194)) = box17503_15_gram2481_run16 := by decide +kernel

private theorem box17503_15_gram2481_run : box17503_15_gram2471_right.bind (run row17503Orientation.signs 22 0x312032a921a993a891a4a19492a3a293a891a3919381a251a94121a0a21081a991a851a8a19891a4a981a081) = box17503_15_gram2481_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x312032a921a993a891a4a19492a3a293a891a3919381a251a94121a0a21081a991a851a8a19891a4a981a081 box17503_15_gram2481_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a921a993a891a4a19492a3a293a891a3919381a251a94121a0 box17503_15_gram2481_run8_eq (box17503_15_gram2481_run16_eq))

def box17503_15_gram2481 : Tree 11 := .close 22 0x312032a921a993a891a4a19492a3a293a891a3919381a251a94121a0a21081a991a851a8a19891a4a981a081
private theorem box17503_15_gram2481_checked : box17503_15_gram2481.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2471_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2481_run (by decide +kernel)

def box17503_15_gram2471 : Tree 11 := .split 9 0x91a451a454a1a94151a491a891a487a1a981 1 8 (177226635255925) box17503_15_gram2472 box17503_15_gram2481
theorem box17503_15_gram2471_checked : box17503_15_gram2471.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2470_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2471_run box17503_15_gram2471_left_eq box17503_15_gram2471_right_eq box17503_15_gram2472_checked box17503_15_gram2481_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
