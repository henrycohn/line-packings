module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_8_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram76_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a2a26565a261a5a2659564))).map Grid.toRows)
private def box36647_8_gram77_run0 : Option (Grid 11) := box36647_8_gram77_run0Rows.map Grid.ofRows
private theorem box36647_8_gram77_run0_eq : (box36647_8_gram76_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a2a26565a261a5a2659564)) = box36647_8_gram77_run0 := by decide +kernel

private def box36647_8_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram77_run0.bind (run row36647Orientation.signs 3 0xa26565a2a265))).map Grid.toRows)
private def box36647_8_gram77_run8 : Option (Grid 11) := box36647_8_gram77_run8Rows.map Grid.ofRows
private theorem box36647_8_gram77_run8_eq : (box36647_8_gram77_run0.bind (run row36647Orientation.signs 3 0xa26565a2a265)) = box36647_8_gram77_run8 := by decide +kernel

private theorem box36647_8_gram77_run : box36647_8_gram76_left.bind (run row36647Orientation.signs 11 0xa26565a2a26565a2a26565a2a26565a261a5a2659564) = box36647_8_gram77_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0xa26565a2a26565a2a26565a2a26565a261a5a2659564 box36647_8_gram77_run0_eq (box36647_8_gram77_run8_eq)

private def box36647_8_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram77_run8 0 0 4 5 (71858036567557) false).map Grid.toRows)
private def box36647_8_gram77_left : Option (Grid 11) := box36647_8_gram77_leftRows.map Grid.ofRows
private theorem box36647_8_gram77_left_eq : splitChild? row36647Orientation.signs box36647_8_gram77_run8 0 0 4 5 (71858036567557) false = box36647_8_gram77_left := by decide +kernel

private def box36647_8_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram77_run8 0 0 4 5 (71858036567557) true).map Grid.toRows)
private def box36647_8_gram77_right : Option (Grid 11) := box36647_8_gram77_rightRows.map Grid.ofRows
private theorem box36647_8_gram77_right_eq : splitChild? row36647Orientation.signs box36647_8_gram77_run8 0 0 4 5 (71858036567557) true = box36647_8_gram77_right := by decide +kernel

private def box36647_8_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram77_left.bind (run row36647Orientation.signs 8 0xa4524265425121659154615421a6619495649154))).map Grid.toRows)
private def box36647_8_gram78_run0 : Option (Grid 11) := box36647_8_gram78_run0Rows.map Grid.ofRows
private theorem box36647_8_gram78_run0_eq : (box36647_8_gram77_left.bind (run row36647Orientation.signs 8 0xa4524265425121659154615421a6619495649154)) = box36647_8_gram78_run0 := by decide +kernel

private def box36647_8_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram78_run0.bind (run row36647Orientation.signs 2 0xa4524265))).map Grid.toRows)
private def box36647_8_gram78_run8 : Option (Grid 11) := box36647_8_gram78_run8Rows.map Grid.ofRows
private theorem box36647_8_gram78_run8_eq : (box36647_8_gram78_run0.bind (run row36647Orientation.signs 2 0xa4524265)) = box36647_8_gram78_run8 := by decide +kernel

private theorem box36647_8_gram78_run : box36647_8_gram77_left.bind (run row36647Orientation.signs 10 0xa4524265425121659154615421a6619495649154) = box36647_8_gram78_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0xa4524265425121659154615421a6619495649154 box36647_8_gram78_run0_eq (box36647_8_gram78_run8_eq)

private def box36647_8_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram78_run8 0 0 4 6 (-172840822932960) false).map Grid.toRows)
private def box36647_8_gram78_left : Option (Grid 11) := box36647_8_gram78_leftRows.map Grid.ofRows
private theorem box36647_8_gram78_left_eq : splitChild? row36647Orientation.signs box36647_8_gram78_run8 0 0 4 6 (-172840822932960) false = box36647_8_gram78_left := by decide +kernel

private def box36647_8_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram78_run8 0 0 4 6 (-172840822932960) true).map Grid.toRows)
private def box36647_8_gram78_right : Option (Grid 11) := box36647_8_gram78_rightRows.map Grid.ofRows
private theorem box36647_8_gram78_right_eq : splitChild? row36647Orientation.signs box36647_8_gram78_run8 0 0 4 6 (-172840822932960) true = box36647_8_gram78_right := by decide +kernel

private def box36647_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram78_left.bind (run row36647Orientation.signs 8 0x92a6a964986450217495a46586949564))).map Grid.toRows)
private def box36647_8_gram79_run0 : Option (Grid 11) := box36647_8_gram79_run0Rows.map Grid.ofRows
private theorem box36647_8_gram79_run0_eq : (box36647_8_gram78_left.bind (run row36647Orientation.signs 8 0x92a6a964986450217495a46586949564)) = box36647_8_gram79_run0 := by decide +kernel

private theorem box36647_8_gram79_run : box36647_8_gram78_left.bind (run row36647Orientation.signs 8 0x92a6a964986450217495a46586949564) = box36647_8_gram79_run0 :=
  box36647_8_gram79_run0_eq

private def box36647_8_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram79_run0 0 0 4 5 (59235188271882) false).map Grid.toRows)
private def box36647_8_gram79_left : Option (Grid 11) := box36647_8_gram79_leftRows.map Grid.ofRows
private theorem box36647_8_gram79_left_eq : splitChild? row36647Orientation.signs box36647_8_gram79_run0 0 0 4 5 (59235188271882) false = box36647_8_gram79_left := by decide +kernel

private def box36647_8_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram79_run0 0 0 4 5 (59235188271882) true).map Grid.toRows)
private def box36647_8_gram79_right : Option (Grid 11) := box36647_8_gram79_rightRows.map Grid.ofRows
private theorem box36647_8_gram79_right_eq : splitChild? row36647Orientation.signs box36647_8_gram79_run0 0 0 4 5 (59235188271882) true = box36647_8_gram79_right := by decide +kernel

private def box36647_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram79_left.bind (run row36647Orientation.signs 8 0x804181a0812080a940a8a0988073a0629842874290a170a160a1a75182a980a9a7657654725471547492a062984290a160a182a686a49254725491547492a062605290415021a4654265a16521659564925472546154749242514051))).map Grid.toRows)
private def box36647_8_gram80_run0 : Option (Grid 11) := box36647_8_gram80_run0Rows.map Grid.ofRows
private theorem box36647_8_gram80_run0_eq : (box36647_8_gram79_left.bind (run row36647Orientation.signs 8 0x804181a0812080a940a8a0988073a0629842874290a170a160a1a75182a980a9a7657654725471547492a062984290a160a182a686a49254725491547492a062605290415021a4654265a16521659564925472546154749242514051)) = box36647_8_gram80_run0 := by decide +kernel

private def box36647_8_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram80_run0.bind (run row36647Orientation.signs 8 0x804181a0812080a940a8a0988073a0629842874290a170a160a1a75182a980a9a7657654725471547492a062984290a160a182a686a49254725491547492a062605290415021a4654265a165))).map Grid.toRows)
private def box36647_8_gram80_run8 : Option (Grid 11) := box36647_8_gram80_run8Rows.map Grid.ofRows
private theorem box36647_8_gram80_run8_eq : (box36647_8_gram80_run0.bind (run row36647Orientation.signs 8 0x804181a0812080a940a8a0988073a0629842874290a170a160a1a75182a980a9a7657654725471547492a062984290a160a182a686a49254725491547492a062605290415021a4654265a165)) = box36647_8_gram80_run8 := by decide +kernel

private def box36647_8_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram80_run8.bind (run row36647Orientation.signs 8 0x804181a0812080a940a8a0988073a0629842874290a170a160a1a75182a980a9a7657654725471547492a062984290a160a182a686a4925472549154))).map Grid.toRows)
private def box36647_8_gram80_run16 : Option (Grid 11) := box36647_8_gram80_run16Rows.map Grid.ofRows
private theorem box36647_8_gram80_run16_eq : (box36647_8_gram80_run8.bind (run row36647Orientation.signs 8 0x804181a0812080a940a8a0988073a0629842874290a170a160a1a75182a980a9a7657654725471547492a062984290a160a182a686a4925472549154)) = box36647_8_gram80_run16 := by decide +kernel

private def box36647_8_gram80_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram80_run16.bind (run row36647Orientation.signs 8 0x804181a0812080a940a8a0988073a0629842874290a170a160a1a75182a980a9a7657654725471547492a062))).map Grid.toRows)
private def box36647_8_gram80_run24 : Option (Grid 11) := box36647_8_gram80_run24Rows.map Grid.ofRows
private theorem box36647_8_gram80_run24_eq : (box36647_8_gram80_run16.bind (run row36647Orientation.signs 8 0x804181a0812080a940a8a0988073a0629842874290a170a160a1a75182a980a9a7657654725471547492a062)) = box36647_8_gram80_run24 := by decide +kernel

private def box36647_8_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram80_run24.bind (run row36647Orientation.signs 8 0x804181a0812080a940a8a0988073a0629842874290a170a160a1a751))).map Grid.toRows)
private def box36647_8_gram80_run32 : Option (Grid 11) := box36647_8_gram80_run32Rows.map Grid.ofRows
private theorem box36647_8_gram80_run32_eq : (box36647_8_gram80_run24.bind (run row36647Orientation.signs 8 0x804181a0812080a940a8a0988073a0629842874290a170a160a1a751)) = box36647_8_gram80_run32 := by decide +kernel

private def box36647_8_gram80_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram80_run32.bind (run row36647Orientation.signs 6 0x804181a0812080a940a8a098))).map Grid.toRows)
private def box36647_8_gram80_run40 : Option (Grid 11) := box36647_8_gram80_run40Rows.map Grid.ofRows
private theorem box36647_8_gram80_run40_eq : (box36647_8_gram80_run32.bind (run row36647Orientation.signs 6 0x804181a0812080a940a8a098)) = box36647_8_gram80_run40 := by decide +kernel

private theorem box36647_8_gram80_run : box36647_8_gram79_left.bind (run row36647Orientation.signs 46 0x804181a0812080a940a8a0988073a0629842874290a170a160a1a75182a980a9a7657654725471547492a062984290a160a182a686a49254725491547492a062605290415021a4654265a16521659564925472546154749242514051) = box36647_8_gram80_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x804181a0812080a940a8a0988073a0629842874290a170a160a1a75182a980a9a7657654725471547492a062984290a160a182a686a49254725491547492a062605290415021a4654265a16521659564925472546154749242514051 box36647_8_gram80_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x804181a0812080a940a8a0988073a0629842874290a170a160a1a75182a980a9a7657654725471547492a062984290a160a182a686a49254725491547492a062605290415021a4654265a165 box36647_8_gram80_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x804181a0812080a940a8a0988073a0629842874290a170a160a1a75182a980a9a7657654725471547492a062984290a160a182a686a4925472549154 box36647_8_gram80_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x804181a0812080a940a8a0988073a0629842874290a170a160a1a75182a980a9a7657654725471547492a062 box36647_8_gram80_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x804181a0812080a940a8a0988073a0629842874290a170a160a1a751 box36647_8_gram80_run32_eq (box36647_8_gram80_run40_eq)))))

def box36647_8_gram80 : Tree 11 := .close 46 0x804181a0812080a940a8a0988073a0629842874290a170a160a1a75182a980a9a7657654725471547492a062984290a160a182a686a49254725491547492a062605290415021a4654265a16521659564925472546154749242514051
private theorem box36647_8_gram80_checked : box36647_8_gram80.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram79_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram80_run (by decide +kernel)

private def box36647_8_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram79_right.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8a0988073a0629842874290a170a160a1a751405182a980a9a76571657654725471547492a062984290a160a150a182a982a686a4a9649254725491547492a0626052605190415021a46592654265a1652165956472546154749242514051))).map Grid.toRows)
private def box36647_8_gram81_run0 : Option (Grid 11) := box36647_8_gram81_run0Rows.map Grid.ofRows
private theorem box36647_8_gram81_run0_eq : (box36647_8_gram79_right.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8a0988073a0629842874290a170a160a1a751405182a980a9a76571657654725471547492a062984290a160a150a182a982a686a4a9649254725491547492a0626052605190415021a46592654265a1652165956472546154749242514051)) = box36647_8_gram81_run0 := by decide +kernel

private def box36647_8_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram81_run0.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8a0988073a0629842874290a170a160a1a751405182a980a9a76571657654725471547492a062984290a160a150a182a982a686a4a9649254725491547492a0626052605190415021a46592654265))).map Grid.toRows)
private def box36647_8_gram81_run8 : Option (Grid 11) := box36647_8_gram81_run8Rows.map Grid.ofRows
private theorem box36647_8_gram81_run8_eq : (box36647_8_gram81_run0.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8a0988073a0629842874290a170a160a1a751405182a980a9a76571657654725471547492a062984290a160a150a182a982a686a4a9649254725491547492a0626052605190415021a46592654265)) = box36647_8_gram81_run8 := by decide +kernel

private def box36647_8_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram81_run8.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8a0988073a0629842874290a170a160a1a751405182a980a9a76571657654725471547492a062984290a160a150a182a982a686a4a9649254725491547492))).map Grid.toRows)
private def box36647_8_gram81_run16 : Option (Grid 11) := box36647_8_gram81_run16Rows.map Grid.ofRows
private theorem box36647_8_gram81_run16_eq : (box36647_8_gram81_run8.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8a0988073a0629842874290a170a160a1a751405182a980a9a76571657654725471547492a062984290a160a150a182a982a686a4a9649254725491547492)) = box36647_8_gram81_run16 := by decide +kernel

private def box36647_8_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram81_run16.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8a0988073a0629842874290a170a160a1a751405182a980a9a76571657654725471547492a062984290a160a150a1))).map Grid.toRows)
private def box36647_8_gram81_run24 : Option (Grid 11) := box36647_8_gram81_run24Rows.map Grid.ofRows
private theorem box36647_8_gram81_run24_eq : (box36647_8_gram81_run16.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8a0988073a0629842874290a170a160a1a751405182a980a9a76571657654725471547492a062984290a160a150a1)) = box36647_8_gram81_run24 := by decide +kernel

private def box36647_8_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram81_run24.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8a0988073a0629842874290a170a160a1a751405182a980a9a76571657654))).map Grid.toRows)
private def box36647_8_gram81_run32 : Option (Grid 11) := box36647_8_gram81_run32Rows.map Grid.ofRows
private theorem box36647_8_gram81_run32_eq : (box36647_8_gram81_run24.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8a0988073a0629842874290a170a160a1a751405182a980a9a76571657654)) = box36647_8_gram81_run32 := by decide +kernel

private def box36647_8_gram81_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram81_run32.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8a0988073a0629842874290a170a1))).map Grid.toRows)
private def box36647_8_gram81_run40 : Option (Grid 11) := box36647_8_gram81_run40Rows.map Grid.ofRows
private theorem box36647_8_gram81_run40_eq : (box36647_8_gram81_run32.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8a0988073a0629842874290a170a1)) = box36647_8_gram81_run40 := by decide +kernel

private def box36647_8_gram81_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram81_run40.bind (run row36647Orientation.signs 5 0x8140812082a980a990a8))).map Grid.toRows)
private def box36647_8_gram81_run48 : Option (Grid 11) := box36647_8_gram81_run48Rows.map Grid.ofRows
private theorem box36647_8_gram81_run48_eq : (box36647_8_gram81_run40.bind (run row36647Orientation.signs 5 0x8140812082a980a990a8)) = box36647_8_gram81_run48 := by decide +kernel

private theorem box36647_8_gram81_run : box36647_8_gram79_right.bind (run row36647Orientation.signs 53 0x8140812082a980a990a840a8a0988073a0629842874290a170a160a1a751405182a980a9a76571657654725471547492a062984290a160a150a182a982a686a4a9649254725491547492a0626052605190415021a46592654265a1652165956472546154749242514051) = box36647_8_gram81_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x8140812082a980a990a840a8a0988073a0629842874290a170a160a1a751405182a980a9a76571657654725471547492a062984290a160a150a182a982a686a4a9649254725491547492a0626052605190415021a46592654265a1652165956472546154749242514051 box36647_8_gram81_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x8140812082a980a990a840a8a0988073a0629842874290a170a160a1a751405182a980a9a76571657654725471547492a062984290a160a150a182a982a686a4a9649254725491547492a0626052605190415021a46592654265 box36647_8_gram81_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x8140812082a980a990a840a8a0988073a0629842874290a170a160a1a751405182a980a9a76571657654725471547492a062984290a160a150a182a982a686a4a9649254725491547492 box36647_8_gram81_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x8140812082a980a990a840a8a0988073a0629842874290a170a160a1a751405182a980a9a76571657654725471547492a062984290a160a150a1 box36647_8_gram81_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x8140812082a980a990a840a8a0988073a0629842874290a170a160a1a751405182a980a9a76571657654 box36647_8_gram81_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x8140812082a980a990a840a8a0988073a0629842874290a170a1 box36647_8_gram81_run40_eq (box36647_8_gram81_run48_eq))))))

def box36647_8_gram81 : Tree 11 := .close 53 0x8140812082a980a990a840a8a0988073a0629842874290a170a160a1a751405182a980a9a76571657654725471547492a062984290a160a150a182a982a686a4a9649254725491547492a0626052605190415021a46592654265a1652165956472546154749242514051
private theorem box36647_8_gram81_checked : box36647_8_gram81.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram79_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram81_run (by decide +kernel)

def box36647_8_gram79 : Tree 11 := .split 8 0x92a6a964986450217495a46586949564 4 5 (59235188271882) box36647_8_gram80 box36647_8_gram81
private theorem box36647_8_gram79_checked : box36647_8_gram79.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram78_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram79_run box36647_8_gram79_left_eq box36647_8_gram79_right_eq box36647_8_gram80_checked box36647_8_gram81_checked

private def box36647_8_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram78_right.bind (run row36647Orientation.signs 8 0x807387928092984242519041702182a982a671652165a96498649264916476547254715461547492a461546164519251405195415021a4654265216586a491646154a462))).map Grid.toRows)
private def box36647_8_gram82_run0 : Option (Grid 11) := box36647_8_gram82_run0Rows.map Grid.ofRows
private theorem box36647_8_gram82_run0_eq : (box36647_8_gram78_right.bind (run row36647Orientation.signs 8 0x807387928092984242519041702182a982a671652165a96498649264916476547254715461547492a461546164519251405195415021a4654265216586a491646154a462)) = box36647_8_gram82_run0 := by decide +kernel

private def box36647_8_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram82_run0.bind (run row36647Orientation.signs 8 0x807387928092984242519041702182a982a671652165a96498649264916476547254715461547492a46154616451925140519541))).map Grid.toRows)
private def box36647_8_gram82_run8 : Option (Grid 11) := box36647_8_gram82_run8Rows.map Grid.ofRows
private theorem box36647_8_gram82_run8_eq : (box36647_8_gram82_run0.bind (run row36647Orientation.signs 8 0x807387928092984242519041702182a982a671652165a96498649264916476547254715461547492a46154616451925140519541)) = box36647_8_gram82_run8 := by decide +kernel

private def box36647_8_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram82_run8.bind (run row36647Orientation.signs 8 0x807387928092984242519041702182a982a671652165a964986492649164765472547154))).map Grid.toRows)
private def box36647_8_gram82_run16 : Option (Grid 11) := box36647_8_gram82_run16Rows.map Grid.ofRows
private theorem box36647_8_gram82_run16_eq : (box36647_8_gram82_run8.bind (run row36647Orientation.signs 8 0x807387928092984242519041702182a982a671652165a964986492649164765472547154)) = box36647_8_gram82_run16 := by decide +kernel

private def box36647_8_gram82_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram82_run16.bind (run row36647Orientation.signs 8 0x807387928092984242519041702182a982a67165))).map Grid.toRows)
private def box36647_8_gram82_run24 : Option (Grid 11) := box36647_8_gram82_run24Rows.map Grid.ofRows
private theorem box36647_8_gram82_run24_eq : (box36647_8_gram82_run16.bind (run row36647Orientation.signs 8 0x807387928092984242519041702182a982a67165)) = box36647_8_gram82_run24 := by decide +kernel

private def box36647_8_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram82_run24.bind (run row36647Orientation.signs 2 0x80738792))).map Grid.toRows)
private def box36647_8_gram82_run32 : Option (Grid 11) := box36647_8_gram82_run32Rows.map Grid.ofRows
private theorem box36647_8_gram82_run32_eq : (box36647_8_gram82_run24.bind (run row36647Orientation.signs 2 0x80738792)) = box36647_8_gram82_run32 := by decide +kernel

private theorem box36647_8_gram82_run : box36647_8_gram78_right.bind (run row36647Orientation.signs 34 0x807387928092984242519041702182a982a671652165a96498649264916476547254715461547492a461546164519251405195415021a4654265216586a491646154a462) = box36647_8_gram82_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x807387928092984242519041702182a982a671652165a96498649264916476547254715461547492a461546164519251405195415021a4654265216586a491646154a462 box36647_8_gram82_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x807387928092984242519041702182a982a671652165a96498649264916476547254715461547492a46154616451925140519541 box36647_8_gram82_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x807387928092984242519041702182a982a671652165a964986492649164765472547154 box36647_8_gram82_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x807387928092984242519041702182a982a67165 box36647_8_gram82_run24_eq (box36647_8_gram82_run32_eq))))

def box36647_8_gram82 : Tree 11 := .close 34 0x807387928092984242519041702182a982a671652165a96498649264916476547254715461547492a461546164519251405195415021a4654265216586a491646154a462
private theorem box36647_8_gram82_checked : box36647_8_gram82.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram78_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram82_run (by decide +kernel)

def box36647_8_gram78 : Tree 11 := .split 10 0xa4524265425121659154615421a6619495649154 4 6 (-172840822932960) box36647_8_gram79 box36647_8_gram82
private theorem box36647_8_gram78_checked : box36647_8_gram78.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram77_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram78_run box36647_8_gram78_left_eq box36647_8_gram78_right_eq box36647_8_gram79_checked box36647_8_gram82_checked

private def box36647_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram77_right.bind (run row36647Orientation.signs 8 0xa06260525021216561549062a4526052645142515021a1652165615421a66194915465a2))).map Grid.toRows)
private def box36647_8_gram83_run0 : Option (Grid 11) := box36647_8_gram83_run0Rows.map Grid.ofRows
private theorem box36647_8_gram83_run0_eq : (box36647_8_gram77_right.bind (run row36647Orientation.signs 8 0xa06260525021216561549062a4526052645142515021a1652165615421a66194915465a2)) = box36647_8_gram83_run0 := by decide +kernel

private def box36647_8_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram83_run0.bind (run row36647Orientation.signs 8 0xa06260525021216561549062a452605264514251))).map Grid.toRows)
private def box36647_8_gram83_run8 : Option (Grid 11) := box36647_8_gram83_run8Rows.map Grid.ofRows
private theorem box36647_8_gram83_run8_eq : (box36647_8_gram83_run0.bind (run row36647Orientation.signs 8 0xa06260525021216561549062a452605264514251)) = box36647_8_gram83_run8 := by decide +kernel

private def box36647_8_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram83_run8.bind (run row36647Orientation.signs 2 0xa0626052))).map Grid.toRows)
private def box36647_8_gram83_run16 : Option (Grid 11) := box36647_8_gram83_run16Rows.map Grid.ofRows
private theorem box36647_8_gram83_run16_eq : (box36647_8_gram83_run8.bind (run row36647Orientation.signs 2 0xa0626052)) = box36647_8_gram83_run16 := by decide +kernel

private theorem box36647_8_gram83_run : box36647_8_gram77_right.bind (run row36647Orientation.signs 18 0xa06260525021216561549062a4526052645142515021a1652165615421a66194915465a2) = box36647_8_gram83_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0xa06260525021216561549062a4526052645142515021a1652165615421a66194915465a2 box36647_8_gram83_run0_eq (run_from_eq row36647Orientation.signs 8 2 0xa06260525021216561549062a452605264514251 box36647_8_gram83_run8_eq (box36647_8_gram83_run16_eq))

private def box36647_8_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram83_run16 0 0 4 6 (-181712858592689) false).map Grid.toRows)
private def box36647_8_gram83_left : Option (Grid 11) := box36647_8_gram83_leftRows.map Grid.ofRows
private theorem box36647_8_gram83_left_eq : splitChild? row36647Orientation.signs box36647_8_gram83_run16 0 0 4 6 (-181712858592689) false = box36647_8_gram83_left := by decide +kernel

private def box36647_8_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram83_run16 0 0 4 6 (-181712858592689) true).map Grid.toRows)
private def box36647_8_gram83_right : Option (Grid 11) := box36647_8_gram83_rightRows.map Grid.ofRows
private theorem box36647_8_gram83_right_eq : splitChild? row36647Orientation.signs box36647_8_gram83_run16 0 0 4 6 (-181712858592689) true = box36647_8_gram83_right := by decide +kernel

private def box36647_8_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram83_left.bind (run row36647Orientation.signs 8 0x659495747451712070838742702182a980a9986471547492a06290a160a192a686a4a9649154a062605260a1502142a6a465a1652165869495646154a06260a1))).map Grid.toRows)
private def box36647_8_gram84_run0 : Option (Grid 11) := box36647_8_gram84_run0Rows.map Grid.ofRows
private theorem box36647_8_gram84_run0_eq : (box36647_8_gram83_left.bind (run row36647Orientation.signs 8 0x659495747451712070838742702182a980a9986471547492a06290a160a192a686a4a9649154a062605260a1502142a6a465a1652165869495646154a06260a1)) = box36647_8_gram84_run0 := by decide +kernel

private def box36647_8_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram84_run0.bind (run row36647Orientation.signs 8 0x659495747451712070838742702182a980a9986471547492a06290a160a192a686a4a9649154a062605260a1502142a6))).map Grid.toRows)
private def box36647_8_gram84_run8 : Option (Grid 11) := box36647_8_gram84_run8Rows.map Grid.ofRows
private theorem box36647_8_gram84_run8_eq : (box36647_8_gram84_run0.bind (run row36647Orientation.signs 8 0x659495747451712070838742702182a980a9986471547492a06290a160a192a686a4a9649154a062605260a1502142a6)) = box36647_8_gram84_run8 := by decide +kernel

private def box36647_8_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram84_run8.bind (run row36647Orientation.signs 8 0x659495747451712070838742702182a980a9986471547492a06290a160a192a6))).map Grid.toRows)
private def box36647_8_gram84_run16 : Option (Grid 11) := box36647_8_gram84_run16Rows.map Grid.ofRows
private theorem box36647_8_gram84_run16_eq : (box36647_8_gram84_run8.bind (run row36647Orientation.signs 8 0x659495747451712070838742702182a980a9986471547492a06290a160a192a6)) = box36647_8_gram84_run16 := by decide +kernel

private def box36647_8_gram84_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram84_run16.bind (run row36647Orientation.signs 8 0x659495747451712070838742702182a9))).map Grid.toRows)
private def box36647_8_gram84_run24 : Option (Grid 11) := box36647_8_gram84_run24Rows.map Grid.ofRows
private theorem box36647_8_gram84_run24_eq : (box36647_8_gram84_run16.bind (run row36647Orientation.signs 8 0x659495747451712070838742702182a9)) = box36647_8_gram84_run24 := by decide +kernel

private theorem box36647_8_gram84_run : box36647_8_gram83_left.bind (run row36647Orientation.signs 32 0x659495747451712070838742702182a980a9986471547492a06290a160a192a686a4a9649154a062605260a1502142a6a465a1652165869495646154a06260a1) = box36647_8_gram84_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x659495747451712070838742702182a980a9986471547492a06290a160a192a686a4a9649154a062605260a1502142a6a465a1652165869495646154a06260a1 box36647_8_gram84_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x659495747451712070838742702182a980a9986471547492a06290a160a192a686a4a9649154a062605260a1502142a6 box36647_8_gram84_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x659495747451712070838742702182a980a9986471547492a06290a160a192a6 box36647_8_gram84_run16_eq (box36647_8_gram84_run24_eq)))

def box36647_8_gram84 : Tree 11 := .close 32 0x659495747451712070838742702182a980a9986471547492a06290a160a192a686a4a9649154a062605260a1502142a6a465a1652165869495646154a06260a1
private theorem box36647_8_gram84_checked : box36647_8_gram84.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram83_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram84_run (by decide +kernel)

private def box36647_8_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram83_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_8_gram85_run0 : Option (Grid 11) := box36647_8_gram85_run0Rows.map Grid.ofRows
private theorem box36647_8_gram85_run0_eq : (box36647_8_gram83_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_8_gram85_run0 := by decide +kernel

private theorem box36647_8_gram85_run : box36647_8_gram83_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_8_gram85_run0 :=
  box36647_8_gram85_run0_eq

def box36647_8_gram85 : Tree 11 := .close 1 0x6541
private theorem box36647_8_gram85_checked : box36647_8_gram85.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram83_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram85_run (by decide +kernel)

def box36647_8_gram83 : Tree 11 := .split 18 0xa06260525021216561549062a4526052645142515021a1652165615421a66194915465a2 4 6 (-181712858592689) box36647_8_gram84 box36647_8_gram85
private theorem box36647_8_gram83_checked : box36647_8_gram83.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram77_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram83_run box36647_8_gram83_left_eq box36647_8_gram83_right_eq box36647_8_gram84_checked box36647_8_gram85_checked

def box36647_8_gram77 : Tree 11 := .split 11 0xa26565a2a26565a2a26565a2a26565a261a5a2659564 4 5 (71858036567557) box36647_8_gram78 box36647_8_gram83
theorem box36647_8_gram77_checked : box36647_8_gram77.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram76_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram77_run box36647_8_gram77_left_eq box36647_8_gram77_right_eq box36647_8_gram78_checked box36647_8_gram83_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
