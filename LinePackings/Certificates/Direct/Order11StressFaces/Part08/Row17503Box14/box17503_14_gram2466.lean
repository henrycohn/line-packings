module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram2466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2440_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_14_gram2466_run0 : Option (Grid 11) := box17503_14_gram2466_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2466_run0_eq : (box17503_14_gram2440_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_14_gram2466_run0 := by decide +kernel

private theorem box17503_14_gram2466_run : box17503_14_gram2440_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_14_gram2466_run0 :=
  box17503_14_gram2466_run0_eq

private def box17503_14_gram2466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2466_run0 0 0 1 10 (163680793849423) false).map Grid.toRows)
private def box17503_14_gram2466_left : Option (Grid 11) := box17503_14_gram2466_leftRows.map Grid.ofRows
private theorem box17503_14_gram2466_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2466_run0 0 0 1 10 (163680793849423) false = box17503_14_gram2466_left := by decide +kernel

private def box17503_14_gram2466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2466_run0 0 0 1 10 (163680793849423) true).map Grid.toRows)
private def box17503_14_gram2466_right : Option (Grid 11) := box17503_14_gram2466_rightRows.map Grid.ofRows
private theorem box17503_14_gram2466_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2466_run0 0 0 1 10 (163680793849423) true = box17503_14_gram2466_right := by decide +kernel

private def box17503_14_gram2467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2466_left.bind (run row17503Orientation.signs 3 0x51a454a151a4))).map Grid.toRows)
private def box17503_14_gram2467_run0 : Option (Grid 11) := box17503_14_gram2467_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2467_run0_eq : (box17503_14_gram2466_left.bind (run row17503Orientation.signs 3 0x51a454a151a4)) = box17503_14_gram2467_run0 := by decide +kernel

private theorem box17503_14_gram2467_run : box17503_14_gram2466_left.bind (run row17503Orientation.signs 3 0x51a454a151a4) = box17503_14_gram2467_run0 :=
  box17503_14_gram2467_run0_eq

private def box17503_14_gram2467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2467_run0 0 0 8 10 (-40397740279893) false).map Grid.toRows)
private def box17503_14_gram2467_left : Option (Grid 11) := box17503_14_gram2467_leftRows.map Grid.ofRows
private theorem box17503_14_gram2467_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2467_run0 0 0 8 10 (-40397740279893) false = box17503_14_gram2467_left := by decide +kernel

private def box17503_14_gram2467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2467_run0 0 0 8 10 (-40397740279893) true).map Grid.toRows)
private def box17503_14_gram2467_right : Option (Grid 11) := box17503_14_gram2467_rightRows.map Grid.ofRows
private theorem box17503_14_gram2467_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2467_run0 0 0 8 10 (-40397740279893) true = box17503_14_gram2467_right := by decide +kernel

private def box17503_14_gram2468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2467_left.bind (run row17503Orientation.signs 8 0x84a5a941954191a451a454a1a94191a851a8))).map Grid.toRows)
private def box17503_14_gram2468_run0 : Option (Grid 11) := box17503_14_gram2468_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2468_run0_eq : (box17503_14_gram2467_left.bind (run row17503Orientation.signs 8 0x84a5a941954191a451a454a1a94191a851a8)) = box17503_14_gram2468_run0 := by decide +kernel

private def box17503_14_gram2468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2468_run0.bind (run row17503Orientation.signs 1 0x84a5))).map Grid.toRows)
private def box17503_14_gram2468_run8 : Option (Grid 11) := box17503_14_gram2468_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2468_run8_eq : (box17503_14_gram2468_run0.bind (run row17503Orientation.signs 1 0x84a5)) = box17503_14_gram2468_run8 := by decide +kernel

private theorem box17503_14_gram2468_run : box17503_14_gram2467_left.bind (run row17503Orientation.signs 9 0x84a5a941954191a451a454a1a94191a851a8) = box17503_14_gram2468_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x84a5a941954191a451a454a1a94191a851a8 box17503_14_gram2468_run0_eq (box17503_14_gram2468_run8_eq)

private def box17503_14_gram2468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2468_run8 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram2468_left : Option (Grid 11) := box17503_14_gram2468_leftRows.map Grid.ofRows
private theorem box17503_14_gram2468_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2468_run8 0 0 1 8 (188687280159868) false = box17503_14_gram2468_left := by decide +kernel

private def box17503_14_gram2468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2468_run8 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram2468_right : Option (Grid 11) := box17503_14_gram2468_rightRows.map Grid.ofRows
private theorem box17503_14_gram2468_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2468_run8 0 0 1 8 (188687280159868) true = box17503_14_gram2468_right := by decide +kernel

private def box17503_14_gram2469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2468_left.bind (run row17503Orientation.signs 8 0xa285903150318295928595a893a882a5a9434381a25193a853a851a884a1a3818031))).map Grid.toRows)
private def box17503_14_gram2469_run0 : Option (Grid 11) := box17503_14_gram2469_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2469_run0_eq : (box17503_14_gram2468_left.bind (run row17503Orientation.signs 8 0xa285903150318295928595a893a882a5a9434381a25193a853a851a884a1a3818031)) = box17503_14_gram2469_run0 := by decide +kernel

private def box17503_14_gram2469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2469_run0.bind (run row17503Orientation.signs 8 0xa285903150318295928595a893a882a5a943))).map Grid.toRows)
private def box17503_14_gram2469_run8 : Option (Grid 11) := box17503_14_gram2469_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2469_run8_eq : (box17503_14_gram2469_run0.bind (run row17503Orientation.signs 8 0xa285903150318295928595a893a882a5a943)) = box17503_14_gram2469_run8 := by decide +kernel

private def box17503_14_gram2469_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2469_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_14_gram2469_run16 : Option (Grid 11) := box17503_14_gram2469_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2469_run16_eq : (box17503_14_gram2469_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_14_gram2469_run16 := by decide +kernel

private theorem box17503_14_gram2469_run : box17503_14_gram2468_left.bind (run row17503Orientation.signs 17 0xa285903150318295928595a893a882a5a9434381a25193a853a851a884a1a3818031) = box17503_14_gram2469_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa285903150318295928595a893a882a5a9434381a25193a853a851a884a1a3818031 box17503_14_gram2469_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa285903150318295928595a893a882a5a943 box17503_14_gram2469_run8_eq (box17503_14_gram2469_run16_eq))

private def box17503_14_gram2469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2469_run16 0 0 1 10 (157516641170946) false).map Grid.toRows)
private def box17503_14_gram2469_left : Option (Grid 11) := box17503_14_gram2469_leftRows.map Grid.ofRows
private theorem box17503_14_gram2469_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2469_run16 0 0 1 10 (157516641170946) false = box17503_14_gram2469_left := by decide +kernel

private def box17503_14_gram2469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2469_run16 0 0 1 10 (157516641170946) true).map Grid.toRows)
private def box17503_14_gram2469_right : Option (Grid 11) := box17503_14_gram2469_rightRows.map Grid.ofRows
private theorem box17503_14_gram2469_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2469_run16 0 0 1 10 (157516641170946) true = box17503_14_gram2469_right := by decide +kernel

private def box17503_14_gram2470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2469_left.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a58295a285a9435043905254a14381a25150318490215095a893a892a8509882a591a451a4a943905254a14381a25150318490215092a8509882a58295a9439052a251215095a893a85098928551a4a943905254a195a893a892a882a58295a9434381a2515031215095a893a853a851a850a851a4a94384a154a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2470_run0 : Option (Grid 11) := box17503_14_gram2470_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2470_run0_eq : (box17503_14_gram2469_left.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a58295a285a9435043905254a14381a25150318490215095a893a892a8509882a591a451a4a943905254a14381a25150318490215092a8509882a58295a9439052a251215095a893a85098928551a4a943905254a195a893a892a882a58295a9434381a2515031215095a893a853a851a850a851a4a94384a154a140a1a381a081)) = box17503_14_gram2470_run0 := by decide +kernel

private def box17503_14_gram2470_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2470_run0.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a58295a285a9435043905254a14381a25150318490215095a893a892a8509882a591a451a4a943905254a14381a25150318490215092a8509882a58295a9439052a251215095a893a85098928551a4a943905254a195a893a892a882a58295a9434381a2515031215095a893a853a851a8))).map Grid.toRows)
private def box17503_14_gram2470_run8 : Option (Grid 11) := box17503_14_gram2470_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2470_run8_eq : (box17503_14_gram2470_run0.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a58295a285a9435043905254a14381a25150318490215095a893a892a8509882a591a451a4a943905254a14381a25150318490215092a8509882a58295a9439052a251215095a893a85098928551a4a943905254a195a893a892a882a58295a9434381a2515031215095a893a853a851a8)) = box17503_14_gram2470_run8 := by decide +kernel

private def box17503_14_gram2470_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2470_run8.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a58295a285a9435043905254a14381a25150318490215095a893a892a8509882a591a451a4a943905254a14381a25150318490215092a8509882a58295a9439052a251215095a893a85098928551a4a943905254a195a893a892a882a58295a943))).map Grid.toRows)
private def box17503_14_gram2470_run16 : Option (Grid 11) := box17503_14_gram2470_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2470_run16_eq : (box17503_14_gram2470_run8.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a58295a285a9435043905254a14381a25150318490215095a893a892a8509882a591a451a4a943905254a14381a25150318490215092a8509882a58295a9439052a251215095a893a85098928551a4a943905254a195a893a892a882a58295a943)) = box17503_14_gram2470_run16 := by decide +kernel

private def box17503_14_gram2470_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2470_run16.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a58295a285a9435043905254a14381a25150318490215095a893a892a8509882a591a451a4a943905254a14381a25150318490215092a8509882a58295a9439052a251215095a893a85098928551a4a943))).map Grid.toRows)
private def box17503_14_gram2470_run24 : Option (Grid 11) := box17503_14_gram2470_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2470_run24_eq : (box17503_14_gram2470_run16.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a58295a285a9435043905254a14381a25150318490215095a893a892a8509882a591a451a4a943905254a14381a25150318490215092a8509882a58295a9439052a251215095a893a85098928551a4a943)) = box17503_14_gram2470_run24 := by decide +kernel

private def box17503_14_gram2470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2470_run24.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a58295a285a9435043905254a14381a25150318490215095a893a892a8509882a591a451a4a943905254a14381a25150318490215092a8509882a58295a9439052))).map Grid.toRows)
private def box17503_14_gram2470_run32 : Option (Grid 11) := box17503_14_gram2470_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2470_run32_eq : (box17503_14_gram2470_run24.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a58295a285a9435043905254a14381a25150318490215095a893a892a8509882a591a451a4a943905254a14381a25150318490215092a8509882a58295a9439052)) = box17503_14_gram2470_run32 := by decide +kernel

private def box17503_14_gram2470_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2470_run32.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a58295a285a9435043905254a14381a25150318490215095a893a892a8509882a591a451a4a943905254a14381a2515031))).map Grid.toRows)
private def box17503_14_gram2470_run40 : Option (Grid 11) := box17503_14_gram2470_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2470_run40_eq : (box17503_14_gram2470_run32.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a58295a285a9435043905254a14381a25150318490215095a893a892a8509882a591a451a4a943905254a14381a2515031)) = box17503_14_gram2470_run40 := by decide +kernel

private def box17503_14_gram2470_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2470_run40.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a58295a285a9435043905254a14381a25150318490215095a893a892a8509882a5))).map Grid.toRows)
private def box17503_14_gram2470_run48 : Option (Grid 11) := box17503_14_gram2470_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2470_run48_eq : (box17503_14_gram2470_run40.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a58295a285a9435043905254a14381a25150318490215095a893a892a8509882a5)) = box17503_14_gram2470_run48 := by decide +kernel

private def box17503_14_gram2470_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2470_run48.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a58295a285a9435043905254a14381a251))).map Grid.toRows)
private def box17503_14_gram2470_run56 : Option (Grid 11) := box17503_14_gram2470_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2470_run56_eq : (box17503_14_gram2470_run48.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a58295a285a9435043905254a14381a251)) = box17503_14_gram2470_run56 := by decide +kernel

private def box17503_14_gram2470_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2470_run56.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a5))).map Grid.toRows)
private def box17503_14_gram2470_run64 : Option (Grid 11) := box17503_14_gram2470_run64Rows.map Grid.ofRows
private theorem box17503_14_gram2470_run64_eq : (box17503_14_gram2470_run56.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a5)) = box17503_14_gram2470_run64 := by decide +kernel

private def box17503_14_gram2470_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2470_run64.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a0))).map Grid.toRows)
private def box17503_14_gram2470_run72 : Option (Grid 11) := box17503_14_gram2470_run72Rows.map Grid.ofRows
private theorem box17503_14_gram2470_run72_eq : (box17503_14_gram2470_run64.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a0)) = box17503_14_gram2470_run72 := by decide +kernel

private def box17503_14_gram2470_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2470_run72.bind (run row17503Orientation.signs 7 0xa932a9413290a2809130321082a9))).map Grid.toRows)
private def box17503_14_gram2470_run80 : Option (Grid 11) := box17503_14_gram2470_run80Rows.map Grid.ofRows
private theorem box17503_14_gram2470_run80_eq : (box17503_14_gram2470_run72.bind (run row17503Orientation.signs 7 0xa932a9413290a2809130321082a9)) = box17503_14_gram2470_run80 := by decide +kernel

private theorem box17503_14_gram2470_run : box17503_14_gram2469_left.bind (run row17503Orientation.signs 87 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a58295a285a9435043905254a14381a25150318490215095a893a892a8509882a591a451a4a943905254a14381a25150318490215092a8509882a58295a9439052a251215095a893a85098928551a4a943905254a195a893a892a882a58295a9434381a2515031215095a893a853a851a850a851a4a94384a154a140a1a381a081) = box17503_14_gram2470_run80 :=
  run_from_eq row17503Orientation.signs 8 79 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a58295a285a9435043905254a14381a25150318490215095a893a892a8509882a591a451a4a943905254a14381a25150318490215092a8509882a58295a9439052a251215095a893a85098928551a4a943905254a195a893a892a882a58295a9434381a2515031215095a893a853a851a850a851a4a94384a154a140a1a381a081 box17503_14_gram2470_run0_eq (run_from_eq row17503Orientation.signs 8 71 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a58295a285a9435043905254a14381a25150318490215095a893a892a8509882a591a451a4a943905254a14381a25150318490215092a8509882a58295a9439052a251215095a893a85098928551a4a943905254a195a893a892a882a58295a9434381a2515031215095a893a853a851a8 box17503_14_gram2470_run8_eq (run_from_eq row17503Orientation.signs 8 63 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a58295a285a9435043905254a14381a25150318490215095a893a892a8509882a591a451a4a943905254a14381a25150318490215092a8509882a58295a9439052a251215095a893a85098928551a4a943905254a195a893a892a882a58295a943 box17503_14_gram2470_run16_eq (run_from_eq row17503Orientation.signs 8 55 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a58295a285a9435043905254a14381a25150318490215095a893a892a8509882a591a451a4a943905254a14381a25150318490215092a8509882a58295a9439052a251215095a893a85098928551a4a943 box17503_14_gram2470_run24_eq (run_from_eq row17503Orientation.signs 8 47 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a58295a285a9435043905254a14381a25150318490215095a893a892a8509882a591a451a4a943905254a14381a25150318490215092a8509882a58295a9439052 box17503_14_gram2470_run32_eq (run_from_eq row17503Orientation.signs 8 39 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a58295a285a9435043905254a14381a25150318490215095a893a892a8509882a591a451a4a943905254a14381a2515031 box17503_14_gram2470_run40_eq (run_from_eq row17503Orientation.signs 8 31 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a58295a285a9435043905254a14381a25150318490215095a893a892a8509882a5 box17503_14_gram2470_run48_eq (run_from_eq row17503Orientation.signs 8 23 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a58295a285a9435043905254a14381a251 box17503_14_gram2470_run56_eq (run_from_eq row17503Orientation.signs 8 15 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a5 box17503_14_gram2470_run64_eq (run_from_eq row17503Orientation.signs 8 7 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a0 box17503_14_gram2470_run72_eq (box17503_14_gram2470_run80_eq))))))))))

def box17503_14_gram2470 : Tree 11 := .close 87 0xa932a9413290a2809130321082a993a892a8a943904390524381a25121a08490a31095a893a892a8a098509882a58295a285a9435043905254a14381a25150318490215095a893a892a8509882a591a451a4a943905254a14381a25150318490215092a8509882a58295a9439052a251215095a893a85098928551a4a943905254a195a893a892a882a58295a9434381a2515031215095a893a853a851a850a851a4a94384a154a140a1a381a081
private theorem box17503_14_gram2470_checked : box17503_14_gram2470.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2469_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2470_run (by decide +kernel)

private def box17503_14_gram2471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2469_right.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a25142519231a92184903290a280923091302130321082a932a993a892a8a298429682a5a9439043905243816451a2518490215095a893a892a8509884a582a5829591a451a46194a943905254a192a143816571a2515031215064a995a893a861a851a850a891a451a4a94375a184a154a140a1a381a081a031))).map Grid.toRows)
private def box17503_14_gram2471_run0 : Option (Grid 11) := box17503_14_gram2471_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2471_run0_eq : (box17503_14_gram2469_right.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a25142519231a92184903290a280923091302130321082a932a993a892a8a298429682a5a9439043905243816451a2518490215095a893a892a8509884a582a5829591a451a46194a943905254a192a143816571a2515031215064a995a893a861a851a850a891a451a4a94375a184a154a140a1a381a081a031)) = box17503_14_gram2471_run0 := by decide +kernel

private def box17503_14_gram2471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2471_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a25142519231a92184903290a280923091302130321082a932a993a892a8a298429682a5a9439043905243816451a2518490215095a893a892a8509884a582a5829591a451a46194a943905254a192a143816571a2515031215064a995a893a861a851a850a891a451a4))).map Grid.toRows)
private def box17503_14_gram2471_run8 : Option (Grid 11) := box17503_14_gram2471_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2471_run8_eq : (box17503_14_gram2471_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a25142519231a92184903290a280923091302130321082a932a993a892a8a298429682a5a9439043905243816451a2518490215095a893a892a8509884a582a5829591a451a46194a943905254a192a143816571a2515031215064a995a893a861a851a850a891a451a4)) = box17503_14_gram2471_run8 := by decide +kernel

private def box17503_14_gram2471_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2471_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a25142519231a92184903290a280923091302130321082a932a993a892a8a298429682a5a9439043905243816451a2518490215095a893a892a8509884a582a5829591a451a46194a943905254a192a143816571a25150312150))).map Grid.toRows)
private def box17503_14_gram2471_run16 : Option (Grid 11) := box17503_14_gram2471_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2471_run16_eq : (box17503_14_gram2471_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a25142519231a92184903290a280923091302130321082a932a993a892a8a298429682a5a9439043905243816451a2518490215095a893a892a8509884a582a5829591a451a46194a943905254a192a143816571a25150312150)) = box17503_14_gram2471_run16 := by decide +kernel

private def box17503_14_gram2471_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2471_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a25142519231a92184903290a280923091302130321082a932a993a892a8a298429682a5a9439043905243816451a2518490215095a893a892a8509884a582a5829591a451a46194a943))).map Grid.toRows)
private def box17503_14_gram2471_run24 : Option (Grid 11) := box17503_14_gram2471_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2471_run24_eq : (box17503_14_gram2471_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a25142519231a92184903290a280923091302130321082a932a993a892a8a298429682a5a9439043905243816451a2518490215095a893a892a8509884a582a5829591a451a46194a943)) = box17503_14_gram2471_run24 := by decide +kernel

private def box17503_14_gram2471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2471_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a25142519231a92184903290a280923091302130321082a932a993a892a8a298429682a5a9439043905243816451a2518490215095a893a892a8))).map Grid.toRows)
private def box17503_14_gram2471_run32 : Option (Grid 11) := box17503_14_gram2471_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2471_run32_eq : (box17503_14_gram2471_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a25142519231a92184903290a280923091302130321082a932a993a892a8a298429682a5a9439043905243816451a2518490215095a893a892a8)) = box17503_14_gram2471_run32 := by decide +kernel

private def box17503_14_gram2471_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2471_run32.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a25142519231a92184903290a280923091302130321082a932a993a892a8a298429682a5a94390439052))).map Grid.toRows)
private def box17503_14_gram2471_run40 : Option (Grid 11) := box17503_14_gram2471_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2471_run40_eq : (box17503_14_gram2471_run32.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a25142519231a92184903290a280923091302130321082a932a993a892a8a298429682a5a94390439052)) = box17503_14_gram2471_run40 := by decide +kernel

private def box17503_14_gram2471_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2471_run40.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a25142519231a92184903290a280923091302130321082a932a9))).map Grid.toRows)
private def box17503_14_gram2471_run48 : Option (Grid 11) := box17503_14_gram2471_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2471_run48_eq : (box17503_14_gram2471_run40.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a25142519231a92184903290a280923091302130321082a932a9)) = box17503_14_gram2471_run48 := by decide +kernel

private def box17503_14_gram2471_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2471_run48.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a25142519231a9218490))).map Grid.toRows)
private def box17503_14_gram2471_run56 : Option (Grid 11) := box17503_14_gram2471_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2471_run56_eq : (box17503_14_gram2471_run48.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a25142519231a9218490)) = box17503_14_gram2471_run56 := by decide +kernel

private def box17503_14_gram2471_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2471_run56.bind (run row17503Orientation.signs 2 0x943292a1))).map Grid.toRows)
private def box17503_14_gram2471_run64 : Option (Grid 11) := box17503_14_gram2471_run64Rows.map Grid.ofRows
private theorem box17503_14_gram2471_run64_eq : (box17503_14_gram2471_run56.bind (run row17503Orientation.signs 2 0x943292a1)) = box17503_14_gram2471_run64 := by decide +kernel

private theorem box17503_14_gram2471_run : box17503_14_gram2469_right.bind (run row17503Orientation.signs 66 0x943292a142a1a2914381a25142519231a92184903290a280923091302130321082a932a993a892a8a298429682a5a9439043905243816451a2518490215095a893a892a8509884a582a5829591a451a46194a943905254a192a143816571a2515031215064a995a893a861a851a850a891a451a4a94375a184a154a140a1a381a081a031) = box17503_14_gram2471_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0x943292a142a1a2914381a25142519231a92184903290a280923091302130321082a932a993a892a8a298429682a5a9439043905243816451a2518490215095a893a892a8509884a582a5829591a451a46194a943905254a192a143816571a2515031215064a995a893a861a851a850a891a451a4a94375a184a154a140a1a381a081a031 box17503_14_gram2471_run0_eq (run_from_eq row17503Orientation.signs 8 50 0x943292a142a1a2914381a25142519231a92184903290a280923091302130321082a932a993a892a8a298429682a5a9439043905243816451a2518490215095a893a892a8509884a582a5829591a451a46194a943905254a192a143816571a2515031215064a995a893a861a851a850a891a451a4 box17503_14_gram2471_run8_eq (run_from_eq row17503Orientation.signs 8 42 0x943292a142a1a2914381a25142519231a92184903290a280923091302130321082a932a993a892a8a298429682a5a9439043905243816451a2518490215095a893a892a8509884a582a5829591a451a46194a943905254a192a143816571a25150312150 box17503_14_gram2471_run16_eq (run_from_eq row17503Orientation.signs 8 34 0x943292a142a1a2914381a25142519231a92184903290a280923091302130321082a932a993a892a8a298429682a5a9439043905243816451a2518490215095a893a892a8509884a582a5829591a451a46194a943 box17503_14_gram2471_run24_eq (run_from_eq row17503Orientation.signs 8 26 0x943292a142a1a2914381a25142519231a92184903290a280923091302130321082a932a993a892a8a298429682a5a9439043905243816451a2518490215095a893a892a8 box17503_14_gram2471_run32_eq (run_from_eq row17503Orientation.signs 8 18 0x943292a142a1a2914381a25142519231a92184903290a280923091302130321082a932a993a892a8a298429682a5a94390439052 box17503_14_gram2471_run40_eq (run_from_eq row17503Orientation.signs 8 10 0x943292a142a1a2914381a25142519231a92184903290a280923091302130321082a932a9 box17503_14_gram2471_run48_eq (run_from_eq row17503Orientation.signs 8 2 0x943292a142a1a2914381a25142519231a9218490 box17503_14_gram2471_run56_eq (box17503_14_gram2471_run64_eq))))))))

def box17503_14_gram2471 : Tree 11 := .close 66 0x943292a142a1a2914381a25142519231a92184903290a280923091302130321082a932a993a892a8a298429682a5a9439043905243816451a2518490215095a893a892a8509884a582a5829591a451a46194a943905254a192a143816571a2515031215064a995a893a861a851a850a891a451a4a94375a184a154a140a1a381a081a031
private theorem box17503_14_gram2471_checked : box17503_14_gram2471.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2469_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2471_run (by decide +kernel)

def box17503_14_gram2469 : Tree 11 := .split 17 0xa285903150318295928595a893a882a5a9434381a25193a853a851a884a1a3818031 1 10 (157516641170946) box17503_14_gram2470 box17503_14_gram2471
private theorem box17503_14_gram2469_checked : box17503_14_gram2469.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2468_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2469_run box17503_14_gram2469_left_eq box17503_14_gram2469_right_eq box17503_14_gram2470_checked box17503_14_gram2471_checked

private def box17503_14_gram2472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2468_right.bind (run row17503Orientation.signs 4 0x108551a454a151a8))).map Grid.toRows)
private def box17503_14_gram2472_run0 : Option (Grid 11) := box17503_14_gram2472_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2472_run0_eq : (box17503_14_gram2468_right.bind (run row17503Orientation.signs 4 0x108551a454a151a8)) = box17503_14_gram2472_run0 := by decide +kernel

private theorem box17503_14_gram2472_run : box17503_14_gram2468_right.bind (run row17503Orientation.signs 4 0x108551a454a151a8) = box17503_14_gram2472_run0 :=
  box17503_14_gram2472_run0_eq

def box17503_14_gram2472 : Tree 11 := .close 4 0x108551a454a151a8
private theorem box17503_14_gram2472_checked : box17503_14_gram2472.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2468_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2472_run (by decide +kernel)

def box17503_14_gram2468 : Tree 11 := .split 9 0x84a5a941954191a451a454a1a94191a851a8 1 8 (188687280159868) box17503_14_gram2469 box17503_14_gram2472
private theorem box17503_14_gram2468_checked : box17503_14_gram2468.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2467_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2468_run box17503_14_gram2468_left_eq box17503_14_gram2468_right_eq box17503_14_gram2469_checked box17503_14_gram2472_checked

private def box17503_14_gram2473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2467_right.bind (run row17503Orientation.signs 8 0x84a551a454a1a94191a4a94191a851a8))).map Grid.toRows)
private def box17503_14_gram2473_run0 : Option (Grid 11) := box17503_14_gram2473_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2473_run0_eq : (box17503_14_gram2467_right.bind (run row17503Orientation.signs 8 0x84a551a454a1a94191a4a94191a851a8)) = box17503_14_gram2473_run0 := by decide +kernel

private theorem box17503_14_gram2473_run : box17503_14_gram2467_right.bind (run row17503Orientation.signs 8 0x84a551a454a1a94191a4a94191a851a8) = box17503_14_gram2473_run0 :=
  box17503_14_gram2473_run0_eq

private def box17503_14_gram2473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2473_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram2473_left : Option (Grid 11) := box17503_14_gram2473_leftRows.map Grid.ofRows
private theorem box17503_14_gram2473_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2473_run0 0 0 1 8 (188687280159868) false = box17503_14_gram2473_left := by decide +kernel

private def box17503_14_gram2473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2473_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram2473_right : Option (Grid 11) := box17503_14_gram2473_rightRows.map Grid.ofRows
private theorem box17503_14_gram2473_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2473_run0 0 0 1 8 (188687280159868) true = box17503_14_gram2473_right := by decide +kernel

private def box17503_14_gram2474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2473_left.bind (run row17503Orientation.signs 8 0x928595a893a882a5a943954354a14381a251903193a853a884a1a38150818031))).map Grid.toRows)
private def box17503_14_gram2474_run0 : Option (Grid 11) := box17503_14_gram2474_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2474_run0_eq : (box17503_14_gram2473_left.bind (run row17503Orientation.signs 8 0x928595a893a882a5a943954354a14381a251903193a853a884a1a38150818031)) = box17503_14_gram2474_run0 := by decide +kernel

private def box17503_14_gram2474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2474_run0.bind (run row17503Orientation.signs 8 0x928595a893a882a5a943954354a14381))).map Grid.toRows)
private def box17503_14_gram2474_run8 : Option (Grid 11) := box17503_14_gram2474_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2474_run8_eq : (box17503_14_gram2474_run0.bind (run row17503Orientation.signs 8 0x928595a893a882a5a943954354a14381)) = box17503_14_gram2474_run8 := by decide +kernel

private theorem box17503_14_gram2474_run : box17503_14_gram2473_left.bind (run row17503Orientation.signs 16 0x928595a893a882a5a943954354a14381a251903193a853a884a1a38150818031) = box17503_14_gram2474_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x928595a893a882a5a943954354a14381a251903193a853a884a1a38150818031 box17503_14_gram2474_run0_eq (box17503_14_gram2474_run8_eq)

private def box17503_14_gram2474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2474_run8 0 0 1 10 (157516641170946) false).map Grid.toRows)
private def box17503_14_gram2474_left : Option (Grid 11) := box17503_14_gram2474_leftRows.map Grid.ofRows
private theorem box17503_14_gram2474_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2474_run8 0 0 1 10 (157516641170946) false = box17503_14_gram2474_left := by decide +kernel

private def box17503_14_gram2474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2474_run8 0 0 1 10 (157516641170946) true).map Grid.toRows)
private def box17503_14_gram2474_right : Option (Grid 11) := box17503_14_gram2474_rightRows.map Grid.ofRows
private theorem box17503_14_gram2474_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2474_run8 0 0 1 10 (157516641170946) true = box17503_14_gram2474_right := by decide +kernel

private def box17503_14_gram2475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2474_left.bind (run row17503Orientation.signs 8 0x409880944093905250a140a14381a0415031849095a893a84098928551a4a943905254a14381503182a0849095a893a8928551a4a943905254a14381a251503182a095a853a851a850a851a4a94384a154a140a1a381a081a251))).map Grid.toRows)
private def box17503_14_gram2475_run0 : Option (Grid 11) := box17503_14_gram2475_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2475_run0_eq : (box17503_14_gram2474_left.bind (run row17503Orientation.signs 8 0x409880944093905250a140a14381a0415031849095a893a84098928551a4a943905254a14381503182a0849095a893a8928551a4a943905254a14381a251503182a095a853a851a850a851a4a94384a154a140a1a381a081a251)) = box17503_14_gram2475_run0 := by decide +kernel

private def box17503_14_gram2475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2475_run0.bind (run row17503Orientation.signs 8 0x409880944093905250a140a14381a0415031849095a893a84098928551a4a943905254a14381503182a0849095a893a8928551a4a943905254a14381a251503182a095a853a851a850a8))).map Grid.toRows)
private def box17503_14_gram2475_run8 : Option (Grid 11) := box17503_14_gram2475_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2475_run8_eq : (box17503_14_gram2475_run0.bind (run row17503Orientation.signs 8 0x409880944093905250a140a14381a0415031849095a893a84098928551a4a943905254a14381503182a0849095a893a8928551a4a943905254a14381a251503182a095a853a851a850a8)) = box17503_14_gram2475_run8 := by decide +kernel

private def box17503_14_gram2475_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2475_run8.bind (run row17503Orientation.signs 8 0x409880944093905250a140a14381a0415031849095a893a84098928551a4a943905254a14381503182a0849095a893a8928551a4a943905254a1))).map Grid.toRows)
private def box17503_14_gram2475_run16 : Option (Grid 11) := box17503_14_gram2475_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2475_run16_eq : (box17503_14_gram2475_run8.bind (run row17503Orientation.signs 8 0x409880944093905250a140a14381a0415031849095a893a84098928551a4a943905254a14381503182a0849095a893a8928551a4a943905254a1)) = box17503_14_gram2475_run16 := by decide +kernel

private def box17503_14_gram2475_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2475_run16.bind (run row17503Orientation.signs 8 0x409880944093905250a140a14381a0415031849095a893a84098928551a4a943905254a14381503182a0))).map Grid.toRows)
private def box17503_14_gram2475_run24 : Option (Grid 11) := box17503_14_gram2475_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2475_run24_eq : (box17503_14_gram2475_run16.bind (run row17503Orientation.signs 8 0x409880944093905250a140a14381a0415031849095a893a84098928551a4a943905254a14381503182a0)) = box17503_14_gram2475_run24 := by decide +kernel

private def box17503_14_gram2475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2475_run24.bind (run row17503Orientation.signs 8 0x409880944093905250a140a14381a0415031849095a893a84098))).map Grid.toRows)
private def box17503_14_gram2475_run32 : Option (Grid 11) := box17503_14_gram2475_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2475_run32_eq : (box17503_14_gram2475_run24.bind (run row17503Orientation.signs 8 0x409880944093905250a140a14381a0415031849095a893a84098)) = box17503_14_gram2475_run32 := by decide +kernel

private def box17503_14_gram2475_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2475_run32.bind (run row17503Orientation.signs 5 0x409880944093905250a1))).map Grid.toRows)
private def box17503_14_gram2475_run40 : Option (Grid 11) := box17503_14_gram2475_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2475_run40_eq : (box17503_14_gram2475_run32.bind (run row17503Orientation.signs 5 0x409880944093905250a1)) = box17503_14_gram2475_run40 := by decide +kernel

private theorem box17503_14_gram2475_run : box17503_14_gram2474_left.bind (run row17503Orientation.signs 45 0x409880944093905250a140a14381a0415031849095a893a84098928551a4a943905254a14381503182a0849095a893a8928551a4a943905254a14381a251503182a095a853a851a850a851a4a94384a154a140a1a381a081a251) = box17503_14_gram2475_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x409880944093905250a140a14381a0415031849095a893a84098928551a4a943905254a14381503182a0849095a893a8928551a4a943905254a14381a251503182a095a853a851a850a851a4a94384a154a140a1a381a081a251 box17503_14_gram2475_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x409880944093905250a140a14381a0415031849095a893a84098928551a4a943905254a14381503182a0849095a893a8928551a4a943905254a14381a251503182a095a853a851a850a8 box17503_14_gram2475_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x409880944093905250a140a14381a0415031849095a893a84098928551a4a943905254a14381503182a0849095a893a8928551a4a943905254a1 box17503_14_gram2475_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x409880944093905250a140a14381a0415031849095a893a84098928551a4a943905254a14381503182a0 box17503_14_gram2475_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x409880944093905250a140a14381a0415031849095a893a84098 box17503_14_gram2475_run32_eq (box17503_14_gram2475_run40_eq)))))

def box17503_14_gram2475 : Tree 11 := .close 45 0x409880944093905250a140a14381a0415031849095a893a84098928551a4a943905254a14381503182a0849095a893a8928551a4a943905254a14381a251503182a095a853a851a850a851a4a94384a154a140a1a381a081a251
private theorem box17503_14_gram2475_checked : box17503_14_gram2475.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2474_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2475_run (by decide +kernel)

private def box17503_14_gram2476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2474_right.bind (run row17503Orientation.signs 8 0x80944093905292a150a14381a2519541a04150318490918021509130409891a451a4a9439043905254a143815081503195a893a851a851a4a94384a154a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2476_run0 : Option (Grid 11) := box17503_14_gram2476_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2476_run0_eq : (box17503_14_gram2474_right.bind (run row17503Orientation.signs 8 0x80944093905292a150a14381a2519541a04150318490918021509130409891a451a4a9439043905254a143815081503195a893a851a851a4a94384a154a140a1a381a081)) = box17503_14_gram2476_run0 := by decide +kernel

private def box17503_14_gram2476_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2476_run0.bind (run row17503Orientation.signs 8 0x80944093905292a150a14381a2519541a04150318490918021509130409891a451a4a9439043905254a143815081503195a893a8))).map Grid.toRows)
private def box17503_14_gram2476_run8 : Option (Grid 11) := box17503_14_gram2476_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2476_run8_eq : (box17503_14_gram2476_run0.bind (run row17503Orientation.signs 8 0x80944093905292a150a14381a2519541a04150318490918021509130409891a451a4a9439043905254a143815081503195a893a8)) = box17503_14_gram2476_run8 := by decide +kernel

private def box17503_14_gram2476_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2476_run8.bind (run row17503Orientation.signs 8 0x80944093905292a150a14381a2519541a04150318490918021509130409891a451a4a943))).map Grid.toRows)
private def box17503_14_gram2476_run16 : Option (Grid 11) := box17503_14_gram2476_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2476_run16_eq : (box17503_14_gram2476_run8.bind (run row17503Orientation.signs 8 0x80944093905292a150a14381a2519541a04150318490918021509130409891a451a4a943)) = box17503_14_gram2476_run16 := by decide +kernel

private def box17503_14_gram2476_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2476_run16.bind (run row17503Orientation.signs 8 0x80944093905292a150a14381a2519541a0415031))).map Grid.toRows)
private def box17503_14_gram2476_run24 : Option (Grid 11) := box17503_14_gram2476_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2476_run24_eq : (box17503_14_gram2476_run16.bind (run row17503Orientation.signs 8 0x80944093905292a150a14381a2519541a0415031)) = box17503_14_gram2476_run24 := by decide +kernel

private def box17503_14_gram2476_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2476_run24.bind (run row17503Orientation.signs 2 0x80944093))).map Grid.toRows)
private def box17503_14_gram2476_run32 : Option (Grid 11) := box17503_14_gram2476_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2476_run32_eq : (box17503_14_gram2476_run24.bind (run row17503Orientation.signs 2 0x80944093)) = box17503_14_gram2476_run32 := by decide +kernel

private theorem box17503_14_gram2476_run : box17503_14_gram2474_right.bind (run row17503Orientation.signs 34 0x80944093905292a150a14381a2519541a04150318490918021509130409891a451a4a9439043905254a143815081503195a893a851a851a4a94384a154a140a1a381a081) = box17503_14_gram2476_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x80944093905292a150a14381a2519541a04150318490918021509130409891a451a4a9439043905254a143815081503195a893a851a851a4a94384a154a140a1a381a081 box17503_14_gram2476_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x80944093905292a150a14381a2519541a04150318490918021509130409891a451a4a9439043905254a143815081503195a893a8 box17503_14_gram2476_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x80944093905292a150a14381a2519541a04150318490918021509130409891a451a4a943 box17503_14_gram2476_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x80944093905292a150a14381a2519541a0415031 box17503_14_gram2476_run24_eq (box17503_14_gram2476_run32_eq))))

def box17503_14_gram2476 : Tree 11 := .close 34 0x80944093905292a150a14381a2519541a04150318490918021509130409891a451a4a9439043905254a143815081503195a893a851a851a4a94384a154a140a1a381a081
private theorem box17503_14_gram2476_checked : box17503_14_gram2476.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2474_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2476_run (by decide +kernel)

def box17503_14_gram2474 : Tree 11 := .split 16 0x928595a893a882a5a943954354a14381a251903193a853a884a1a38150818031 1 10 (157516641170946) box17503_14_gram2475 box17503_14_gram2476
private theorem box17503_14_gram2474_checked : box17503_14_gram2474.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2473_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2474_run box17503_14_gram2474_left_eq box17503_14_gram2474_right_eq box17503_14_gram2475_checked box17503_14_gram2476_checked

private def box17503_14_gram2477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2473_right.bind (run row17503Orientation.signs 4 0x108551a454a151a8))).map Grid.toRows)
private def box17503_14_gram2477_run0 : Option (Grid 11) := box17503_14_gram2477_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2477_run0_eq : (box17503_14_gram2473_right.bind (run row17503Orientation.signs 4 0x108551a454a151a8)) = box17503_14_gram2477_run0 := by decide +kernel

private theorem box17503_14_gram2477_run : box17503_14_gram2473_right.bind (run row17503Orientation.signs 4 0x108551a454a151a8) = box17503_14_gram2477_run0 :=
  box17503_14_gram2477_run0_eq

def box17503_14_gram2477 : Tree 11 := .close 4 0x108551a454a151a8
private theorem box17503_14_gram2477_checked : box17503_14_gram2477.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2473_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2477_run (by decide +kernel)

def box17503_14_gram2473 : Tree 11 := .split 8 0x84a551a454a1a94191a4a94191a851a8 1 8 (188687280159868) box17503_14_gram2474 box17503_14_gram2477
private theorem box17503_14_gram2473_checked : box17503_14_gram2473.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2467_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2473_run box17503_14_gram2473_left_eq box17503_14_gram2473_right_eq box17503_14_gram2474_checked box17503_14_gram2477_checked

def box17503_14_gram2467 : Tree 11 := .split 3 0x51a454a151a4 8 10 (-40397740279893) box17503_14_gram2468 box17503_14_gram2473
private theorem box17503_14_gram2467_checked : box17503_14_gram2467.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2466_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2467_run box17503_14_gram2467_left_eq box17503_14_gram2467_right_eq box17503_14_gram2468_checked box17503_14_gram2473_checked

private def box17503_14_gram2478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2466_right.bind (run row17503Orientation.signs 8 0x9581508191a451a454a1a941503191a451a454a1a94151a454a151a487a354a1a31053a891a851a891a451a4a081a031))).map Grid.toRows)
private def box17503_14_gram2478_run0 : Option (Grid 11) := box17503_14_gram2478_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2478_run0_eq : (box17503_14_gram2466_right.bind (run row17503Orientation.signs 8 0x9581508191a451a454a1a941503191a451a454a1a94151a454a151a487a354a1a31053a891a851a891a451a4a081a031)) = box17503_14_gram2478_run0 := by decide +kernel

private def box17503_14_gram2478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2478_run0.bind (run row17503Orientation.signs 8 0x9581508191a451a454a1a941503191a451a454a1a94151a454a151a487a354a1))).map Grid.toRows)
private def box17503_14_gram2478_run8 : Option (Grid 11) := box17503_14_gram2478_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2478_run8_eq : (box17503_14_gram2478_run0.bind (run row17503Orientation.signs 8 0x9581508191a451a454a1a941503191a451a454a1a94151a454a151a487a354a1)) = box17503_14_gram2478_run8 := by decide +kernel

private def box17503_14_gram2478_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2478_run8.bind (run row17503Orientation.signs 8 0x9581508191a451a454a1a941503191a4))).map Grid.toRows)
private def box17503_14_gram2478_run16 : Option (Grid 11) := box17503_14_gram2478_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2478_run16_eq : (box17503_14_gram2478_run8.bind (run row17503Orientation.signs 8 0x9581508191a451a454a1a941503191a4)) = box17503_14_gram2478_run16 := by decide +kernel

private theorem box17503_14_gram2478_run : box17503_14_gram2466_right.bind (run row17503Orientation.signs 24 0x9581508191a451a454a1a941503191a451a454a1a94151a454a151a487a354a1a31053a891a851a891a451a4a081a031) = box17503_14_gram2478_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9581508191a451a454a1a941503191a451a454a1a94151a454a151a487a354a1a31053a891a851a891a451a4a081a031 box17503_14_gram2478_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9581508191a451a454a1a941503191a451a454a1a94151a454a151a487a354a1 box17503_14_gram2478_run8_eq (box17503_14_gram2478_run16_eq))

private def box17503_14_gram2478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2478_run16 0 0 8 10 (-40397740279893) false).map Grid.toRows)
private def box17503_14_gram2478_left : Option (Grid 11) := box17503_14_gram2478_leftRows.map Grid.ofRows
private theorem box17503_14_gram2478_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2478_run16 0 0 8 10 (-40397740279893) false = box17503_14_gram2478_left := by decide +kernel

private def box17503_14_gram2478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2478_run16 0 0 8 10 (-40397740279893) true).map Grid.toRows)
private def box17503_14_gram2478_right : Option (Grid 11) := box17503_14_gram2478_rightRows.map Grid.ofRows
private theorem box17503_14_gram2478_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2478_run16 0 0 8 10 (-40397740279893) true = box17503_14_gram2478_right := by decide +kernel

private def box17503_14_gram2479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2478_left.bind (run row17503Orientation.signs 8 0x5092958292a1a2518251a9419031503191302130321082a9a2988295928591a451a43294905254a192714351a25182514251a94190315031217097a895a893a853a891a451a4708354a17251a9412150a31075a891a851a870a4718387a140a1a081))).map Grid.toRows)
private def box17503_14_gram2479_run0 : Option (Grid 11) := box17503_14_gram2479_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2479_run0_eq : (box17503_14_gram2478_left.bind (run row17503Orientation.signs 8 0x5092958292a1a2518251a9419031503191302130321082a9a2988295928591a451a43294905254a192714351a25182514251a94190315031217097a895a893a853a891a451a4708354a17251a9412150a31075a891a851a870a4718387a140a1a081)) = box17503_14_gram2479_run0 := by decide +kernel

private def box17503_14_gram2479_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2479_run0.bind (run row17503Orientation.signs 8 0x5092958292a1a2518251a9419031503191302130321082a9a2988295928591a451a43294905254a192714351a25182514251a94190315031217097a895a893a853a891a451a4708354a17251a9412150a310))).map Grid.toRows)
private def box17503_14_gram2479_run8 : Option (Grid 11) := box17503_14_gram2479_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2479_run8_eq : (box17503_14_gram2479_run0.bind (run row17503Orientation.signs 8 0x5092958292a1a2518251a9419031503191302130321082a9a2988295928591a451a43294905254a192714351a25182514251a94190315031217097a895a893a853a891a451a4708354a17251a9412150a310)) = box17503_14_gram2479_run8 := by decide +kernel

private def box17503_14_gram2479_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2479_run8.bind (run row17503Orientation.signs 8 0x5092958292a1a2518251a9419031503191302130321082a9a2988295928591a451a43294905254a192714351a25182514251a94190315031217097a895a893a853a8))).map Grid.toRows)
private def box17503_14_gram2479_run16 : Option (Grid 11) := box17503_14_gram2479_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2479_run16_eq : (box17503_14_gram2479_run8.bind (run row17503Orientation.signs 8 0x5092958292a1a2518251a9419031503191302130321082a9a2988295928591a451a43294905254a192714351a25182514251a94190315031217097a895a893a853a8)) = box17503_14_gram2479_run16 := by decide +kernel

private def box17503_14_gram2479_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2479_run16.bind (run row17503Orientation.signs 8 0x5092958292a1a2518251a9419031503191302130321082a9a2988295928591a451a43294905254a192714351a25182514251))).map Grid.toRows)
private def box17503_14_gram2479_run24 : Option (Grid 11) := box17503_14_gram2479_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2479_run24_eq : (box17503_14_gram2479_run16.bind (run row17503Orientation.signs 8 0x5092958292a1a2518251a9419031503191302130321082a9a2988295928591a451a43294905254a192714351a25182514251)) = box17503_14_gram2479_run24 := by decide +kernel

private def box17503_14_gram2479_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2479_run24.bind (run row17503Orientation.signs 8 0x5092958292a1a2518251a9419031503191302130321082a9a2988295928591a451a4))).map Grid.toRows)
private def box17503_14_gram2479_run32 : Option (Grid 11) := box17503_14_gram2479_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2479_run32_eq : (box17503_14_gram2479_run24.bind (run row17503Orientation.signs 8 0x5092958292a1a2518251a9419031503191302130321082a9a2988295928591a451a4)) = box17503_14_gram2479_run32 := by decide +kernel

private def box17503_14_gram2479_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2479_run32.bind (run row17503Orientation.signs 8 0x5092958292a1a2518251a941903150319130))).map Grid.toRows)
private def box17503_14_gram2479_run40 : Option (Grid 11) := box17503_14_gram2479_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2479_run40_eq : (box17503_14_gram2479_run32.bind (run row17503Orientation.signs 8 0x5092958292a1a2518251a941903150319130)) = box17503_14_gram2479_run40 := by decide +kernel

private def box17503_14_gram2479_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2479_run40.bind (run row17503Orientation.signs 1 0x5092))).map Grid.toRows)
private def box17503_14_gram2479_run48 : Option (Grid 11) := box17503_14_gram2479_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2479_run48_eq : (box17503_14_gram2479_run40.bind (run row17503Orientation.signs 1 0x5092)) = box17503_14_gram2479_run48 := by decide +kernel

private theorem box17503_14_gram2479_run : box17503_14_gram2478_left.bind (run row17503Orientation.signs 49 0x5092958292a1a2518251a9419031503191302130321082a9a2988295928591a451a43294905254a192714351a25182514251a94190315031217097a895a893a853a891a451a4708354a17251a9412150a31075a891a851a870a4718387a140a1a081) = box17503_14_gram2479_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x5092958292a1a2518251a9419031503191302130321082a9a2988295928591a451a43294905254a192714351a25182514251a94190315031217097a895a893a853a891a451a4708354a17251a9412150a31075a891a851a870a4718387a140a1a081 box17503_14_gram2479_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x5092958292a1a2518251a9419031503191302130321082a9a2988295928591a451a43294905254a192714351a25182514251a94190315031217097a895a893a853a891a451a4708354a17251a9412150a310 box17503_14_gram2479_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x5092958292a1a2518251a9419031503191302130321082a9a2988295928591a451a43294905254a192714351a25182514251a94190315031217097a895a893a853a8 box17503_14_gram2479_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x5092958292a1a2518251a9419031503191302130321082a9a2988295928591a451a43294905254a192714351a25182514251 box17503_14_gram2479_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x5092958292a1a2518251a9419031503191302130321082a9a2988295928591a451a4 box17503_14_gram2479_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x5092958292a1a2518251a941903150319130 box17503_14_gram2479_run40_eq (box17503_14_gram2479_run48_eq))))))

def box17503_14_gram2479 : Tree 11 := .close 49 0x5092958292a1a2518251a9419031503191302130321082a9a2988295928591a451a43294905254a192714351a25182514251a94190315031217097a895a893a853a891a451a4708354a17251a9412150a31075a891a851a870a4718387a140a1a081
private theorem box17503_14_gram2479_checked : box17503_14_gram2479.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2478_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2479_run (by decide +kernel)

private def box17503_14_gram2480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2478_right.bind (run row17503Orientation.signs 8 0x20544293509254a192a1438150818451a25142514051a94190315031849091302130321093a8a2984298928591a451a43294905254a192a1438150818451a251825142514051a94190315031215095a893a8a28591a451a454a18251a9419541503153a891a851a8))).map Grid.toRows)
private def box17503_14_gram2480_run0 : Option (Grid 11) := box17503_14_gram2480_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2480_run0_eq : (box17503_14_gram2478_right.bind (run row17503Orientation.signs 8 0x20544293509254a192a1438150818451a25142514051a94190315031849091302130321093a8a2984298928591a451a43294905254a192a1438150818451a251825142514051a94190315031215095a893a8a28591a451a454a18251a9419541503153a891a851a8)) = box17503_14_gram2480_run0 := by decide +kernel

private def box17503_14_gram2480_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2480_run0.bind (run row17503Orientation.signs 8 0x20544293509254a192a1438150818451a25142514051a94190315031849091302130321093a8a2984298928591a451a43294905254a192a1438150818451a251825142514051a94190315031215095a893a8a28591a451a4))).map Grid.toRows)
private def box17503_14_gram2480_run8 : Option (Grid 11) := box17503_14_gram2480_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2480_run8_eq : (box17503_14_gram2480_run0.bind (run row17503Orientation.signs 8 0x20544293509254a192a1438150818451a25142514051a94190315031849091302130321093a8a2984298928591a451a43294905254a192a1438150818451a251825142514051a94190315031215095a893a8a28591a451a4)) = box17503_14_gram2480_run8 := by decide +kernel

private def box17503_14_gram2480_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2480_run8.bind (run row17503Orientation.signs 8 0x20544293509254a192a1438150818451a25142514051a94190315031849091302130321093a8a2984298928591a451a43294905254a192a1438150818451a251825142514051a941))).map Grid.toRows)
private def box17503_14_gram2480_run16 : Option (Grid 11) := box17503_14_gram2480_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2480_run16_eq : (box17503_14_gram2480_run8.bind (run row17503Orientation.signs 8 0x20544293509254a192a1438150818451a25142514051a94190315031849091302130321093a8a2984298928591a451a43294905254a192a1438150818451a251825142514051a941)) = box17503_14_gram2480_run16 := by decide +kernel

private def box17503_14_gram2480_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2480_run16.bind (run row17503Orientation.signs 8 0x20544293509254a192a1438150818451a25142514051a94190315031849091302130321093a8a2984298928591a451a43294905254a192a1))).map Grid.toRows)
private def box17503_14_gram2480_run24 : Option (Grid 11) := box17503_14_gram2480_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2480_run24_eq : (box17503_14_gram2480_run16.bind (run row17503Orientation.signs 8 0x20544293509254a192a1438150818451a25142514051a94190315031849091302130321093a8a2984298928591a451a43294905254a192a1)) = box17503_14_gram2480_run24 := by decide +kernel

private def box17503_14_gram2480_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2480_run24.bind (run row17503Orientation.signs 8 0x20544293509254a192a1438150818451a25142514051a94190315031849091302130321093a8a298))).map Grid.toRows)
private def box17503_14_gram2480_run32 : Option (Grid 11) := box17503_14_gram2480_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2480_run32_eq : (box17503_14_gram2480_run24.bind (run row17503Orientation.signs 8 0x20544293509254a192a1438150818451a25142514051a94190315031849091302130321093a8a298)) = box17503_14_gram2480_run32 := by decide +kernel

private def box17503_14_gram2480_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2480_run32.bind (run row17503Orientation.signs 8 0x20544293509254a192a1438150818451a25142514051a941))).map Grid.toRows)
private def box17503_14_gram2480_run40 : Option (Grid 11) := box17503_14_gram2480_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2480_run40_eq : (box17503_14_gram2480_run32.bind (run row17503Orientation.signs 8 0x20544293509254a192a1438150818451a25142514051a941)) = box17503_14_gram2480_run40 := by decide +kernel

private def box17503_14_gram2480_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2480_run40.bind (run row17503Orientation.signs 4 0x20544293509254a1))).map Grid.toRows)
private def box17503_14_gram2480_run48 : Option (Grid 11) := box17503_14_gram2480_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2480_run48_eq : (box17503_14_gram2480_run40.bind (run row17503Orientation.signs 4 0x20544293509254a1)) = box17503_14_gram2480_run48 := by decide +kernel

private theorem box17503_14_gram2480_run : box17503_14_gram2478_right.bind (run row17503Orientation.signs 52 0x20544293509254a192a1438150818451a25142514051a94190315031849091302130321093a8a2984298928591a451a43294905254a192a1438150818451a251825142514051a94190315031215095a893a8a28591a451a454a18251a9419541503153a891a851a8) = box17503_14_gram2480_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x20544293509254a192a1438150818451a25142514051a94190315031849091302130321093a8a2984298928591a451a43294905254a192a1438150818451a251825142514051a94190315031215095a893a8a28591a451a454a18251a9419541503153a891a851a8 box17503_14_gram2480_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x20544293509254a192a1438150818451a25142514051a94190315031849091302130321093a8a2984298928591a451a43294905254a192a1438150818451a251825142514051a94190315031215095a893a8a28591a451a4 box17503_14_gram2480_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x20544293509254a192a1438150818451a25142514051a94190315031849091302130321093a8a2984298928591a451a43294905254a192a1438150818451a251825142514051a941 box17503_14_gram2480_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x20544293509254a192a1438150818451a25142514051a94190315031849091302130321093a8a2984298928591a451a43294905254a192a1 box17503_14_gram2480_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x20544293509254a192a1438150818451a25142514051a94190315031849091302130321093a8a298 box17503_14_gram2480_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x20544293509254a192a1438150818451a25142514051a941 box17503_14_gram2480_run40_eq (box17503_14_gram2480_run48_eq))))))

def box17503_14_gram2480 : Tree 11 := .close 52 0x20544293509254a192a1438150818451a25142514051a94190315031849091302130321093a8a2984298928591a451a43294905254a192a1438150818451a251825142514051a94190315031215095a893a8a28591a451a454a18251a9419541503153a891a851a8
private theorem box17503_14_gram2480_checked : box17503_14_gram2480.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2478_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2480_run (by decide +kernel)

def box17503_14_gram2478 : Tree 11 := .split 24 0x9581508191a451a454a1a941503191a451a454a1a94151a454a151a487a354a1a31053a891a851a891a451a4a081a031 8 10 (-40397740279893) box17503_14_gram2479 box17503_14_gram2480
private theorem box17503_14_gram2478_checked : box17503_14_gram2478.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2466_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2478_run box17503_14_gram2478_left_eq box17503_14_gram2478_right_eq box17503_14_gram2479_checked box17503_14_gram2480_checked

def box17503_14_gram2466 : Tree 11 := .split 1 0x8031 1 10 (163680793849423) box17503_14_gram2467 box17503_14_gram2478
theorem box17503_14_gram2466_checked : box17503_14_gram2466.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2440_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2466_run box17503_14_gram2466_left_eq box17503_14_gram2466_right_eq box17503_14_gram2467_checked box17503_14_gram2478_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
