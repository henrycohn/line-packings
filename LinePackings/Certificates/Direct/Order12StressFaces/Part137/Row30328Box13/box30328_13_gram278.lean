module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

/-! # Gram checks for row 30328 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_13_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram264_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_13_gram278_run0 : Option (Grid 12) := box30328_13_gram278_run0Rows.map Grid.ofRows
private theorem box30328_13_gram278_run0_eq : (box30328_13_gram264_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_13_gram278_run0 := by decide +kernel

private theorem box30328_13_gram278_run : box30328_13_gram264_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_13_gram278_run0 :=
  box30328_13_gram278_run0_eq

private def box30328_13_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram278_run0 0 0 5 7 (-140561289538332) false).map Grid.toRows)
private def box30328_13_gram278_left : Option (Grid 12) := box30328_13_gram278_leftRows.map Grid.ofRows
private theorem box30328_13_gram278_left_eq : splitChild? row30328Orientation.signs box30328_13_gram278_run0 0 0 5 7 (-140561289538332) false = box30328_13_gram278_left := by decide +kernel

private def box30328_13_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram278_run0 0 0 5 7 (-140561289538332) true).map Grid.toRows)
private def box30328_13_gram278_right : Option (Grid 12) := box30328_13_gram278_rightRows.map Grid.ofRows
private theorem box30328_13_gram278_right_eq : splitChild? row30328Orientation.signs box30328_13_gram278_run0 0 0 5 7 (-140561289538332) true = box30328_13_gram278_right := by decide +kernel

private def box30328_13_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram278_left.bind (run row30328Orientation.signs 32 0x82b68073805287b082a08670873082b6a2b5a0b58073805287b0b2a082a08670873082b6a2b58073b0a2805287b0b2a082a08670873082b6a2b5a0b58073b0a2805287b0b2a082a08670873082b6a2b58073805287b0b2a082a0867082b6a2b58073805287b0b2a082a08670a2b5a0b58073a853b0a2a372805287b0b2a082a0a2b5a0b5b0a28052b2a082a082b6a2b5a0b5a853b0a2a372b2a08670a2b56072b2a03270a8b772b5a0b571a58073b05287b0a1b0b2a0a0b5b0a5ba75b07553707250))).map Grid.toRows)
private def box30328_13_gram279_run0 : Option (Grid 12) := box30328_13_gram279_run0Rows.map Grid.ofRows
private theorem box30328_13_gram279_run0_eq : (box30328_13_gram278_left.bind (run row30328Orientation.signs 32 0x82b68073805287b082a08670873082b6a2b5a0b58073805287b0b2a082a08670873082b6a2b58073b0a2805287b0b2a082a08670873082b6a2b5a0b58073b0a2805287b0b2a082a08670873082b6a2b58073805287b0b2a082a0867082b6a2b58073805287b0b2a082a08670a2b5a0b58073a853b0a2a372805287b0b2a082a0a2b5a0b5b0a28052b2a082a082b6a2b5a0b5a853b0a2a372b2a08670a2b56072b2a03270a8b772b5a0b571a58073b05287b0a1b0b2a0a0b5b0a5ba75b07553707250)) = box30328_13_gram279_run0 := by decide +kernel

private def box30328_13_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram279_run0.bind (run row30328Orientation.signs 32 0x82b68073805287b082a08670873082b6a2b5a0b58073805287b0b2a082a08670873082b6a2b58073b0a2805287b0b2a082a08670873082b6a2b5a0b58073b0a2805287b0b2a082a08670873082b6a2b58073805287b0b2a082a0867082b6a2b58073805287b0b2a082a08670a2b5a0b58073a853b0a2a372805287b0b2a082a0a2b5))).map Grid.toRows)
private def box30328_13_gram279_run32 : Option (Grid 12) := box30328_13_gram279_run32Rows.map Grid.ofRows
private theorem box30328_13_gram279_run32_eq : (box30328_13_gram279_run0.bind (run row30328Orientation.signs 32 0x82b68073805287b082a08670873082b6a2b5a0b58073805287b0b2a082a08670873082b6a2b58073b0a2805287b0b2a082a08670873082b6a2b5a0b58073b0a2805287b0b2a082a08670873082b6a2b58073805287b0b2a082a0867082b6a2b58073805287b0b2a082a08670a2b5a0b58073a853b0a2a372805287b0b2a082a0a2b5)) = box30328_13_gram279_run32 := by decide +kernel

private def box30328_13_gram279_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram279_run32.bind (run row30328Orientation.signs 32 0x82b68073805287b082a08670873082b6a2b5a0b58073805287b0b2a082a08670873082b6a2b58073b0a2805287b0b2a082a08670873082b6a2b5a0b58073b0a28052))).map Grid.toRows)
private def box30328_13_gram279_run64 : Option (Grid 12) := box30328_13_gram279_run64Rows.map Grid.ofRows
private theorem box30328_13_gram279_run64_eq : (box30328_13_gram279_run32.bind (run row30328Orientation.signs 32 0x82b68073805287b082a08670873082b6a2b5a0b58073805287b0b2a082a08670873082b6a2b58073b0a2805287b0b2a082a08670873082b6a2b5a0b58073b0a28052)) = box30328_13_gram279_run64 := by decide +kernel

private def box30328_13_gram279_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram279_run64.bind (run row30328Orientation.signs 1 0x82b6))).map Grid.toRows)
private def box30328_13_gram279_run96 : Option (Grid 12) := box30328_13_gram279_run96Rows.map Grid.ofRows
private theorem box30328_13_gram279_run96_eq : (box30328_13_gram279_run64.bind (run row30328Orientation.signs 1 0x82b6)) = box30328_13_gram279_run96 := by decide +kernel

private theorem box30328_13_gram279_run : box30328_13_gram278_left.bind (run row30328Orientation.signs 97 0x82b68073805287b082a08670873082b6a2b5a0b58073805287b0b2a082a08670873082b6a2b58073b0a2805287b0b2a082a08670873082b6a2b5a0b58073b0a2805287b0b2a082a08670873082b6a2b58073805287b0b2a082a0867082b6a2b58073805287b0b2a082a08670a2b5a0b58073a853b0a2a372805287b0b2a082a0a2b5a0b5b0a28052b2a082a082b6a2b5a0b5a853b0a2a372b2a08670a2b56072b2a03270a8b772b5a0b571a58073b05287b0a1b0b2a0a0b5b0a5ba75b07553707250) = box30328_13_gram279_run96 :=
  run_from_eq row30328Orientation.signs 32 65 0x82b68073805287b082a08670873082b6a2b5a0b58073805287b0b2a082a08670873082b6a2b58073b0a2805287b0b2a082a08670873082b6a2b5a0b58073b0a2805287b0b2a082a08670873082b6a2b58073805287b0b2a082a0867082b6a2b58073805287b0b2a082a08670a2b5a0b58073a853b0a2a372805287b0b2a082a0a2b5a0b5b0a28052b2a082a082b6a2b5a0b5a853b0a2a372b2a08670a2b56072b2a03270a8b772b5a0b571a58073b05287b0a1b0b2a0a0b5b0a5ba75b07553707250 box30328_13_gram279_run0_eq (run_from_eq row30328Orientation.signs 32 33 0x82b68073805287b082a08670873082b6a2b5a0b58073805287b0b2a082a08670873082b6a2b58073b0a2805287b0b2a082a08670873082b6a2b5a0b58073b0a2805287b0b2a082a08670873082b6a2b58073805287b0b2a082a0867082b6a2b58073805287b0b2a082a08670a2b5a0b58073a853b0a2a372805287b0b2a082a0a2b5 box30328_13_gram279_run32_eq (run_from_eq row30328Orientation.signs 32 1 0x82b68073805287b082a08670873082b6a2b5a0b58073805287b0b2a082a08670873082b6a2b58073b0a2805287b0b2a082a08670873082b6a2b5a0b58073b0a28052 box30328_13_gram279_run64_eq (box30328_13_gram279_run96_eq)))

private def box30328_13_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram279_run96 0 0 0 5 (194763383102669) false).map Grid.toRows)
private def box30328_13_gram279_left : Option (Grid 12) := box30328_13_gram279_leftRows.map Grid.ofRows
private theorem box30328_13_gram279_left_eq : splitChild? row30328Orientation.signs box30328_13_gram279_run96 0 0 0 5 (194763383102669) false = box30328_13_gram279_left := by decide +kernel

private def box30328_13_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram279_run96 0 0 0 5 (194763383102669) true).map Grid.toRows)
private def box30328_13_gram279_right : Option (Grid 12) := box30328_13_gram279_rightRows.map Grid.ofRows
private theorem box30328_13_gram279_right_eq : splitChild? row30328Orientation.signs box30328_13_gram279_run96 0 0 0 5 (194763383102669) true = box30328_13_gram279_right := by decide +kernel

private def box30328_13_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram279_left.bind (run row30328Orientation.signs 14 0x8150852081208276728580738172805287b086708250725021508730))).map Grid.toRows)
private def box30328_13_gram280_run0 : Option (Grid 12) := box30328_13_gram280_run0Rows.map Grid.ofRows
private theorem box30328_13_gram280_run0_eq : (box30328_13_gram279_left.bind (run row30328Orientation.signs 14 0x8150852081208276728580738172805287b086708250725021508730)) = box30328_13_gram280_run0 := by decide +kernel

private theorem box30328_13_gram280_run : box30328_13_gram279_left.bind (run row30328Orientation.signs 14 0x8150852081208276728580738172805287b086708250725021508730) = box30328_13_gram280_run0 :=
  box30328_13_gram280_run0_eq

def box30328_13_gram280 : Tree 12 := .close 14 0x8150852081208276728580738172805287b086708250725021508730
private theorem box30328_13_gram280_checked : box30328_13_gram280.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram279_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram280_run (by decide +kernel)

private def box30328_13_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram279_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_13_gram281_run0 : Option (Grid 12) := box30328_13_gram281_run0Rows.map Grid.ofRows
private theorem box30328_13_gram281_run0_eq : (box30328_13_gram279_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_13_gram281_run0 := by decide +kernel

private theorem box30328_13_gram281_run : box30328_13_gram279_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_13_gram281_run0 :=
  box30328_13_gram281_run0_eq

def box30328_13_gram281 : Tree 12 := .close 1 0x7150
private theorem box30328_13_gram281_checked : box30328_13_gram281.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram279_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram281_run (by decide +kernel)

def box30328_13_gram279 : Tree 12 := .split 97 0x82b68073805287b082a08670873082b6a2b5a0b58073805287b0b2a082a08670873082b6a2b58073b0a2805287b0b2a082a08670873082b6a2b5a0b58073b0a2805287b0b2a082a08670873082b6a2b58073805287b0b2a082a0867082b6a2b58073805287b0b2a082a08670a2b5a0b58073a853b0a2a372805287b0b2a082a0a2b5a0b5b0a28052b2a082a082b6a2b5a0b5a853b0a2a372b2a08670a2b56072b2a03270a8b772b5a0b571a58073b05287b0a1b0b2a0a0b5b0a5ba75b07553707250 0 5 (194763383102669) box30328_13_gram280 box30328_13_gram281
private theorem box30328_13_gram279_checked : box30328_13_gram279.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram278_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram279_run box30328_13_gram279_left_eq box30328_13_gram279_right_eq box30328_13_gram280_checked box30328_13_gram281_checked

private def box30328_13_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram278_right.bind (run row30328Orientation.signs 32 0x63b8b376a2b572b586756072b052b2a072a06370652063b8a2b572b5a0b5b0a586756072b052b2a0b376a2b572b5a0b5b052b2a063706520a2b5a0b5b052b2a063726072b052b2a03270823072b5a0b5b0a58073b2a072a0327065b7b3a7b0a787b572b5a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_13_gram282_run0 : Option (Grid 12) := box30328_13_gram282_run0Rows.map Grid.ofRows
private theorem box30328_13_gram282_run0_eq : (box30328_13_gram278_right.bind (run row30328Orientation.signs 32 0x63b8b376a2b572b586756072b052b2a072a06370652063b8a2b572b5a0b5b0a586756072b052b2a0b376a2b572b5a0b5b052b2a063706520a2b5a0b5b052b2a063726072b052b2a03270823072b5a0b5b0a58073b2a072a0327065b7b3a7b0a787b572b5a0b5b0a5ba75b075)) = box30328_13_gram282_run0 := by decide +kernel

private def box30328_13_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram282_run0.bind (run row30328Orientation.signs 22 0x63b8b376a2b572b586756072b052b2a072a06370652063b8a2b572b5a0b5b0a586756072b052b2a0b376a2b5))).map Grid.toRows)
private def box30328_13_gram282_run32 : Option (Grid 12) := box30328_13_gram282_run32Rows.map Grid.ofRows
private theorem box30328_13_gram282_run32_eq : (box30328_13_gram282_run0.bind (run row30328Orientation.signs 22 0x63b8b376a2b572b586756072b052b2a072a06370652063b8a2b572b5a0b5b0a586756072b052b2a0b376a2b5)) = box30328_13_gram282_run32 := by decide +kernel

private theorem box30328_13_gram282_run : box30328_13_gram278_right.bind (run row30328Orientation.signs 54 0x63b8b376a2b572b586756072b052b2a072a06370652063b8a2b572b5a0b5b0a586756072b052b2a0b376a2b572b5a0b5b052b2a063706520a2b5a0b5b052b2a063726072b052b2a03270823072b5a0b5b0a58073b2a072a0327065b7b3a7b0a787b572b5a0b5b0a5ba75b075) = box30328_13_gram282_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x63b8b376a2b572b586756072b052b2a072a06370652063b8a2b572b5a0b5b0a586756072b052b2a0b376a2b572b5a0b5b052b2a063706520a2b5a0b5b052b2a063726072b052b2a03270823072b5a0b5b0a58073b2a072a0327065b7b3a7b0a787b572b5a0b5b0a5ba75b075 box30328_13_gram282_run0_eq (box30328_13_gram282_run32_eq)

private def box30328_13_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram282_run32 0 0 0 5 (194763383102669) false).map Grid.toRows)
private def box30328_13_gram282_left : Option (Grid 12) := box30328_13_gram282_leftRows.map Grid.ofRows
private theorem box30328_13_gram282_left_eq : splitChild? row30328Orientation.signs box30328_13_gram282_run32 0 0 0 5 (194763383102669) false = box30328_13_gram282_left := by decide +kernel

private def box30328_13_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram282_run32 0 0 0 5 (194763383102669) true).map Grid.toRows)
private def box30328_13_gram282_right : Option (Grid 12) := box30328_13_gram282_rightRows.map Grid.ofRows
private theorem box30328_13_gram282_right_eq : splitChild? row30328Orientation.signs box30328_13_gram282_run32 0 0 0 5 (194763383102669) true = box30328_13_gram282_right := by decide +kernel

private def box30328_13_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram282_left.bind (run row30328Orientation.signs 32 0x63b8b310a2b5b1a5b0a58675807331726072b05287b0a1b0b2a072a0327071306520a2b5a0b5b1a571a5b0a531726072b052a1b0b2a072a07130a2b5a0b5b1a571a5b0a53172b052a1b0b2a0a0b5b1a571a5a152b05232702150))).map Grid.toRows)
private def box30328_13_gram283_run0 : Option (Grid 12) := box30328_13_gram283_run0Rows.map Grid.ofRows
private theorem box30328_13_gram283_run0_eq : (box30328_13_gram282_left.bind (run row30328Orientation.signs 32 0x63b8b310a2b5b1a5b0a58675807331726072b05287b0a1b0b2a072a0327071306520a2b5a0b5b1a571a5b0a531726072b052a1b0b2a072a07130a2b5a0b5b1a571a5b0a53172b052a1b0b2a0a0b5b1a571a5a152b05232702150)) = box30328_13_gram283_run0 := by decide +kernel

private def box30328_13_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram283_run0.bind (run row30328Orientation.signs 13 0x63b8b310a2b5b1a5b0a58675807331726072b05287b0a1b0b2a0))).map Grid.toRows)
private def box30328_13_gram283_run32 : Option (Grid 12) := box30328_13_gram283_run32Rows.map Grid.ofRows
private theorem box30328_13_gram283_run32_eq : (box30328_13_gram283_run0.bind (run row30328Orientation.signs 13 0x63b8b310a2b5b1a5b0a58675807331726072b05287b0a1b0b2a0)) = box30328_13_gram283_run32 := by decide +kernel

private theorem box30328_13_gram283_run : box30328_13_gram282_left.bind (run row30328Orientation.signs 45 0x63b8b310a2b5b1a5b0a58675807331726072b05287b0a1b0b2a072a0327071306520a2b5a0b5b1a571a5b0a531726072b052a1b0b2a072a07130a2b5a0b5b1a571a5b0a53172b052a1b0b2a0a0b5b1a571a5a152b05232702150) = box30328_13_gram283_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x63b8b310a2b5b1a5b0a58675807331726072b05287b0a1b0b2a072a0327071306520a2b5a0b5b1a571a5b0a531726072b052a1b0b2a072a07130a2b5a0b5b1a571a5b0a53172b052a1b0b2a0a0b5b1a571a5a152b05232702150 box30328_13_gram283_run0_eq (box30328_13_gram283_run32_eq)

private def box30328_13_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram283_run32 0 0 0 7 (101878972027678) false).map Grid.toRows)
private def box30328_13_gram283_left : Option (Grid 12) := box30328_13_gram283_leftRows.map Grid.ofRows
private theorem box30328_13_gram283_left_eq : splitChild? row30328Orientation.signs box30328_13_gram283_run32 0 0 0 7 (101878972027678) false = box30328_13_gram283_left := by decide +kernel

private def box30328_13_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram283_run32 0 0 0 7 (101878972027678) true).map Grid.toRows)
private def box30328_13_gram283_right : Option (Grid 12) := box30328_13_gram283_rightRows.map Grid.ofRows
private theorem box30328_13_gram283_right_eq : splitChild? row30328Orientation.signs box30328_13_gram283_run32 0 0 0 7 (101878972027678) true = box30328_13_gram283_right := by decide +kernel

private def box30328_13_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram283_left.bind (run row30328Orientation.signs 29 0x853282b686538253653282a05310321063b882b6a2b586738073a853b271637031707130b3105310a8b7b1a587656572a1723172a072607272a0))).map Grid.toRows)
private def box30328_13_gram284_run0 : Option (Grid 12) := box30328_13_gram284_run0Rows.map Grid.ofRows
private theorem box30328_13_gram284_run0_eq : (box30328_13_gram283_left.bind (run row30328Orientation.signs 29 0x853282b686538253653282a05310321063b882b6a2b586738073a853b271637031707130b3105310a8b7b1a587656572a1723172a072607272a0)) = box30328_13_gram284_run0 := by decide +kernel

private theorem box30328_13_gram284_run : box30328_13_gram283_left.bind (run row30328Orientation.signs 29 0x853282b686538253653282a05310321063b882b6a2b586738073a853b271637031707130b3105310a8b7b1a587656572a1723172a072607272a0) = box30328_13_gram284_run0 :=
  box30328_13_gram284_run0_eq

def box30328_13_gram284 : Tree 12 := .close 29 0x853282b686538253653282a05310321063b882b6a2b586738073a853b271637031707130b3105310a8b7b1a587656572a1723172a072607272a0
private theorem box30328_13_gram284_checked : box30328_13_gram284.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram283_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram284_run (by decide +kernel)

private def box30328_13_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram283_right.bind (run row30328Orientation.signs 32 0x8765876385638653653232a063708730531063b8a2b5a0b586736073a3726072b052805287b0b2a082a072a032a0a3703170b31063b8a8b782b6b376a0b5b1a5b0a5a1758673a0738073a853317287b06370537032707130))).map Grid.toRows)
private def box30328_13_gram285_run0 : Option (Grid 12) := box30328_13_gram285_run0Rows.map Grid.ofRows
private theorem box30328_13_gram285_run0_eq : (box30328_13_gram283_right.bind (run row30328Orientation.signs 32 0x8765876385638653653232a063708730531063b8a2b5a0b586736073a3726072b052805287b0b2a082a072a032a0a3703170b31063b8a8b782b6b376a0b5b1a5b0a5a1758673a0738073a853317287b06370537032707130)) = box30328_13_gram285_run0 := by decide +kernel

private def box30328_13_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram285_run0.bind (run row30328Orientation.signs 12 0x8765876385638653653232a063708730531063b8a2b5a0b5))).map Grid.toRows)
private def box30328_13_gram285_run32 : Option (Grid 12) := box30328_13_gram285_run32Rows.map Grid.ofRows
private theorem box30328_13_gram285_run32_eq : (box30328_13_gram285_run0.bind (run row30328Orientation.signs 12 0x8765876385638653653232a063708730531063b8a2b5a0b5)) = box30328_13_gram285_run32 := by decide +kernel

private theorem box30328_13_gram285_run : box30328_13_gram283_right.bind (run row30328Orientation.signs 44 0x8765876385638653653232a063708730531063b8a2b5a0b586736073a3726072b052805287b0b2a082a072a032a0a3703170b31063b8a8b782b6b376a0b5b1a5b0a5a1758673a0738073a853317287b06370537032707130) = box30328_13_gram285_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x8765876385638653653232a063708730531063b8a2b5a0b586736073a3726072b052805287b0b2a082a072a032a0a3703170b31063b8a8b782b6b376a0b5b1a5b0a5a1758673a0738073a853317287b06370537032707130 box30328_13_gram285_run0_eq (box30328_13_gram285_run32_eq)

def box30328_13_gram285 : Tree 12 := .close 44 0x8765876385638653653232a063708730531063b8a2b5a0b586736073a3726072b052805287b0b2a082a072a032a0a3703170b31063b8a8b782b6b376a0b5b1a5b0a5a1758673a0738073a853317287b06370537032707130
private theorem box30328_13_gram285_checked : box30328_13_gram285.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram283_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram285_run (by decide +kernel)

def box30328_13_gram283 : Tree 12 := .split 45 0x63b8b310a2b5b1a5b0a58675807331726072b05287b0a1b0b2a072a0327071306520a2b5a0b5b1a571a5b0a531726072b052a1b0b2a072a07130a2b5a0b5b1a571a5b0a53172b052a1b0b2a0a0b5b1a571a5a152b05232702150 0 7 (101878972027678) box30328_13_gram284 box30328_13_gram285
private theorem box30328_13_gram283_checked : box30328_13_gram283.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram282_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram283_run box30328_13_gram283_left_eq box30328_13_gram283_right_eq box30328_13_gram284_checked box30328_13_gram285_checked

private def box30328_13_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram282_right.bind (run row30328Orientation.signs 32 0x52808250852082b68073805287b082a08670873082b6b0a5867380736072805287b082a072a0873082b6a2b5a0b5b0a586738073a853a372b052805287b0b2a082a06370531063b8a8b782b6b376a2b5a0b5b0a586738073a853a37231726072b05287b0b2a072a0637032707130312063b8b376a2b5a0b571a5b0a586756072a152b052b2a072a063705370327021506520))).map Grid.toRows)
private def box30328_13_gram286_run0 : Option (Grid 12) := box30328_13_gram286_run0Rows.map Grid.ofRows
private theorem box30328_13_gram286_run0_eq : (box30328_13_gram282_right.bind (run row30328Orientation.signs 32 0x52808250852082b68073805287b082a08670873082b6b0a5867380736072805287b082a072a0873082b6a2b5a0b5b0a586738073a853a372b052805287b0b2a082a06370531063b8a8b782b6b376a2b5a0b5b0a586738073a853a37231726072b05287b0b2a072a0637032707130312063b8b376a2b5a0b571a5b0a586756072a152b052b2a072a063705370327021506520)) = box30328_13_gram286_run0 := by decide +kernel

private def box30328_13_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram286_run0.bind (run row30328Orientation.signs 32 0x52808250852082b68073805287b082a08670873082b6b0a5867380736072805287b082a072a0873082b6a2b5a0b5b0a586738073a853a372b052805287b0b2a082a06370531063b8a8b782b6b376a2b5a0b5))).map Grid.toRows)
private def box30328_13_gram286_run32 : Option (Grid 12) := box30328_13_gram286_run32Rows.map Grid.ofRows
private theorem box30328_13_gram286_run32_eq : (box30328_13_gram286_run0.bind (run row30328Orientation.signs 32 0x52808250852082b68073805287b082a08670873082b6b0a5867380736072805287b082a072a0873082b6a2b5a0b5b0a586738073a853a372b052805287b0b2a082a06370531063b8a8b782b6b376a2b5a0b5)) = box30328_13_gram286_run32 := by decide +kernel

private def box30328_13_gram286_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram286_run32.bind (run row30328Orientation.signs 9 0x52808250852082b68073805287b082a08670))).map Grid.toRows)
private def box30328_13_gram286_run64 : Option (Grid 12) := box30328_13_gram286_run64Rows.map Grid.ofRows
private theorem box30328_13_gram286_run64_eq : (box30328_13_gram286_run32.bind (run row30328Orientation.signs 9 0x52808250852082b68073805287b082a08670)) = box30328_13_gram286_run64 := by decide +kernel

private theorem box30328_13_gram286_run : box30328_13_gram282_right.bind (run row30328Orientation.signs 73 0x52808250852082b68073805287b082a08670873082b6b0a5867380736072805287b082a072a0873082b6a2b5a0b5b0a586738073a853a372b052805287b0b2a082a06370531063b8a8b782b6b376a2b5a0b5b0a586738073a853a37231726072b05287b0b2a072a0637032707130312063b8b376a2b5a0b571a5b0a586756072a152b052b2a072a063705370327021506520) = box30328_13_gram286_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0x52808250852082b68073805287b082a08670873082b6b0a5867380736072805287b082a072a0873082b6a2b5a0b5b0a586738073a853a372b052805287b0b2a082a06370531063b8a8b782b6b376a2b5a0b5b0a586738073a853a37231726072b05287b0b2a072a0637032707130312063b8b376a2b5a0b571a5b0a586756072a152b052b2a072a063705370327021506520 box30328_13_gram286_run0_eq (run_from_eq row30328Orientation.signs 32 9 0x52808250852082b68073805287b082a08670873082b6b0a5867380736072805287b082a072a0873082b6a2b5a0b5b0a586738073a853a372b052805287b0b2a082a06370531063b8a8b782b6b376a2b5a0b5 box30328_13_gram286_run32_eq (box30328_13_gram286_run64_eq))

def box30328_13_gram286 : Tree 12 := .close 73 0x52808250852082b68073805287b082a08670873082b6b0a5867380736072805287b082a072a0873082b6a2b5a0b5b0a586738073a853a372b052805287b0b2a082a06370531063b8a8b782b6b376a2b5a0b5b0a586738073a853a37231726072b05287b0b2a072a0637032707130312063b8b376a2b5a0b571a5b0a586756072a152b052b2a072a063705370327021506520
private theorem box30328_13_gram286_checked : box30328_13_gram286.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram282_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram286_run (by decide +kernel)

def box30328_13_gram282 : Tree 12 := .split 54 0x63b8b376a2b572b586756072b052b2a072a06370652063b8a2b572b5a0b5b0a586756072b052b2a0b376a2b572b5a0b5b052b2a063706520a2b5a0b5b052b2a063726072b052b2a03270823072b5a0b5b0a58073b2a072a0327065b7b3a7b0a787b572b5a0b5b0a5ba75b075 0 5 (194763383102669) box30328_13_gram283 box30328_13_gram286
private theorem box30328_13_gram282_checked : box30328_13_gram282.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram278_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram282_run box30328_13_gram282_left_eq box30328_13_gram282_right_eq box30328_13_gram283_checked box30328_13_gram286_checked

def box30328_13_gram278 : Tree 12 := .split 1 0xa073 5 7 (-140561289538332) box30328_13_gram279 box30328_13_gram282
theorem box30328_13_gram278_checked : box30328_13_gram278.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram264_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram278_run box30328_13_gram278_left_eq box30328_13_gram278_right_eq box30328_13_gram279_checked box30328_13_gram282_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
