module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_25_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram449_right.bind (run row30328Orientation.signs 9 0xb2a072a0a0b565a7b0a7a0b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_25_gram459_run0 : Option (Grid 12) := box30328_25_gram459_run0Rows.map Grid.ofRows
private theorem box30328_25_gram459_run0_eq : (box30328_25_gram449_right.bind (run row30328Orientation.signs 9 0xb2a072a0a0b565a7b0a7a0b5b2a5b0a5ba75)) = box30328_25_gram459_run0 := by decide +kernel

private theorem box30328_25_gram459_run : box30328_25_gram449_right.bind (run row30328Orientation.signs 9 0xb2a072a0a0b565a7b0a7a0b5b2a5b0a5ba75) = box30328_25_gram459_run0 :=
  box30328_25_gram459_run0_eq

private def box30328_25_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram459_run0 0 0 0 7 (106521794291261) false).map Grid.toRows)
private def box30328_25_gram459_left : Option (Grid 12) := box30328_25_gram459_leftRows.map Grid.ofRows
private theorem box30328_25_gram459_left_eq : splitChild? row30328Orientation.signs box30328_25_gram459_run0 0 0 0 7 (106521794291261) false = box30328_25_gram459_left := by decide +kernel

private def box30328_25_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram459_run0 0 0 0 7 (106521794291261) true).map Grid.toRows)
private def box30328_25_gram459_right : Option (Grid 12) := box30328_25_gram459_rightRows.map Grid.ofRows
private theorem box30328_25_gram459_right_eq : splitChild? row30328Orientation.signs box30328_25_gram459_run0 0 0 0 7 (106521794291261) true = box30328_25_gram459_right := by decide +kernel

private def box30328_25_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram459_left.bind (run row30328Orientation.signs 6 0x6372b0523270b2a772b572a0))).map Grid.toRows)
private def box30328_25_gram460_run0 : Option (Grid 12) := box30328_25_gram460_run0Rows.map Grid.ofRows
private theorem box30328_25_gram460_run0_eq : (box30328_25_gram459_left.bind (run row30328Orientation.signs 6 0x6372b0523270b2a772b572a0)) = box30328_25_gram460_run0 := by decide +kernel

private theorem box30328_25_gram460_run : box30328_25_gram459_left.bind (run row30328Orientation.signs 6 0x6372b0523270b2a772b572a0) = box30328_25_gram460_run0 :=
  box30328_25_gram460_run0_eq

private def box30328_25_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram460_run0 0 0 0 5 (174567631382846) false).map Grid.toRows)
private def box30328_25_gram460_left : Option (Grid 12) := box30328_25_gram460_leftRows.map Grid.ofRows
private theorem box30328_25_gram460_left_eq : splitChild? row30328Orientation.signs box30328_25_gram460_run0 0 0 0 5 (174567631382846) false = box30328_25_gram460_left := by decide +kernel

private def box30328_25_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram460_run0 0 0 0 5 (174567631382846) true).map Grid.toRows)
private def box30328_25_gram460_right : Option (Grid 12) := box30328_25_gram460_rightRows.map Grid.ofRows
private theorem box30328_25_gram460_right_eq : splitChild? row30328Orientation.signs box30328_25_gram460_run0 0 0 0 5 (174567631382846) true = box30328_25_gram460_right := by decide +kernel

private def box30328_25_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram460_left.bind (run row30328Orientation.signs 7 0xa0b5b052b2a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_25_gram461_run0 : Option (Grid 12) := box30328_25_gram461_run0Rows.map Grid.ofRows
private theorem box30328_25_gram461_run0_eq : (box30328_25_gram460_left.bind (run row30328Orientation.signs 7 0xa0b5b052b2a0a0b5b0a5b0522150)) = box30328_25_gram461_run0 := by decide +kernel

private theorem box30328_25_gram461_run : box30328_25_gram460_left.bind (run row30328Orientation.signs 7 0xa0b5b052b2a0a0b5b0a5b0522150) = box30328_25_gram461_run0 :=
  box30328_25_gram461_run0_eq

private def box30328_25_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram461_run0 0 0 5 7 (-136813202713842) false).map Grid.toRows)
private def box30328_25_gram461_left : Option (Grid 12) := box30328_25_gram461_leftRows.map Grid.ofRows
private theorem box30328_25_gram461_left_eq : splitChild? row30328Orientation.signs box30328_25_gram461_run0 0 0 5 7 (-136813202713842) false = box30328_25_gram461_left := by decide +kernel

private def box30328_25_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram461_run0 0 0 5 7 (-136813202713842) true).map Grid.toRows)
private def box30328_25_gram461_right : Option (Grid 12) := box30328_25_gram461_rightRows.map Grid.ofRows
private theorem box30328_25_gram461_right_eq : splitChild? row30328Orientation.signs box30328_25_gram461_run0 0 0 5 7 (-136813202713842) true = box30328_25_gram461_right := by decide +kernel

private def box30328_25_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram461_left.bind (run row30328Orientation.signs 32 0x8765876365328730763063b880b6867380738753b3706370b3105310321063b8b1a58675a17565726072b052b271b07171b072a03170b310a2b572b5b1a571a5b0a5b275a1753172b052a051a1b0b2a0327071207210a2b572b5a0b5b1a571a5b0a5b052a051a1b0b2a0b3a7a0b5b0a5ba75b052b2a0))).map Grid.toRows)
private def box30328_25_gram462_run0 : Option (Grid 12) := box30328_25_gram462_run0Rows.map Grid.ofRows
private theorem box30328_25_gram462_run0_eq : (box30328_25_gram461_left.bind (run row30328Orientation.signs 32 0x8765876365328730763063b880b6867380738753b3706370b3105310321063b8b1a58675a17565726072b052b271b07171b072a03170b310a2b572b5b1a571a5b0a5b275a1753172b052a051a1b0b2a0327071207210a2b572b5a0b5b1a571a5b0a5b052a051a1b0b2a0b3a7a0b5b0a5ba75b052b2a0)) = box30328_25_gram462_run0 := by decide +kernel

private def box30328_25_gram462_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram462_run0.bind (run row30328Orientation.signs 27 0x8765876365328730763063b880b6867380738753b3706370b3105310321063b8b1a58675a17565726072b052b271b07171b072a03170))).map Grid.toRows)
private def box30328_25_gram462_run32 : Option (Grid 12) := box30328_25_gram462_run32Rows.map Grid.ofRows
private theorem box30328_25_gram462_run32_eq : (box30328_25_gram462_run0.bind (run row30328Orientation.signs 27 0x8765876365328730763063b880b6867380738753b3706370b3105310321063b8b1a58675a17565726072b052b271b07171b072a03170)) = box30328_25_gram462_run32 := by decide +kernel

private theorem box30328_25_gram462_run : box30328_25_gram461_left.bind (run row30328Orientation.signs 59 0x8765876365328730763063b880b6867380738753b3706370b3105310321063b8b1a58675a17565726072b052b271b07171b072a03170b310a2b572b5b1a571a5b0a5b275a1753172b052a051a1b0b2a0327071207210a2b572b5a0b5b1a571a5b0a5b052a051a1b0b2a0b3a7a0b5b0a5ba75b052b2a0) = box30328_25_gram462_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x8765876365328730763063b880b6867380738753b3706370b3105310321063b8b1a58675a17565726072b052b271b07171b072a03170b310a2b572b5b1a571a5b0a5b275a1753172b052a051a1b0b2a0327071207210a2b572b5a0b5b1a571a5b0a5b052a051a1b0b2a0b3a7a0b5b0a5ba75b052b2a0 box30328_25_gram462_run0_eq (box30328_25_gram462_run32_eq)

def box30328_25_gram462 : Tree 12 := .close 59 0x8765876365328730763063b880b6867380738753b3706370b3105310321063b8b1a58675a17565726072b052b271b07171b072a03170b310a2b572b5b1a571a5b0a5b275a1753172b052a051a1b0b2a0327071207210a2b572b5a0b5b1a571a5b0a5b052a051a1b0b2a0b3a7a0b5b0a5ba75b052b2a0
private theorem box30328_25_gram462_checked : box30328_25_gram462.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram461_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram462_run (by decide +kernel)

private def box30328_25_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram461_right.bind (run row30328Orientation.signs 32 0x763063b8607386536572607272a0b3706370b310531063b8b0a7b1a58675a175b3a26572a37231726072b052a0513270a12071207210a0b7a2b572b571a5b275a172b05272a07120b3a7b2a7a2b572b571a5ba75a1b0b2a072a0))).map Grid.toRows)
private def box30328_25_gram463_run0 : Option (Grid 12) := box30328_25_gram463_run0Rows.map Grid.ofRows
private theorem box30328_25_gram463_run0_eq : (box30328_25_gram461_right.bind (run row30328Orientation.signs 32 0x763063b8607386536572607272a0b3706370b310531063b8b0a7b1a58675a175b3a26572a37231726072b052a0513270a12071207210a0b7a2b572b571a5b275a172b05272a07120b3a7b2a7a2b572b571a5ba75a1b0b2a072a0)) = box30328_25_gram463_run0 := by decide +kernel

private def box30328_25_gram463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram463_run0.bind (run row30328Orientation.signs 13 0x763063b8607386536572607272a0b3706370b310531063b8b0a7))).map Grid.toRows)
private def box30328_25_gram463_run32 : Option (Grid 12) := box30328_25_gram463_run32Rows.map Grid.ofRows
private theorem box30328_25_gram463_run32_eq : (box30328_25_gram463_run0.bind (run row30328Orientation.signs 13 0x763063b8607386536572607272a0b3706370b310531063b8b0a7)) = box30328_25_gram463_run32 := by decide +kernel

private theorem box30328_25_gram463_run : box30328_25_gram461_right.bind (run row30328Orientation.signs 45 0x763063b8607386536572607272a0b3706370b310531063b8b0a7b1a58675a175b3a26572a37231726072b052a0513270a12071207210a0b7a2b572b571a5b275a172b05272a07120b3a7b2a7a2b572b571a5ba75a1b0b2a072a0) = box30328_25_gram463_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x763063b8607386536572607272a0b3706370b310531063b8b0a7b1a58675a175b3a26572a37231726072b052a0513270a12071207210a0b7a2b572b571a5b275a172b05272a07120b3a7b2a7a2b572b571a5ba75a1b0b2a072a0 box30328_25_gram463_run0_eq (box30328_25_gram463_run32_eq)

def box30328_25_gram463 : Tree 12 := .close 45 0x763063b8607386536572607272a0b3706370b310531063b8b0a7b1a58675a175b3a26572a37231726072b052a0513270a12071207210a0b7a2b572b571a5b275a172b05272a07120b3a7b2a7a2b572b571a5ba75a1b0b2a072a0
private theorem box30328_25_gram463_checked : box30328_25_gram463.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram461_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram463_run (by decide +kernel)

def box30328_25_gram461 : Tree 12 := .split 7 0xa0b5b052b2a0a0b5b0a5b0522150 5 7 (-136813202713842) box30328_25_gram462 box30328_25_gram463
private theorem box30328_25_gram461_checked : box30328_25_gram461.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram460_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram461_run box30328_25_gram461_left_eq box30328_25_gram461_right_eq box30328_25_gram462_checked box30328_25_gram463_checked

private def box30328_25_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram460_right.bind (run row30328Orientation.signs 32 0xb1a53172a1b072a0637032707130a2b5a0b5b1a571a5807363a231726072b05287b0a1b0b2a072a032707130a2b5a0b5b1a571a53172b052a1b0b2a072a03270b1a571a5b0a5b052a1b0b2a0a2b572b5a0b5b1a5b052a1b0b2a0a8b7a2b5a0b5b0a58073b05287b0b2a071303120a0b5b0a52150))).map Grid.toRows)
private def box30328_25_gram464_run0 : Option (Grid 12) := box30328_25_gram464_run0Rows.map Grid.ofRows
private theorem box30328_25_gram464_run0_eq : (box30328_25_gram460_right.bind (run row30328Orientation.signs 32 0xb1a53172a1b072a0637032707130a2b5a0b5b1a571a5807363a231726072b05287b0a1b0b2a072a032707130a2b5a0b5b1a571a53172b052a1b0b2a072a03270b1a571a5b0a5b052a1b0b2a0a2b572b5a0b5b1a5b052a1b0b2a0a8b7a2b5a0b5b0a58073b05287b0b2a071303120a0b5b0a52150)) = box30328_25_gram464_run0 := by decide +kernel

private def box30328_25_gram464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram464_run0.bind (run row30328Orientation.signs 26 0xb1a53172a1b072a0637032707130a2b5a0b5b1a571a5807363a231726072b05287b0a1b0b2a072a032707130a2b5a0b5b1a571a5))).map Grid.toRows)
private def box30328_25_gram464_run32 : Option (Grid 12) := box30328_25_gram464_run32Rows.map Grid.ofRows
private theorem box30328_25_gram464_run32_eq : (box30328_25_gram464_run0.bind (run row30328Orientation.signs 26 0xb1a53172a1b072a0637032707130a2b5a0b5b1a571a5807363a231726072b05287b0a1b0b2a072a032707130a2b5a0b5b1a571a5)) = box30328_25_gram464_run32 := by decide +kernel

private theorem box30328_25_gram464_run : box30328_25_gram460_right.bind (run row30328Orientation.signs 58 0xb1a53172a1b072a0637032707130a2b5a0b5b1a571a5807363a231726072b05287b0a1b0b2a072a032707130a2b5a0b5b1a571a53172b052a1b0b2a072a03270b1a571a5b0a5b052a1b0b2a0a2b572b5a0b5b1a5b052a1b0b2a0a8b7a2b5a0b5b0a58073b05287b0b2a071303120a0b5b0a52150) = box30328_25_gram464_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0xb1a53172a1b072a0637032707130a2b5a0b5b1a571a5807363a231726072b05287b0a1b0b2a072a032707130a2b5a0b5b1a571a53172b052a1b0b2a072a03270b1a571a5b0a5b052a1b0b2a0a2b572b5a0b5b1a5b052a1b0b2a0a8b7a2b5a0b5b0a58073b05287b0b2a071303120a0b5b0a52150 box30328_25_gram464_run0_eq (box30328_25_gram464_run32_eq)

private def box30328_25_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram464_run32 0 0 5 7 (-136813202713842) false).map Grid.toRows)
private def box30328_25_gram464_left : Option (Grid 12) := box30328_25_gram464_leftRows.map Grid.ofRows
private theorem box30328_25_gram464_left_eq : splitChild? row30328Orientation.signs box30328_25_gram464_run32 0 0 5 7 (-136813202713842) false = box30328_25_gram464_left := by decide +kernel

private def box30328_25_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram464_run32 0 0 5 7 (-136813202713842) true).map Grid.toRows)
private def box30328_25_gram464_right : Option (Grid 12) := box30328_25_gram464_rightRows.map Grid.ofRows
private theorem box30328_25_gram464_right_eq : splitChild? row30328Orientation.signs box30328_25_gram464_run32 0 0 5 7 (-136813202713842) true = box30328_25_gram464_right := by decide +kernel

private def box30328_25_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram464_left.bind (run row30328Orientation.signs 32 0x50626587876560738732653287305310321063b882b68673805282a063703170b31063b8a8b782b6a2b5b1a586738073a85331726072b05287b0a1b0b2a072a0b31063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b2758673875365725370b310))).map Grid.toRows)
private def box30328_25_gram465_run0 : Option (Grid 12) := box30328_25_gram465_run0Rows.map Grid.ofRows
private theorem box30328_25_gram465_run0_eq : (box30328_25_gram464_left.bind (run row30328Orientation.signs 32 0x50626587876560738732653287305310321063b882b68673805282a063703170b31063b8a8b782b6a2b5b1a586738073a85331726072b05287b0a1b0b2a072a0b31063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b2758673875365725370b310)) = box30328_25_gram465_run0 := by decide +kernel

private def box30328_25_gram465_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram465_run0.bind (run row30328Orientation.signs 16 0x50626587876560738732653287305310321063b882b68673805282a063703170))).map Grid.toRows)
private def box30328_25_gram465_run32 : Option (Grid 12) := box30328_25_gram465_run32Rows.map Grid.ofRows
private theorem box30328_25_gram465_run32_eq : (box30328_25_gram465_run0.bind (run row30328Orientation.signs 16 0x50626587876560738732653287305310321063b882b68673805282a063703170)) = box30328_25_gram465_run32 := by decide +kernel

private theorem box30328_25_gram465_run : box30328_25_gram464_left.bind (run row30328Orientation.signs 48 0x50626587876560738732653287305310321063b882b68673805282a063703170b31063b8a8b782b6a2b5b1a586738073a85331726072b05287b0a1b0b2a072a0b31063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b2758673875365725370b310) = box30328_25_gram465_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x50626587876560738732653287305310321063b882b68673805282a063703170b31063b8a8b782b6a2b5b1a586738073a85331726072b05287b0a1b0b2a072a0b31063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b2758673875365725370b310 box30328_25_gram465_run0_eq (box30328_25_gram465_run32_eq)

def box30328_25_gram465 : Tree 12 := .close 48 0x50626587876560738732653287305310321063b882b68673805282a063703170b31063b8a8b782b6a2b5b1a586738073a85331726072b05287b0a1b0b2a072a0b31063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b2758673875365725370b310
private theorem box30328_25_gram465_checked : box30328_25_gram465.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram464_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram465_run (by decide +kernel)

private def box30328_25_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram464_right.bind (run row30328Orientation.signs 32 0xb06565838673607385638653875263707260873076306520531063b882b680b66073865382536572607282a072a0637032703170b310531063b882b6a2b5b1a5b275a17586738073a8533172a0726072b05287b072a032707120b31063b865b7b3a7a2b572b5a0b5b1a571a5b0a5ba75a8758675b275a17565727130b3105310))).map Grid.toRows)
private def box30328_25_gram466_run0 : Option (Grid 12) := box30328_25_gram466_run0Rows.map Grid.ofRows
private theorem box30328_25_gram466_run0_eq : (box30328_25_gram464_right.bind (run row30328Orientation.signs 32 0xb06565838673607385638653875263707260873076306520531063b882b680b66073865382536572607282a072a0637032703170b310531063b882b6a2b5b1a5b275a17586738073a8533172a0726072b05287b072a032707120b31063b865b7b3a7a2b572b5a0b5b1a571a5b0a5ba75a8758675b275a17565727130b3105310)) = box30328_25_gram466_run0 := by decide +kernel

private def box30328_25_gram466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram466_run0.bind (run row30328Orientation.signs 32 0xb06565838673607385638653875263707260873076306520531063b882b680b66073865382536572607282a072a0637032703170b310531063b882b6a2b5b1a5))).map Grid.toRows)
private def box30328_25_gram466_run32 : Option (Grid 12) := box30328_25_gram466_run32Rows.map Grid.ofRows
private theorem box30328_25_gram466_run32_eq : (box30328_25_gram466_run0.bind (run row30328Orientation.signs 32 0xb06565838673607385638653875263707260873076306520531063b882b680b66073865382536572607282a072a0637032703170b310531063b882b6a2b5b1a5)) = box30328_25_gram466_run32 := by decide +kernel

private theorem box30328_25_gram466_run : box30328_25_gram464_right.bind (run row30328Orientation.signs 64 0xb06565838673607385638653875263707260873076306520531063b882b680b66073865382536572607282a072a0637032703170b310531063b882b6a2b5b1a5b275a17586738073a8533172a0726072b05287b072a032707120b31063b865b7b3a7a2b572b5a0b5b1a571a5b0a5ba75a8758675b275a17565727130b3105310) = box30328_25_gram466_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0xb06565838673607385638653875263707260873076306520531063b882b680b66073865382536572607282a072a0637032703170b310531063b882b6a2b5b1a5b275a17586738073a8533172a0726072b05287b072a032707120b31063b865b7b3a7a2b572b5a0b5b1a571a5b0a5ba75a8758675b275a17565727130b3105310 box30328_25_gram466_run0_eq (box30328_25_gram466_run32_eq)

def box30328_25_gram466 : Tree 12 := .close 64 0xb06565838673607385638653875263707260873076306520531063b882b680b66073865382536572607282a072a0637032703170b310531063b882b6a2b5b1a5b275a17586738073a8533172a0726072b05287b072a032707120b31063b865b7b3a7a2b572b5a0b5b1a571a5b0a5ba75a8758675b275a17565727130b3105310
private theorem box30328_25_gram466_checked : box30328_25_gram466.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram464_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram466_run (by decide +kernel)

def box30328_25_gram464 : Tree 12 := .split 58 0xb1a53172a1b072a0637032707130a2b5a0b5b1a571a5807363a231726072b05287b0a1b0b2a072a032707130a2b5a0b5b1a571a53172b052a1b0b2a072a03270b1a571a5b0a5b052a1b0b2a0a2b572b5a0b5b1a5b052a1b0b2a0a8b7a2b5a0b5b0a58073b05287b0b2a071303120a0b5b0a52150 5 7 (-136813202713842) box30328_25_gram465 box30328_25_gram466
private theorem box30328_25_gram464_checked : box30328_25_gram464.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram460_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram464_run box30328_25_gram464_left_eq box30328_25_gram464_right_eq box30328_25_gram465_checked box30328_25_gram466_checked

def box30328_25_gram460 : Tree 12 := .split 6 0x6372b0523270b2a772b572a0 0 5 (174567631382846) box30328_25_gram461 box30328_25_gram464
private theorem box30328_25_gram460_checked : box30328_25_gram460.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram459_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram460_run box30328_25_gram460_left_eq box30328_25_gram460_right_eq box30328_25_gram461_checked box30328_25_gram464_checked

private def box30328_25_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram459_right.bind (run row30328Orientation.signs 32 0xa0b571a5a372a1723172b05232a07130a2b571a5b275a372a172317232a0713071a5a372a172317272a032a07130a2b5a0b571a5b275a372a1723172b05272a032a07130a2b5a0b571a5b275a372a1723172b05272a032a07130a2b572b5a0b571a5b275a3723172b052a1b0b2a072a032a071303120a2b572b5a0b571a5a372b052a1b0b2a072a032a0a2b572b5a0b5a372b052b2a072a0a2b572b5a0b5b0a5b052b2a03270a2b572b5a0b5b052b2a072a0b052b2a0b3a7b0a7a0b5b0a5a0736372b05232707230))).map Grid.toRows)
private def box30328_25_gram467_run0 : Option (Grid 12) := box30328_25_gram467_run0Rows.map Grid.ofRows
private theorem box30328_25_gram467_run0_eq : (box30328_25_gram459_right.bind (run row30328Orientation.signs 32 0xa0b571a5a372a1723172b05232a07130a2b571a5b275a372a172317232a0713071a5a372a172317272a032a07130a2b5a0b571a5b275a372a1723172b05272a032a07130a2b5a0b571a5b275a372a1723172b05272a032a07130a2b572b5a0b571a5b275a3723172b052a1b0b2a072a032a071303120a2b572b5a0b571a5a372b052a1b0b2a072a032a0a2b572b5a0b5a372b052b2a072a0a2b572b5a0b5b0a5b052b2a03270a2b572b5a0b5b052b2a072a0b052b2a0b3a7b0a7a0b5b0a5a0736372b05232707230)) = box30328_25_gram467_run0 := by decide +kernel

private def box30328_25_gram467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram467_run0.bind (run row30328Orientation.signs 32 0xa0b571a5a372a1723172b05232a07130a2b571a5b275a372a172317232a0713071a5a372a172317272a032a07130a2b5a0b571a5b275a372a1723172b05272a032a07130a2b5a0b571a5b275a372a1723172b05272a032a07130a2b572b5a0b571a5b275a3723172b052a1b0b2a072a032a071303120a2b572b5a0b571a5a372b052a1b0b2a072a0))).map Grid.toRows)
private def box30328_25_gram467_run32 : Option (Grid 12) := box30328_25_gram467_run32Rows.map Grid.ofRows
private theorem box30328_25_gram467_run32_eq : (box30328_25_gram467_run0.bind (run row30328Orientation.signs 32 0xa0b571a5a372a1723172b05232a07130a2b571a5b275a372a172317232a0713071a5a372a172317272a032a07130a2b5a0b571a5b275a372a1723172b05272a032a07130a2b5a0b571a5b275a372a1723172b05272a032a07130a2b572b5a0b571a5b275a3723172b052a1b0b2a072a032a071303120a2b572b5a0b571a5a372b052a1b0b2a072a0)) = box30328_25_gram467_run32 := by decide +kernel

private def box30328_25_gram467_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram467_run32.bind (run row30328Orientation.signs 32 0xa0b571a5a372a1723172b05232a07130a2b571a5b275a372a172317232a0713071a5a372a172317272a032a07130a2b5a0b571a5b275a372a1723172b05272a032a07130a2b5a0b5))).map Grid.toRows)
private def box30328_25_gram467_run64 : Option (Grid 12) := box30328_25_gram467_run64Rows.map Grid.ofRows
private theorem box30328_25_gram467_run64_eq : (box30328_25_gram467_run32.bind (run row30328Orientation.signs 32 0xa0b571a5a372a1723172b05232a07130a2b571a5b275a372a172317232a0713071a5a372a172317272a032a07130a2b5a0b571a5b275a372a1723172b05272a032a07130a2b5a0b5)) = box30328_25_gram467_run64 := by decide +kernel

private def box30328_25_gram467_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram467_run64.bind (run row30328Orientation.signs 4 0xa0b571a5a372a172))).map Grid.toRows)
private def box30328_25_gram467_run96 : Option (Grid 12) := box30328_25_gram467_run96Rows.map Grid.ofRows
private theorem box30328_25_gram467_run96_eq : (box30328_25_gram467_run64.bind (run row30328Orientation.signs 4 0xa0b571a5a372a172)) = box30328_25_gram467_run96 := by decide +kernel

private theorem box30328_25_gram467_run : box30328_25_gram459_right.bind (run row30328Orientation.signs 100 0xa0b571a5a372a1723172b05232a07130a2b571a5b275a372a172317232a0713071a5a372a172317272a032a07130a2b5a0b571a5b275a372a1723172b05272a032a07130a2b5a0b571a5b275a372a1723172b05272a032a07130a2b572b5a0b571a5b275a3723172b052a1b0b2a072a032a071303120a2b572b5a0b571a5a372b052a1b0b2a072a032a0a2b572b5a0b5a372b052b2a072a0a2b572b5a0b5b0a5b052b2a03270a2b572b5a0b5b052b2a072a0b052b2a0b3a7b0a7a0b5b0a5a0736372b05232707230) = box30328_25_gram467_run96 :=
  run_from_eq row30328Orientation.signs 32 68 0xa0b571a5a372a1723172b05232a07130a2b571a5b275a372a172317232a0713071a5a372a172317272a032a07130a2b5a0b571a5b275a372a1723172b05272a032a07130a2b5a0b571a5b275a372a1723172b05272a032a07130a2b572b5a0b571a5b275a3723172b052a1b0b2a072a032a071303120a2b572b5a0b571a5a372b052a1b0b2a072a032a0a2b572b5a0b5a372b052b2a072a0a2b572b5a0b5b0a5b052b2a03270a2b572b5a0b5b052b2a072a0b052b2a0b3a7b0a7a0b5b0a5a0736372b05232707230 box30328_25_gram467_run0_eq (run_from_eq row30328Orientation.signs 32 36 0xa0b571a5a372a1723172b05232a07130a2b571a5b275a372a172317232a0713071a5a372a172317272a032a07130a2b5a0b571a5b275a372a1723172b05272a032a07130a2b5a0b571a5b275a372a1723172b05272a032a07130a2b572b5a0b571a5b275a3723172b052a1b0b2a072a032a071303120a2b572b5a0b571a5a372b052a1b0b2a072a0 box30328_25_gram467_run32_eq (run_from_eq row30328Orientation.signs 32 4 0xa0b571a5a372a1723172b05232a07130a2b571a5b275a372a172317232a0713071a5a372a172317272a032a07130a2b5a0b571a5b275a372a1723172b05272a032a07130a2b5a0b5 box30328_25_gram467_run64_eq (box30328_25_gram467_run96_eq)))

private def box30328_25_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram467_run96 0 0 0 5 (174567631382846) false).map Grid.toRows)
private def box30328_25_gram467_left : Option (Grid 12) := box30328_25_gram467_leftRows.map Grid.ofRows
private theorem box30328_25_gram467_left_eq : splitChild? row30328Orientation.signs box30328_25_gram467_run96 0 0 0 5 (174567631382846) false = box30328_25_gram467_left := by decide +kernel

private def box30328_25_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram467_run96 0 0 0 5 (174567631382846) true).map Grid.toRows)
private def box30328_25_gram467_right : Option (Grid 12) := box30328_25_gram467_rightRows.map Grid.ofRows
private theorem box30328_25_gram467_right_eq : splitChild? row30328Orientation.signs box30328_25_gram467_run96 0 0 0 5 (174567631382846) true = box30328_25_gram467_right := by decide +kernel

private def box30328_25_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram467_left.bind (run row30328Orientation.signs 32 0x70636052653263b86587b38786728730805282b6867382536370823063b8867380738753b310531032103170b1a571a5b0a563a2a1723172607272a063707130a0b571a5a17231726072b0522150))).map Grid.toRows)
private def box30328_25_gram468_run0 : Option (Grid 12) := box30328_25_gram468_run0Rows.map Grid.ofRows
private theorem box30328_25_gram468_run0_eq : (box30328_25_gram467_left.bind (run row30328Orientation.signs 32 0x70636052653263b86587b38786728730805282b6867382536370823063b8867380738753b310531032103170b1a571a5b0a563a2a1723172607272a063707130a0b571a5a17231726072b0522150)) = box30328_25_gram468_run0 := by decide +kernel

private def box30328_25_gram468_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram468_run0.bind (run row30328Orientation.signs 7 0x70636052653263b86587b3878672))).map Grid.toRows)
private def box30328_25_gram468_run32 : Option (Grid 12) := box30328_25_gram468_run32Rows.map Grid.ofRows
private theorem box30328_25_gram468_run32_eq : (box30328_25_gram468_run0.bind (run row30328Orientation.signs 7 0x70636052653263b86587b3878672)) = box30328_25_gram468_run32 := by decide +kernel

private theorem box30328_25_gram468_run : box30328_25_gram467_left.bind (run row30328Orientation.signs 39 0x70636052653263b86587b38786728730805282b6867382536370823063b8867380738753b310531032103170b1a571a5b0a563a2a1723172607272a063707130a0b571a5a17231726072b0522150) = box30328_25_gram468_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x70636052653263b86587b38786728730805282b6867382536370823063b8867380738753b310531032103170b1a571a5b0a563a2a1723172607272a063707130a0b571a5a17231726072b0522150 box30328_25_gram468_run0_eq (box30328_25_gram468_run32_eq)

def box30328_25_gram468 : Tree 12 := .close 39 0x70636052653263b86587b38786728730805282b6867382536370823063b8867380738753b310531032103170b1a571a5b0a563a2a1723172607272a063707130a0b571a5a17231726072b0522150
private theorem box30328_25_gram468_checked : box30328_25_gram468.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram467_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram468_run (by decide +kernel)

private def box30328_25_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram467_right.bind (run row30328Orientation.signs 32 0x8576768586758765657287306520807360736072805287b082a072a063b882b6a2b5a0b5b0a586738073a853b052805287b0b2a082a06370b310531063b8a8b782b6a2b5a0b5b1a5b0a586738073a85363a231726072b05287b0a1b0b2a072a032a0637071303120b3105310a0b5b1a571a5b0a580738753a372a1723172607272a032a05370215071305310))).map Grid.toRows)
private def box30328_25_gram469_run0 : Option (Grid 12) := box30328_25_gram469_run0Rows.map Grid.ofRows
private theorem box30328_25_gram469_run0_eq : (box30328_25_gram467_right.bind (run row30328Orientation.signs 32 0x8576768586758765657287306520807360736072805287b082a072a063b882b6a2b5a0b5b0a586738073a853b052805287b0b2a082a06370b310531063b8a8b782b6a2b5a0b5b1a5b0a586738073a85363a231726072b05287b0a1b0b2a072a032a0637071303120b3105310a0b5b1a571a5b0a580738753a372a1723172607272a032a05370215071305310)) = box30328_25_gram469_run0 := by decide +kernel

private def box30328_25_gram469_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram469_run0.bind (run row30328Orientation.signs 32 0x8576768586758765657287306520807360736072805287b082a072a063b882b6a2b5a0b5b0a586738073a853b052805287b0b2a082a06370b310531063b8a8b782b6a2b5a0b5b1a5b0a58673))).map Grid.toRows)
private def box30328_25_gram469_run32 : Option (Grid 12) := box30328_25_gram469_run32Rows.map Grid.ofRows
private theorem box30328_25_gram469_run32_eq : (box30328_25_gram469_run0.bind (run row30328Orientation.signs 32 0x8576768586758765657287306520807360736072805287b082a072a063b882b6a2b5a0b5b0a586738073a853b052805287b0b2a082a06370b310531063b8a8b782b6a2b5a0b5b1a5b0a58673)) = box30328_25_gram469_run32 := by decide +kernel

private def box30328_25_gram469_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram469_run32.bind (run row30328Orientation.signs 6 0x857676858675876565728730))).map Grid.toRows)
private def box30328_25_gram469_run64 : Option (Grid 12) := box30328_25_gram469_run64Rows.map Grid.ofRows
private theorem box30328_25_gram469_run64_eq : (box30328_25_gram469_run32.bind (run row30328Orientation.signs 6 0x857676858675876565728730)) = box30328_25_gram469_run64 := by decide +kernel

private theorem box30328_25_gram469_run : box30328_25_gram467_right.bind (run row30328Orientation.signs 70 0x8576768586758765657287306520807360736072805287b082a072a063b882b6a2b5a0b5b0a586738073a853b052805287b0b2a082a06370b310531063b8a8b782b6a2b5a0b5b1a5b0a586738073a85363a231726072b05287b0a1b0b2a072a032a0637071303120b3105310a0b5b1a571a5b0a580738753a372a1723172607272a032a05370215071305310) = box30328_25_gram469_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x8576768586758765657287306520807360736072805287b082a072a063b882b6a2b5a0b5b0a586738073a853b052805287b0b2a082a06370b310531063b8a8b782b6a2b5a0b5b1a5b0a586738073a85363a231726072b05287b0a1b0b2a072a032a0637071303120b3105310a0b5b1a571a5b0a580738753a372a1723172607272a032a05370215071305310 box30328_25_gram469_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x8576768586758765657287306520807360736072805287b082a072a063b882b6a2b5a0b5b0a586738073a853b052805287b0b2a082a06370b310531063b8a8b782b6a2b5a0b5b1a5b0a58673 box30328_25_gram469_run32_eq (box30328_25_gram469_run64_eq))

def box30328_25_gram469 : Tree 12 := .close 70 0x8576768586758765657287306520807360736072805287b082a072a063b882b6a2b5a0b5b0a586738073a853b052805287b0b2a082a06370b310531063b8a8b782b6a2b5a0b5b1a5b0a586738073a85363a231726072b05287b0a1b0b2a072a032a0637071303120b3105310a0b5b1a571a5b0a580738753a372a1723172607272a032a05370215071305310
private theorem box30328_25_gram469_checked : box30328_25_gram469.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram467_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram469_run (by decide +kernel)

def box30328_25_gram467 : Tree 12 := .split 100 0xa0b571a5a372a1723172b05232a07130a2b571a5b275a372a172317232a0713071a5a372a172317272a032a07130a2b5a0b571a5b275a372a1723172b05272a032a07130a2b5a0b571a5b275a372a1723172b05272a032a07130a2b572b5a0b571a5b275a3723172b052a1b0b2a072a032a071303120a2b572b5a0b571a5a372b052a1b0b2a072a032a0a2b572b5a0b5a372b052b2a072a0a2b572b5a0b5b0a5b052b2a03270a2b572b5a0b5b052b2a072a0b052b2a0b3a7b0a7a0b5b0a5a0736372b05232707230 0 5 (174567631382846) box30328_25_gram468 box30328_25_gram469
private theorem box30328_25_gram467_checked : box30328_25_gram467.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram459_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram467_run box30328_25_gram467_left_eq box30328_25_gram467_right_eq box30328_25_gram468_checked box30328_25_gram469_checked

def box30328_25_gram459 : Tree 12 := .split 9 0xb2a072a0a0b565a7b0a7a0b5b2a5b0a5ba75 0 7 (106521794291261) box30328_25_gram460 box30328_25_gram467
theorem box30328_25_gram459_checked : box30328_25_gram459.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram449_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram459_run box30328_25_gram459_left_eq box30328_25_gram459_right_eq box30328_25_gram460_checked box30328_25_gram467_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
