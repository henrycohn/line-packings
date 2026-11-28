module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

/-! # Gram checks for row 30328 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_12_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram254_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_12_gram268_run0 : Option (Grid 12) := box30328_12_gram268_run0Rows.map Grid.ofRows
private theorem box30328_12_gram268_run0_eq : (box30328_12_gram254_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_12_gram268_run0 := by decide +kernel

private theorem box30328_12_gram268_run : box30328_12_gram254_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_12_gram268_run0 :=
  box30328_12_gram268_run0_eq

private def box30328_12_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram268_run0 0 0 5 7 (-140054615874931) false).map Grid.toRows)
private def box30328_12_gram268_left : Option (Grid 12) := box30328_12_gram268_leftRows.map Grid.ofRows
private theorem box30328_12_gram268_left_eq : splitChild? row30328Orientation.signs box30328_12_gram268_run0 0 0 5 7 (-140054615874931) false = box30328_12_gram268_left := by decide +kernel

private def box30328_12_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram268_run0 0 0 5 7 (-140054615874931) true).map Grid.toRows)
private def box30328_12_gram268_right : Option (Grid 12) := box30328_12_gram268_rightRows.map Grid.ofRows
private theorem box30328_12_gram268_right_eq : splitChild? row30328Orientation.signs box30328_12_gram268_run0 0 0 5 7 (-140054615874931) true = box30328_12_gram268_right := by decide +kernel

private def box30328_12_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram268_left.bind (run row30328Orientation.signs 32 0x82b6a2b58073805287b0b2a082a0867082b6a2b5a0b58073b0a2805287b0b2a082a0867082b6a2b58073805287b0b2a082a0867082b6a2b5a0b58073a853b0a2a372805287b0b2a082a08670a2b58073805287b082b68052b2a082a08670a2b5a0b58073b0a287b0b2a0a2b58052b2a082a082b6a2b5a0b5b2a08670a853b0a2a37263726072b2a032708230a8b7a2b572b5a0b571a58073b0a287b0a1b0b2a0b0a7a0b5b0a5ba75b075537032707250))).map Grid.toRows)
private def box30328_12_gram269_run0 : Option (Grid 12) := box30328_12_gram269_run0Rows.map Grid.ofRows
private theorem box30328_12_gram269_run0_eq : (box30328_12_gram268_left.bind (run row30328Orientation.signs 32 0x82b6a2b58073805287b0b2a082a0867082b6a2b5a0b58073b0a2805287b0b2a082a0867082b6a2b58073805287b0b2a082a0867082b6a2b5a0b58073a853b0a2a372805287b0b2a082a08670a2b58073805287b082b68052b2a082a08670a2b5a0b58073b0a287b0b2a0a2b58052b2a082a082b6a2b5a0b5b2a08670a853b0a2a37263726072b2a032708230a8b7a2b572b5a0b571a58073b0a287b0a1b0b2a0b0a7a0b5b0a5ba75b075537032707250)) = box30328_12_gram269_run0 := by decide +kernel

private def box30328_12_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram269_run0.bind (run row30328Orientation.signs 32 0x82b6a2b58073805287b0b2a082a0867082b6a2b5a0b58073b0a2805287b0b2a082a0867082b6a2b58073805287b0b2a082a0867082b6a2b5a0b58073a853b0a2a372805287b0b2a082a08670a2b58073805287b082b68052b2a082a08670a2b5a0b58073b0a287b0b2a0a2b58052b2a0))).map Grid.toRows)
private def box30328_12_gram269_run32 : Option (Grid 12) := box30328_12_gram269_run32Rows.map Grid.ofRows
private theorem box30328_12_gram269_run32_eq : (box30328_12_gram269_run0.bind (run row30328Orientation.signs 32 0x82b6a2b58073805287b0b2a082a0867082b6a2b5a0b58073b0a2805287b0b2a082a0867082b6a2b58073805287b0b2a082a0867082b6a2b5a0b58073a853b0a2a372805287b0b2a082a08670a2b58073805287b082b68052b2a082a08670a2b5a0b58073b0a287b0b2a0a2b58052b2a0)) = box30328_12_gram269_run32 := by decide +kernel

private def box30328_12_gram269_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram269_run32.bind (run row30328Orientation.signs 24 0x82b6a2b58073805287b0b2a082a0867082b6a2b5a0b58073b0a2805287b0b2a082a0867082b6a2b58073805287b0b2a0))).map Grid.toRows)
private def box30328_12_gram269_run64 : Option (Grid 12) := box30328_12_gram269_run64Rows.map Grid.ofRows
private theorem box30328_12_gram269_run64_eq : (box30328_12_gram269_run32.bind (run row30328Orientation.signs 24 0x82b6a2b58073805287b0b2a082a0867082b6a2b5a0b58073b0a2805287b0b2a082a0867082b6a2b58073805287b0b2a0)) = box30328_12_gram269_run64 := by decide +kernel

private theorem box30328_12_gram269_run : box30328_12_gram268_left.bind (run row30328Orientation.signs 88 0x82b6a2b58073805287b0b2a082a0867082b6a2b5a0b58073b0a2805287b0b2a082a0867082b6a2b58073805287b0b2a082a0867082b6a2b5a0b58073a853b0a2a372805287b0b2a082a08670a2b58073805287b082b68052b2a082a08670a2b5a0b58073b0a287b0b2a0a2b58052b2a082a082b6a2b5a0b5b2a08670a853b0a2a37263726072b2a032708230a8b7a2b572b5a0b571a58073b0a287b0a1b0b2a0b0a7a0b5b0a5ba75b075537032707250) = box30328_12_gram269_run64 :=
  run_from_eq row30328Orientation.signs 32 56 0x82b6a2b58073805287b0b2a082a0867082b6a2b5a0b58073b0a2805287b0b2a082a0867082b6a2b58073805287b0b2a082a0867082b6a2b5a0b58073a853b0a2a372805287b0b2a082a08670a2b58073805287b082b68052b2a082a08670a2b5a0b58073b0a287b0b2a0a2b58052b2a082a082b6a2b5a0b5b2a08670a853b0a2a37263726072b2a032708230a8b7a2b572b5a0b571a58073b0a287b0a1b0b2a0b0a7a0b5b0a5ba75b075537032707250 box30328_12_gram269_run0_eq (run_from_eq row30328Orientation.signs 32 24 0x82b6a2b58073805287b0b2a082a0867082b6a2b5a0b58073b0a2805287b0b2a082a0867082b6a2b58073805287b0b2a082a0867082b6a2b5a0b58073a853b0a2a372805287b0b2a082a08670a2b58073805287b082b68052b2a082a08670a2b5a0b58073b0a287b0b2a0a2b58052b2a0 box30328_12_gram269_run32_eq (box30328_12_gram269_run64_eq))

private def box30328_12_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram269_run64 0 0 0 5 (194556397255601) false).map Grid.toRows)
private def box30328_12_gram269_left : Option (Grid 12) := box30328_12_gram269_leftRows.map Grid.ofRows
private theorem box30328_12_gram269_left_eq : splitChild? row30328Orientation.signs box30328_12_gram269_run64 0 0 0 5 (194556397255601) false = box30328_12_gram269_left := by decide +kernel

private def box30328_12_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram269_run64 0 0 0 5 (194556397255601) true).map Grid.toRows)
private def box30328_12_gram269_right : Option (Grid 12) := box30328_12_gram269_rightRows.map Grid.ofRows
private theorem box30328_12_gram269_right_eq : splitChild? row30328Orientation.signs box30328_12_gram269_run64 0 0 0 5 (194556397255601) true = box30328_12_gram269_right := by decide +kernel

private def box30328_12_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram269_left.bind (run row30328Orientation.signs 32 0x8076768586758765708380736073805287b082a08730652063b8658782b6a2b5a0b5b3a580736073a8538753b05280528732b2a082a086708730b3105310321063b882b6a2b5a0b5b1a58073a853b052805287b0a1b0b2a082a08670637031708730b310531082b6a0b58073a853a37231726072b052805287b0b2a082a0867053703270725071502150))).map Grid.toRows)
private def box30328_12_gram270_run0 : Option (Grid 12) := box30328_12_gram270_run0Rows.map Grid.ofRows
private theorem box30328_12_gram270_run0_eq : (box30328_12_gram269_left.bind (run row30328Orientation.signs 32 0x8076768586758765708380736073805287b082a08730652063b8658782b6a2b5a0b5b3a580736073a8538753b05280528732b2a082a086708730b3105310321063b882b6a2b5a0b5b1a58073a853b052805287b0a1b0b2a082a08670637031708730b310531082b6a0b58073a853a37231726072b052805287b0b2a082a0867053703270725071502150)) = box30328_12_gram270_run0 := by decide +kernel

private def box30328_12_gram270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram270_run0.bind (run row30328Orientation.signs 32 0x8076768586758765708380736073805287b082a08730652063b8658782b6a2b5a0b5b3a580736073a8538753b05280528732b2a082a086708730b3105310321063b882b6a2b5a0b5b1a5))).map Grid.toRows)
private def box30328_12_gram270_run32 : Option (Grid 12) := box30328_12_gram270_run32Rows.map Grid.ofRows
private theorem box30328_12_gram270_run32_eq : (box30328_12_gram270_run0.bind (run row30328Orientation.signs 32 0x8076768586758765708380736073805287b082a08730652063b8658782b6a2b5a0b5b3a580736073a8538753b05280528732b2a082a086708730b3105310321063b882b6a2b5a0b5b1a5)) = box30328_12_gram270_run32 := by decide +kernel

private def box30328_12_gram270_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram270_run32.bind (run row30328Orientation.signs 5 0x80767685867587657083))).map Grid.toRows)
private def box30328_12_gram270_run64 : Option (Grid 12) := box30328_12_gram270_run64Rows.map Grid.ofRows
private theorem box30328_12_gram270_run64_eq : (box30328_12_gram270_run32.bind (run row30328Orientation.signs 5 0x80767685867587657083)) = box30328_12_gram270_run64 := by decide +kernel

private theorem box30328_12_gram270_run : box30328_12_gram269_left.bind (run row30328Orientation.signs 69 0x8076768586758765708380736073805287b082a08730652063b8658782b6a2b5a0b5b3a580736073a8538753b05280528732b2a082a086708730b3105310321063b882b6a2b5a0b5b1a58073a853b052805287b0a1b0b2a082a08670637031708730b310531082b6a0b58073a853a37231726072b052805287b0b2a082a0867053703270725071502150) = box30328_12_gram270_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x8076768586758765708380736073805287b082a08730652063b8658782b6a2b5a0b5b3a580736073a8538753b05280528732b2a082a086708730b3105310321063b882b6a2b5a0b5b1a58073a853b052805287b0a1b0b2a082a08670637031708730b310531082b6a0b58073a853a37231726072b052805287b0b2a082a0867053703270725071502150 box30328_12_gram270_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x8076768586758765708380736073805287b082a08730652063b8658782b6a2b5a0b5b3a580736073a8538753b05280528732b2a082a086708730b3105310321063b882b6a2b5a0b5b1a5 box30328_12_gram270_run32_eq (box30328_12_gram270_run64_eq))

def box30328_12_gram270 : Tree 12 := .close 69 0x8076768586758765708380736073805287b082a08730652063b8658782b6a2b5a0b5b3a580736073a8538753b05280528732b2a082a086708730b3105310321063b882b6a2b5a0b5b1a58073a853b052805287b0a1b0b2a082a08670637031708730b310531082b6a0b58073a853a37231726072b052805287b0b2a082a0867053703270725071502150
private theorem box30328_12_gram270_checked : box30328_12_gram270.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram269_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram270_run (by decide +kernel)

private def box30328_12_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram269_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_12_gram271_run0 : Option (Grid 12) := box30328_12_gram271_run0Rows.map Grid.ofRows
private theorem box30328_12_gram271_run0_eq : (box30328_12_gram269_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_12_gram271_run0 := by decide +kernel

private theorem box30328_12_gram271_run : box30328_12_gram269_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_12_gram271_run0 :=
  box30328_12_gram271_run0_eq

def box30328_12_gram271 : Tree 12 := .close 1 0x7150
private theorem box30328_12_gram271_checked : box30328_12_gram271.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram269_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram271_run (by decide +kernel)

def box30328_12_gram269 : Tree 12 := .split 88 0x82b6a2b58073805287b0b2a082a0867082b6a2b5a0b58073b0a2805287b0b2a082a0867082b6a2b58073805287b0b2a082a0867082b6a2b5a0b58073a853b0a2a372805287b0b2a082a08670a2b58073805287b082b68052b2a082a08670a2b5a0b58073b0a287b0b2a0a2b58052b2a082a082b6a2b5a0b5b2a08670a853b0a2a37263726072b2a032708230a8b7a2b572b5a0b571a58073b0a287b0a1b0b2a0b0a7a0b5b0a5ba75b075537032707250 0 5 (194556397255601) box30328_12_gram270 box30328_12_gram271
private theorem box30328_12_gram269_checked : box30328_12_gram269.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram268_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram269_run box30328_12_gram269_left_eq box30328_12_gram269_right_eq box30328_12_gram270_checked box30328_12_gram271_checked

private def box30328_12_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram268_right.bind (run row30328Orientation.signs 32 0x63b8b376a2b572b5a0b586756072b052b2a072a06370652063b8b376a2b572b5a0b571a5b0a586756072b052a1b0b2a072a063706520a2b572b5a0b5b0a56072b052b2a0a2b572b5b052b2a0a2b5a0b5b052b2a031206372b052b2a0327072b5a0b5b0a5b2a072a065b7b3a7b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_12_gram272_run0 : Option (Grid 12) := box30328_12_gram272_run0Rows.map Grid.ofRows
private theorem box30328_12_gram272_run0_eq : (box30328_12_gram268_right.bind (run row30328Orientation.signs 32 0x63b8b376a2b572b5a0b586756072b052b2a072a06370652063b8b376a2b572b5a0b571a5b0a586756072b052a1b0b2a072a063706520a2b572b5a0b5b0a56072b052b2a0a2b572b5b052b2a0a2b5a0b5b052b2a031206372b052b2a0327072b5a0b5b0a5b2a072a065b7b3a7b0a7a0b5b0a5ba75b075)) = box30328_12_gram272_run0 := by decide +kernel

private def box30328_12_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram272_run0.bind (run row30328Orientation.signs 27 0x63b8b376a2b572b5a0b586756072b052b2a072a06370652063b8b376a2b572b5a0b571a5b0a586756072b052a1b0b2a072a063706520))).map Grid.toRows)
private def box30328_12_gram272_run32 : Option (Grid 12) := box30328_12_gram272_run32Rows.map Grid.ofRows
private theorem box30328_12_gram272_run32_eq : (box30328_12_gram272_run0.bind (run row30328Orientation.signs 27 0x63b8b376a2b572b5a0b586756072b052b2a072a06370652063b8b376a2b572b5a0b571a5b0a586756072b052a1b0b2a072a063706520)) = box30328_12_gram272_run32 := by decide +kernel

private theorem box30328_12_gram272_run : box30328_12_gram268_right.bind (run row30328Orientation.signs 59 0x63b8b376a2b572b5a0b586756072b052b2a072a06370652063b8b376a2b572b5a0b571a5b0a586756072b052a1b0b2a072a063706520a2b572b5a0b5b0a56072b052b2a0a2b572b5b052b2a0a2b5a0b5b052b2a031206372b052b2a0327072b5a0b5b0a5b2a072a065b7b3a7b0a7a0b5b0a5ba75b075) = box30328_12_gram272_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x63b8b376a2b572b5a0b586756072b052b2a072a06370652063b8b376a2b572b5a0b571a5b0a586756072b052a1b0b2a072a063706520a2b572b5a0b5b0a56072b052b2a0a2b572b5b052b2a0a2b5a0b5b052b2a031206372b052b2a0327072b5a0b5b0a5b2a072a065b7b3a7b0a7a0b5b0a5ba75b075 box30328_12_gram272_run0_eq (box30328_12_gram272_run32_eq)

private def box30328_12_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram272_run32 0 0 0 5 (194556397255601) false).map Grid.toRows)
private def box30328_12_gram272_left : Option (Grid 12) := box30328_12_gram272_leftRows.map Grid.ofRows
private theorem box30328_12_gram272_left_eq : splitChild? row30328Orientation.signs box30328_12_gram272_run32 0 0 0 5 (194556397255601) false = box30328_12_gram272_left := by decide +kernel

private def box30328_12_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram272_run32 0 0 0 5 (194556397255601) true).map Grid.toRows)
private def box30328_12_gram272_right : Option (Grid 12) := box30328_12_gram272_rightRows.map Grid.ofRows
private theorem box30328_12_gram272_right_eq : splitChild? row30328Orientation.signs box30328_12_gram272_run32 0 0 0 5 (194556397255601) true = box30328_12_gram272_right := by decide +kernel

private def box30328_12_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram272_left.bind (run row30328Orientation.signs 32 0xb31063b8a2b5a0b5b0a58675807331726072b05287b0b2a072a0327071306520b310a2b5a0b5b1a5b0a531726072b052a1b0b2a0a2b5a0b5b1a571a5b0a5b052a1b0b2a072a032707130a2b572b5a0b5b052b2a072a03172b052b2a0327021507130))).map Grid.toRows)
private def box30328_12_gram273_run0 : Option (Grid 12) := box30328_12_gram273_run0Rows.map Grid.ofRows
private theorem box30328_12_gram273_run0_eq : (box30328_12_gram272_left.bind (run row30328Orientation.signs 32 0xb31063b8a2b5a0b5b0a58675807331726072b05287b0b2a072a0327071306520b310a2b5a0b5b1a5b0a531726072b052a1b0b2a0a2b5a0b5b1a571a5b0a5b052a1b0b2a072a032707130a2b572b5a0b5b052b2a072a03172b052b2a0327021507130)) = box30328_12_gram273_run0 := by decide +kernel

private def box30328_12_gram273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram273_run0.bind (run row30328Orientation.signs 17 0xb31063b8a2b5a0b5b0a58675807331726072b05287b0b2a072a0327071306520b310))).map Grid.toRows)
private def box30328_12_gram273_run32 : Option (Grid 12) := box30328_12_gram273_run32Rows.map Grid.ofRows
private theorem box30328_12_gram273_run32_eq : (box30328_12_gram273_run0.bind (run row30328Orientation.signs 17 0xb31063b8a2b5a0b5b0a58675807331726072b05287b0b2a072a0327071306520b310)) = box30328_12_gram273_run32 := by decide +kernel

private theorem box30328_12_gram273_run : box30328_12_gram272_left.bind (run row30328Orientation.signs 49 0xb31063b8a2b5a0b5b0a58675807331726072b05287b0b2a072a0327071306520b310a2b5a0b5b1a5b0a531726072b052a1b0b2a0a2b5a0b5b1a571a5b0a5b052a1b0b2a072a032707130a2b572b5a0b5b052b2a072a03172b052b2a0327021507130) = box30328_12_gram273_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0xb31063b8a2b5a0b5b0a58675807331726072b05287b0b2a072a0327071306520b310a2b5a0b5b1a5b0a531726072b052a1b0b2a0a2b5a0b5b1a571a5b0a5b052a1b0b2a072a032707130a2b572b5a0b5b052b2a072a03172b052b2a0327021507130 box30328_12_gram273_run0_eq (box30328_12_gram273_run32_eq)

private def box30328_12_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram273_run32 0 0 0 7 (101493843031802) false).map Grid.toRows)
private def box30328_12_gram273_left : Option (Grid 12) := box30328_12_gram273_leftRows.map Grid.ofRows
private theorem box30328_12_gram273_left_eq : splitChild? row30328Orientation.signs box30328_12_gram273_run32 0 0 0 7 (101493843031802) false = box30328_12_gram273_left := by decide +kernel

private def box30328_12_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram273_run32 0 0 0 7 (101493843031802) true).map Grid.toRows)
private def box30328_12_gram273_right : Option (Grid 12) := box30328_12_gram273_rightRows.map Grid.ofRows
private theorem box30328_12_gram273_right_eq : splitChild? row30328Orientation.signs box30328_12_gram273_run32 0 0 0 7 (101493843031802) true = box30328_12_gram273_right := by decide +kernel

private def box30328_12_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram273_left.bind (run row30328Orientation.signs 32 0x658385638653653263705310321063b88673607272a063703170b31063b8a2b5b1a5a1758765867365723172a0726072b052b271b07187b072a06370327071307210))).map Grid.toRows)
private def box30328_12_gram274_run0 : Option (Grid 12) := box30328_12_gram274_run0Rows.map Grid.ofRows
private theorem box30328_12_gram274_run0_eq : (box30328_12_gram273_left.bind (run row30328Orientation.signs 32 0x658385638653653263705310321063b88673607272a063703170b31063b8a2b5b1a5a1758765867365723172a0726072b052b271b07187b072a06370327071307210)) = box30328_12_gram274_run0 := by decide +kernel

private def box30328_12_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram274_run0.bind (run row30328Orientation.signs 1 0x6583))).map Grid.toRows)
private def box30328_12_gram274_run32 : Option (Grid 12) := box30328_12_gram274_run32Rows.map Grid.ofRows
private theorem box30328_12_gram274_run32_eq : (box30328_12_gram274_run0.bind (run row30328Orientation.signs 1 0x6583)) = box30328_12_gram274_run32 := by decide +kernel

private theorem box30328_12_gram274_run : box30328_12_gram273_left.bind (run row30328Orientation.signs 33 0x658385638653653263705310321063b88673607272a063703170b31063b8a2b5b1a5a1758765867365723172a0726072b052b271b07187b072a06370327071307210) = box30328_12_gram274_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x658385638653653263705310321063b88673607272a063703170b31063b8a2b5b1a5a1758765867365723172a0726072b052b271b07187b072a06370327071307210 box30328_12_gram274_run0_eq (box30328_12_gram274_run32_eq)

def box30328_12_gram274 : Tree 12 := .close 33 0x658385638653653263705310321063b88673607272a063703170b31063b8a2b5b1a5a1758765867365723172a0726072b052b271b07187b072a06370327071307210
private theorem box30328_12_gram274_checked : box30328_12_gram274.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram273_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram274_run (by decide +kernel)

private def box30328_12_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram273_right.bind (run row30328Orientation.signs 29 0x853232a082b6a2b5a0b5865382536572a372b052b27182a072a0823071305310321063b8a8b7b376b1a5a1758673a073807387b0637031707130))).map Grid.toRows)
private def box30328_12_gram275_run0 : Option (Grid 12) := box30328_12_gram275_run0Rows.map Grid.ofRows
private theorem box30328_12_gram275_run0_eq : (box30328_12_gram273_right.bind (run row30328Orientation.signs 29 0x853232a082b6a2b5a0b5865382536572a372b052b27182a072a0823071305310321063b8a8b7b376b1a5a1758673a073807387b0637031707130)) = box30328_12_gram275_run0 := by decide +kernel

private theorem box30328_12_gram275_run : box30328_12_gram273_right.bind (run row30328Orientation.signs 29 0x853232a082b6a2b5a0b5865382536572a372b052b27182a072a0823071305310321063b8a8b7b376b1a5a1758673a073807387b0637031707130) = box30328_12_gram275_run0 :=
  box30328_12_gram275_run0_eq

def box30328_12_gram275 : Tree 12 := .close 29 0x853232a082b6a2b5a0b5865382536572a372b052b27182a072a0823071305310321063b8a8b7b376b1a5a1758673a073807387b0637031707130
private theorem box30328_12_gram275_checked : box30328_12_gram275.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram273_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram275_run (by decide +kernel)

def box30328_12_gram273 : Tree 12 := .split 49 0xb31063b8a2b5a0b5b0a58675807331726072b05287b0b2a072a0327071306520b310a2b5a0b5b1a5b0a531726072b052a1b0b2a0a2b5a0b5b1a571a5b0a5b052a1b0b2a072a032707130a2b572b5a0b5b052b2a072a03172b052b2a0327021507130 0 7 (101493843031802) box30328_12_gram274 box30328_12_gram275
private theorem box30328_12_gram273_checked : box30328_12_gram273.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram272_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram273_run box30328_12_gram273_left_eq box30328_12_gram273_right_eq box30328_12_gram274_checked box30328_12_gram275_checked

private def box30328_12_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram272_right.bind (run row30328Orientation.signs 32 0x52808250852082b68073805287b082a08670873082b6b0a5867380736072805287b082a072a063b882b6a2b5a0b5b0a586738073a853a372b052805287b0b2a082a06370531063b8a8b782b6b376a2b572b5a0b5b0a586738073a853a37231726072b05287b0b2a072a06370327071303120531063b8b376a2b572b5a0b571a5b0a5867531726072a152b052b2a072a063703270215071306520))).map Grid.toRows)
private def box30328_12_gram276_run0 : Option (Grid 12) := box30328_12_gram276_run0Rows.map Grid.ofRows
private theorem box30328_12_gram276_run0_eq : (box30328_12_gram272_right.bind (run row30328Orientation.signs 32 0x52808250852082b68073805287b082a08670873082b6b0a5867380736072805287b082a072a063b882b6a2b5a0b5b0a586738073a853a372b052805287b0b2a082a06370531063b8a8b782b6b376a2b572b5a0b5b0a586738073a853a37231726072b05287b0b2a072a06370327071303120531063b8b376a2b572b5a0b571a5b0a5867531726072a152b052b2a072a063703270215071306520)) = box30328_12_gram276_run0 := by decide +kernel

private def box30328_12_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram276_run0.bind (run row30328Orientation.signs 32 0x52808250852082b68073805287b082a08670873082b6b0a5867380736072805287b082a072a063b882b6a2b5a0b5b0a586738073a853a372b052805287b0b2a082a06370531063b8a8b782b6b376a2b572b5a0b5b0a586738073))).map Grid.toRows)
private def box30328_12_gram276_run32 : Option (Grid 12) := box30328_12_gram276_run32Rows.map Grid.ofRows
private theorem box30328_12_gram276_run32_eq : (box30328_12_gram276_run0.bind (run row30328Orientation.signs 32 0x52808250852082b68073805287b082a08670873082b6b0a5867380736072805287b082a072a063b882b6a2b5a0b5b0a586738073a853a372b052805287b0b2a082a06370531063b8a8b782b6b376a2b572b5a0b5b0a586738073)) = box30328_12_gram276_run32 := by decide +kernel

private def box30328_12_gram276_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram276_run32.bind (run row30328Orientation.signs 13 0x52808250852082b68073805287b082a08670873082b6b0a58673))).map Grid.toRows)
private def box30328_12_gram276_run64 : Option (Grid 12) := box30328_12_gram276_run64Rows.map Grid.ofRows
private theorem box30328_12_gram276_run64_eq : (box30328_12_gram276_run32.bind (run row30328Orientation.signs 13 0x52808250852082b68073805287b082a08670873082b6b0a58673)) = box30328_12_gram276_run64 := by decide +kernel

private theorem box30328_12_gram276_run : box30328_12_gram272_right.bind (run row30328Orientation.signs 77 0x52808250852082b68073805287b082a08670873082b6b0a5867380736072805287b082a072a063b882b6a2b5a0b5b0a586738073a853a372b052805287b0b2a082a06370531063b8a8b782b6b376a2b572b5a0b5b0a586738073a853a37231726072b05287b0b2a072a06370327071303120531063b8b376a2b572b5a0b571a5b0a5867531726072a152b052b2a072a063703270215071306520) = box30328_12_gram276_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0x52808250852082b68073805287b082a08670873082b6b0a5867380736072805287b082a072a063b882b6a2b5a0b5b0a586738073a853a372b052805287b0b2a082a06370531063b8a8b782b6b376a2b572b5a0b5b0a586738073a853a37231726072b05287b0b2a072a06370327071303120531063b8b376a2b572b5a0b571a5b0a5867531726072a152b052b2a072a063703270215071306520 box30328_12_gram276_run0_eq (run_from_eq row30328Orientation.signs 32 13 0x52808250852082b68073805287b082a08670873082b6b0a5867380736072805287b082a072a063b882b6a2b5a0b5b0a586738073a853a372b052805287b0b2a082a06370531063b8a8b782b6b376a2b572b5a0b5b0a586738073 box30328_12_gram276_run32_eq (box30328_12_gram276_run64_eq))

def box30328_12_gram276 : Tree 12 := .close 77 0x52808250852082b68073805287b082a08670873082b6b0a5867380736072805287b082a072a063b882b6a2b5a0b5b0a586738073a853a372b052805287b0b2a082a06370531063b8a8b782b6b376a2b572b5a0b5b0a586738073a853a37231726072b05287b0b2a072a06370327071303120531063b8b376a2b572b5a0b571a5b0a5867531726072a152b052b2a072a063703270215071306520
private theorem box30328_12_gram276_checked : box30328_12_gram276.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram272_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram276_run (by decide +kernel)

def box30328_12_gram272 : Tree 12 := .split 59 0x63b8b376a2b572b5a0b586756072b052b2a072a06370652063b8b376a2b572b5a0b571a5b0a586756072b052a1b0b2a072a063706520a2b572b5a0b5b0a56072b052b2a0a2b572b5b052b2a0a2b5a0b5b052b2a031206372b052b2a0327072b5a0b5b0a5b2a072a065b7b3a7b0a7a0b5b0a5ba75b075 0 5 (194556397255601) box30328_12_gram273 box30328_12_gram276
private theorem box30328_12_gram272_checked : box30328_12_gram272.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram268_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram272_run box30328_12_gram272_left_eq box30328_12_gram272_right_eq box30328_12_gram273_checked box30328_12_gram276_checked

def box30328_12_gram268 : Tree 12 := .split 1 0xa073 5 7 (-140054615874931) box30328_12_gram269 box30328_12_gram272
theorem box30328_12_gram268_checked : box30328_12_gram268.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram254_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram268_run box30328_12_gram268_left_eq box30328_12_gram268_right_eq box30328_12_gram269_checked box30328_12_gram272_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
