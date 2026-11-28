module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

/-! # Gram checks for row 30328 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_7_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram249_right.bind (run row30328Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30328_7_gram261_run0 : Option (Grid 12) := box30328_7_gram261_run0Rows.map Grid.ofRows
private theorem box30328_7_gram261_run0_eq : (box30328_7_gram249_right.bind (run row30328Orientation.signs 2 0xa0522150)) = box30328_7_gram261_run0 := by decide +kernel

private theorem box30328_7_gram261_run : box30328_7_gram249_right.bind (run row30328Orientation.signs 2 0xa0522150) = box30328_7_gram261_run0 :=
  box30328_7_gram261_run0_eq

private def box30328_7_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram261_run0 0 0 0 7 (134803401766387) false).map Grid.toRows)
private def box30328_7_gram261_left : Option (Grid 12) := box30328_7_gram261_leftRows.map Grid.ofRows
private theorem box30328_7_gram261_left_eq : splitChild? row30328Orientation.signs box30328_7_gram261_run0 0 0 0 7 (134803401766387) false = box30328_7_gram261_left := by decide +kernel

private def box30328_7_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram261_run0 0 0 0 7 (134803401766387) true).map Grid.toRows)
private def box30328_7_gram261_right : Option (Grid 12) := box30328_7_gram261_rightRows.map Grid.ofRows
private theorem box30328_7_gram261_right_eq : splitChild? row30328Orientation.signs box30328_7_gram261_run0 0 0 0 7 (134803401766387) true = box30328_7_gram261_right := by decide +kernel

private def box30328_7_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram261_left.bind (run row30328Orientation.signs 4 0x6372a072327072a0))).map Grid.toRows)
private def box30328_7_gram262_run0 : Option (Grid 12) := box30328_7_gram262_run0Rows.map Grid.ofRows
private theorem box30328_7_gram262_run0_eq : (box30328_7_gram261_left.bind (run row30328Orientation.signs 4 0x6372a072327072a0)) = box30328_7_gram262_run0 := by decide +kernel

private theorem box30328_7_gram262_run : box30328_7_gram261_left.bind (run row30328Orientation.signs 4 0x6372a072327072a0) = box30328_7_gram262_run0 :=
  box30328_7_gram262_run0_eq

private def box30328_7_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram262_run0 0 0 5 7 (-137600055727039) false).map Grid.toRows)
private def box30328_7_gram262_left : Option (Grid 12) := box30328_7_gram262_leftRows.map Grid.ofRows
private theorem box30328_7_gram262_left_eq : splitChild? row30328Orientation.signs box30328_7_gram262_run0 0 0 5 7 (-137600055727039) false = box30328_7_gram262_left := by decide +kernel

private def box30328_7_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram262_run0 0 0 5 7 (-137600055727039) true).map Grid.toRows)
private def box30328_7_gram262_right : Option (Grid 12) := box30328_7_gram262_rightRows.map Grid.ofRows
private theorem box30328_7_gram262_right_eq : splitChild? row30328Orientation.signs box30328_7_gram262_run0 0 0 5 7 (-137600055727039) true = box30328_7_gram262_right := by decide +kernel

private def box30328_7_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram262_left.bind (run row30328Orientation.signs 32 0xa0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073b052a051a1b0b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a07130a0b5b073a3723172b052b3a0b2a072a032a0a0b571a5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a03270a0b5b05272a0b2a5b0a5ba75a07272a0))).map Grid.toRows)
private def box30328_7_gram263_run0 : Option (Grid 12) := box30328_7_gram263_run0Rows.map Grid.ofRows
private theorem box30328_7_gram263_run0_eq : (box30328_7_gram262_left.bind (run row30328Orientation.signs 32 0xa0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073b052a051a1b0b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a07130a0b5b073a3723172b052b3a0b2a072a032a0a0b571a5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a03270a0b5b05272a0b2a5b0a5ba75a07272a0)) = box30328_7_gram263_run0 := by decide +kernel

private def box30328_7_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram263_run0.bind (run row30328Orientation.signs 32 0xa0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073b052a051a1b0b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a07130a0b5b073a3723172b052b3a0b2a072a032a0a0b571a5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052))).map Grid.toRows)
private def box30328_7_gram263_run32 : Option (Grid 12) := box30328_7_gram263_run32Rows.map Grid.ofRows
private theorem box30328_7_gram263_run32_eq : (box30328_7_gram263_run0.bind (run row30328Orientation.signs 32 0xa0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073b052a051a1b0b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a07130a0b5b073a3723172b052b3a0b2a072a032a0a0b571a5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052)) = box30328_7_gram263_run32 := by decide +kernel

private def box30328_7_gram263_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram263_run32.bind (run row30328Orientation.signs 29 0xa0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073b052a051a1b0b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0))).map Grid.toRows)
private def box30328_7_gram263_run64 : Option (Grid 12) := box30328_7_gram263_run64Rows.map Grid.ofRows
private theorem box30328_7_gram263_run64_eq : (box30328_7_gram263_run32.bind (run row30328Orientation.signs 29 0xa0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073b052a051a1b0b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0)) = box30328_7_gram263_run64 := by decide +kernel

private theorem box30328_7_gram263_run : box30328_7_gram262_left.bind (run row30328Orientation.signs 93 0xa0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073b052a051a1b0b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a07130a0b5b073a3723172b052b3a0b2a072a032a0a0b571a5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a03270a0b5b05272a0b2a5b0a5ba75a07272a0) = box30328_7_gram263_run64 :=
  run_from_eq row30328Orientation.signs 32 61 0xa0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073b052a051a1b0b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a07130a0b5b073a3723172b052b3a0b2a072a032a0a0b571a5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a03270a0b5b05272a0b2a5b0a5ba75a07272a0 box30328_7_gram263_run0_eq (run_from_eq row30328Orientation.signs 32 29 0xa0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073b052a051a1b0b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a07130a0b5b073a3723172b052b3a0b2a072a032a0a0b571a5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052 box30328_7_gram263_run32_eq (box30328_7_gram263_run64_eq))

private def box30328_7_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram263_run64 0 0 0 5 (146547105933030) false).map Grid.toRows)
private def box30328_7_gram263_left : Option (Grid 12) := box30328_7_gram263_leftRows.map Grid.ofRows
private theorem box30328_7_gram263_left_eq : splitChild? row30328Orientation.signs box30328_7_gram263_run64 0 0 0 5 (146547105933030) false = box30328_7_gram263_left := by decide +kernel

private def box30328_7_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram263_run64 0 0 0 5 (146547105933030) true).map Grid.toRows)
private def box30328_7_gram263_right : Option (Grid 12) := box30328_7_gram263_rightRows.map Grid.ofRows
private theorem box30328_7_gram263_right_eq : splitChild? row30328Orientation.signs box30328_7_gram263_run64 0 0 0 5 (146547105933030) true = box30328_7_gram263_right := by decide +kernel

private def box30328_7_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram263_left.bind (run row30328Orientation.signs 32 0x82b68273876286b086a072a0a853a25382538053a672a372607253103210a8b78073875372a03170315082305310321053b771a53172a051a1b0b3a071303120a0b5b0522150))).map Grid.toRows)
private def box30328_7_gram264_run0 : Option (Grid 12) := box30328_7_gram264_run0Rows.map Grid.ofRows
private theorem box30328_7_gram264_run0_eq : (box30328_7_gram263_left.bind (run row30328Orientation.signs 32 0x82b68273876286b086a072a0a853a25382538053a672a372607253103210a8b78073875372a03170315082305310321053b771a53172a051a1b0b3a071303120a0b5b0522150)) = box30328_7_gram264_run0 := by decide +kernel

private def box30328_7_gram264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram264_run0.bind (run row30328Orientation.signs 3 0x82b682738762))).map Grid.toRows)
private def box30328_7_gram264_run32 : Option (Grid 12) := box30328_7_gram264_run32Rows.map Grid.ofRows
private theorem box30328_7_gram264_run32_eq : (box30328_7_gram264_run0.bind (run row30328Orientation.signs 3 0x82b682738762)) = box30328_7_gram264_run32 := by decide +kernel

private theorem box30328_7_gram264_run : box30328_7_gram263_left.bind (run row30328Orientation.signs 35 0x82b68273876286b086a072a0a853a25382538053a672a372607253103210a8b78073875372a03170315082305310321053b771a53172a051a1b0b3a071303120a0b5b0522150) = box30328_7_gram264_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x82b68273876286b086a072a0a853a25382538053a672a372607253103210a8b78073875372a03170315082305310321053b771a53172a051a1b0b3a071303120a0b5b0522150 box30328_7_gram264_run0_eq (box30328_7_gram264_run32_eq)

def box30328_7_gram264 : Tree 12 := .close 35 0x82b68273876286b086a072a0a853a25382538053a672a372607253103210a8b78073875372a03170315082305310321053b771a53172a051a1b0b3a071303120a0b5b0522150
private theorem box30328_7_gram264_checked : box30328_7_gram264.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram263_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram264_run (by decide +kernel)

private def box30328_7_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram263_right.bind (run row30328Orientation.signs 32 0x80738762805287b082b672638253805286a032a063b882b6a3726372605265b086a032a06520a0b5a8538253a672a372b0526052a051a8b065b0a1b0b2a072a0823065203210a8b7a0b580738753b0526052a05165b03170531053b771a5a1b0b3a0b2a031707130a0b571a5b0733172b0526052a051a1b0b3a0b2a072a032a021507130))).map Grid.toRows)
private def box30328_7_gram265_run0 : Option (Grid 12) := box30328_7_gram265_run0Rows.map Grid.ofRows
private theorem box30328_7_gram265_run0_eq : (box30328_7_gram263_right.bind (run row30328Orientation.signs 32 0x80738762805287b082b672638253805286a032a063b882b6a3726372605265b086a032a06520a0b5a8538253a672a372b0526052a051a8b065b0a1b0b2a072a0823065203210a8b7a0b580738753b0526052a05165b03170531053b771a5a1b0b3a0b2a031707130a0b571a5b0733172b0526052a051a1b0b3a0b2a072a032a021507130)) = box30328_7_gram265_run0 := by decide +kernel

private def box30328_7_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram265_run0.bind (run row30328Orientation.signs 32 0x80738762805287b082b672638253805286a032a063b882b6a3726372605265b086a032a06520a0b5a8538253a672a372b0526052a051a8b065b0a1b0b2a072a082306520))).map Grid.toRows)
private def box30328_7_gram265_run32 : Option (Grid 12) := box30328_7_gram265_run32Rows.map Grid.ofRows
private theorem box30328_7_gram265_run32_eq : (box30328_7_gram265_run0.bind (run row30328Orientation.signs 32 0x80738762805287b082b672638253805286a032a063b882b6a3726372605265b086a032a06520a0b5a8538253a672a372b0526052a051a8b065b0a1b0b2a072a082306520)) = box30328_7_gram265_run32 := by decide +kernel

private def box30328_7_gram265_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram265_run32.bind (run row30328Orientation.signs 2 0x80738762))).map Grid.toRows)
private def box30328_7_gram265_run64 : Option (Grid 12) := box30328_7_gram265_run64Rows.map Grid.ofRows
private theorem box30328_7_gram265_run64_eq : (box30328_7_gram265_run32.bind (run row30328Orientation.signs 2 0x80738762)) = box30328_7_gram265_run64 := by decide +kernel

private theorem box30328_7_gram265_run : box30328_7_gram263_right.bind (run row30328Orientation.signs 66 0x80738762805287b082b672638253805286a032a063b882b6a3726372605265b086a032a06520a0b5a8538253a672a372b0526052a051a8b065b0a1b0b2a072a0823065203210a8b7a0b580738753b0526052a05165b03170531053b771a5a1b0b3a0b2a031707130a0b571a5b0733172b0526052a051a1b0b3a0b2a072a032a021507130) = box30328_7_gram265_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x80738762805287b082b672638253805286a032a063b882b6a3726372605265b086a032a06520a0b5a8538253a672a372b0526052a051a8b065b0a1b0b2a072a0823065203210a8b7a0b580738753b0526052a05165b03170531053b771a5a1b0b3a0b2a031707130a0b571a5b0733172b0526052a051a1b0b3a0b2a072a032a021507130 box30328_7_gram265_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x80738762805287b082b672638253805286a032a063b882b6a3726372605265b086a032a06520a0b5a8538253a672a372b0526052a051a8b065b0a1b0b2a072a082306520 box30328_7_gram265_run32_eq (box30328_7_gram265_run64_eq))

def box30328_7_gram265 : Tree 12 := .close 66 0x80738762805287b082b672638253805286a032a063b882b6a3726372605265b086a032a06520a0b5a8538253a672a372b0526052a051a8b065b0a1b0b2a072a0823065203210a8b7a0b580738753b0526052a05165b03170531053b771a5a1b0b3a0b2a031707130a0b571a5b0733172b0526052a051a1b0b3a0b2a072a032a021507130
private theorem box30328_7_gram265_checked : box30328_7_gram265.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram263_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram265_run (by decide +kernel)

def box30328_7_gram263 : Tree 12 := .split 93 0xa0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073b052a051a1b0b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a07130a0b5b073a3723172b052b3a0b2a072a032a0a0b571a5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a03270a0b5b05272a0b2a5b0a5ba75a07272a0 0 5 (146547105933030) box30328_7_gram264 box30328_7_gram265
private theorem box30328_7_gram263_checked : box30328_7_gram263.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram262_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram263_run box30328_7_gram263_left_eq box30328_7_gram263_right_eq box30328_7_gram264_checked box30328_7_gram265_checked

private def box30328_7_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram262_right.bind (run row30328Orientation.signs 11 0xb2a772a0a0b58073605265b765a7b3a7b0a787b5ba75))).map Grid.toRows)
private def box30328_7_gram266_run0 : Option (Grid 12) := box30328_7_gram266_run0Rows.map Grid.ofRows
private theorem box30328_7_gram266_run0_eq : (box30328_7_gram262_right.bind (run row30328Orientation.signs 11 0xb2a772a0a0b58073605265b765a7b3a7b0a787b5ba75)) = box30328_7_gram266_run0 := by decide +kernel

private theorem box30328_7_gram266_run : box30328_7_gram262_right.bind (run row30328Orientation.signs 11 0xb2a772a0a0b58073605265b765a7b3a7b0a787b5ba75) = box30328_7_gram266_run0 :=
  box30328_7_gram266_run0_eq

private def box30328_7_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram266_run0 0 0 0 5 (146547105933030) false).map Grid.toRows)
private def box30328_7_gram266_left : Option (Grid 12) := box30328_7_gram266_leftRows.map Grid.ofRows
private theorem box30328_7_gram266_left_eq : splitChild? row30328Orientation.signs box30328_7_gram266_run0 0 0 0 5 (146547105933030) false = box30328_7_gram266_left := by decide +kernel

private def box30328_7_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram266_run0 0 0 0 5 (146547105933030) true).map Grid.toRows)
private def box30328_7_gram266_right : Option (Grid 12) := box30328_7_gram266_rightRows.map Grid.ofRows
private theorem box30328_7_gram266_right_eq : splitChild? row30328Orientation.signs box30328_7_gram266_run0 0 0 0 5 (146547105933030) true = box30328_7_gram266_right := by decide +kernel

private def box30328_7_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram266_left.bind (run row30328Orientation.signs 32 0x6053536260526532321063b853b765838673637272a032a0b3703150b310531063b8a3b753b7a0b7a2b572b5b1a5b0733172b052a051a1b0b3a0b2a072a032a0a3b7a0b771a5b073a172b052b3a07130b21071a5b073a372a1723172b3a032a071a5a37272a032a0a1b7a0b7a372b05272a071203120b210a0b5b052327086502150))).map Grid.toRows)
private def box30328_7_gram267_run0 : Option (Grid 12) := box30328_7_gram267_run0Rows.map Grid.ofRows
private theorem box30328_7_gram267_run0_eq : (box30328_7_gram266_left.bind (run row30328Orientation.signs 32 0x6053536260526532321063b853b765838673637272a032a0b3703150b310531063b8a3b753b7a0b7a2b572b5b1a5b0733172b052a051a1b0b3a0b2a072a032a0a3b7a0b771a5b073a172b052b3a07130b21071a5b073a372a1723172b3a032a071a5a37272a032a0a1b7a0b7a372b05272a071203120b210a0b5b052327086502150)) = box30328_7_gram267_run0 := by decide +kernel

private def box30328_7_gram267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram267_run0.bind (run row30328Orientation.signs 32 0x6053536260526532321063b853b765838673637272a032a0b3703150b310531063b8a3b753b7a0b7a2b572b5b1a5b0733172b052a051a1b0b3a0b2a072a032a0a3b7))).map Grid.toRows)
private def box30328_7_gram267_run32 : Option (Grid 12) := box30328_7_gram267_run32Rows.map Grid.ofRows
private theorem box30328_7_gram267_run32_eq : (box30328_7_gram267_run0.bind (run row30328Orientation.signs 32 0x6053536260526532321063b853b765838673637272a032a0b3703150b310531063b8a3b753b7a0b7a2b572b5b1a5b0733172b052a051a1b0b3a0b2a072a032a0a3b7)) = box30328_7_gram267_run32 := by decide +kernel

private def box30328_7_gram267_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram267_run32.bind (run row30328Orientation.signs 1 0x6053))).map Grid.toRows)
private def box30328_7_gram267_run64 : Option (Grid 12) := box30328_7_gram267_run64Rows.map Grid.ofRows
private theorem box30328_7_gram267_run64_eq : (box30328_7_gram267_run32.bind (run row30328Orientation.signs 1 0x6053)) = box30328_7_gram267_run64 := by decide +kernel

private theorem box30328_7_gram267_run : box30328_7_gram266_left.bind (run row30328Orientation.signs 65 0x6053536260526532321063b853b765838673637272a032a0b3703150b310531063b8a3b753b7a0b7a2b572b5b1a5b0733172b052a051a1b0b3a0b2a072a032a0a3b7a0b771a5b073a172b052b3a07130b21071a5b073a372a1723172b3a032a071a5a37272a032a0a1b7a0b7a372b05272a071203120b210a0b5b052327086502150) = box30328_7_gram267_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x6053536260526532321063b853b765838673637272a032a0b3703150b310531063b8a3b753b7a0b7a2b572b5b1a5b0733172b052a051a1b0b3a0b2a072a032a0a3b7a0b771a5b073a172b052b3a07130b21071a5b073a372a1723172b3a032a071a5a37272a032a0a1b7a0b7a372b05272a071203120b210a0b5b052327086502150 box30328_7_gram267_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x6053536260526532321063b853b765838673637272a032a0b3703150b310531063b8a3b753b7a0b7a2b572b5b1a5b0733172b052a051a1b0b3a0b2a072a032a0a3b7 box30328_7_gram267_run32_eq (box30328_7_gram267_run64_eq))

def box30328_7_gram267 : Tree 12 := .close 65 0x6053536260526532321063b853b765838673637272a032a0b3703150b310531063b8a3b753b7a0b7a2b572b5b1a5b0733172b052a051a1b0b3a0b2a072a032a0a3b7a0b771a5b073a172b052b3a07130b21071a5b073a372a1723172b3a032a071a5a37272a032a0a1b7a0b7a372b05272a071203120b210a0b5b052327086502150
private theorem box30328_7_gram267_checked : box30328_7_gram267.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram266_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram267_run (by decide +kernel)

private def box30328_7_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram266_right.bind (run row30328Orientation.signs 32 0x70636052652063b865878675607387538730b310531063b853b7b1a58673b073a1723172b0528052b27172a032a082507130b31063b882b6a0b5b1a571a58673b073a372a1723172b052b271b3a072a032a0713063b8a0b571a58673a372a1723172b052b271b3a072a032a0713063b8a0b571a58673a372a1723172b052b2a072a032a08230713063b8a0b571a5b073a372a1723172b052b2a072a032a07130b376a0b571a5a372a1723172b052b2a072a032a07130312063b8b376a0b571a5b0a5a372a172b052b2a072a032a0867063707120a0b571a5b0a5a372a152b052605232702150))).map Grid.toRows)
private def box30328_7_gram268_run0 : Option (Grid 12) := box30328_7_gram268_run0Rows.map Grid.ofRows
private theorem box30328_7_gram268_run0_eq : (box30328_7_gram266_right.bind (run row30328Orientation.signs 32 0x70636052652063b865878675607387538730b310531063b853b7b1a58673b073a1723172b0528052b27172a032a082507130b31063b882b6a0b5b1a571a58673b073a372a1723172b052b271b3a072a032a0713063b8a0b571a58673a372a1723172b052b271b3a072a032a0713063b8a0b571a58673a372a1723172b052b2a072a032a08230713063b8a0b571a5b073a372a1723172b052b2a072a032a07130b376a0b571a5a372a1723172b052b2a072a032a07130312063b8b376a0b571a5b0a5a372a172b052b2a072a032a0867063707120a0b571a5b0a5a372a152b052605232702150)) = box30328_7_gram268_run0 := by decide +kernel

private def box30328_7_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram268_run0.bind (run row30328Orientation.signs 32 0x70636052652063b865878675607387538730b310531063b853b7b1a58673b073a1723172b0528052b27172a032a082507130b31063b882b6a0b5b1a571a58673b073a372a1723172b052b271b3a072a032a0713063b8a0b571a58673a372a1723172b052b271b3a072a032a0713063b8a0b571a58673a372a1723172b052b2a072a032a08230713063b8a0b571a5b073a372a1723172b052b2a072a032a07130b376a0b571a5))).map Grid.toRows)
private def box30328_7_gram268_run32 : Option (Grid 12) := box30328_7_gram268_run32Rows.map Grid.ofRows
private theorem box30328_7_gram268_run32_eq : (box30328_7_gram268_run0.bind (run row30328Orientation.signs 32 0x70636052652063b865878675607387538730b310531063b853b7b1a58673b073a1723172b0528052b27172a032a082507130b31063b882b6a0b5b1a571a58673b073a372a1723172b052b271b3a072a032a0713063b8a0b571a58673a372a1723172b052b271b3a072a032a0713063b8a0b571a58673a372a1723172b052b2a072a032a08230713063b8a0b571a5b073a372a1723172b052b2a072a032a07130b376a0b571a5)) = box30328_7_gram268_run32 := by decide +kernel

private def box30328_7_gram268_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram268_run32.bind (run row30328Orientation.signs 32 0x70636052652063b865878675607387538730b310531063b853b7b1a58673b073a1723172b0528052b27172a032a082507130b31063b882b6a0b5b1a571a58673b073a372a1723172b052b271b3a072a032a0713063b8a0b571a58673a372a1723172b052b271))).map Grid.toRows)
private def box30328_7_gram268_run64 : Option (Grid 12) := box30328_7_gram268_run64Rows.map Grid.ofRows
private theorem box30328_7_gram268_run64_eq : (box30328_7_gram268_run32.bind (run row30328Orientation.signs 32 0x70636052652063b865878675607387538730b310531063b853b7b1a58673b073a1723172b0528052b27172a032a082507130b31063b882b6a0b5b1a571a58673b073a372a1723172b052b271b3a072a032a0713063b8a0b571a58673a372a1723172b052b271)) = box30328_7_gram268_run64 := by decide +kernel

private def box30328_7_gram268_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram268_run64.bind (run row30328Orientation.signs 19 0x70636052652063b865878675607387538730b310531063b853b7b1a58673b073a1723172b052))).map Grid.toRows)
private def box30328_7_gram268_run96 : Option (Grid 12) := box30328_7_gram268_run96Rows.map Grid.ofRows
private theorem box30328_7_gram268_run96_eq : (box30328_7_gram268_run64.bind (run row30328Orientation.signs 19 0x70636052652063b865878675607387538730b310531063b853b7b1a58673b073a1723172b052)) = box30328_7_gram268_run96 := by decide +kernel

private theorem box30328_7_gram268_run : box30328_7_gram266_right.bind (run row30328Orientation.signs 115 0x70636052652063b865878675607387538730b310531063b853b7b1a58673b073a1723172b0528052b27172a032a082507130b31063b882b6a0b5b1a571a58673b073a372a1723172b052b271b3a072a032a0713063b8a0b571a58673a372a1723172b052b271b3a072a032a0713063b8a0b571a58673a372a1723172b052b2a072a032a08230713063b8a0b571a5b073a372a1723172b052b2a072a032a07130b376a0b571a5a372a1723172b052b2a072a032a07130312063b8b376a0b571a5b0a5a372a172b052b2a072a032a0867063707120a0b571a5b0a5a372a152b052605232702150) = box30328_7_gram268_run96 :=
  run_from_eq row30328Orientation.signs 32 83 0x70636052652063b865878675607387538730b310531063b853b7b1a58673b073a1723172b0528052b27172a032a082507130b31063b882b6a0b5b1a571a58673b073a372a1723172b052b271b3a072a032a0713063b8a0b571a58673a372a1723172b052b271b3a072a032a0713063b8a0b571a58673a372a1723172b052b2a072a032a08230713063b8a0b571a5b073a372a1723172b052b2a072a032a07130b376a0b571a5a372a1723172b052b2a072a032a07130312063b8b376a0b571a5b0a5a372a172b052b2a072a032a0867063707120a0b571a5b0a5a372a152b052605232702150 box30328_7_gram268_run0_eq (run_from_eq row30328Orientation.signs 32 51 0x70636052652063b865878675607387538730b310531063b853b7b1a58673b073a1723172b0528052b27172a032a082507130b31063b882b6a0b5b1a571a58673b073a372a1723172b052b271b3a072a032a0713063b8a0b571a58673a372a1723172b052b271b3a072a032a0713063b8a0b571a58673a372a1723172b052b2a072a032a08230713063b8a0b571a5b073a372a1723172b052b2a072a032a07130b376a0b571a5 box30328_7_gram268_run32_eq (run_from_eq row30328Orientation.signs 32 19 0x70636052652063b865878675607387538730b310531063b853b7b1a58673b073a1723172b0528052b27172a032a082507130b31063b882b6a0b5b1a571a58673b073a372a1723172b052b271b3a072a032a0713063b8a0b571a58673a372a1723172b052b271 box30328_7_gram268_run64_eq (box30328_7_gram268_run96_eq)))

def box30328_7_gram268 : Tree 12 := .close 115 0x70636052652063b865878675607387538730b310531063b853b7b1a58673b073a1723172b0528052b27172a032a082507130b31063b882b6a0b5b1a571a58673b073a372a1723172b052b271b3a072a032a0713063b8a0b571a58673a372a1723172b052b271b3a072a032a0713063b8a0b571a58673a372a1723172b052b2a072a032a08230713063b8a0b571a5b073a372a1723172b052b2a072a032a07130b376a0b571a5a372a1723172b052b2a072a032a07130312063b8b376a0b571a5b0a5a372a172b052b2a072a032a0867063707120a0b571a5b0a5a372a152b052605232702150
private theorem box30328_7_gram268_checked : box30328_7_gram268.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram266_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram268_run (by decide +kernel)

def box30328_7_gram266 : Tree 12 := .split 11 0xb2a772a0a0b58073605265b765a7b3a7b0a787b5ba75 0 5 (146547105933030) box30328_7_gram267 box30328_7_gram268
private theorem box30328_7_gram266_checked : box30328_7_gram266.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram262_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram266_run box30328_7_gram266_left_eq box30328_7_gram266_right_eq box30328_7_gram267_checked box30328_7_gram268_checked

def box30328_7_gram262 : Tree 12 := .split 4 0x6372a072327072a0 5 7 (-137600055727039) box30328_7_gram263 box30328_7_gram266
private theorem box30328_7_gram262_checked : box30328_7_gram262.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram261_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram262_run box30328_7_gram262_left_eq box30328_7_gram262_right_eq box30328_7_gram263_checked box30328_7_gram266_checked

private def box30328_7_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram261_right.bind (run row30328Orientation.signs 32 0x71a5a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a1723172a07272a032a07130a3723172a07272a0a0723270712072a0a07272a06372a07272a0a120a073807332707230))).map Grid.toRows)
private def box30328_7_gram269_run0 : Option (Grid 12) := box30328_7_gram269_run0Rows.map Grid.ofRows
private theorem box30328_7_gram269_run0_eq : (box30328_7_gram261_right.bind (run row30328Orientation.signs 32 0x71a5a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a1723172a07272a032a07130a3723172a07272a0a0723270712072a0a07272a06372a07272a0a120a073807332707230)) = box30328_7_gram269_run0 := by decide +kernel

private def box30328_7_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram269_run0.bind (run row30328Orientation.signs 23 0x71a5a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a1723172a07272a032a0713071a5))).map Grid.toRows)
private def box30328_7_gram269_run32 : Option (Grid 12) := box30328_7_gram269_run32Rows.map Grid.ofRows
private theorem box30328_7_gram269_run32_eq : (box30328_7_gram269_run0.bind (run row30328Orientation.signs 23 0x71a5a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a1723172a07272a032a0713071a5)) = box30328_7_gram269_run32 := by decide +kernel

private theorem box30328_7_gram269_run : box30328_7_gram261_right.bind (run row30328Orientation.signs 55 0x71a5a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a1723172a07272a032a07130a3723172a07272a0a0723270712072a0a07272a06372a07272a0a120a073807332707230) = box30328_7_gram269_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x71a5a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a1723172a07272a032a07130a3723172a07272a0a0723270712072a0a07272a06372a07272a0a120a073807332707230 box30328_7_gram269_run0_eq (box30328_7_gram269_run32_eq)

private def box30328_7_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram269_run32 0 0 5 7 (-137600055727039) false).map Grid.toRows)
private def box30328_7_gram269_left : Option (Grid 12) := box30328_7_gram269_leftRows.map Grid.ofRows
private theorem box30328_7_gram269_left_eq : splitChild? row30328Orientation.signs box30328_7_gram269_run32 0 0 5 7 (-137600055727039) false = box30328_7_gram269_left := by decide +kernel

private def box30328_7_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram269_run32 0 0 5 7 (-137600055727039) true).map Grid.toRows)
private def box30328_7_gram269_right : Option (Grid 12) := box30328_7_gram269_rightRows.map Grid.ofRows
private theorem box30328_7_gram269_right_eq : splitChild? row30328Orientation.signs box30328_7_gram269_run32 0 0 5 7 (-137600055727039) true = box30328_7_gram269_right := by decide +kernel

private def box30328_7_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram269_left.bind (run row30328Orientation.signs 32 0x3076768563858675658370836073538280528732653287b063a032a08730531063b853b782b680b6a0b58253a3723172b05286a065a0b3a0b2a072a032a082508230a8b753b7a0b571a58073b3a2a672a172b0526052a8b087b0b2a072a032a0b2a7b0a7a0b571a5b0a5ba756572a372b052b27172a071305310))).map Grid.toRows)
private def box30328_7_gram270_run0 : Option (Grid 12) := box30328_7_gram270_run0Rows.map Grid.ofRows
private theorem box30328_7_gram270_run0_eq : (box30328_7_gram269_left.bind (run row30328Orientation.signs 32 0x3076768563858675658370836073538280528732653287b063a032a08730531063b853b782b680b6a0b58253a3723172b05286a065a0b3a0b2a072a032a082508230a8b753b7a0b571a58073b3a2a672a172b0526052a8b087b0b2a072a032a0b2a7b0a7a0b571a5b0a5ba756572a372b052b27172a071305310)) = box30328_7_gram270_run0 := by decide +kernel

private def box30328_7_gram270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram270_run0.bind (run row30328Orientation.signs 29 0x3076768563858675658370836073538280528732653287b063a032a08730531063b853b782b680b6a0b58253a3723172b05286a065a0b3a0b2a0))).map Grid.toRows)
private def box30328_7_gram270_run32 : Option (Grid 12) := box30328_7_gram270_run32Rows.map Grid.ofRows
private theorem box30328_7_gram270_run32_eq : (box30328_7_gram270_run0.bind (run row30328Orientation.signs 29 0x3076768563858675658370836073538280528732653287b063a032a08730531063b853b782b680b6a0b58253a3723172b05286a065a0b3a0b2a0)) = box30328_7_gram270_run32 := by decide +kernel

private theorem box30328_7_gram270_run : box30328_7_gram269_left.bind (run row30328Orientation.signs 61 0x3076768563858675658370836073538280528732653287b063a032a08730531063b853b782b680b6a0b58253a3723172b05286a065a0b3a0b2a072a032a082508230a8b753b7a0b571a58073b3a2a672a172b0526052a8b087b0b2a072a032a0b2a7b0a7a0b571a5b0a5ba756572a372b052b27172a071305310) = box30328_7_gram270_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x3076768563858675658370836073538280528732653287b063a032a08730531063b853b782b680b6a0b58253a3723172b05286a065a0b3a0b2a072a032a082508230a8b753b7a0b571a58073b3a2a672a172b0526052a8b087b0b2a072a032a0b2a7b0a7a0b571a5b0a5ba756572a372b052b27172a071305310 box30328_7_gram270_run0_eq (box30328_7_gram270_run32_eq)

def box30328_7_gram270 : Tree 12 := .close 61 0x3076768563858675658370836073538280528732653287b063a032a08730531063b853b782b680b6a0b58253a3723172b05286a065a0b3a0b2a072a032a082508230a8b753b7a0b571a58073b3a2a672a172b0526052a8b087b0b2a072a032a0b2a7b0a7a0b571a5b0a5ba756572a372b052b27172a071305310
private theorem box30328_7_gram270_checked : box30328_7_gram270.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram269_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram270_run (by decide +kernel)

private def box30328_7_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram269_right.bind (run row30328Orientation.signs 32 0x763063b8b3a56073865386a06370531063b8a3b753b7b3a53172a8b086a0531071a58073a672a1723172b0526052a8b0b2a0a8b765a7b3a787b571a5b0a5ba756572a172b052b2717130))).map Grid.toRows)
private def box30328_7_gram271_run0 : Option (Grid 12) := box30328_7_gram271_run0Rows.map Grid.ofRows
private theorem box30328_7_gram271_run0_eq : (box30328_7_gram269_right.bind (run row30328Orientation.signs 32 0x763063b8b3a56073865386a06370531063b8a3b753b7b3a53172a8b086a0531071a58073a672a1723172b0526052a8b0b2a0a8b765a7b3a787b571a5b0a5ba756572a172b052b2717130)) = box30328_7_gram271_run0 := by decide +kernel

private def box30328_7_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram271_run0.bind (run row30328Orientation.signs 5 0x763063b8b3a560738653))).map Grid.toRows)
private def box30328_7_gram271_run32 : Option (Grid 12) := box30328_7_gram271_run32Rows.map Grid.ofRows
private theorem box30328_7_gram271_run32_eq : (box30328_7_gram271_run0.bind (run row30328Orientation.signs 5 0x763063b8b3a560738653)) = box30328_7_gram271_run32 := by decide +kernel

private theorem box30328_7_gram271_run : box30328_7_gram269_right.bind (run row30328Orientation.signs 37 0x763063b8b3a56073865386a06370531063b8a3b753b7b3a53172a8b086a0531071a58073a672a1723172b0526052a8b0b2a0a8b765a7b3a787b571a5b0a5ba756572a172b052b2717130) = box30328_7_gram271_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x763063b8b3a56073865386a06370531063b8a3b753b7b3a53172a8b086a0531071a58073a672a1723172b0526052a8b0b2a0a8b765a7b3a787b571a5b0a5ba756572a172b052b2717130 box30328_7_gram271_run0_eq (box30328_7_gram271_run32_eq)

def box30328_7_gram271 : Tree 12 := .close 37 0x763063b8b3a56073865386a06370531063b8a3b753b7b3a53172a8b086a0531071a58073a672a1723172b0526052a8b0b2a0a8b765a7b3a787b571a5b0a5ba756572a172b052b2717130
private theorem box30328_7_gram271_checked : box30328_7_gram271.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram269_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram271_run (by decide +kernel)

def box30328_7_gram269 : Tree 12 := .split 55 0x71a5a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a1723172a07272a032a07130a3723172a07272a0a0723270712072a0a07272a06372a07272a0a120a073807332707230 5 7 (-137600055727039) box30328_7_gram270 box30328_7_gram271
private theorem box30328_7_gram269_checked : box30328_7_gram269.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram261_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram269_run box30328_7_gram269_left_eq box30328_7_gram269_right_eq box30328_7_gram270_checked box30328_7_gram271_checked

def box30328_7_gram261 : Tree 12 := .split 2 0xa0522150 0 7 (134803401766387) box30328_7_gram262 box30328_7_gram269
theorem box30328_7_gram261_checked : box30328_7_gram261.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram249_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram261_run box30328_7_gram261_left_eq box30328_7_gram261_right_eq box30328_7_gram262_checked box30328_7_gram269_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
