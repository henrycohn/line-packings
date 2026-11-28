module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box10.Bounds

/-! # Gram checks for row 30664 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30664_10_gram1_run : box30664_10_gram0_left.bind (run row30664Orientation.signs 0 0x0) = box30664_10_gram0_left :=
  run_from_zero row30664Orientation.signs 0 box30664_10_gram0_left

private def box30664_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram0_left 0 0 9 11 (-135275485099232) false).map Grid.toRows)
private def box30664_10_gram1_left : Option (Grid 12) := box30664_10_gram1_leftRows.map Grid.ofRows
private theorem box30664_10_gram1_left_eq : splitChild? row30664Orientation.signs box30664_10_gram0_left 0 0 9 11 (-135275485099232) false = box30664_10_gram1_left := by decide +kernel

private def box30664_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram0_left 0 0 9 11 (-135275485099232) true).map Grid.toRows)
private def box30664_10_gram1_right : Option (Grid 12) := box30664_10_gram1_rightRows.map Grid.ofRows
private theorem box30664_10_gram1_right_eq : splitChild? row30664Orientation.signs box30664_10_gram0_left 0 0 9 11 (-135275485099232) true = box30664_10_gram1_right := by decide +kernel

private def box30664_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram1_left.bind (run row30664Orientation.signs 1 0x98b6))).map Grid.toRows)
private def box30664_10_gram2_run0 : Option (Grid 12) := box30664_10_gram2_run0Rows.map Grid.ofRows
private theorem box30664_10_gram2_run0_eq : (box30664_10_gram1_left.bind (run row30664Orientation.signs 1 0x98b6)) = box30664_10_gram2_run0 := by decide +kernel

private theorem box30664_10_gram2_run : box30664_10_gram1_left.bind (run row30664Orientation.signs 1 0x98b6) = box30664_10_gram2_run0 :=
  box30664_10_gram2_run0_eq

private def box30664_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram2_run0 0 0 6 7 (73001715535639) false).map Grid.toRows)
private def box30664_10_gram2_left : Option (Grid 12) := box30664_10_gram2_leftRows.map Grid.ofRows
private theorem box30664_10_gram2_left_eq : splitChild? row30664Orientation.signs box30664_10_gram2_run0 0 0 6 7 (73001715535639) false = box30664_10_gram2_left := by decide +kernel

private def box30664_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram2_run0 0 0 6 7 (73001715535639) true).map Grid.toRows)
private def box30664_10_gram2_right : Option (Grid 12) := box30664_10_gram2_rightRows.map Grid.ofRows
private theorem box30664_10_gram2_right_eq : splitChild? row30664Orientation.signs box30664_10_gram2_run0 0 0 6 7 (73001715535639) true = box30664_10_gram2_right := by decide +kernel

private def box30664_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram2_left.bind (run row30664Orientation.signs 11 0xb27676b2b27676b2b27676b2b27676b2b27676b2b276))).map Grid.toRows)
private def box30664_10_gram3_run0 : Option (Grid 12) := box30664_10_gram3_run0Rows.map Grid.ofRows
private theorem box30664_10_gram3_run0_eq : (box30664_10_gram2_left.bind (run row30664Orientation.signs 11 0xb27676b2b27676b2b27676b2b27676b2b27676b2b276)) = box30664_10_gram3_run0 := by decide +kernel

private theorem box30664_10_gram3_run : box30664_10_gram2_left.bind (run row30664Orientation.signs 11 0xb27676b2b27676b2b27676b2b27676b2b27676b2b276) = box30664_10_gram3_run0 :=
  box30664_10_gram3_run0_eq

def box30664_10_gram3 : Tree 12 := .close 11 0xb27676b2b27676b2b27676b2b27676b2b27676b2b276
private theorem box30664_10_gram3_checked : box30664_10_gram3.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box30664_10_gram3_run (by decide +kernel)

private def box30664_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram2_right.bind (run row30664Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30664_10_gram4_run0 : Option (Grid 12) := box30664_10_gram4_run0Rows.map Grid.ofRows
private theorem box30664_10_gram4_run0_eq : (box30664_10_gram2_right.bind (run row30664Orientation.signs 1 0xb276)) = box30664_10_gram4_run0 := by decide +kernel

private theorem box30664_10_gram4_run : box30664_10_gram2_right.bind (run row30664Orientation.signs 1 0xb276) = box30664_10_gram4_run0 :=
  box30664_10_gram4_run0_eq

private def box30664_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram4_run0 0 0 9 11 (-172117735467403) false).map Grid.toRows)
private def box30664_10_gram4_left : Option (Grid 12) := box30664_10_gram4_leftRows.map Grid.ofRows
private theorem box30664_10_gram4_left_eq : splitChild? row30664Orientation.signs box30664_10_gram4_run0 0 0 9 11 (-172117735467403) false = box30664_10_gram4_left := by decide +kernel

private def box30664_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram4_run0 0 0 9 11 (-172117735467403) true).map Grid.toRows)
private def box30664_10_gram4_right : Option (Grid 12) := box30664_10_gram4_rightRows.map Grid.ofRows
private theorem box30664_10_gram4_right_eq : splitChild? row30664Orientation.signs box30664_10_gram4_run0 0 0 9 11 (-172117735467403) true = box30664_10_gram4_right := by decide +kernel

private def box30664_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram4_left.bind (run row30664Orientation.signs 2 0x97b6b596))).map Grid.toRows)
private def box30664_10_gram5_run0 : Option (Grid 12) := box30664_10_gram5_run0Rows.map Grid.ofRows
private theorem box30664_10_gram5_run0_eq : (box30664_10_gram4_left.bind (run row30664Orientation.signs 2 0x97b6b596)) = box30664_10_gram5_run0 := by decide +kernel

private theorem box30664_10_gram5_run : box30664_10_gram4_left.bind (run row30664Orientation.signs 2 0x97b6b596) = box30664_10_gram5_run0 :=
  box30664_10_gram5_run0_eq

private def box30664_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram5_run0 0 0 6 7 (95661427252294) false).map Grid.toRows)
private def box30664_10_gram5_left : Option (Grid 12) := box30664_10_gram5_leftRows.map Grid.ofRows
private theorem box30664_10_gram5_left_eq : splitChild? row30664Orientation.signs box30664_10_gram5_run0 0 0 6 7 (95661427252294) false = box30664_10_gram5_left := by decide +kernel

private def box30664_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram5_run0 0 0 6 7 (95661427252294) true).map Grid.toRows)
private def box30664_10_gram5_right : Option (Grid 12) := box30664_10_gram5_rightRows.map Grid.ofRows
private theorem box30664_10_gram5_right_eq : splitChild? row30664Orientation.signs box30664_10_gram5_run0 0 0 6 7 (95661427252294) true = box30664_10_gram5_right := by decide +kernel

private def box30664_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram5_left.bind (run row30664Orientation.signs 4 0x529797b675b67596))).map Grid.toRows)
private def box30664_10_gram6_run0 : Option (Grid 12) := box30664_10_gram6_run0Rows.map Grid.ofRows
private theorem box30664_10_gram6_run0_eq : (box30664_10_gram5_left.bind (run row30664Orientation.signs 4 0x529797b675b67596)) = box30664_10_gram6_run0 := by decide +kernel

private theorem box30664_10_gram6_run : box30664_10_gram5_left.bind (run row30664Orientation.signs 4 0x529797b675b67596) = box30664_10_gram6_run0 :=
  box30664_10_gram6_run0_eq

private def box30664_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram6_run0 0 0 9 11 (-190538860651488) false).map Grid.toRows)
private def box30664_10_gram6_left : Option (Grid 12) := box30664_10_gram6_leftRows.map Grid.ofRows
private theorem box30664_10_gram6_left_eq : splitChild? row30664Orientation.signs box30664_10_gram6_run0 0 0 9 11 (-190538860651488) false = box30664_10_gram6_left := by decide +kernel

private def box30664_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram6_run0 0 0 9 11 (-190538860651488) true).map Grid.toRows)
private def box30664_10_gram6_right : Option (Grid 12) := box30664_10_gram6_rightRows.map Grid.ofRows
private theorem box30664_10_gram6_right_eq : splitChild? row30664Orientation.signs box30664_10_gram6_run0 0 0 9 11 (-190538860651488) true = box30664_10_gram6_right := by decide +kernel

private def box30664_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram6_left.bind (run row30664Orientation.signs 11 0x98b5987686a5a86363a9a6b586a5a6b9b3a997b6b596))).map Grid.toRows)
private def box30664_10_gram7_run0 : Option (Grid 12) := box30664_10_gram7_run0Rows.map Grid.ofRows
private theorem box30664_10_gram7_run0_eq : (box30664_10_gram6_left.bind (run row30664Orientation.signs 11 0x98b5987686a5a86363a9a6b586a5a6b9b3a997b6b596)) = box30664_10_gram7_run0 := by decide +kernel

private theorem box30664_10_gram7_run : box30664_10_gram6_left.bind (run row30664Orientation.signs 11 0x98b5987686a5a86363a9a6b586a5a6b9b3a997b6b596) = box30664_10_gram7_run0 :=
  box30664_10_gram7_run0_eq

private def box30664_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram7_run0 0 0 6 7 (84331571393966) false).map Grid.toRows)
private def box30664_10_gram7_left : Option (Grid 12) := box30664_10_gram7_leftRows.map Grid.ofRows
private theorem box30664_10_gram7_left_eq : splitChild? row30664Orientation.signs box30664_10_gram7_run0 0 0 6 7 (84331571393966) false = box30664_10_gram7_left := by decide +kernel

private def box30664_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram7_run0 0 0 6 7 (84331571393966) true).map Grid.toRows)
private def box30664_10_gram7_right : Option (Grid 12) := box30664_10_gram7_rightRows.map Grid.ofRows
private theorem box30664_10_gram7_right_eq : splitChild? row30664Orientation.signs box30664_10_gram7_run0 0 0 6 7 (84331571393966) true = box30664_10_gram7_right := by decide +kernel

private def box30664_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram7_left.bind (run row30664Orientation.signs 2 0x8695b276))).map Grid.toRows)
private def box30664_10_gram8_run0 : Option (Grid 12) := box30664_10_gram8_run0Rows.map Grid.ofRows
private theorem box30664_10_gram8_run0_eq : (box30664_10_gram7_left.bind (run row30664Orientation.signs 2 0x8695b276)) = box30664_10_gram8_run0 := by decide +kernel

private theorem box30664_10_gram8_run : box30664_10_gram7_left.bind (run row30664Orientation.signs 2 0x8695b276) = box30664_10_gram8_run0 :=
  box30664_10_gram8_run0_eq

private def box30664_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram8_run0 0 0 9 11 (-199749423243531) false).map Grid.toRows)
private def box30664_10_gram8_left : Option (Grid 12) := box30664_10_gram8_leftRows.map Grid.ofRows
private theorem box30664_10_gram8_left_eq : splitChild? row30664Orientation.signs box30664_10_gram8_run0 0 0 9 11 (-199749423243531) false = box30664_10_gram8_left := by decide +kernel

private def box30664_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram8_run0 0 0 9 11 (-199749423243531) true).map Grid.toRows)
private def box30664_10_gram8_right : Option (Grid 12) := box30664_10_gram8_rightRows.map Grid.ofRows
private theorem box30664_10_gram8_right_eq : splitChild? row30664Orientation.signs box30664_10_gram8_run0 0 0 9 11 (-199749423243531) true = box30664_10_gram8_right := by decide +kernel

private def box30664_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram8_left.bind (run row30664Orientation.signs 32 0x7321713021303120321032b73197218797b673b6738681b586a58695829571a4a7b376b370b3b8739873b173a863a763b152b05250412130312063b782b732b731972197409773b67386b8a586a582a5a165b1736173a86354a2a5927092312063b773b632b67386a2b586a571942194a863a6b9a5b963b9b3a9429797b692b652b6b596))).map Grid.toRows)
private def box30664_10_gram9_run0 : Option (Grid 12) := box30664_10_gram9_run0Rows.map Grid.ofRows
private theorem box30664_10_gram9_run0_eq : (box30664_10_gram8_left.bind (run row30664Orientation.signs 32 0x7321713021303120321032b73197218797b673b6738681b586a58695829571a4a7b376b370b3b8739873b173a863a763b152b05250412130312063b782b732b731972197409773b67386b8a586a582a5a165b1736173a86354a2a5927092312063b773b632b67386a2b586a571942194a863a6b9a5b963b9b3a9429797b692b652b6b596)) = box30664_10_gram9_run0 := by decide +kernel

private def box30664_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram9_run0.bind (run row30664Orientation.signs 32 0x7321713021303120321032b73197218797b673b6738681b586a58695829571a4a7b376b370b3b8739873b173a863a763b152b05250412130312063b782b732b731972197))).map Grid.toRows)
private def box30664_10_gram9_run32 : Option (Grid 12) := box30664_10_gram9_run32Rows.map Grid.ofRows
private theorem box30664_10_gram9_run32_eq : (box30664_10_gram9_run0.bind (run row30664Orientation.signs 32 0x7321713021303120321032b73197218797b673b6738681b586a58695829571a4a7b376b370b3b8739873b173a863a763b152b05250412130312063b782b732b731972197)) = box30664_10_gram9_run32 := by decide +kernel

private def box30664_10_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram9_run32.bind (run row30664Orientation.signs 2 0x73217130))).map Grid.toRows)
private def box30664_10_gram9_run64 : Option (Grid 12) := box30664_10_gram9_run64Rows.map Grid.ofRows
private theorem box30664_10_gram9_run64_eq : (box30664_10_gram9_run32.bind (run row30664Orientation.signs 2 0x73217130)) = box30664_10_gram9_run64 := by decide +kernel

private theorem box30664_10_gram9_run : box30664_10_gram8_left.bind (run row30664Orientation.signs 66 0x7321713021303120321032b73197218797b673b6738681b586a58695829571a4a7b376b370b3b8739873b173a863a763b152b05250412130312063b782b732b731972197409773b67386b8a586a582a5a165b1736173a86354a2a5927092312063b773b632b67386a2b586a571942194a863a6b9a5b963b9b3a9429797b692b652b6b596) = box30664_10_gram9_run64 :=
  run_from_eq row30664Orientation.signs 32 34 0x7321713021303120321032b73197218797b673b6738681b586a58695829571a4a7b376b370b3b8739873b173a863a763b152b05250412130312063b782b732b731972197409773b67386b8a586a582a5a165b1736173a86354a2a5927092312063b773b632b67386a2b586a571942194a863a6b9a5b963b9b3a9429797b692b652b6b596 box30664_10_gram9_run0_eq (run_from_eq row30664Orientation.signs 32 2 0x7321713021303120321032b73197218797b673b6738681b586a58695829571a4a7b376b370b3b8739873b173a863a763b152b05250412130312063b782b732b731972197 box30664_10_gram9_run32_eq (box30664_10_gram9_run64_eq))

def box30664_10_gram9 : Tree 12 := .close 66 0x7321713021303120321032b73197218797b673b6738681b586a58695829571a4a7b376b370b3b8739873b173a863a763b152b05250412130312063b782b732b731972197409773b67386b8a586a582a5a165b1736173a86354a2a5927092312063b773b632b67386a2b586a571942194a863a6b9a5b963b9b3a9429797b692b652b6b596
private theorem box30664_10_gram9_checked : box30664_10_gram9.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box30664_10_gram9_run (by decide +kernel)

private def box30664_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram8_right.bind (run row30664Orientation.signs 21 0x63b7b38773b67386b8a586a5869576b39873a86363b773b6738686a5a863a6b9a5b963b9b3a997b6b596))).map Grid.toRows)
private def box30664_10_gram10_run0 : Option (Grid 12) := box30664_10_gram10_run0Rows.map Grid.ofRows
private theorem box30664_10_gram10_run0_eq : (box30664_10_gram8_right.bind (run row30664Orientation.signs 21 0x63b7b38773b67386b8a586a5869576b39873a86363b773b6738686a5a863a6b9a5b963b9b3a997b6b596)) = box30664_10_gram10_run0 := by decide +kernel

private theorem box30664_10_gram10_run : box30664_10_gram8_right.bind (run row30664Orientation.signs 21 0x63b7b38773b67386b8a586a5869576b39873a86363b773b6738686a5a863a6b9a5b963b9b3a997b6b596) = box30664_10_gram10_run0 :=
  box30664_10_gram10_run0_eq

def box30664_10_gram10 : Tree 12 := .close 21 0x63b7b38773b67386b8a586a5869576b39873a86363b773b6738686a5a863a6b9a5b963b9b3a997b6b596
private theorem box30664_10_gram10_checked : box30664_10_gram10.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box30664_10_gram10_run (by decide +kernel)

def box30664_10_gram8 : Tree 12 := .split 2 0x8695b276 9 11 (-199749423243531) box30664_10_gram9 box30664_10_gram10
private theorem box30664_10_gram8_checked : box30664_10_gram8.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box30664_10_gram8_run box30664_10_gram8_left_eq box30664_10_gram8_right_eq box30664_10_gram9_checked box30664_10_gram10_checked

private theorem box30664_10_gram11_run : box30664_10_gram7_right.bind (run row30664Orientation.signs 0 0x0) = box30664_10_gram7_right :=
  run_from_zero row30664Orientation.signs 0 box30664_10_gram7_right

private def box30664_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram7_right 0 0 9 11 (-199749423243531) false).map Grid.toRows)
private def box30664_10_gram11_left : Option (Grid 12) := box30664_10_gram11_leftRows.map Grid.ofRows
private theorem box30664_10_gram11_left_eq : splitChild? row30664Orientation.signs box30664_10_gram7_right 0 0 9 11 (-199749423243531) false = box30664_10_gram11_left := by decide +kernel

private def box30664_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram7_right 0 0 9 11 (-199749423243531) true).map Grid.toRows)
private def box30664_10_gram11_right : Option (Grid 12) := box30664_10_gram11_rightRows.map Grid.ofRows
private theorem box30664_10_gram11_right_eq : splitChild? row30664Orientation.signs box30664_10_gram7_right 0 0 9 11 (-199749423243531) true = box30664_10_gram11_right := by decide +kernel

private def box30664_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram11_left.bind (run row30664Orientation.signs 22 0x73b6738686a576b3a5938673a86353b863b773b67386b87686a5a863a6b9a5b963b9b3a953b6b596869598b3))).map Grid.toRows)
private def box30664_10_gram12_run0 : Option (Grid 12) := box30664_10_gram12_run0Rows.map Grid.ofRows
private theorem box30664_10_gram12_run0_eq : (box30664_10_gram11_left.bind (run row30664Orientation.signs 22 0x73b6738686a576b3a5938673a86353b863b773b67386b87686a5a863a6b9a5b963b9b3a953b6b596869598b3)) = box30664_10_gram12_run0 := by decide +kernel

private theorem box30664_10_gram12_run : box30664_10_gram11_left.bind (run row30664Orientation.signs 22 0x73b6738686a576b3a5938673a86353b863b773b67386b87686a5a863a6b9a5b963b9b3a953b6b596869598b3) = box30664_10_gram12_run0 :=
  box30664_10_gram12_run0_eq

def box30664_10_gram12 : Tree 12 := .close 22 0x73b6738686a576b3a5938673a86353b863b773b67386b87686a5a863a6b9a5b963b9b3a953b6b596869598b3
private theorem box30664_10_gram12_checked : box30664_10_gram12.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box30664_10_gram12_run (by decide +kernel)

private def box30664_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram11_right.bind (run row30664Orientation.signs 14 0x73b6738686a576b3a86363b773b6738686a5a863a6b9a5b963b9b3a9))).map Grid.toRows)
private def box30664_10_gram13_run0 : Option (Grid 12) := box30664_10_gram13_run0Rows.map Grid.ofRows
private theorem box30664_10_gram13_run0_eq : (box30664_10_gram11_right.bind (run row30664Orientation.signs 14 0x73b6738686a576b3a86363b773b6738686a5a863a6b9a5b963b9b3a9)) = box30664_10_gram13_run0 := by decide +kernel

private theorem box30664_10_gram13_run : box30664_10_gram11_right.bind (run row30664Orientation.signs 14 0x73b6738686a576b3a86363b773b6738686a5a863a6b9a5b963b9b3a9) = box30664_10_gram13_run0 :=
  box30664_10_gram13_run0_eq

def box30664_10_gram13 : Tree 12 := .close 14 0x73b6738686a576b3a86363b773b6738686a5a863a6b9a5b963b9b3a9
private theorem box30664_10_gram13_checked : box30664_10_gram13.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box30664_10_gram13_run (by decide +kernel)

def box30664_10_gram11 : Tree 12 := .split 0 0x0 9 11 (-199749423243531) box30664_10_gram12 box30664_10_gram13
private theorem box30664_10_gram11_checked : box30664_10_gram11.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box30664_10_gram11_run box30664_10_gram11_left_eq box30664_10_gram11_right_eq box30664_10_gram12_checked box30664_10_gram13_checked

def box30664_10_gram7 : Tree 12 := .split 11 0x98b5987686a5a86363a9a6b586a5a6b9b3a997b6b596 6 7 (84331571393966) box30664_10_gram8 box30664_10_gram11
private theorem box30664_10_gram7_checked : box30664_10_gram7.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box30664_10_gram7_run box30664_10_gram7_left_eq box30664_10_gram7_right_eq box30664_10_gram8_checked box30664_10_gram11_checked

private def box30664_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram6_right.bind (run row30664Orientation.signs 4 0xa6b9b3a998b6b596))).map Grid.toRows)
private def box30664_10_gram14_run0 : Option (Grid 12) := box30664_10_gram14_run0Rows.map Grid.ofRows
private theorem box30664_10_gram14_run0_eq : (box30664_10_gram6_right.bind (run row30664Orientation.signs 4 0xa6b9b3a998b6b596)) = box30664_10_gram14_run0 := by decide +kernel

private theorem box30664_10_gram14_run : box30664_10_gram6_right.bind (run row30664Orientation.signs 4 0xa6b9b3a998b6b596) = box30664_10_gram14_run0 :=
  box30664_10_gram14_run0_eq

private def box30664_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram14_run0 0 0 6 7 (84331571393966) false).map Grid.toRows)
private def box30664_10_gram14_left : Option (Grid 12) := box30664_10_gram14_leftRows.map Grid.ofRows
private theorem box30664_10_gram14_left_eq : splitChild? row30664Orientation.signs box30664_10_gram14_run0 0 0 6 7 (84331571393966) false = box30664_10_gram14_left := by decide +kernel

private def box30664_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram14_run0 0 0 6 7 (84331571393966) true).map Grid.toRows)
private def box30664_10_gram14_right : Option (Grid 12) := box30664_10_gram14_rightRows.map Grid.ofRows
private theorem box30664_10_gram14_right_eq : splitChild? row30664Orientation.signs box30664_10_gram14_run0 0 0 6 7 (84331571393966) true = box30664_10_gram14_right := by decide +kernel

private def box30664_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram14_left.bind (run row30664Orientation.signs 14 0x987373b6738663a9a6b594bab49694ba64b7b497649797b673b6b276))).map Grid.toRows)
private def box30664_10_gram15_run0 : Option (Grid 12) := box30664_10_gram15_run0Rows.map Grid.ofRows
private theorem box30664_10_gram15_run0_eq : (box30664_10_gram14_left.bind (run row30664Orientation.signs 14 0x987373b6738663a9a6b594bab49694ba64b7b497649797b673b6b276)) = box30664_10_gram15_run0 := by decide +kernel

private theorem box30664_10_gram15_run : box30664_10_gram14_left.bind (run row30664Orientation.signs 14 0x987373b6738663a9a6b594bab49694ba64b7b497649797b673b6b276) = box30664_10_gram15_run0 :=
  box30664_10_gram15_run0_eq

private def box30664_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram15_run0 0 0 9 11 (-181328298059446) false).map Grid.toRows)
private def box30664_10_gram15_left : Option (Grid 12) := box30664_10_gram15_leftRows.map Grid.ofRows
private theorem box30664_10_gram15_left_eq : splitChild? row30664Orientation.signs box30664_10_gram15_run0 0 0 9 11 (-181328298059446) false = box30664_10_gram15_left := by decide +kernel

private def box30664_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram15_run0 0 0 9 11 (-181328298059446) true).map Grid.toRows)
private def box30664_10_gram15_right : Option (Grid 12) := box30664_10_gram15_rightRows.map Grid.ofRows
private theorem box30664_10_gram15_right_eq : splitChild? row30664Orientation.signs box30664_10_gram15_run0 0 0 9 11 (-181328298059446) true = box30664_10_gram15_right := by decide +kernel

private def box30664_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram15_left.bind (run row30664Orientation.signs 32 0x82438472437284324391425121303120321082b732b743973197219773b67386b8a586a5869582957194a8635492a6b9a5b963b9b3a9429797b692b652b6b596))).map Grid.toRows)
private def box30664_10_gram16_run0 : Option (Grid 12) := box30664_10_gram16_run0Rows.map Grid.ofRows
private theorem box30664_10_gram16_run0_eq : (box30664_10_gram15_left.bind (run row30664Orientation.signs 32 0x82438472437284324391425121303120321082b732b743973197219773b67386b8a586a5869582957194a8635492a6b9a5b963b9b3a9429797b692b652b6b596)) = box30664_10_gram16_run0 := by decide +kernel

private theorem box30664_10_gram16_run : box30664_10_gram15_left.bind (run row30664Orientation.signs 32 0x82438472437284324391425121303120321082b732b743973197219773b67386b8a586a5869582957194a8635492a6b9a5b963b9b3a9429797b692b652b6b596) = box30664_10_gram16_run0 :=
  box30664_10_gram16_run0_eq

def box30664_10_gram16 : Tree 12 := .close 32 0x82438472437284324391425121303120321082b732b743973197219773b67386b8a586a5869582957194a8635492a6b9a5b963b9b3a9429797b692b652b6b596
private theorem box30664_10_gram16_checked : box30664_10_gram16.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box30664_10_gram16_run (by decide +kernel)

private def box30664_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram15_right.bind (run row30664Orientation.signs 11 0xb38773b67386b8a586a5a863a6b9a5b963b9b3a9b596))).map Grid.toRows)
private def box30664_10_gram17_run0 : Option (Grid 12) := box30664_10_gram17_run0Rows.map Grid.ofRows
private theorem box30664_10_gram17_run0_eq : (box30664_10_gram15_right.bind (run row30664Orientation.signs 11 0xb38773b67386b8a586a5a863a6b9a5b963b9b3a9b596)) = box30664_10_gram17_run0 := by decide +kernel

private theorem box30664_10_gram17_run : box30664_10_gram15_right.bind (run row30664Orientation.signs 11 0xb38773b67386b8a586a5a863a6b9a5b963b9b3a9b596) = box30664_10_gram17_run0 :=
  box30664_10_gram17_run0_eq

def box30664_10_gram17 : Tree 12 := .close 11 0xb38773b67386b8a586a5a863a6b9a5b963b9b3a9b596
private theorem box30664_10_gram17_checked : box30664_10_gram17.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box30664_10_gram17_run (by decide +kernel)

def box30664_10_gram15 : Tree 12 := .split 14 0x987373b6738663a9a6b594bab49694ba64b7b497649797b673b6b276 9 11 (-181328298059446) box30664_10_gram16 box30664_10_gram17
private theorem box30664_10_gram15_checked : box30664_10_gram15.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box30664_10_gram15_run box30664_10_gram15_left_eq box30664_10_gram15_right_eq box30664_10_gram16_checked box30664_10_gram17_checked

private theorem box30664_10_gram18_run : box30664_10_gram14_right.bind (run row30664Orientation.signs 0 0x0) = box30664_10_gram14_right :=
  run_from_zero row30664Orientation.signs 0 box30664_10_gram14_right

private def box30664_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram14_right 0 0 9 11 (-181328298059446) false).map Grid.toRows)
private def box30664_10_gram18_left : Option (Grid 12) := box30664_10_gram18_leftRows.map Grid.ofRows
private theorem box30664_10_gram18_left_eq : splitChild? row30664Orientation.signs box30664_10_gram14_right 0 0 9 11 (-181328298059446) false = box30664_10_gram18_left := by decide +kernel

private def box30664_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram14_right 0 0 9 11 (-181328298059446) true).map Grid.toRows)
private def box30664_10_gram18_right : Option (Grid 12) := box30664_10_gram18_rightRows.map Grid.ofRows
private theorem box30664_10_gram18_right_eq : splitChild? row30664Orientation.signs box30664_10_gram14_right 0 0 9 11 (-181328298059446) true = box30664_10_gram18_right := by decide +kernel

private def box30664_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram18_left.bind (run row30664Orientation.signs 13 0xb38773b67386b876b8a586a58695a863a6b9a5b963b9b3a998b5))).map Grid.toRows)
private def box30664_10_gram19_run0 : Option (Grid 12) := box30664_10_gram19_run0Rows.map Grid.ofRows
private theorem box30664_10_gram19_run0_eq : (box30664_10_gram18_left.bind (run row30664Orientation.signs 13 0xb38773b67386b876b8a586a58695a863a6b9a5b963b9b3a998b5)) = box30664_10_gram19_run0 := by decide +kernel

private theorem box30664_10_gram19_run : box30664_10_gram18_left.bind (run row30664Orientation.signs 13 0xb38773b67386b876b8a586a58695a863a6b9a5b963b9b3a998b5) = box30664_10_gram19_run0 :=
  box30664_10_gram19_run0_eq

def box30664_10_gram19 : Tree 12 := .close 13 0xb38773b67386b876b8a586a58695a863a6b9a5b963b9b3a998b5
private theorem box30664_10_gram19_checked : box30664_10_gram19.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box30664_10_gram19_run (by decide +kernel)

private def box30664_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram18_right.bind (run row30664Orientation.signs 13 0xb38773b67386b8a586a58695a863a6b9a5b963b9b3a9b59698b5))).map Grid.toRows)
private def box30664_10_gram20_run0 : Option (Grid 12) := box30664_10_gram20_run0Rows.map Grid.ofRows
private theorem box30664_10_gram20_run0_eq : (box30664_10_gram18_right.bind (run row30664Orientation.signs 13 0xb38773b67386b8a586a58695a863a6b9a5b963b9b3a9b59698b5)) = box30664_10_gram20_run0 := by decide +kernel

private theorem box30664_10_gram20_run : box30664_10_gram18_right.bind (run row30664Orientation.signs 13 0xb38773b67386b8a586a58695a863a6b9a5b963b9b3a9b59698b5) = box30664_10_gram20_run0 :=
  box30664_10_gram20_run0_eq

def box30664_10_gram20 : Tree 12 := .close 13 0xb38773b67386b8a586a58695a863a6b9a5b963b9b3a9b59698b5
private theorem box30664_10_gram20_checked : box30664_10_gram20.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box30664_10_gram20_run (by decide +kernel)

def box30664_10_gram18 : Tree 12 := .split 0 0x0 9 11 (-181328298059446) box30664_10_gram19 box30664_10_gram20
private theorem box30664_10_gram18_checked : box30664_10_gram18.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box30664_10_gram18_run box30664_10_gram18_left_eq box30664_10_gram18_right_eq box30664_10_gram19_checked box30664_10_gram20_checked

def box30664_10_gram14 : Tree 12 := .split 4 0xa6b9b3a998b6b596 6 7 (84331571393966) box30664_10_gram15 box30664_10_gram18
private theorem box30664_10_gram14_checked : box30664_10_gram14.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box30664_10_gram14_run box30664_10_gram14_left_eq box30664_10_gram14_right_eq box30664_10_gram15_checked box30664_10_gram18_checked

def box30664_10_gram6 : Tree 12 := .split 4 0x529797b675b67596 9 11 (-190538860651488) box30664_10_gram7 box30664_10_gram14
private theorem box30664_10_gram6_checked : box30664_10_gram6.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box30664_10_gram6_run box30664_10_gram6_left_eq box30664_10_gram6_right_eq box30664_10_gram7_checked box30664_10_gram14_checked

private def box30664_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram5_right.bind (run row30664Orientation.signs 3 0x92b6b2765276))).map Grid.toRows)
private def box30664_10_gram21_run0 : Option (Grid 12) := box30664_10_gram21_run0Rows.map Grid.ofRows
private theorem box30664_10_gram21_run0_eq : (box30664_10_gram5_right.bind (run row30664Orientation.signs 3 0x92b6b2765276)) = box30664_10_gram21_run0 := by decide +kernel

private theorem box30664_10_gram21_run : box30664_10_gram5_right.bind (run row30664Orientation.signs 3 0x92b6b2765276) = box30664_10_gram21_run0 :=
  box30664_10_gram21_run0_eq

private def box30664_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram21_run0 0 0 9 11 (-190538860651488) false).map Grid.toRows)
private def box30664_10_gram21_left : Option (Grid 12) := box30664_10_gram21_leftRows.map Grid.ofRows
private theorem box30664_10_gram21_left_eq : splitChild? row30664Orientation.signs box30664_10_gram21_run0 0 0 9 11 (-190538860651488) false = box30664_10_gram21_left := by decide +kernel

private def box30664_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram21_run0 0 0 9 11 (-190538860651488) true).map Grid.toRows)
private def box30664_10_gram21_right : Option (Grid 12) := box30664_10_gram21_rightRows.map Grid.ofRows
private theorem box30664_10_gram21_right_eq : splitChild? row30664Orientation.signs box30664_10_gram21_run0 0 0 9 11 (-190538860651488) true = box30664_10_gram21_right := by decide +kernel

private def box30664_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram21_left.bind (run row30664Orientation.signs 15 0x504186a5a8635492409242b7b47373b663a998b5a6b5a6b9b3a952b6b596))).map Grid.toRows)
private def box30664_10_gram22_run0 : Option (Grid 12) := box30664_10_gram22_run0Rows.map Grid.ofRows
private theorem box30664_10_gram22_run0_eq : (box30664_10_gram21_left.bind (run row30664Orientation.signs 15 0x504186a5a8635492409242b7b47373b663a998b5a6b5a6b9b3a952b6b596)) = box30664_10_gram22_run0 := by decide +kernel

private theorem box30664_10_gram22_run : box30664_10_gram21_left.bind (run row30664Orientation.signs 15 0x504186a5a8635492409242b7b47373b663a998b5a6b5a6b9b3a952b6b596) = box30664_10_gram22_run0 :=
  box30664_10_gram22_run0_eq

private def box30664_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram22_run0 0 0 6 7 (106991283110622) false).map Grid.toRows)
private def box30664_10_gram22_left : Option (Grid 12) := box30664_10_gram22_leftRows.map Grid.ofRows
private theorem box30664_10_gram22_left_eq : splitChild? row30664Orientation.signs box30664_10_gram22_run0 0 0 6 7 (106991283110622) false = box30664_10_gram22_left := by decide +kernel

private def box30664_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram22_run0 0 0 6 7 (106991283110622) true).map Grid.toRows)
private def box30664_10_gram22_right : Option (Grid 12) := box30664_10_gram22_rightRows.map Grid.ofRows
private theorem box30664_10_gram22_right_eq : splitChild? row30664Orientation.signs box30664_10_gram22_run0 0 0 6 7 (106991283110622) true = box30664_10_gram22_right := by decide +kernel

private def box30664_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram22_left.bind (run row30664Orientation.signs 14 0x86959873738686959872827682a5829597b673b6a2b692b652b6b276))).map Grid.toRows)
private def box30664_10_gram23_run0 : Option (Grid 12) := box30664_10_gram23_run0Rows.map Grid.ofRows
private theorem box30664_10_gram23_run0_eq : (box30664_10_gram22_left.bind (run row30664Orientation.signs 14 0x86959873738686959872827682a5829597b673b6a2b692b652b6b276)) = box30664_10_gram23_run0 := by decide +kernel

private theorem box30664_10_gram23_run : box30664_10_gram22_left.bind (run row30664Orientation.signs 14 0x86959873738686959872827682a5829597b673b6a2b692b652b6b276) = box30664_10_gram23_run0 :=
  box30664_10_gram23_run0_eq

private def box30664_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram23_run0 0 0 9 11 (-199749423243531) false).map Grid.toRows)
private def box30664_10_gram23_left : Option (Grid 12) := box30664_10_gram23_leftRows.map Grid.ofRows
private theorem box30664_10_gram23_left_eq : splitChild? row30664Orientation.signs box30664_10_gram23_run0 0 0 9 11 (-199749423243531) false = box30664_10_gram23_left := by decide +kernel

private def box30664_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram23_run0 0 0 9 11 (-199749423243531) true).map Grid.toRows)
private def box30664_10_gram23_right : Option (Grid 12) := box30664_10_gram23_rightRows.map Grid.ofRows
private theorem box30664_10_gram23_right_eq : splitChild? row30664Orientation.signs box30664_10_gram23_run0 0 0 9 11 (-199749423243531) true = box30664_10_gram23_right := by decide +kernel

private def box30664_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram23_left.bind (run row30664Orientation.signs 16 0x73b6738686a5869576b39873a86363b773b6738686a5a863a6b9a5b963b9b3a9))).map Grid.toRows)
private def box30664_10_gram24_run0 : Option (Grid 12) := box30664_10_gram24_run0Rows.map Grid.ofRows
private theorem box30664_10_gram24_run0_eq : (box30664_10_gram23_left.bind (run row30664Orientation.signs 16 0x73b6738686a5869576b39873a86363b773b6738686a5a863a6b9a5b963b9b3a9)) = box30664_10_gram24_run0 := by decide +kernel

private theorem box30664_10_gram24_run : box30664_10_gram23_left.bind (run row30664Orientation.signs 16 0x73b6738686a5869576b39873a86363b773b6738686a5a863a6b9a5b963b9b3a9) = box30664_10_gram24_run0 :=
  box30664_10_gram24_run0_eq

def box30664_10_gram24 : Tree 12 := .close 16 0x73b6738686a5869576b39873a86363b773b6738686a5a863a6b9a5b963b9b3a9
private theorem box30664_10_gram24_checked : box30664_10_gram24.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box30664_10_gram24_run (by decide +kernel)

private def box30664_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram23_right.bind (run row30664Orientation.signs 12 0x805282b78276b8a586a5a863a6b9a5b963b9b3a952b6b596))).map Grid.toRows)
private def box30664_10_gram25_run0 : Option (Grid 12) := box30664_10_gram25_run0Rows.map Grid.ofRows
private theorem box30664_10_gram25_run0_eq : (box30664_10_gram23_right.bind (run row30664Orientation.signs 12 0x805282b78276b8a586a5a863a6b9a5b963b9b3a952b6b596)) = box30664_10_gram25_run0 := by decide +kernel

private theorem box30664_10_gram25_run : box30664_10_gram23_right.bind (run row30664Orientation.signs 12 0x805282b78276b8a586a5a863a6b9a5b963b9b3a952b6b596) = box30664_10_gram25_run0 :=
  box30664_10_gram25_run0_eq

def box30664_10_gram25 : Tree 12 := .close 12 0x805282b78276b8a586a5a863a6b9a5b963b9b3a952b6b596
private theorem box30664_10_gram25_checked : box30664_10_gram25.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box30664_10_gram25_run (by decide +kernel)

def box30664_10_gram23 : Tree 12 := .split 14 0x86959873738686959872827682a5829597b673b6a2b692b652b6b276 9 11 (-199749423243531) box30664_10_gram24 box30664_10_gram25
private theorem box30664_10_gram23_checked : box30664_10_gram23.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box30664_10_gram23_run box30664_10_gram23_left_eq box30664_10_gram23_right_eq box30664_10_gram24_checked box30664_10_gram25_checked

private def box30664_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram22_right.bind (run row30664Orientation.signs 32 0x62b7b287b8a58295a893a593987352909850532053b873b632b67386b8768695639580b398735092b052504152909850532053b873b632b67386b876869580b35492509240929872b052905250415290985082a5829580b3a89394a2a592549240929872b0529052504152909850a23063a932b6a6b5a2b582a5829580b3a093a86394a2a5924092b05290525041a23063a9a6b5a2b5a09394a2a5925492409290525041a23042b7a2b5a0b554924092b452b05242b797b692b652b632b6b276))).map Grid.toRows)
private def box30664_10_gram26_run0 : Option (Grid 12) := box30664_10_gram26_run0Rows.map Grid.ofRows
private theorem box30664_10_gram26_run0_eq : (box30664_10_gram22_right.bind (run row30664Orientation.signs 32 0x62b7b287b8a58295a893a593987352909850532053b873b632b67386b8768695639580b398735092b052504152909850532053b873b632b67386b876869580b35492509240929872b052905250415290985082a5829580b3a89394a2a592549240929872b0529052504152909850a23063a932b6a6b5a2b582a5829580b3a093a86394a2a5924092b05290525041a23063a9a6b5a2b5a09394a2a5925492409290525041a23042b7a2b5a0b554924092b452b05242b797b692b652b632b6b276)) = box30664_10_gram26_run0 := by decide +kernel

private def box30664_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram26_run0.bind (run row30664Orientation.signs 32 0x62b7b287b8a58295a893a593987352909850532053b873b632b67386b8768695639580b398735092b052504152909850532053b873b632b67386b876869580b35492509240929872b052905250415290985082a5829580b3a89394a2a592549240929872b0529052504152909850a23063a932b6a6b5a2b582a5829580b3a093))).map Grid.toRows)
private def box30664_10_gram26_run32 : Option (Grid 12) := box30664_10_gram26_run32Rows.map Grid.ofRows
private theorem box30664_10_gram26_run32_eq : (box30664_10_gram26_run0.bind (run row30664Orientation.signs 32 0x62b7b287b8a58295a893a593987352909850532053b873b632b67386b8768695639580b398735092b052504152909850532053b873b632b67386b876869580b35492509240929872b052905250415290985082a5829580b3a89394a2a592549240929872b0529052504152909850a23063a932b6a6b5a2b582a5829580b3a093)) = box30664_10_gram26_run32 := by decide +kernel

private def box30664_10_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram26_run32.bind (run row30664Orientation.signs 32 0x62b7b287b8a58295a893a593987352909850532053b873b632b67386b8768695639580b398735092b052504152909850532053b873b632b67386b876869580b3))).map Grid.toRows)
private def box30664_10_gram26_run64 : Option (Grid 12) := box30664_10_gram26_run64Rows.map Grid.ofRows
private theorem box30664_10_gram26_run64_eq : (box30664_10_gram26_run32.bind (run row30664Orientation.signs 32 0x62b7b287b8a58295a893a593987352909850532053b873b632b67386b8768695639580b398735092b052504152909850532053b873b632b67386b876869580b3)) = box30664_10_gram26_run64 := by decide +kernel

private theorem box30664_10_gram26_run : box30664_10_gram22_right.bind (run row30664Orientation.signs 96 0x62b7b287b8a58295a893a593987352909850532053b873b632b67386b8768695639580b398735092b052504152909850532053b873b632b67386b876869580b35492509240929872b052905250415290985082a5829580b3a89394a2a592549240929872b0529052504152909850a23063a932b6a6b5a2b582a5829580b3a093a86394a2a5924092b05290525041a23063a9a6b5a2b5a09394a2a5925492409290525041a23042b7a2b5a0b554924092b452b05242b797b692b652b632b6b276) = box30664_10_gram26_run64 :=
  run_from_eq row30664Orientation.signs 32 64 0x62b7b287b8a58295a893a593987352909850532053b873b632b67386b8768695639580b398735092b052504152909850532053b873b632b67386b876869580b35492509240929872b052905250415290985082a5829580b3a89394a2a592549240929872b0529052504152909850a23063a932b6a6b5a2b582a5829580b3a093a86394a2a5924092b05290525041a23063a9a6b5a2b5a09394a2a5925492409290525041a23042b7a2b5a0b554924092b452b05242b797b692b652b632b6b276 box30664_10_gram26_run0_eq (run_from_eq row30664Orientation.signs 32 32 0x62b7b287b8a58295a893a593987352909850532053b873b632b67386b8768695639580b398735092b052504152909850532053b873b632b67386b876869580b35492509240929872b052905250415290985082a5829580b3a89394a2a592549240929872b0529052504152909850a23063a932b6a6b5a2b582a5829580b3a093 box30664_10_gram26_run32_eq (box30664_10_gram26_run64_eq))

def box30664_10_gram26 : Tree 12 := .close 96 0x62b7b287b8a58295a893a593987352909850532053b873b632b67386b8768695639580b398735092b052504152909850532053b873b632b67386b876869580b35492509240929872b052905250415290985082a5829580b3a89394a2a592549240929872b0529052504152909850a23063a932b6a6b5a2b582a5829580b3a093a86394a2a5924092b05290525041a23063a9a6b5a2b5a09394a2a5925492409290525041a23042b7a2b5a0b554924092b452b05242b797b692b652b632b6b276
private theorem box30664_10_gram26_checked : box30664_10_gram26.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box30664_10_gram26_run (by decide +kernel)

def box30664_10_gram22 : Tree 12 := .split 15 0x504186a5a8635492409242b7b47373b663a998b5a6b5a6b9b3a952b6b596 6 7 (106991283110622) box30664_10_gram23 box30664_10_gram26
private theorem box30664_10_gram22_checked : box30664_10_gram22.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box30664_10_gram22_run box30664_10_gram22_left_eq box30664_10_gram22_right_eq box30664_10_gram23_checked box30664_10_gram26_checked

private def box30664_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram21_right.bind (run row30664Orientation.signs 20 0x437673b68695504154ba63a953b898b5a6b52194409294baa6b9a5b9b3a964b742b792b6b596b492))).map Grid.toRows)
private def box30664_10_gram27_run0 : Option (Grid 12) := box30664_10_gram27_run0Rows.map Grid.ofRows
private theorem box30664_10_gram27_run0_eq : (box30664_10_gram21_right.bind (run row30664Orientation.signs 20 0x437673b68695504154ba63a953b898b5a6b52194409294baa6b9a5b9b3a964b742b792b6b596b492)) = box30664_10_gram27_run0 := by decide +kernel

private theorem box30664_10_gram27_run : box30664_10_gram21_right.bind (run row30664Orientation.signs 20 0x437673b68695504154ba63a953b898b5a6b52194409294baa6b9a5b9b3a964b742b792b6b596b492) = box30664_10_gram27_run0 :=
  box30664_10_gram27_run0_eq

private def box30664_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram27_run0 0 0 6 7 (106991283110622) false).map Grid.toRows)
private def box30664_10_gram27_left : Option (Grid 12) := box30664_10_gram27_leftRows.map Grid.ofRows
private theorem box30664_10_gram27_left_eq : splitChild? row30664Orientation.signs box30664_10_gram27_run0 0 0 6 7 (106991283110622) false = box30664_10_gram27_left := by decide +kernel

private def box30664_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram27_run0 0 0 6 7 (106991283110622) true).map Grid.toRows)
private def box30664_10_gram27_right : Option (Grid 12) := box30664_10_gram27_rightRows.map Grid.ofRows
private theorem box30664_10_gram27_right_eq : splitChild? row30664Orientation.signs box30664_10_gram27_run0 0 0 6 7 (106991283110622) true = box30664_10_gram27_right := by decide +kernel

private def box30664_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram27_left.bind (run row30664Orientation.signs 32 0x7095708550b37593809375839873b0739073807398537092b052905250415290532053b873b632b67386b876b8a58695a893987398534092905253415041312054ba63a953b8b4967386b876a6b586952194a59398739143549250924092905243915320312064b742b76497429797b673b692b652b632b67386b276))).map Grid.toRows)
private def box30664_10_gram28_run0 : Option (Grid 12) := box30664_10_gram28_run0Rows.map Grid.ofRows
private theorem box30664_10_gram28_run0_eq : (box30664_10_gram27_left.bind (run row30664Orientation.signs 32 0x7095708550b37593809375839873b0739073807398537092b052905250415290532053b873b632b67386b876b8a58695a893987398534092905253415041312054ba63a953b8b4967386b876a6b586952194a59398739143549250924092905243915320312064b742b76497429797b673b692b652b632b67386b276)) = box30664_10_gram28_run0 := by decide +kernel

private def box30664_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram28_run0.bind (run row30664Orientation.signs 30 0x7095708550b37593809375839873b0739073807398537092b052905250415290532053b873b632b67386b876b8a58695a89398739853409290525341))).map Grid.toRows)
private def box30664_10_gram28_run32 : Option (Grid 12) := box30664_10_gram28_run32Rows.map Grid.ofRows
private theorem box30664_10_gram28_run32_eq : (box30664_10_gram28_run0.bind (run row30664Orientation.signs 30 0x7095708550b37593809375839873b0739073807398537092b052905250415290532053b873b632b67386b876b8a58695a89398739853409290525341)) = box30664_10_gram28_run32 := by decide +kernel

private theorem box30664_10_gram28_run : box30664_10_gram27_left.bind (run row30664Orientation.signs 62 0x7095708550b37593809375839873b0739073807398537092b052905250415290532053b873b632b67386b876b8a58695a893987398534092905253415041312054ba63a953b8b4967386b876a6b586952194a59398739143549250924092905243915320312064b742b76497429797b673b692b652b632b67386b276) = box30664_10_gram28_run32 :=
  run_from_eq row30664Orientation.signs 32 30 0x7095708550b37593809375839873b0739073807398537092b052905250415290532053b873b632b67386b876b8a58695a893987398534092905253415041312054ba63a953b8b4967386b876a6b586952194a59398739143549250924092905243915320312064b742b76497429797b673b692b652b632b67386b276 box30664_10_gram28_run0_eq (box30664_10_gram28_run32_eq)

def box30664_10_gram28 : Tree 12 := .close 62 0x7095708550b37593809375839873b0739073807398537092b052905250415290532053b873b632b67386b876b8a58695a893987398534092905253415041312054ba63a953b8b4967386b876a6b586952194a59398739143549250924092905243915320312064b742b76497429797b673b692b652b632b67386b276
private theorem box30664_10_gram28_checked : box30664_10_gram28.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box30664_10_gram28_run (by decide +kernel)

private def box30664_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram27_right.bind (run row30664Orientation.signs 12 0x5421219021945492915290525290219042b792b652b6b276))).map Grid.toRows)
private def box30664_10_gram29_run0 : Option (Grid 12) := box30664_10_gram29_run0Rows.map Grid.ofRows
private theorem box30664_10_gram29_run0_eq : (box30664_10_gram27_right.bind (run row30664Orientation.signs 12 0x5421219021945492915290525290219042b792b652b6b276)) = box30664_10_gram29_run0 := by decide +kernel

private theorem box30664_10_gram29_run : box30664_10_gram27_right.bind (run row30664Orientation.signs 12 0x5421219021945492915290525290219042b792b652b6b276) = box30664_10_gram29_run0 :=
  box30664_10_gram29_run0_eq

def box30664_10_gram29 : Tree 12 := .close 12 0x5421219021945492915290525290219042b792b652b6b276
private theorem box30664_10_gram29_checked : box30664_10_gram29.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box30664_10_gram29_run (by decide +kernel)

def box30664_10_gram27 : Tree 12 := .split 20 0x437673b68695504154ba63a953b898b5a6b52194409294baa6b9a5b9b3a964b742b792b6b596b492 6 7 (106991283110622) box30664_10_gram28 box30664_10_gram29
private theorem box30664_10_gram27_checked : box30664_10_gram27.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box30664_10_gram27_run box30664_10_gram27_left_eq box30664_10_gram27_right_eq box30664_10_gram28_checked box30664_10_gram29_checked

def box30664_10_gram21 : Tree 12 := .split 3 0x92b6b2765276 9 11 (-190538860651488) box30664_10_gram22 box30664_10_gram27
private theorem box30664_10_gram21_checked : box30664_10_gram21.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box30664_10_gram21_run box30664_10_gram21_left_eq box30664_10_gram21_right_eq box30664_10_gram22_checked box30664_10_gram27_checked

def box30664_10_gram5 : Tree 12 := .split 2 0x97b6b596 6 7 (95661427252294) box30664_10_gram6 box30664_10_gram21
private theorem box30664_10_gram5_checked : box30664_10_gram5.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box30664_10_gram5_run box30664_10_gram5_left_eq box30664_10_gram5_right_eq box30664_10_gram6_checked box30664_10_gram21_checked

private def box30664_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram4_right.bind (run row30664Orientation.signs 14 0x409294ba63a953b864b7a6b5869598b3b4926492b3a998b692b6b596))).map Grid.toRows)
private def box30664_10_gram30_run0 : Option (Grid 12) := box30664_10_gram30_run0Rows.map Grid.ofRows
private theorem box30664_10_gram30_run0_eq : (box30664_10_gram4_right.bind (run row30664Orientation.signs 14 0x409294ba63a953b864b7a6b5869598b3b4926492b3a998b692b6b596)) = box30664_10_gram30_run0 := by decide +kernel

private theorem box30664_10_gram30_run : box30664_10_gram4_right.bind (run row30664Orientation.signs 14 0x409294ba63a953b864b7a6b5869598b3b4926492b3a998b692b6b596) = box30664_10_gram30_run0 :=
  box30664_10_gram30_run0_eq

private def box30664_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram30_run0 0 0 6 7 (95661427252294) false).map Grid.toRows)
private def box30664_10_gram30_left : Option (Grid 12) := box30664_10_gram30_leftRows.map Grid.ofRows
private theorem box30664_10_gram30_left_eq : splitChild? row30664Orientation.signs box30664_10_gram30_run0 0 0 6 7 (95661427252294) false = box30664_10_gram30_left := by decide +kernel

private def box30664_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram30_run0 0 0 6 7 (95661427252294) true).map Grid.toRows)
private def box30664_10_gram30_right : Option (Grid 12) := box30664_10_gram30_rightRows.map Grid.ofRows
private theorem box30664_10_gram30_right_eq : splitChild? row30664Orientation.signs box30664_10_gram30_run0 0 0 6 7 (95661427252294) true = box30664_10_gram30_right := by decide +kernel

private def box30664_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram30_left.bind (run row30664Orientation.signs 3 0x7386b2767364))).map Grid.toRows)
private def box30664_10_gram31_run0 : Option (Grid 12) := box30664_10_gram31_run0Rows.map Grid.ofRows
private theorem box30664_10_gram31_run0_eq : (box30664_10_gram30_left.bind (run row30664Orientation.signs 3 0x7386b2767364)) = box30664_10_gram31_run0 := by decide +kernel

private theorem box30664_10_gram31_run : box30664_10_gram30_left.bind (run row30664Orientation.signs 3 0x7386b2767364) = box30664_10_gram31_run0 :=
  box30664_10_gram31_run0_eq

private def box30664_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram31_run0 0 0 9 11 (-153696610283318) false).map Grid.toRows)
private def box30664_10_gram31_left : Option (Grid 12) := box30664_10_gram31_leftRows.map Grid.ofRows
private theorem box30664_10_gram31_left_eq : splitChild? row30664Orientation.signs box30664_10_gram31_run0 0 0 9 11 (-153696610283318) false = box30664_10_gram31_left := by decide +kernel

private def box30664_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_10_gram31_run0 0 0 9 11 (-153696610283318) true).map Grid.toRows)
private def box30664_10_gram31_right : Option (Grid 12) := box30664_10_gram31_rightRows.map Grid.ofRows
private theorem box30664_10_gram31_right_eq : splitChild? row30664Orientation.signs box30664_10_gram31_run0 0 0 9 11 (-153696610283318) true = box30664_10_gram31_right := by decide +kernel

private def box30664_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram31_left.bind (run row30664Orientation.signs 32 0xb08780b5b8a5709480b370b3a893a5939783b0739073985370924092b0529052405150415290532097b673b632b67386b276869576b370b350b3b073907370924092b0525290532063a953b873b652b632b6529698b5a6b5b8a5504194ba54baa6b9a5b952b9b3a997b692b6b596))).map Grid.toRows)
private def box30664_10_gram32_run0 : Option (Grid 12) := box30664_10_gram32_run0Rows.map Grid.ofRows
private theorem box30664_10_gram32_run0_eq : (box30664_10_gram31_left.bind (run row30664Orientation.signs 32 0xb08780b5b8a5709480b370b3a893a5939783b0739073985370924092b0529052405150415290532097b673b632b67386b276869576b370b350b3b073907370924092b0525290532063a953b873b652b632b6529698b5a6b5b8a5504194ba54baa6b9a5b952b9b3a997b692b6b596)) = box30664_10_gram32_run0 := by decide +kernel

private def box30664_10_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram32_run0.bind (run row30664Orientation.signs 23 0xb08780b5b8a5709480b370b3a893a5939783b0739073985370924092b0529052405150415290532097b673b632b6))).map Grid.toRows)
private def box30664_10_gram32_run32 : Option (Grid 12) := box30664_10_gram32_run32Rows.map Grid.ofRows
private theorem box30664_10_gram32_run32_eq : (box30664_10_gram32_run0.bind (run row30664Orientation.signs 23 0xb08780b5b8a5709480b370b3a893a5939783b0739073985370924092b0529052405150415290532097b673b632b6)) = box30664_10_gram32_run32 := by decide +kernel

private theorem box30664_10_gram32_run : box30664_10_gram31_left.bind (run row30664Orientation.signs 55 0xb08780b5b8a5709480b370b3a893a5939783b0739073985370924092b0529052405150415290532097b673b632b67386b276869576b370b350b3b073907370924092b0525290532063a953b873b652b632b6529698b5a6b5b8a5504194ba54baa6b9a5b952b9b3a997b692b6b596) = box30664_10_gram32_run32 :=
  run_from_eq row30664Orientation.signs 32 23 0xb08780b5b8a5709480b370b3a893a5939783b0739073985370924092b0529052405150415290532097b673b632b67386b276869576b370b350b3b073907370924092b0525290532063a953b873b652b632b6529698b5a6b5b8a5504194ba54baa6b9a5b952b9b3a997b692b6b596 box30664_10_gram32_run0_eq (box30664_10_gram32_run32_eq)

def box30664_10_gram32 : Tree 12 := .close 55 0xb08780b5b8a5709480b370b3a893a5939783b0739073985370924092b0529052405150415290532097b673b632b67386b276869576b370b350b3b073907370924092b0525290532063a953b873b652b632b6529698b5a6b5b8a5504194ba54baa6b9a5b952b9b3a997b692b6b596
private theorem box30664_10_gram32_checked : box30664_10_gram32.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box30664_10_gram32_run (by decide +kernel)

private def box30664_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram31_right.bind (run row30664Orientation.signs 6 0xb38773b6b8a5a5b9b3a9b596))).map Grid.toRows)
private def box30664_10_gram33_run0 : Option (Grid 12) := box30664_10_gram33_run0Rows.map Grid.ofRows
private theorem box30664_10_gram33_run0_eq : (box30664_10_gram31_right.bind (run row30664Orientation.signs 6 0xb38773b6b8a5a5b9b3a9b596)) = box30664_10_gram33_run0 := by decide +kernel

private theorem box30664_10_gram33_run : box30664_10_gram31_right.bind (run row30664Orientation.signs 6 0xb38773b6b8a5a5b9b3a9b596) = box30664_10_gram33_run0 :=
  box30664_10_gram33_run0_eq

def box30664_10_gram33 : Tree 12 := .close 6 0xb38773b6b8a5a5b9b3a9b596
private theorem box30664_10_gram33_checked : box30664_10_gram33.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box30664_10_gram33_run (by decide +kernel)

def box30664_10_gram31 : Tree 12 := .split 3 0x7386b2767364 9 11 (-153696610283318) box30664_10_gram32 box30664_10_gram33
private theorem box30664_10_gram31_checked : box30664_10_gram31.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram30_left = true :=
  Tree.checkToFrom_split_eq box30664_10_gram31_run box30664_10_gram31_left_eq box30664_10_gram31_right_eq box30664_10_gram32_checked box30664_10_gram33_checked

private def box30664_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram30_right.bind (run row30664Orientation.signs 27 0x6351312061b531b5619532942194b153b14391436143b1924391912031204376b1a42194b462219042b7649797b673b692b632b6b276))).map Grid.toRows)
private def box30664_10_gram34_run0 : Option (Grid 12) := box30664_10_gram34_run0Rows.map Grid.ofRows
private theorem box30664_10_gram34_run0_eq : (box30664_10_gram30_right.bind (run row30664Orientation.signs 27 0x6351312061b531b5619532942194b153b14391436143b1924391912031204376b1a42194b462219042b7649797b673b692b632b6b276)) = box30664_10_gram34_run0 := by decide +kernel

private theorem box30664_10_gram34_run : box30664_10_gram30_right.bind (run row30664Orientation.signs 27 0x6351312061b531b5619532942194b153b14391436143b1924391912031204376b1a42194b462219042b7649797b673b692b632b6b276) = box30664_10_gram34_run0 :=
  box30664_10_gram34_run0_eq

def box30664_10_gram34 : Tree 12 := .close 27 0x6351312061b531b5619532942194b153b14391436143b1924391912031204376b1a42194b462219042b7649797b673b692b632b6b276
private theorem box30664_10_gram34_checked : box30664_10_gram34.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box30664_10_gram34_run (by decide +kernel)

def box30664_10_gram30 : Tree 12 := .split 14 0x409294ba63a953b864b7a6b5869598b3b4926492b3a998b692b6b596 6 7 (95661427252294) box30664_10_gram31 box30664_10_gram34
private theorem box30664_10_gram30_checked : box30664_10_gram30.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box30664_10_gram30_run box30664_10_gram30_left_eq box30664_10_gram30_right_eq box30664_10_gram31_checked box30664_10_gram34_checked

def box30664_10_gram4 : Tree 12 := .split 1 0xb276 9 11 (-172117735467403) box30664_10_gram5 box30664_10_gram30
private theorem box30664_10_gram4_checked : box30664_10_gram4.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box30664_10_gram4_run box30664_10_gram4_left_eq box30664_10_gram4_right_eq box30664_10_gram5_checked box30664_10_gram30_checked

def box30664_10_gram2 : Tree 12 := .split 1 0x98b6 6 7 (73001715535639) box30664_10_gram3 box30664_10_gram4
private theorem box30664_10_gram2_checked : box30664_10_gram2.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box30664_10_gram2_run box30664_10_gram2_left_eq box30664_10_gram2_right_eq box30664_10_gram3_checked box30664_10_gram4_checked

private def box30664_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram1_right.bind (run row30664Orientation.signs 32 0x42a8429884b782b7a2b692b682b682a5b895b985b294a264a893a5838463b49294ba84ba64baa6b953b943b952b963a992b6b59698b5b985b294b596b9859853b492a6b953b9b596b294b492))).map Grid.toRows)
private def box30664_10_gram35_run0 : Option (Grid 12) := box30664_10_gram35_run0Rows.map Grid.ofRows
private theorem box30664_10_gram35_run0_eq : (box30664_10_gram1_right.bind (run row30664Orientation.signs 32 0x42a8429884b782b7a2b692b682b682a5b895b985b294a264a893a5838463b49294ba84ba64baa6b953b943b952b963a992b6b59698b5b985b294b596b9859853b492a6b953b9b596b294b492)) = box30664_10_gram35_run0 := by decide +kernel

private def box30664_10_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_10_gram35_run0.bind (run row30664Orientation.signs 6 0x42a8429884b782b7a2b692b6))).map Grid.toRows)
private def box30664_10_gram35_run32 : Option (Grid 12) := box30664_10_gram35_run32Rows.map Grid.ofRows
private theorem box30664_10_gram35_run32_eq : (box30664_10_gram35_run0.bind (run row30664Orientation.signs 6 0x42a8429884b782b7a2b692b6)) = box30664_10_gram35_run32 := by decide +kernel

private theorem box30664_10_gram35_run : box30664_10_gram1_right.bind (run row30664Orientation.signs 38 0x42a8429884b782b7a2b692b682b682a5b895b985b294a264a893a5838463b49294ba84ba64baa6b953b943b952b963a992b6b59698b5b985b294b596b9859853b492a6b953b9b596b294b492) = box30664_10_gram35_run32 :=
  run_from_eq row30664Orientation.signs 32 6 0x42a8429884b782b7a2b692b682b682a5b895b985b294a264a893a5838463b49294ba84ba64baa6b953b943b952b963a992b6b59698b5b985b294b596b9859853b492a6b953b9b596b294b492 box30664_10_gram35_run0_eq (box30664_10_gram35_run32_eq)

def box30664_10_gram35 : Tree 12 := .close 38 0x42a8429884b782b7a2b692b682b682a5b895b985b294a264a893a5838463b49294ba84ba64baa6b953b943b952b963a992b6b59698b5b985b294b596b9859853b492a6b953b9b596b294b492
private theorem box30664_10_gram35_checked : box30664_10_gram35.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box30664_10_gram35_run (by decide +kernel)

def box30664_10_gram1 : Tree 12 := .split 0 0x0 9 11 (-135275485099232) box30664_10_gram2 box30664_10_gram35
theorem box30664_10_gram1_checked : box30664_10_gram1.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box30664_10_gram1_run box30664_10_gram1_left_eq box30664_10_gram1_right_eq box30664_10_gram2_checked box30664_10_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
