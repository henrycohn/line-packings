module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box08.Bounds

/-! # Gram checks for row 30664 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30664_8_gram1_run : box30664_8_gram0_left.bind (run row30664Orientation.signs 0 0x0) = box30664_8_gram0_left :=
  run_from_zero row30664Orientation.signs 0 box30664_8_gram0_left

private def box30664_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram0_left 0 0 9 11 (-142354392380234) false).map Grid.toRows)
private def box30664_8_gram1_left : Option (Grid 12) := box30664_8_gram1_leftRows.map Grid.ofRows
private theorem box30664_8_gram1_left_eq : splitChild? row30664Orientation.signs box30664_8_gram0_left 0 0 9 11 (-142354392380234) false = box30664_8_gram1_left := by decide +kernel

private def box30664_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram0_left 0 0 9 11 (-142354392380234) true).map Grid.toRows)
private def box30664_8_gram1_right : Option (Grid 12) := box30664_8_gram1_rightRows.map Grid.ofRows
private theorem box30664_8_gram1_right_eq : splitChild? row30664Orientation.signs box30664_8_gram0_left 0 0 9 11 (-142354392380234) true = box30664_8_gram1_right := by decide +kernel

private def box30664_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram1_left.bind (run row30664Orientation.signs 1 0x98b6))).map Grid.toRows)
private def box30664_8_gram2_run0 : Option (Grid 12) := box30664_8_gram2_run0Rows.map Grid.ofRows
private theorem box30664_8_gram2_run0_eq : (box30664_8_gram1_left.bind (run row30664Orientation.signs 1 0x98b6)) = box30664_8_gram2_run0 := by decide +kernel

private theorem box30664_8_gram2_run : box30664_8_gram1_left.bind (run row30664Orientation.signs 1 0x98b6) = box30664_8_gram2_run0 :=
  box30664_8_gram2_run0_eq

private def box30664_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram2_run0 0 0 6 7 (71177256309250) false).map Grid.toRows)
private def box30664_8_gram2_left : Option (Grid 12) := box30664_8_gram2_leftRows.map Grid.ofRows
private theorem box30664_8_gram2_left_eq : splitChild? row30664Orientation.signs box30664_8_gram2_run0 0 0 6 7 (71177256309250) false = box30664_8_gram2_left := by decide +kernel

private def box30664_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram2_run0 0 0 6 7 (71177256309250) true).map Grid.toRows)
private def box30664_8_gram2_right : Option (Grid 12) := box30664_8_gram2_rightRows.map Grid.ofRows
private theorem box30664_8_gram2_right_eq : splitChild? row30664Orientation.signs box30664_8_gram2_run0 0 0 6 7 (71177256309250) true = box30664_8_gram2_right := by decide +kernel

private def box30664_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram2_left.bind (run row30664Orientation.signs 17 0xb27676b2b27676b2b27676b2b27676b2b27676b2b27676b2b27676b2b27676b2b276))).map Grid.toRows)
private def box30664_8_gram3_run0 : Option (Grid 12) := box30664_8_gram3_run0Rows.map Grid.ofRows
private theorem box30664_8_gram3_run0_eq : (box30664_8_gram2_left.bind (run row30664Orientation.signs 17 0xb27676b2b27676b2b27676b2b27676b2b27676b2b27676b2b27676b2b27676b2b276)) = box30664_8_gram3_run0 := by decide +kernel

private theorem box30664_8_gram3_run : box30664_8_gram2_left.bind (run row30664Orientation.signs 17 0xb27676b2b27676b2b27676b2b27676b2b27676b2b27676b2b27676b2b27676b2b276) = box30664_8_gram3_run0 :=
  box30664_8_gram3_run0_eq

def box30664_8_gram3 : Tree 12 := .close 17 0xb27676b2b27676b2b27676b2b27676b2b27676b2b27676b2b27676b2b27676b2b276
private theorem box30664_8_gram3_checked : box30664_8_gram3.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box30664_8_gram3_run (by decide +kernel)

private def box30664_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram2_right.bind (run row30664Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30664_8_gram4_run0 : Option (Grid 12) := box30664_8_gram4_run0Rows.map Grid.ofRows
private theorem box30664_8_gram4_run0_eq : (box30664_8_gram2_right.bind (run row30664Orientation.signs 1 0xb276)) = box30664_8_gram4_run0 := by decide +kernel

private theorem box30664_8_gram4_run : box30664_8_gram2_right.bind (run row30664Orientation.signs 1 0xb276) = box30664_8_gram4_run0 :=
  box30664_8_gram4_run0_eq

private def box30664_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram4_run0 0 0 9 11 (-175287753200971) false).map Grid.toRows)
private def box30664_8_gram4_left : Option (Grid 12) := box30664_8_gram4_leftRows.map Grid.ofRows
private theorem box30664_8_gram4_left_eq : splitChild? row30664Orientation.signs box30664_8_gram4_run0 0 0 9 11 (-175287753200971) false = box30664_8_gram4_left := by decide +kernel

private def box30664_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram4_run0 0 0 9 11 (-175287753200971) true).map Grid.toRows)
private def box30664_8_gram4_right : Option (Grid 12) := box30664_8_gram4_rightRows.map Grid.ofRows
private theorem box30664_8_gram4_right_eq : splitChild? row30664Orientation.signs box30664_8_gram4_run0 0 0 9 11 (-175287753200971) true = box30664_8_gram4_right := by decide +kernel

private def box30664_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram4_left.bind (run row30664Orientation.signs 2 0x75b6b596))).map Grid.toRows)
private def box30664_8_gram5_run0 : Option (Grid 12) := box30664_8_gram5_run0Rows.map Grid.ofRows
private theorem box30664_8_gram5_run0_eq : (box30664_8_gram4_left.bind (run row30664Orientation.signs 2 0x75b6b596)) = box30664_8_gram5_run0 := by decide +kernel

private theorem box30664_8_gram5_run : box30664_8_gram4_left.bind (run row30664Orientation.signs 2 0x75b6b596) = box30664_8_gram5_run0 :=
  box30664_8_gram5_run0_eq

private def box30664_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram5_run0 0 0 6 7 (94017899261326) false).map Grid.toRows)
private def box30664_8_gram5_left : Option (Grid 12) := box30664_8_gram5_leftRows.map Grid.ofRows
private theorem box30664_8_gram5_left_eq : splitChild? row30664Orientation.signs box30664_8_gram5_run0 0 0 6 7 (94017899261326) false = box30664_8_gram5_left := by decide +kernel

private def box30664_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram5_run0 0 0 6 7 (94017899261326) true).map Grid.toRows)
private def box30664_8_gram5_right : Option (Grid 12) := box30664_8_gram5_rightRows.map Grid.ofRows
private theorem box30664_8_gram5_right_eq : splitChild? row30664Orientation.signs box30664_8_gram5_run0 0 0 6 7 (94017899261326) true = box30664_8_gram5_right := by decide +kernel

private def box30664_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram5_left.bind (run row30664Orientation.signs 4 0x529797b675b6b276))).map Grid.toRows)
private def box30664_8_gram6_run0 : Option (Grid 12) := box30664_8_gram6_run0Rows.map Grid.ofRows
private theorem box30664_8_gram6_run0_eq : (box30664_8_gram5_left.bind (run row30664Orientation.signs 4 0x529797b675b6b276)) = box30664_8_gram6_run0 := by decide +kernel

private theorem box30664_8_gram6_run : box30664_8_gram5_left.bind (run row30664Orientation.signs 4 0x529797b675b6b276) = box30664_8_gram6_run0 :=
  box30664_8_gram6_run0_eq

private def box30664_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram6_run0 0 0 9 11 (-191754433611339) false).map Grid.toRows)
private def box30664_8_gram6_left : Option (Grid 12) := box30664_8_gram6_leftRows.map Grid.ofRows
private theorem box30664_8_gram6_left_eq : splitChild? row30664Orientation.signs box30664_8_gram6_run0 0 0 9 11 (-191754433611339) false = box30664_8_gram6_left := by decide +kernel

private def box30664_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram6_run0 0 0 9 11 (-191754433611339) true).map Grid.toRows)
private def box30664_8_gram6_right : Option (Grid 12) := box30664_8_gram6_rightRows.map Grid.ofRows
private theorem box30664_8_gram6_right_eq : splitChild? row30664Orientation.signs box30664_8_gram6_run0 0 0 9 11 (-191754433611339) true = box30664_8_gram6_right := by decide +kernel

private def box30664_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram6_left.bind (run row30664Orientation.signs 22 0x86a5a86386a5a86363a9a6b586a5a593a86353b873b653b686a5a86363a998b5a6b586a5a6b9a5b9b3a9b596))).map Grid.toRows)
private def box30664_8_gram7_run0 : Option (Grid 12) := box30664_8_gram7_run0Rows.map Grid.ofRows
private theorem box30664_8_gram7_run0_eq : (box30664_8_gram6_left.bind (run row30664Orientation.signs 22 0x86a5a86386a5a86363a9a6b586a5a593a86353b873b653b686a5a86363a998b5a6b586a5a6b9a5b9b3a9b596)) = box30664_8_gram7_run0 := by decide +kernel

private theorem box30664_8_gram7_run : box30664_8_gram6_left.bind (run row30664Orientation.signs 22 0x86a5a86386a5a86363a9a6b586a5a593a86353b873b653b686a5a86363a998b5a6b586a5a6b9a5b9b3a9b596) = box30664_8_gram7_run0 :=
  box30664_8_gram7_run0_eq

private def box30664_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram7_run0 0 0 6 7 (82597577785288) false).map Grid.toRows)
private def box30664_8_gram7_left : Option (Grid 12) := box30664_8_gram7_leftRows.map Grid.ofRows
private theorem box30664_8_gram7_left_eq : splitChild? row30664Orientation.signs box30664_8_gram7_run0 0 0 6 7 (82597577785288) false = box30664_8_gram7_left := by decide +kernel

private def box30664_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram7_run0 0 0 6 7 (82597577785288) true).map Grid.toRows)
private def box30664_8_gram7_right : Option (Grid 12) := box30664_8_gram7_rightRows.map Grid.ofRows
private theorem box30664_8_gram7_right_eq : splitChild? row30664Orientation.signs box30664_8_gram7_run0 0 0 6 7 (82597577785288) true = box30664_8_gram7_right := by decide +kernel

private def box30664_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram7_left.bind (run row30664Orientation.signs 32 0x321032b73197218797b673b6738681b586a58295986571a4a7b376b371b3b8738673b173a863a592b152a1522130312063b782b732b73197219797b673b692b652b67386b376b276a2b586a5829571a4a7b376b38673b173b863a863a763a592a152219063b773b67386a2b586a5869598739073a863a592709263b773b67386a2b586a58695a5939873a86353b863b797b673b692b652b67386b876b276))).map Grid.toRows)
private def box30664_8_gram8_run0 : Option (Grid 12) := box30664_8_gram8_run0Rows.map Grid.ofRows
private theorem box30664_8_gram8_run0_eq : (box30664_8_gram7_left.bind (run row30664Orientation.signs 32 0x321032b73197218797b673b6738681b586a58295986571a4a7b376b371b3b8738673b173a863a592b152a1522130312063b782b732b73197219797b673b692b652b67386b376b276a2b586a5829571a4a7b376b38673b173b863a863a763a592a152219063b773b67386a2b586a5869598739073a863a592709263b773b67386a2b586a58695a5939873a86353b863b797b673b692b652b67386b876b276)) = box30664_8_gram8_run0 := by decide +kernel

private def box30664_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram8_run0.bind (run row30664Orientation.signs 32 0x321032b73197218797b673b6738681b586a58295986571a4a7b376b371b3b8738673b173a863a592b152a1522130312063b782b732b73197219797b673b692b652b67386b376b276a2b586a5829571a4a7b376b38673b173b863a863a763))).map Grid.toRows)
private def box30664_8_gram8_run32 : Option (Grid 12) := box30664_8_gram8_run32Rows.map Grid.ofRows
private theorem box30664_8_gram8_run32_eq : (box30664_8_gram8_run0.bind (run row30664Orientation.signs 32 0x321032b73197218797b673b6738681b586a58295986571a4a7b376b371b3b8738673b173a863a592b152a1522130312063b782b732b73197219797b673b692b652b67386b376b276a2b586a5829571a4a7b376b38673b173b863a863a763)) = box30664_8_gram8_run32 := by decide +kernel

private def box30664_8_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram8_run32.bind (run row30664Orientation.signs 15 0x321032b73197218797b673b6738681b586a58295986571a4a7b376b371b3))).map Grid.toRows)
private def box30664_8_gram8_run64 : Option (Grid 12) := box30664_8_gram8_run64Rows.map Grid.ofRows
private theorem box30664_8_gram8_run64_eq : (box30664_8_gram8_run32.bind (run row30664Orientation.signs 15 0x321032b73197218797b673b6738681b586a58295986571a4a7b376b371b3)) = box30664_8_gram8_run64 := by decide +kernel

private theorem box30664_8_gram8_run : box30664_8_gram7_left.bind (run row30664Orientation.signs 79 0x321032b73197218797b673b6738681b586a58295986571a4a7b376b371b3b8738673b173a863a592b152a1522130312063b782b732b73197219797b673b692b652b67386b376b276a2b586a5829571a4a7b376b38673b173b863a863a763a592a152219063b773b67386a2b586a5869598739073a863a592709263b773b67386a2b586a58695a5939873a86353b863b797b673b692b652b67386b876b276) = box30664_8_gram8_run64 :=
  run_from_eq row30664Orientation.signs 32 47 0x321032b73197218797b673b6738681b586a58295986571a4a7b376b371b3b8738673b173a863a592b152a1522130312063b782b732b73197219797b673b692b652b67386b376b276a2b586a5829571a4a7b376b38673b173b863a863a763a592a152219063b773b67386a2b586a5869598739073a863a592709263b773b67386a2b586a58695a5939873a86353b863b797b673b692b652b67386b876b276 box30664_8_gram8_run0_eq (run_from_eq row30664Orientation.signs 32 15 0x321032b73197218797b673b6738681b586a58295986571a4a7b376b371b3b8738673b173a863a592b152a1522130312063b782b732b73197219797b673b692b652b67386b376b276a2b586a5829571a4a7b376b38673b173b863a863a763 box30664_8_gram8_run32_eq (box30664_8_gram8_run64_eq))

def box30664_8_gram8 : Tree 12 := .close 79 0x321032b73197218797b673b6738681b586a58295986571a4a7b376b371b3b8738673b173a863a592b152a1522130312063b782b732b73197219797b673b692b652b67386b376b276a2b586a5829571a4a7b376b38673b173b863a863a763a592a152219063b773b67386a2b586a5869598739073a863a592709263b773b67386a2b586a58695a5939873a86353b863b797b673b692b652b67386b876b276
private theorem box30664_8_gram8_checked : box30664_8_gram8.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box30664_8_gram8_run (by decide +kernel)

private def box30664_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram7_right.bind (run row30664Orientation.signs 22 0x638773b686a576b3a593a86363b7538773b67386b37686a5a59375838673a86353b863b775b673b67386b876))).map Grid.toRows)
private def box30664_8_gram9_run0 : Option (Grid 12) := box30664_8_gram9_run0Rows.map Grid.ofRows
private theorem box30664_8_gram9_run0_eq : (box30664_8_gram7_right.bind (run row30664Orientation.signs 22 0x638773b686a576b3a593a86363b7538773b67386b37686a5a59375838673a86353b863b775b673b67386b876)) = box30664_8_gram9_run0 := by decide +kernel

private theorem box30664_8_gram9_run : box30664_8_gram7_right.bind (run row30664Orientation.signs 22 0x638773b686a576b3a593a86363b7538773b67386b37686a5a59375838673a86353b863b775b673b67386b876) = box30664_8_gram9_run0 :=
  box30664_8_gram9_run0_eq

def box30664_8_gram9 : Tree 12 := .close 22 0x638773b686a576b3a593a86363b7538773b67386b37686a5a59375838673a86353b863b775b673b67386b876
private theorem box30664_8_gram9_checked : box30664_8_gram9.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box30664_8_gram9_run (by decide +kernel)

def box30664_8_gram7 : Tree 12 := .split 22 0x86a5a86386a5a86363a9a6b586a5a593a86353b873b653b686a5a86363a998b5a6b586a5a6b9a5b9b3a9b596 6 7 (82597577785288) box30664_8_gram8 box30664_8_gram9
private theorem box30664_8_gram7_checked : box30664_8_gram7.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box30664_8_gram7_run box30664_8_gram7_left_eq box30664_8_gram7_right_eq box30664_8_gram8_checked box30664_8_gram9_checked

private def box30664_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram6_right.bind (run row30664Orientation.signs 32 0x312086a582957194219494baa863b490b0524091504194ba54ba86a5a863b49032b686a58695a863b052504163a998b5a6b554924092409194baa6b9a5b9b3a9b49797b692b652b6b596))).map Grid.toRows)
private def box30664_8_gram10_run0 : Option (Grid 12) := box30664_8_gram10_run0Rows.map Grid.ofRows
private theorem box30664_8_gram10_run0_eq : (box30664_8_gram6_right.bind (run row30664Orientation.signs 32 0x312086a582957194219494baa863b490b0524091504194ba54ba86a5a863b49032b686a58695a863b052504163a998b5a6b554924092409194baa6b9a5b9b3a9b49797b692b652b6b596)) = box30664_8_gram10_run0 := by decide +kernel

private def box30664_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram10_run0.bind (run row30664Orientation.signs 5 0x312086a5829571942194))).map Grid.toRows)
private def box30664_8_gram10_run32 : Option (Grid 12) := box30664_8_gram10_run32Rows.map Grid.ofRows
private theorem box30664_8_gram10_run32_eq : (box30664_8_gram10_run0.bind (run row30664Orientation.signs 5 0x312086a5829571942194)) = box30664_8_gram10_run32 := by decide +kernel

private theorem box30664_8_gram10_run : box30664_8_gram6_right.bind (run row30664Orientation.signs 37 0x312086a582957194219494baa863b490b0524091504194ba54ba86a5a863b49032b686a58695a863b052504163a998b5a6b554924092409194baa6b9a5b9b3a9b49797b692b652b6b596) = box30664_8_gram10_run32 :=
  run_from_eq row30664Orientation.signs 32 5 0x312086a582957194219494baa863b490b0524091504194ba54ba86a5a863b49032b686a58695a863b052504163a998b5a6b554924092409194baa6b9a5b9b3a9b49797b692b652b6b596 box30664_8_gram10_run0_eq (box30664_8_gram10_run32_eq)

private def box30664_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram10_run32 0 0 6 7 (82597577785288) false).map Grid.toRows)
private def box30664_8_gram10_left : Option (Grid 12) := box30664_8_gram10_leftRows.map Grid.ofRows
private theorem box30664_8_gram10_left_eq : splitChild? row30664Orientation.signs box30664_8_gram10_run32 0 0 6 7 (82597577785288) false = box30664_8_gram10_left := by decide +kernel

private def box30664_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram10_run32 0 0 6 7 (82597577785288) true).map Grid.toRows)
private def box30664_8_gram10_right : Option (Grid 12) := box30664_8_gram10_rightRows.map Grid.ofRows
private theorem box30664_8_gram10_right_eq : splitChild? row30664Orientation.signs box30664_8_gram10_run32 0 0 6 7 (82597577785288) true = box30664_8_gram10_right := by decide +kernel

private def box30664_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram10_left.bind (run row30664Orientation.signs 32 0x7321719021303120321031973287218773b6738681b586a58695829571a470b3a793a193b8739873b1739073a86371927092b152b052213063b782b7319797b673b692b652b67386b2768276b8a5))).map Grid.toRows)
private def box30664_8_gram11_run0 : Option (Grid 12) := box30664_8_gram11_run0Rows.map Grid.ofRows
private theorem box30664_8_gram11_run0_eq : (box30664_8_gram10_left.bind (run row30664Orientation.signs 32 0x7321719021303120321031973287218773b6738681b586a58695829571a470b3a793a193b8739873b1739073a86371927092b152b052213063b782b7319797b673b692b652b67386b2768276b8a5)) = box30664_8_gram11_run0 := by decide +kernel

private def box30664_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram11_run0.bind (run row30664Orientation.signs 7 0x7321719021303120321031973287))).map Grid.toRows)
private def box30664_8_gram11_run32 : Option (Grid 12) := box30664_8_gram11_run32Rows.map Grid.ofRows
private theorem box30664_8_gram11_run32_eq : (box30664_8_gram11_run0.bind (run row30664Orientation.signs 7 0x7321719021303120321031973287)) = box30664_8_gram11_run32 := by decide +kernel

private theorem box30664_8_gram11_run : box30664_8_gram10_left.bind (run row30664Orientation.signs 39 0x7321719021303120321031973287218773b6738681b586a58695829571a470b3a793a193b8739873b1739073a86371927092b152b052213063b782b7319797b673b692b652b67386b2768276b8a5) = box30664_8_gram11_run32 :=
  run_from_eq row30664Orientation.signs 32 7 0x7321719021303120321031973287218773b6738681b586a58695829571a470b3a793a193b8739873b1739073a86371927092b152b052213063b782b7319797b673b692b652b67386b2768276b8a5 box30664_8_gram11_run0_eq (box30664_8_gram11_run32_eq)

def box30664_8_gram11 : Tree 12 := .close 39 0x7321719021303120321031973287218773b6738681b586a58695829571a470b3a793a193b8739873b1739073a86371927092b152b052213063b782b7319797b673b692b652b67386b2768276b8a5
private theorem box30664_8_gram11_checked : box30664_8_gram11.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box30664_8_gram11_run (by decide +kernel)

private def box30664_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram10_right.bind (run row30664Orientation.signs 10 0xb38773b67386b8a5a863867282b7b2768276b8a5))).map Grid.toRows)
private def box30664_8_gram12_run0 : Option (Grid 12) := box30664_8_gram12_run0Rows.map Grid.ofRows
private theorem box30664_8_gram12_run0_eq : (box30664_8_gram10_right.bind (run row30664Orientation.signs 10 0xb38773b67386b8a5a863867282b7b2768276b8a5)) = box30664_8_gram12_run0 := by decide +kernel

private theorem box30664_8_gram12_run : box30664_8_gram10_right.bind (run row30664Orientation.signs 10 0xb38773b67386b8a5a863867282b7b2768276b8a5) = box30664_8_gram12_run0 :=
  box30664_8_gram12_run0_eq

def box30664_8_gram12 : Tree 12 := .close 10 0xb38773b67386b8a5a863867282b7b2768276b8a5
private theorem box30664_8_gram12_checked : box30664_8_gram12.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box30664_8_gram12_run (by decide +kernel)

def box30664_8_gram10 : Tree 12 := .split 37 0x312086a582957194219494baa863b490b0524091504194ba54ba86a5a863b49032b686a58695a863b052504163a998b5a6b554924092409194baa6b9a5b9b3a9b49797b692b652b6b596 6 7 (82597577785288) box30664_8_gram11 box30664_8_gram12
private theorem box30664_8_gram10_checked : box30664_8_gram10.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box30664_8_gram10_run box30664_8_gram10_left_eq box30664_8_gram10_right_eq box30664_8_gram11_checked box30664_8_gram12_checked

def box30664_8_gram6 : Tree 12 := .split 4 0x529797b675b6b276 9 11 (-191754433611339) box30664_8_gram7 box30664_8_gram10
private theorem box30664_8_gram6_checked : box30664_8_gram6.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box30664_8_gram6_run box30664_8_gram6_left_eq box30664_8_gram6_right_eq box30664_8_gram7_checked box30664_8_gram10_checked

private def box30664_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram5_right.bind (run row30664Orientation.signs 4 0x439797b6b2765276))).map Grid.toRows)
private def box30664_8_gram13_run0 : Option (Grid 12) := box30664_8_gram13_run0Rows.map Grid.ofRows
private theorem box30664_8_gram13_run0_eq : (box30664_8_gram5_right.bind (run row30664Orientation.signs 4 0x439797b6b2765276)) = box30664_8_gram13_run0 := by decide +kernel

private theorem box30664_8_gram13_run : box30664_8_gram5_right.bind (run row30664Orientation.signs 4 0x439797b6b2765276) = box30664_8_gram13_run0 :=
  box30664_8_gram13_run0_eq

private def box30664_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram13_run0 0 0 9 11 (-191754433611339) false).map Grid.toRows)
private def box30664_8_gram13_left : Option (Grid 12) := box30664_8_gram13_leftRows.map Grid.ofRows
private theorem box30664_8_gram13_left_eq : splitChild? row30664Orientation.signs box30664_8_gram13_run0 0 0 9 11 (-191754433611339) false = box30664_8_gram13_left := by decide +kernel

private def box30664_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram13_run0 0 0 9 11 (-191754433611339) true).map Grid.toRows)
private def box30664_8_gram13_right : Option (Grid 12) := box30664_8_gram13_rightRows.map Grid.ofRows
private theorem box30664_8_gram13_right_eq : splitChild? row30664Orientation.signs box30664_8_gram13_run0 0 0 9 11 (-191754433611339) true = box30664_8_gram13_right := by decide +kernel

private def box30664_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram13_left.bind (run row30664Orientation.signs 30 0x86a5a86386a5b473a8635492409242b773b686a5b473a86363a973b6a6b586a5a593a86363a953b853b6a6b563a97194a6b9b3a997b692b652b6b596))).map Grid.toRows)
private def box30664_8_gram14_run0 : Option (Grid 12) := box30664_8_gram14_run0Rows.map Grid.ofRows
private theorem box30664_8_gram14_run0_eq : (box30664_8_gram13_left.bind (run row30664Orientation.signs 30 0x86a5a86386a5b473a8635492409242b773b686a5b473a86363a973b6a6b586a5a593a86363a953b853b6a6b563a97194a6b9b3a997b692b652b6b596)) = box30664_8_gram14_run0 := by decide +kernel

private theorem box30664_8_gram14_run : box30664_8_gram13_left.bind (run row30664Orientation.signs 30 0x86a5a86386a5b473a8635492409242b773b686a5b473a86363a973b6a6b586a5a593a86363a953b853b6a6b563a97194a6b9b3a997b692b652b6b596) = box30664_8_gram14_run0 :=
  box30664_8_gram14_run0_eq

private def box30664_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram14_run0 0 0 6 7 (105438220737364) false).map Grid.toRows)
private def box30664_8_gram14_left : Option (Grid 12) := box30664_8_gram14_leftRows.map Grid.ofRows
private theorem box30664_8_gram14_left_eq : splitChild? row30664Orientation.signs box30664_8_gram14_run0 0 0 6 7 (105438220737364) false = box30664_8_gram14_left := by decide +kernel

private def box30664_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram14_run0 0 0 6 7 (105438220737364) true).map Grid.toRows)
private def box30664_8_gram14_right : Option (Grid 12) := box30664_8_gram14_rightRows.map Grid.ofRows
private theorem box30664_8_gram14_right_eq : splitChild? row30664Orientation.signs box30664_8_gram14_run0 0 0 6 7 (105438220737364) true = box30664_8_gram14_right := by decide +kernel

private def box30664_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram14_left.bind (run row30664Orientation.signs 19 0x73b6738686a576b38673a86363b773b6738686a58695a5939873a86353b863b797b67386b876))).map Grid.toRows)
private def box30664_8_gram15_run0 : Option (Grid 12) := box30664_8_gram15_run0Rows.map Grid.ofRows
private theorem box30664_8_gram15_run0_eq : (box30664_8_gram14_left.bind (run row30664Orientation.signs 19 0x73b6738686a576b38673a86363b773b6738686a58695a5939873a86353b863b797b67386b876)) = box30664_8_gram15_run0 := by decide +kernel

private theorem box30664_8_gram15_run : box30664_8_gram14_left.bind (run row30664Orientation.signs 19 0x73b6738686a576b38673a86363b773b6738686a58695a5939873a86353b863b797b67386b876) = box30664_8_gram15_run0 :=
  box30664_8_gram15_run0_eq

def box30664_8_gram15 : Tree 12 := .close 19 0x73b6738686a576b38673a86363b773b6738686a58695a5939873a86353b863b797b67386b876
private theorem box30664_8_gram15_checked : box30664_8_gram15.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box30664_8_gram15_run (by decide +kernel)

private def box30664_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram14_right.bind (run row30664Orientation.signs 32 0x308773b67386869563958095708598757054809375839873985354925092409294529052405153415241504154212190312043a953b842b77386b87686a586952194a5939873549250924092b452945291529052914250415421219053b842b74397219797b675b673b692b652b632b67386b876b276))).map Grid.toRows)
private def box30664_8_gram16_run0 : Option (Grid 12) := box30664_8_gram16_run0Rows.map Grid.ofRows
private theorem box30664_8_gram16_run0_eq : (box30664_8_gram14_right.bind (run row30664Orientation.signs 32 0x308773b67386869563958095708598757054809375839873985354925092409294529052405153415241504154212190312043a953b842b77386b87686a586952194a5939873549250924092b452945291529052914250415421219053b842b74397219797b675b673b692b652b632b67386b876b276)) = box30664_8_gram16_run0 := by decide +kernel

private def box30664_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram16_run0.bind (run row30664Orientation.signs 27 0x308773b67386869563958095708598757054809375839873985354925092409294529052405153415241504154212190312043a953b8))).map Grid.toRows)
private def box30664_8_gram16_run32 : Option (Grid 12) := box30664_8_gram16_run32Rows.map Grid.ofRows
private theorem box30664_8_gram16_run32_eq : (box30664_8_gram16_run0.bind (run row30664Orientation.signs 27 0x308773b67386869563958095708598757054809375839873985354925092409294529052405153415241504154212190312043a953b8)) = box30664_8_gram16_run32 := by decide +kernel

private theorem box30664_8_gram16_run : box30664_8_gram14_right.bind (run row30664Orientation.signs 59 0x308773b67386869563958095708598757054809375839873985354925092409294529052405153415241504154212190312043a953b842b77386b87686a586952194a5939873549250924092b452945291529052914250415421219053b842b74397219797b675b673b692b652b632b67386b876b276) = box30664_8_gram16_run32 :=
  run_from_eq row30664Orientation.signs 32 27 0x308773b67386869563958095708598757054809375839873985354925092409294529052405153415241504154212190312043a953b842b77386b87686a586952194a5939873549250924092b452945291529052914250415421219053b842b74397219797b675b673b692b652b632b67386b876b276 box30664_8_gram16_run0_eq (box30664_8_gram16_run32_eq)

def box30664_8_gram16 : Tree 12 := .close 59 0x308773b67386869563958095708598757054809375839873985354925092409294529052405153415241504154212190312043a953b842b77386b87686a586952194a5939873549250924092b452945291529052914250415421219053b842b74397219797b675b673b692b652b632b67386b876b276
private theorem box30664_8_gram16_checked : box30664_8_gram16.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box30664_8_gram16_run (by decide +kernel)

def box30664_8_gram14 : Tree 12 := .split 30 0x86a5a86386a5b473a8635492409242b773b686a5b473a86363a973b6a6b586a5a593a86363a953b853b6a6b563a97194a6b9b3a997b692b652b6b596 6 7 (105438220737364) box30664_8_gram15 box30664_8_gram16
private theorem box30664_8_gram14_checked : box30664_8_gram14.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box30664_8_gram14_run box30664_8_gram14_left_eq box30664_8_gram14_right_eq box30664_8_gram15_checked box30664_8_gram16_checked

private def box30664_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram13_right.bind (run row30664Orientation.signs 32 0xb187b8a58195a893a5938193b153b1439143b1524391529098505320312053b832b643a680952194b17480b371925092b052504154ba63a998b5a6b5817571944092219094baa6b9a5b9b3a964b742b7649797b675b692b652b6b596b492))).map Grid.toRows)
private def box30664_8_gram17_run0 : Option (Grid 12) := box30664_8_gram17_run0Rows.map Grid.ofRows
private theorem box30664_8_gram17_run0_eq : (box30664_8_gram13_right.bind (run row30664Orientation.signs 32 0xb187b8a58195a893a5938193b153b1439143b1524391529098505320312053b832b643a680952194b17480b371925092b052504154ba63a998b5a6b5817571944092219094baa6b9a5b9b3a964b742b7649797b675b692b652b6b596b492)) = box30664_8_gram17_run0 := by decide +kernel

private def box30664_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram17_run0.bind (run row30664Orientation.signs 15 0xb187b8a58195a893a5938193b153b1439143b15243915290985053203120))).map Grid.toRows)
private def box30664_8_gram17_run32 : Option (Grid 12) := box30664_8_gram17_run32Rows.map Grid.ofRows
private theorem box30664_8_gram17_run32_eq : (box30664_8_gram17_run0.bind (run row30664Orientation.signs 15 0xb187b8a58195a893a5938193b153b1439143b15243915290985053203120)) = box30664_8_gram17_run32 := by decide +kernel

private theorem box30664_8_gram17_run : box30664_8_gram13_right.bind (run row30664Orientation.signs 47 0xb187b8a58195a893a5938193b153b1439143b1524391529098505320312053b832b643a680952194b17480b371925092b052504154ba63a998b5a6b5817571944092219094baa6b9a5b9b3a964b742b7649797b675b692b652b6b596b492) = box30664_8_gram17_run32 :=
  run_from_eq row30664Orientation.signs 32 15 0xb187b8a58195a893a5938193b153b1439143b1524391529098505320312053b832b643a680952194b17480b371925092b052504154ba63a998b5a6b5817571944092219094baa6b9a5b9b3a964b742b7649797b675b692b652b6b596b492 box30664_8_gram17_run0_eq (box30664_8_gram17_run32_eq)

def box30664_8_gram17 : Tree 12 := .close 47 0xb187b8a58195a893a5938193b153b1439143b1524391529098505320312053b832b643a680952194b17480b371925092b052504154ba63a998b5a6b5817571944092219094baa6b9a5b9b3a964b742b7649797b675b692b652b6b596b492
private theorem box30664_8_gram17_checked : box30664_8_gram17.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box30664_8_gram17_run (by decide +kernel)

def box30664_8_gram13 : Tree 12 := .split 4 0x439797b6b2765276 9 11 (-191754433611339) box30664_8_gram14 box30664_8_gram17
private theorem box30664_8_gram13_checked : box30664_8_gram13.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box30664_8_gram13_run box30664_8_gram13_left_eq box30664_8_gram13_right_eq box30664_8_gram14_checked box30664_8_gram17_checked

def box30664_8_gram5 : Tree 12 := .split 2 0x75b6b596 6 7 (94017899261326) box30664_8_gram6 box30664_8_gram13
private theorem box30664_8_gram5_checked : box30664_8_gram5.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box30664_8_gram5_run box30664_8_gram5_left_eq box30664_8_gram5_right_eq box30664_8_gram6_checked box30664_8_gram13_checked

private def box30664_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram4_right.bind (run row30664Orientation.signs 28 0x431031b5b185b1a4a1938193312073b632b68695a19471942194b192409194ba63a953b898b5a6b5b8a5b195b4922190b3a997b692b6b596))).map Grid.toRows)
private def box30664_8_gram18_run0 : Option (Grid 12) := box30664_8_gram18_run0Rows.map Grid.ofRows
private theorem box30664_8_gram18_run0_eq : (box30664_8_gram4_right.bind (run row30664Orientation.signs 28 0x431031b5b185b1a4a1938193312073b632b68695a19471942194b192409194ba63a953b898b5a6b5b8a5b195b4922190b3a997b692b6b596)) = box30664_8_gram18_run0 := by decide +kernel

private theorem box30664_8_gram18_run : box30664_8_gram4_right.bind (run row30664Orientation.signs 28 0x431031b5b185b1a4a1938193312073b632b68695a19471942194b192409194ba63a953b898b5a6b5b8a5b195b4922190b3a997b692b6b596) = box30664_8_gram18_run0 :=
  box30664_8_gram18_run0_eq

private def box30664_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram18_run0 0 0 6 7 (94017899261326) false).map Grid.toRows)
private def box30664_8_gram18_left : Option (Grid 12) := box30664_8_gram18_leftRows.map Grid.ofRows
private theorem box30664_8_gram18_left_eq : splitChild? row30664Orientation.signs box30664_8_gram18_run0 0 0 6 7 (94017899261326) false = box30664_8_gram18_left := by decide +kernel

private def box30664_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram18_run0 0 0 6 7 (94017899261326) true).map Grid.toRows)
private def box30664_8_gram18_right : Option (Grid 12) := box30664_8_gram18_rightRows.map Grid.ofRows
private theorem box30664_8_gram18_right_eq : splitChild? row30664Orientation.signs box30664_8_gram18_run0 0 0 6 7 (94017899261326) true = box30664_8_gram18_right := by decide +kernel

private def box30664_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram18_left.bind (run row30664Orientation.signs 29 0x42b7b4878476b8a5a593b4738463b472647253b143914291b4312190912064b76497b27631b5b18581939873b17390737092973197b673b67386))).map Grid.toRows)
private def box30664_8_gram19_run0 : Option (Grid 12) := box30664_8_gram19_run0Rows.map Grid.ofRows
private theorem box30664_8_gram19_run0_eq : (box30664_8_gram18_left.bind (run row30664Orientation.signs 29 0x42b7b4878476b8a5a593b4738463b472647253b143914291b4312190912064b76497b27631b5b18581939873b17390737092973197b673b67386)) = box30664_8_gram19_run0 := by decide +kernel

private theorem box30664_8_gram19_run : box30664_8_gram18_left.bind (run row30664Orientation.signs 29 0x42b7b4878476b8a5a593b4738463b472647253b143914291b4312190912064b76497b27631b5b18581939873b17390737092973197b673b67386) = box30664_8_gram19_run0 :=
  box30664_8_gram19_run0_eq

def box30664_8_gram19 : Tree 12 := .close 29 0x42b7b4878476b8a5a593b4738463b472647253b143914291b4312190912064b76497b27631b5b18581939873b17390737092973197b673b67386
private theorem box30664_8_gram19_checked : box30664_8_gram19.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box30664_8_gram19_run (by decide +kernel)

private def box30664_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram18_right.bind (run row30664Orientation.signs 20 0x21966195916561b3b1539143614353b1439121909120312064b7649792b632b6b27631b5b1a4a193))).map Grid.toRows)
private def box30664_8_gram20_run0 : Option (Grid 12) := box30664_8_gram20_run0Rows.map Grid.ofRows
private theorem box30664_8_gram20_run0_eq : (box30664_8_gram18_right.bind (run row30664Orientation.signs 20 0x21966195916561b3b1539143614353b1439121909120312064b7649792b632b6b27631b5b1a4a193)) = box30664_8_gram20_run0 := by decide +kernel

private theorem box30664_8_gram20_run : box30664_8_gram18_right.bind (run row30664Orientation.signs 20 0x21966195916561b3b1539143614353b1439121909120312064b7649792b632b6b27631b5b1a4a193) = box30664_8_gram20_run0 :=
  box30664_8_gram20_run0_eq

def box30664_8_gram20 : Tree 12 := .close 20 0x21966195916561b3b1539143614353b1439121909120312064b7649792b632b6b27631b5b1a4a193
private theorem box30664_8_gram20_checked : box30664_8_gram20.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box30664_8_gram20_run (by decide +kernel)

def box30664_8_gram18 : Tree 12 := .split 28 0x431031b5b185b1a4a1938193312073b632b68695a19471942194b192409194ba63a953b898b5a6b5b8a5b195b4922190b3a997b692b6b596 6 7 (94017899261326) box30664_8_gram19 box30664_8_gram20
private theorem box30664_8_gram18_checked : box30664_8_gram18.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box30664_8_gram18_run box30664_8_gram18_left_eq box30664_8_gram18_right_eq box30664_8_gram19_checked box30664_8_gram20_checked

def box30664_8_gram4 : Tree 12 := .split 1 0xb276 9 11 (-175287753200971) box30664_8_gram5 box30664_8_gram18
private theorem box30664_8_gram4_checked : box30664_8_gram4.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box30664_8_gram4_run box30664_8_gram4_left_eq box30664_8_gram4_right_eq box30664_8_gram5_checked box30664_8_gram18_checked

def box30664_8_gram2 : Tree 12 := .split 1 0x98b6 6 7 (71177256309250) box30664_8_gram3 box30664_8_gram4
private theorem box30664_8_gram2_checked : box30664_8_gram2.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box30664_8_gram2_run box30664_8_gram2_left_eq box30664_8_gram2_right_eq box30664_8_gram3_checked box30664_8_gram4_checked

private def box30664_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram1_right.bind (run row30664Orientation.signs 32 0xb130312032b62194b153b053b19250412190312094ba54ba53b9b3a9a5b853a892b632b6b596b985b1942194b094b492b092409294bab3a963a992b6b596b985b2949853b492a6b953b9b596b294))).map Grid.toRows)
private def box30664_8_gram21_run0 : Option (Grid 12) := box30664_8_gram21_run0Rows.map Grid.ofRows
private theorem box30664_8_gram21_run0_eq : (box30664_8_gram1_right.bind (run row30664Orientation.signs 32 0xb130312032b62194b153b053b19250412190312094ba54ba53b9b3a9a5b853a892b632b6b596b985b1942194b094b492b092409294bab3a963a992b6b596b985b2949853b492a6b953b9b596b294)) = box30664_8_gram21_run0 := by decide +kernel

private def box30664_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram21_run0.bind (run row30664Orientation.signs 7 0xb130312032b62194b153b053b192))).map Grid.toRows)
private def box30664_8_gram21_run32 : Option (Grid 12) := box30664_8_gram21_run32Rows.map Grid.ofRows
private theorem box30664_8_gram21_run32_eq : (box30664_8_gram21_run0.bind (run row30664Orientation.signs 7 0xb130312032b62194b153b053b192)) = box30664_8_gram21_run32 := by decide +kernel

private theorem box30664_8_gram21_run : box30664_8_gram1_right.bind (run row30664Orientation.signs 39 0xb130312032b62194b153b053b19250412190312094ba54ba53b9b3a9a5b853a892b632b6b596b985b1942194b094b492b092409294bab3a963a992b6b596b985b2949853b492a6b953b9b596b294) = box30664_8_gram21_run32 :=
  run_from_eq row30664Orientation.signs 32 7 0xb130312032b62194b153b053b19250412190312094ba54ba53b9b3a9a5b853a892b632b6b596b985b1942194b094b492b092409294bab3a963a992b6b596b985b2949853b492a6b953b9b596b294 box30664_8_gram21_run0_eq (box30664_8_gram21_run32_eq)

def box30664_8_gram21 : Tree 12 := .close 39 0xb130312032b62194b153b053b19250412190312094ba54ba53b9b3a9a5b853a892b632b6b596b985b1942194b094b492b092409294bab3a963a992b6b596b985b2949853b492a6b953b9b596b294
private theorem box30664_8_gram21_checked : box30664_8_gram21.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box30664_8_gram21_run (by decide +kernel)

def box30664_8_gram1 : Tree 12 := .split 0 0x0 9 11 (-142354392380234) box30664_8_gram2 box30664_8_gram21
theorem box30664_8_gram1_checked : box30664_8_gram1.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box30664_8_gram1_run box30664_8_gram1_left_eq box30664_8_gram1_right_eq box30664_8_gram2_checked box30664_8_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
