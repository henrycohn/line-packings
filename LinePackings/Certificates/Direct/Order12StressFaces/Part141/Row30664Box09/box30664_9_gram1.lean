module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box09.Bounds

/-! # Gram checks for row 30664 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30664_9_gram1_run : box30664_9_gram0_left.bind (run row30664Orientation.signs 0 0x0) = box30664_9_gram0_left :=
  run_from_zero row30664Orientation.signs 0 box30664_9_gram0_left

private def box30664_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_9_gram0_left 0 0 9 11 (-138922505561579) false).map Grid.toRows)
private def box30664_9_gram1_left : Option (Grid 12) := box30664_9_gram1_leftRows.map Grid.ofRows
private theorem box30664_9_gram1_left_eq : splitChild? row30664Orientation.signs box30664_9_gram0_left 0 0 9 11 (-138922505561579) false = box30664_9_gram1_left := by decide +kernel

private def box30664_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_9_gram0_left 0 0 9 11 (-138922505561579) true).map Grid.toRows)
private def box30664_9_gram1_right : Option (Grid 12) := box30664_9_gram1_rightRows.map Grid.ofRows
private theorem box30664_9_gram1_right_eq : splitChild? row30664Orientation.signs box30664_9_gram0_left 0 0 9 11 (-138922505561579) true = box30664_9_gram1_right := by decide +kernel

private theorem box30664_9_gram2_run : box30664_9_gram1_left.bind (run row30664Orientation.signs 0 0x0) = box30664_9_gram1_left :=
  run_from_zero row30664Orientation.signs 0 box30664_9_gram1_left

private def box30664_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_9_gram1_left 0 0 6 7 (72088758595503) false).map Grid.toRows)
private def box30664_9_gram2_left : Option (Grid 12) := box30664_9_gram2_leftRows.map Grid.ofRows
private theorem box30664_9_gram2_left_eq : splitChild? row30664Orientation.signs box30664_9_gram1_left 0 0 6 7 (72088758595503) false = box30664_9_gram2_left := by decide +kernel

private def box30664_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_9_gram1_left 0 0 6 7 (72088758595503) true).map Grid.toRows)
private def box30664_9_gram2_right : Option (Grid 12) := box30664_9_gram2_rightRows.map Grid.ofRows
private theorem box30664_9_gram2_right_eq : splitChild? row30664Orientation.signs box30664_9_gram1_left 0 0 6 7 (72088758595503) true = box30664_9_gram2_right := by decide +kernel

private def box30664_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram2_left.bind (run row30664Orientation.signs 11 0xb27676b2b27676b2b27676b2b27676b2b27676b2b276))).map Grid.toRows)
private def box30664_9_gram3_run0 : Option (Grid 12) := box30664_9_gram3_run0Rows.map Grid.ofRows
private theorem box30664_9_gram3_run0_eq : (box30664_9_gram2_left.bind (run row30664Orientation.signs 11 0xb27676b2b27676b2b27676b2b27676b2b27676b2b276)) = box30664_9_gram3_run0 := by decide +kernel

private theorem box30664_9_gram3_run : box30664_9_gram2_left.bind (run row30664Orientation.signs 11 0xb27676b2b27676b2b27676b2b27676b2b27676b2b276) = box30664_9_gram3_run0 :=
  box30664_9_gram3_run0_eq

def box30664_9_gram3 : Tree 12 := .close 11 0xb27676b2b27676b2b27676b2b27676b2b27676b2b276
private theorem box30664_9_gram3_checked : box30664_9_gram3.checkToFrom row30664Orientation.signs (fun _ => false) box30664_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box30664_9_gram3_run (by decide +kernel)

private def box30664_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram2_right.bind (run row30664Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30664_9_gram4_run0 : Option (Grid 12) := box30664_9_gram4_run0Rows.map Grid.ofRows
private theorem box30664_9_gram4_run0_eq : (box30664_9_gram2_right.bind (run row30664Orientation.signs 1 0xb276)) = box30664_9_gram4_run0 := by decide +kernel

private theorem box30664_9_gram4_run : box30664_9_gram2_right.bind (run row30664Orientation.signs 1 0xb276) = box30664_9_gram4_run0 :=
  box30664_9_gram4_run0_eq

private def box30664_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_9_gram4_run0 0 0 9 11 (-173756527745110) false).map Grid.toRows)
private def box30664_9_gram4_left : Option (Grid 12) := box30664_9_gram4_leftRows.map Grid.ofRows
private theorem box30664_9_gram4_left_eq : splitChild? row30664Orientation.signs box30664_9_gram4_run0 0 0 9 11 (-173756527745110) false = box30664_9_gram4_left := by decide +kernel

private def box30664_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_9_gram4_run0 0 0 9 11 (-173756527745110) true).map Grid.toRows)
private def box30664_9_gram4_right : Option (Grid 12) := box30664_9_gram4_rightRows.map Grid.ofRows
private theorem box30664_9_gram4_right_eq : splitChild? row30664Orientation.signs box30664_9_gram4_run0 0 0 9 11 (-173756527745110) true = box30664_9_gram4_right := by decide +kernel

private def box30664_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram4_left.bind (run row30664Orientation.signs 2 0x75b6b596))).map Grid.toRows)
private def box30664_9_gram5_run0 : Option (Grid 12) := box30664_9_gram5_run0Rows.map Grid.ofRows
private theorem box30664_9_gram5_run0_eq : (box30664_9_gram4_left.bind (run row30664Orientation.signs 2 0x75b6b596)) = box30664_9_gram5_run0 := by decide +kernel

private theorem box30664_9_gram5_run : box30664_9_gram4_left.bind (run row30664Orientation.signs 2 0x75b6b596) = box30664_9_gram5_run0 :=
  box30664_9_gram5_run0_eq

private def box30664_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_9_gram5_run0 0 0 6 7 (94839057151026) false).map Grid.toRows)
private def box30664_9_gram5_left : Option (Grid 12) := box30664_9_gram5_leftRows.map Grid.ofRows
private theorem box30664_9_gram5_left_eq : splitChild? row30664Orientation.signs box30664_9_gram5_run0 0 0 6 7 (94839057151026) false = box30664_9_gram5_left := by decide +kernel

private def box30664_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_9_gram5_run0 0 0 6 7 (94839057151026) true).map Grid.toRows)
private def box30664_9_gram5_right : Option (Grid 12) := box30664_9_gram5_rightRows.map Grid.ofRows
private theorem box30664_9_gram5_right_eq : splitChild? row30664Orientation.signs box30664_9_gram5_run0 0 0 6 7 (94839057151026) true = box30664_9_gram5_right := by decide +kernel

private def box30664_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram5_left.bind (run row30664Orientation.signs 2 0x527675b6))).map Grid.toRows)
private def box30664_9_gram6_run0 : Option (Grid 12) := box30664_9_gram6_run0Rows.map Grid.ofRows
private theorem box30664_9_gram6_run0_eq : (box30664_9_gram5_left.bind (run row30664Orientation.signs 2 0x527675b6)) = box30664_9_gram6_run0 := by decide +kernel

private theorem box30664_9_gram6_run : box30664_9_gram5_left.bind (run row30664Orientation.signs 2 0x527675b6) = box30664_9_gram6_run0 :=
  box30664_9_gram6_run0_eq

private def box30664_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_9_gram6_run0 0 0 9 11 (-191173538836875) false).map Grid.toRows)
private def box30664_9_gram6_left : Option (Grid 12) := box30664_9_gram6_leftRows.map Grid.ofRows
private theorem box30664_9_gram6_left_eq : splitChild? row30664Orientation.signs box30664_9_gram6_run0 0 0 9 11 (-191173538836875) false = box30664_9_gram6_left := by decide +kernel

private def box30664_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_9_gram6_run0 0 0 9 11 (-191173538836875) true).map Grid.toRows)
private def box30664_9_gram6_right : Option (Grid 12) := box30664_9_gram6_rightRows.map Grid.ofRows
private theorem box30664_9_gram6_right_eq : splitChild? row30664Orientation.signs box30664_9_gram6_run0 0 0 9 11 (-191173538836875) true = box30664_9_gram6_right := by decide +kernel

private def box30664_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram6_left.bind (run row30664Orientation.signs 3 0xa6b9b3a9b596))).map Grid.toRows)
private def box30664_9_gram7_run0 : Option (Grid 12) := box30664_9_gram7_run0Rows.map Grid.ofRows
private theorem box30664_9_gram7_run0_eq : (box30664_9_gram6_left.bind (run row30664Orientation.signs 3 0xa6b9b3a9b596)) = box30664_9_gram7_run0 := by decide +kernel

private theorem box30664_9_gram7_run : box30664_9_gram6_left.bind (run row30664Orientation.signs 3 0xa6b9b3a9b596) = box30664_9_gram7_run0 :=
  box30664_9_gram7_run0_eq

private def box30664_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_9_gram7_run0 0 0 6 7 (83463907873264) false).map Grid.toRows)
private def box30664_9_gram7_left : Option (Grid 12) := box30664_9_gram7_leftRows.map Grid.ofRows
private theorem box30664_9_gram7_left_eq : splitChild? row30664Orientation.signs box30664_9_gram7_run0 0 0 6 7 (83463907873264) false = box30664_9_gram7_left := by decide +kernel

private def box30664_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_9_gram7_run0 0 0 6 7 (83463907873264) true).map Grid.toRows)
private def box30664_9_gram7_right : Option (Grid 12) := box30664_9_gram7_rightRows.map Grid.ofRows
private theorem box30664_9_gram7_right_eq : splitChild? row30664Orientation.signs box30664_9_gram7_run0 0 0 6 7 (83463907873264) true = box30664_9_gram7_right := by decide +kernel

private def box30664_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram7_left.bind (run row30664Orientation.signs 19 0x63b773b6738686a5a863a592a2b586a5a863a59263a9a6b5a2b586a5a592a2b592b652b6b276))).map Grid.toRows)
private def box30664_9_gram8_run0 : Option (Grid 12) := box30664_9_gram8_run0Rows.map Grid.ofRows
private theorem box30664_9_gram8_run0_eq : (box30664_9_gram7_left.bind (run row30664Orientation.signs 19 0x63b773b6738686a5a863a592a2b586a5a863a59263a9a6b5a2b586a5a592a2b592b652b6b276)) = box30664_9_gram8_run0 := by decide +kernel

private theorem box30664_9_gram8_run : box30664_9_gram7_left.bind (run row30664Orientation.signs 19 0x63b773b6738686a5a863a592a2b586a5a863a59263a9a6b5a2b586a5a592a2b592b652b6b276) = box30664_9_gram8_run0 :=
  box30664_9_gram8_run0_eq

private def box30664_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_9_gram8_run0 0 0 9 11 (-199882044382758) false).map Grid.toRows)
private def box30664_9_gram8_left : Option (Grid 12) := box30664_9_gram8_leftRows.map Grid.ofRows
private theorem box30664_9_gram8_left_eq : splitChild? row30664Orientation.signs box30664_9_gram8_run0 0 0 9 11 (-199882044382758) false = box30664_9_gram8_left := by decide +kernel

private def box30664_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_9_gram8_run0 0 0 9 11 (-199882044382758) true).map Grid.toRows)
private def box30664_9_gram8_right : Option (Grid 12) := box30664_9_gram8_rightRows.map Grid.ofRows
private theorem box30664_9_gram8_right_eq : splitChild? row30664Orientation.signs box30664_9_gram8_run0 0 0 9 11 (-199882044382758) true = box30664_9_gram8_right := by decide +kernel

private def box30664_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram8_left.bind (run row30664Orientation.signs 14 0x63b7b38773b67386b8a586a5a86363b7738686a5a863a6b963b9b3a9))).map Grid.toRows)
private def box30664_9_gram9_run0 : Option (Grid 12) := box30664_9_gram9_run0Rows.map Grid.ofRows
private theorem box30664_9_gram9_run0_eq : (box30664_9_gram8_left.bind (run row30664Orientation.signs 14 0x63b7b38773b67386b8a586a5a86363b7738686a5a863a6b963b9b3a9)) = box30664_9_gram9_run0 := by decide +kernel

private theorem box30664_9_gram9_run : box30664_9_gram8_left.bind (run row30664Orientation.signs 14 0x63b7b38773b67386b8a586a5a86363b7738686a5a863a6b963b9b3a9) = box30664_9_gram9_run0 :=
  box30664_9_gram9_run0_eq

def box30664_9_gram9 : Tree 12 := .close 14 0x63b7b38773b67386b8a586a5a86363b7738686a5a863a6b963b9b3a9
private theorem box30664_9_gram9_checked : box30664_9_gram9.checkToFrom row30664Orientation.signs (fun _ => false) box30664_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box30664_9_gram9_run (by decide +kernel)

private def box30664_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram8_right.bind (run row30664Orientation.signs 32 0x84a28472843242512130321082b732b742973197219773b67386a2b5b8a586a58695829571949873a8635492987294baa6b9a5b963b9b3a9b497429797b673b692b652b6b596738686a582a5a863))).map Grid.toRows)
private def box30664_9_gram10_run0 : Option (Grid 12) := box30664_9_gram10_run0Rows.map Grid.ofRows
private theorem box30664_9_gram10_run0_eq : (box30664_9_gram8_right.bind (run row30664Orientation.signs 32 0x84a28472843242512130321082b732b742973197219773b67386a2b5b8a586a58695829571949873a8635492987294baa6b9a5b963b9b3a9b497429797b673b692b652b6b596738686a582a5a863)) = box30664_9_gram10_run0 := by decide +kernel

private def box30664_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram10_run0.bind (run row30664Orientation.signs 7 0x84a28472843242512130321082b7))).map Grid.toRows)
private def box30664_9_gram10_run32 : Option (Grid 12) := box30664_9_gram10_run32Rows.map Grid.ofRows
private theorem box30664_9_gram10_run32_eq : (box30664_9_gram10_run0.bind (run row30664Orientation.signs 7 0x84a28472843242512130321082b7)) = box30664_9_gram10_run32 := by decide +kernel

private theorem box30664_9_gram10_run : box30664_9_gram8_right.bind (run row30664Orientation.signs 39 0x84a28472843242512130321082b732b742973197219773b67386a2b5b8a586a58695829571949873a8635492987294baa6b9a5b963b9b3a9b497429797b673b692b652b6b596738686a582a5a863) = box30664_9_gram10_run32 :=
  run_from_eq row30664Orientation.signs 32 7 0x84a28472843242512130321082b732b742973197219773b67386a2b5b8a586a58695829571949873a8635492987294baa6b9a5b963b9b3a9b497429797b673b692b652b6b596738686a582a5a863 box30664_9_gram10_run0_eq (box30664_9_gram10_run32_eq)

def box30664_9_gram10 : Tree 12 := .close 39 0x84a28472843242512130321082b732b742973197219773b67386a2b5b8a586a58695829571949873a8635492987294baa6b9a5b963b9b3a9b497429797b673b692b652b6b596738686a582a5a863
private theorem box30664_9_gram10_checked : box30664_9_gram10.checkToFrom row30664Orientation.signs (fun _ => false) box30664_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box30664_9_gram10_run (by decide +kernel)

def box30664_9_gram8 : Tree 12 := .split 19 0x63b773b6738686a5a863a592a2b586a5a863a59263a9a6b5a2b586a5a592a2b592b652b6b276 9 11 (-199882044382758) box30664_9_gram9 box30664_9_gram10
private theorem box30664_9_gram8_checked : box30664_9_gram8.checkToFrom row30664Orientation.signs (fun _ => false) box30664_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box30664_9_gram8_run box30664_9_gram8_left_eq box30664_9_gram8_right_eq box30664_9_gram9_checked box30664_9_gram10_checked

private def box30664_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram7_right.bind (run row30664Orientation.signs 31 0x63b773b6738686a5a86363b773b6738686a5a86363b7738686a5a863a59273b6a2b586a5a863a592a2b586a5a863a59263a9a6b5a2b586a592b652b6b276))).map Grid.toRows)
private def box30664_9_gram11_run0 : Option (Grid 12) := box30664_9_gram11_run0Rows.map Grid.ofRows
private theorem box30664_9_gram11_run0_eq : (box30664_9_gram7_right.bind (run row30664Orientation.signs 31 0x63b773b6738686a5a86363b773b6738686a5a86363b7738686a5a863a59273b6a2b586a5a863a592a2b586a5a863a59263a9a6b5a2b586a592b652b6b276)) = box30664_9_gram11_run0 := by decide +kernel

private theorem box30664_9_gram11_run : box30664_9_gram7_right.bind (run row30664Orientation.signs 31 0x63b773b6738686a5a86363b773b6738686a5a86363b7738686a5a863a59273b6a2b586a5a863a592a2b586a5a863a59263a9a6b5a2b586a592b652b6b276) = box30664_9_gram11_run0 :=
  box30664_9_gram11_run0_eq

private def box30664_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_9_gram11_run0 0 0 9 11 (-199882044382758) false).map Grid.toRows)
private def box30664_9_gram11_left : Option (Grid 12) := box30664_9_gram11_leftRows.map Grid.ofRows
private theorem box30664_9_gram11_left_eq : splitChild? row30664Orientation.signs box30664_9_gram11_run0 0 0 9 11 (-199882044382758) false = box30664_9_gram11_left := by decide +kernel

private def box30664_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_9_gram11_run0 0 0 9 11 (-199882044382758) true).map Grid.toRows)
private def box30664_9_gram11_right : Option (Grid 12) := box30664_9_gram11_rightRows.map Grid.ofRows
private theorem box30664_9_gram11_right_eq : splitChild? row30664Orientation.signs box30664_9_gram11_run0 0 0 9 11 (-199882044382758) true = box30664_9_gram11_right := by decide +kernel

private def box30664_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram11_left.bind (run row30664Orientation.signs 21 0x63b7b38773b67386b876b8a586a586956395a893a59398739853a6b9538797b675b673b653b6b5967386))).map Grid.toRows)
private def box30664_9_gram12_run0 : Option (Grid 12) := box30664_9_gram12_run0Rows.map Grid.ofRows
private theorem box30664_9_gram12_run0_eq : (box30664_9_gram11_left.bind (run row30664Orientation.signs 21 0x63b7b38773b67386b876b8a586a586956395a893a59398739853a6b9538797b675b673b653b6b5967386)) = box30664_9_gram12_run0 := by decide +kernel

private theorem box30664_9_gram12_run : box30664_9_gram11_left.bind (run row30664Orientation.signs 21 0x63b7b38773b67386b876b8a586a586956395a893a59398739853a6b9538797b675b673b653b6b5967386) = box30664_9_gram12_run0 :=
  box30664_9_gram12_run0_eq

def box30664_9_gram12 : Tree 12 := .close 21 0x63b7b38773b67386b876b8a586a586956395a893a59398739853a6b9538797b675b673b653b6b5967386
private theorem box30664_9_gram12_checked : box30664_9_gram12.checkToFrom row30664Orientation.signs (fun _ => false) box30664_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box30664_9_gram12_run (by decide +kernel)

private def box30664_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram11_right.bind (run row30664Orientation.signs 11 0xb38773b67386b8a586a5a863a6b9a5b963b9b3a9b596))).map Grid.toRows)
private def box30664_9_gram13_run0 : Option (Grid 12) := box30664_9_gram13_run0Rows.map Grid.ofRows
private theorem box30664_9_gram13_run0_eq : (box30664_9_gram11_right.bind (run row30664Orientation.signs 11 0xb38773b67386b8a586a5a863a6b9a5b963b9b3a9b596)) = box30664_9_gram13_run0 := by decide +kernel

private theorem box30664_9_gram13_run : box30664_9_gram11_right.bind (run row30664Orientation.signs 11 0xb38773b67386b8a586a5a863a6b9a5b963b9b3a9b596) = box30664_9_gram13_run0 :=
  box30664_9_gram13_run0_eq

def box30664_9_gram13 : Tree 12 := .close 11 0xb38773b67386b8a586a5a863a6b9a5b963b9b3a9b596
private theorem box30664_9_gram13_checked : box30664_9_gram13.checkToFrom row30664Orientation.signs (fun _ => false) box30664_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box30664_9_gram13_run (by decide +kernel)

def box30664_9_gram11 : Tree 12 := .split 31 0x63b773b6738686a5a86363b773b6738686a5a86363b7738686a5a863a59273b6a2b586a5a863a592a2b586a5a863a59263a9a6b5a2b586a592b652b6b276 9 11 (-199882044382758) box30664_9_gram12 box30664_9_gram13
private theorem box30664_9_gram11_checked : box30664_9_gram11.checkToFrom row30664Orientation.signs (fun _ => false) box30664_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box30664_9_gram11_run box30664_9_gram11_left_eq box30664_9_gram11_right_eq box30664_9_gram12_checked box30664_9_gram13_checked

def box30664_9_gram7 : Tree 12 := .split 3 0xa6b9b3a9b596 6 7 (83463907873264) box30664_9_gram8 box30664_9_gram11
private theorem box30664_9_gram7_checked : box30664_9_gram7.checkToFrom row30664Orientation.signs (fun _ => false) box30664_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box30664_9_gram7_run box30664_9_gram7_left_eq box30664_9_gram7_right_eq box30664_9_gram8_checked box30664_9_gram11_checked

private def box30664_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram6_right.bind (run row30664Orientation.signs 11 0xa86363a973b653b6a6b5b8a5a6b9a5b9b3a998b6b596))).map Grid.toRows)
private def box30664_9_gram14_run0 : Option (Grid 12) := box30664_9_gram14_run0Rows.map Grid.ofRows
private theorem box30664_9_gram14_run0_eq : (box30664_9_gram6_right.bind (run row30664Orientation.signs 11 0xa86363a973b653b6a6b5b8a5a6b9a5b9b3a998b6b596)) = box30664_9_gram14_run0 := by decide +kernel

private theorem box30664_9_gram14_run : box30664_9_gram6_right.bind (run row30664Orientation.signs 11 0xa86363a973b653b6a6b5b8a5a6b9a5b9b3a998b6b596) = box30664_9_gram14_run0 :=
  box30664_9_gram14_run0_eq

private def box30664_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_9_gram14_run0 0 0 6 7 (83463907873264) false).map Grid.toRows)
private def box30664_9_gram14_left : Option (Grid 12) := box30664_9_gram14_leftRows.map Grid.ofRows
private theorem box30664_9_gram14_left_eq : splitChild? row30664Orientation.signs box30664_9_gram14_run0 0 0 6 7 (83463907873264) false = box30664_9_gram14_left := by decide +kernel

private def box30664_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_9_gram14_run0 0 0 6 7 (83463907873264) true).map Grid.toRows)
private def box30664_9_gram14_right : Option (Grid 12) := box30664_9_gram14_rightRows.map Grid.ofRows
private theorem box30664_9_gram14_right_eq : splitChild? row30664Orientation.signs box30664_9_gram14_run0 0 0 6 7 (83463907873264) true = box30664_9_gram14_right := by decide +kernel

private def box30664_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram14_left.bind (run row30664Orientation.signs 32 0x5421213054bab4a884b732b73197b3877386b8768476b8a5869571a4a893a793a593985384a2b472a15291524251b49052902190532063a953b87386b876b8a586a5869598739073a863a592509290525041409773b632b67386a6b5a2b586a58695709470b398739073a863a592b0524091504163a940977386a6b5a2b586a582a52194709470b39073a592549270924092b0524091504194bab4967386a2b586959873907354927092409294bab4976497429797b673b692b652b67386b2766472))).map Grid.toRows)
private def box30664_9_gram15_run0 : Option (Grid 12) := box30664_9_gram15_run0Rows.map Grid.ofRows
private theorem box30664_9_gram15_run0_eq : (box30664_9_gram14_left.bind (run row30664Orientation.signs 32 0x5421213054bab4a884b732b73197b3877386b8768476b8a5869571a4a893a793a593985384a2b472a15291524251b49052902190532063a953b87386b876b8a586a5869598739073a863a592509290525041409773b632b67386a6b5a2b586a58695709470b398739073a863a592b0524091504163a940977386a6b5a2b586a582a52194709470b39073a592549270924092b0524091504194bab4967386a2b586959873907354927092409294bab4976497429797b673b692b652b67386b2766472)) = box30664_9_gram15_run0 := by decide +kernel

private def box30664_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram15_run0.bind (run row30664Orientation.signs 32 0x5421213054bab4a884b732b73197b3877386b8768476b8a5869571a4a893a793a593985384a2b472a15291524251b49052902190532063a953b87386b876b8a586a5869598739073a863a592509290525041409773b632b67386a6b5a2b586a58695709470b398739073a863a592b0524091504163a940977386a6b5a2b586a582a5))).map Grid.toRows)
private def box30664_9_gram15_run32 : Option (Grid 12) := box30664_9_gram15_run32Rows.map Grid.ofRows
private theorem box30664_9_gram15_run32_eq : (box30664_9_gram15_run0.bind (run row30664Orientation.signs 32 0x5421213054bab4a884b732b73197b3877386b8768476b8a5869571a4a893a793a593985384a2b472a15291524251b49052902190532063a953b87386b876b8a586a5869598739073a863a592509290525041409773b632b67386a6b5a2b586a58695709470b398739073a863a592b0524091504163a940977386a6b5a2b586a582a5)) = box30664_9_gram15_run32 := by decide +kernel

private def box30664_9_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram15_run32.bind (run row30664Orientation.signs 32 0x5421213054bab4a884b732b73197b3877386b8768476b8a5869571a4a893a793a593985384a2b472a15291524251b49052902190532063a953b87386b876b8a586a5))).map Grid.toRows)
private def box30664_9_gram15_run64 : Option (Grid 12) := box30664_9_gram15_run64Rows.map Grid.ofRows
private theorem box30664_9_gram15_run64_eq : (box30664_9_gram15_run32.bind (run row30664Orientation.signs 32 0x5421213054bab4a884b732b73197b3877386b8768476b8a5869571a4a893a793a593985384a2b472a15291524251b49052902190532063a953b87386b876b8a586a5)) = box30664_9_gram15_run64 := by decide +kernel

private def box30664_9_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram15_run64.bind (run row30664Orientation.signs 1 0x5421))).map Grid.toRows)
private def box30664_9_gram15_run96 : Option (Grid 12) := box30664_9_gram15_run96Rows.map Grid.ofRows
private theorem box30664_9_gram15_run96_eq : (box30664_9_gram15_run64.bind (run row30664Orientation.signs 1 0x5421)) = box30664_9_gram15_run96 := by decide +kernel

private theorem box30664_9_gram15_run : box30664_9_gram14_left.bind (run row30664Orientation.signs 97 0x5421213054bab4a884b732b73197b3877386b8768476b8a5869571a4a893a793a593985384a2b472a15291524251b49052902190532063a953b87386b876b8a586a5869598739073a863a592509290525041409773b632b67386a6b5a2b586a58695709470b398739073a863a592b0524091504163a940977386a6b5a2b586a582a52194709470b39073a592549270924092b0524091504194bab4967386a2b586959873907354927092409294bab4976497429797b673b692b652b67386b2766472) = box30664_9_gram15_run96 :=
  run_from_eq row30664Orientation.signs 32 65 0x5421213054bab4a884b732b73197b3877386b8768476b8a5869571a4a893a793a593985384a2b472a15291524251b49052902190532063a953b87386b876b8a586a5869598739073a863a592509290525041409773b632b67386a6b5a2b586a58695709470b398739073a863a592b0524091504163a940977386a6b5a2b586a582a52194709470b39073a592549270924092b0524091504194bab4967386a2b586959873907354927092409294bab4976497429797b673b692b652b67386b2766472 box30664_9_gram15_run0_eq (run_from_eq row30664Orientation.signs 32 33 0x5421213054bab4a884b732b73197b3877386b8768476b8a5869571a4a893a793a593985384a2b472a15291524251b49052902190532063a953b87386b876b8a586a5869598739073a863a592509290525041409773b632b67386a6b5a2b586a58695709470b398739073a863a592b0524091504163a940977386a6b5a2b586a582a5 box30664_9_gram15_run32_eq (run_from_eq row30664Orientation.signs 32 1 0x5421213054bab4a884b732b73197b3877386b8768476b8a5869571a4a893a793a593985384a2b472a15291524251b49052902190532063a953b87386b876b8a586a5 box30664_9_gram15_run64_eq (box30664_9_gram15_run96_eq)))

def box30664_9_gram15 : Tree 12 := .close 97 0x5421213054bab4a884b732b73197b3877386b8768476b8a5869571a4a893a793a593985384a2b472a15291524251b49052902190532063a953b87386b876b8a586a5869598739073a863a592509290525041409773b632b67386a6b5a2b586a58695709470b398739073a863a592b0524091504163a940977386a6b5a2b586a582a52194709470b39073a592549270924092b0524091504194bab4967386a2b586959873907354927092409294bab4976497429797b673b692b652b67386b2766472
private theorem box30664_9_gram15_checked : box30664_9_gram15.checkToFrom row30664Orientation.signs (fun _ => false) box30664_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box30664_9_gram15_run (by decide +kernel)

private def box30664_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram14_right.bind (run row30664Orientation.signs 32 0xb38773b67386b8a586956395a893a5939853532053b8b876869550b39873b0737092b052504153b87386b87686957094987354924092409194ba42b7b497429797b673b692b652b632b67386b276))).map Grid.toRows)
private def box30664_9_gram16_run0 : Option (Grid 12) := box30664_9_gram16_run0Rows.map Grid.ofRows
private theorem box30664_9_gram16_run0_eq : (box30664_9_gram14_right.bind (run row30664Orientation.signs 32 0xb38773b67386b8a586956395a893a5939853532053b8b876869550b39873b0737092b052504153b87386b87686957094987354924092409194ba42b7b497429797b673b692b652b632b67386b276)) = box30664_9_gram16_run0 := by decide +kernel

private def box30664_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram16_run0.bind (run row30664Orientation.signs 7 0xb38773b67386b8a586956395a893))).map Grid.toRows)
private def box30664_9_gram16_run32 : Option (Grid 12) := box30664_9_gram16_run32Rows.map Grid.ofRows
private theorem box30664_9_gram16_run32_eq : (box30664_9_gram16_run0.bind (run row30664Orientation.signs 7 0xb38773b67386b8a586956395a893)) = box30664_9_gram16_run32 := by decide +kernel

private theorem box30664_9_gram16_run : box30664_9_gram14_right.bind (run row30664Orientation.signs 39 0xb38773b67386b8a586956395a893a5939853532053b8b876869550b39873b0737092b052504153b87386b87686957094987354924092409194ba42b7b497429797b673b692b652b632b67386b276) = box30664_9_gram16_run32 :=
  run_from_eq row30664Orientation.signs 32 7 0xb38773b67386b8a586956395a893a5939853532053b8b876869550b39873b0737092b052504153b87386b87686957094987354924092409194ba42b7b497429797b673b692b652b632b67386b276 box30664_9_gram16_run0_eq (box30664_9_gram16_run32_eq)

def box30664_9_gram16 : Tree 12 := .close 39 0xb38773b67386b8a586956395a893a5939853532053b8b876869550b39873b0737092b052504153b87386b87686957094987354924092409194ba42b7b497429797b673b692b652b632b67386b276
private theorem box30664_9_gram16_checked : box30664_9_gram16.checkToFrom row30664Orientation.signs (fun _ => false) box30664_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box30664_9_gram16_run (by decide +kernel)

def box30664_9_gram14 : Tree 12 := .split 11 0xa86363a973b653b6a6b5b8a5a6b9a5b9b3a998b6b596 6 7 (83463907873264) box30664_9_gram15 box30664_9_gram16
private theorem box30664_9_gram14_checked : box30664_9_gram14.checkToFrom row30664Orientation.signs (fun _ => false) box30664_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box30664_9_gram14_run box30664_9_gram14_left_eq box30664_9_gram14_right_eq box30664_9_gram15_checked box30664_9_gram16_checked

def box30664_9_gram6 : Tree 12 := .split 2 0x527675b6 9 11 (-191173538836875) box30664_9_gram7 box30664_9_gram14
private theorem box30664_9_gram6_checked : box30664_9_gram6.checkToFrom row30664Orientation.signs (fun _ => false) box30664_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box30664_9_gram6_run box30664_9_gram6_left_eq box30664_9_gram6_right_eq box30664_9_gram7_checked box30664_9_gram14_checked

private def box30664_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram5_right.bind (run row30664Orientation.signs 5 0xa2b5a2b652b6b2765276))).map Grid.toRows)
private def box30664_9_gram17_run0 : Option (Grid 12) := box30664_9_gram17_run0Rows.map Grid.ofRows
private theorem box30664_9_gram17_run0_eq : (box30664_9_gram5_right.bind (run row30664Orientation.signs 5 0xa2b5a2b652b6b2765276)) = box30664_9_gram17_run0 := by decide +kernel

private theorem box30664_9_gram17_run : box30664_9_gram5_right.bind (run row30664Orientation.signs 5 0xa2b5a2b652b6b2765276) = box30664_9_gram17_run0 :=
  box30664_9_gram17_run0_eq

private def box30664_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_9_gram17_run0 0 0 9 11 (-191173538836875) false).map Grid.toRows)
private def box30664_9_gram17_left : Option (Grid 12) := box30664_9_gram17_leftRows.map Grid.ofRows
private theorem box30664_9_gram17_left_eq : splitChild? row30664Orientation.signs box30664_9_gram17_run0 0 0 9 11 (-191173538836875) false = box30664_9_gram17_left := by decide +kernel

private def box30664_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_9_gram17_run0 0 0 9 11 (-191173538836875) true).map Grid.toRows)
private def box30664_9_gram17_right : Option (Grid 12) := box30664_9_gram17_rightRows.map Grid.ofRows
private theorem box30664_9_gram17_right_eq : splitChild? row30664Orientation.signs box30664_9_gram17_run0 0 0 9 11 (-191173538836875) true = box30664_9_gram17_right := by decide +kernel

private def box30664_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram17_left.bind (run row30664Orientation.signs 11 0xb47373b663a9a6b586a582a5a6b9a5b9b3a952b6b596))).map Grid.toRows)
private def box30664_9_gram18_run0 : Option (Grid 12) := box30664_9_gram18_run0Rows.map Grid.ofRows
private theorem box30664_9_gram18_run0_eq : (box30664_9_gram17_left.bind (run row30664Orientation.signs 11 0xb47373b663a9a6b586a582a5a6b9a5b9b3a952b6b596)) = box30664_9_gram18_run0 := by decide +kernel

private theorem box30664_9_gram18_run : box30664_9_gram17_left.bind (run row30664Orientation.signs 11 0xb47373b663a9a6b586a582a5a6b9a5b9b3a952b6b596) = box30664_9_gram18_run0 :=
  box30664_9_gram18_run0_eq

private def box30664_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_9_gram18_run0 0 0 6 7 (106214206428787) false).map Grid.toRows)
private def box30664_9_gram18_left : Option (Grid 12) := box30664_9_gram18_leftRows.map Grid.ofRows
private theorem box30664_9_gram18_left_eq : splitChild? row30664Orientation.signs box30664_9_gram18_run0 0 0 6 7 (106214206428787) false = box30664_9_gram18_left := by decide +kernel

private def box30664_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_9_gram18_run0 0 0 6 7 (106214206428787) true).map Grid.toRows)
private def box30664_9_gram18_right : Option (Grid 12) := box30664_9_gram18_rightRows.map Grid.ofRows
private theorem box30664_9_gram18_right_eq : splitChild? row30664Orientation.signs box30664_9_gram18_run0 0 0 6 7 (106214206428787) true = box30664_9_gram18_right := by decide +kernel

private def box30664_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram18_left.bind (run row30664Orientation.signs 12 0x86a5a863a5927386a2b5987297b673b692b652b6b2768276))).map Grid.toRows)
private def box30664_9_gram19_run0 : Option (Grid 12) := box30664_9_gram19_run0Rows.map Grid.ofRows
private theorem box30664_9_gram19_run0_eq : (box30664_9_gram18_left.bind (run row30664Orientation.signs 12 0x86a5a863a5927386a2b5987297b673b692b652b6b2768276)) = box30664_9_gram19_run0 := by decide +kernel

private theorem box30664_9_gram19_run : box30664_9_gram18_left.bind (run row30664Orientation.signs 12 0x86a5a863a5927386a2b5987297b673b692b652b6b2768276) = box30664_9_gram19_run0 :=
  box30664_9_gram19_run0_eq

private def box30664_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_9_gram19_run0 0 0 9 11 (-199882044382758) false).map Grid.toRows)
private def box30664_9_gram19_left : Option (Grid 12) := box30664_9_gram19_leftRows.map Grid.ofRows
private theorem box30664_9_gram19_left_eq : splitChild? row30664Orientation.signs box30664_9_gram19_run0 0 0 9 11 (-199882044382758) false = box30664_9_gram19_left := by decide +kernel

private def box30664_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_9_gram19_run0 0 0 9 11 (-199882044382758) true).map Grid.toRows)
private def box30664_9_gram19_right : Option (Grid 12) := box30664_9_gram19_rightRows.map Grid.ofRows
private theorem box30664_9_gram19_right_eq : splitChild? row30664Orientation.signs box30664_9_gram19_run0 0 0 9 11 (-199882044382758) true = box30664_9_gram19_right := by decide +kernel

private def box30664_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram19_left.bind (run row30664Orientation.signs 17 0xb3877386b876b8a586a586959873a863a6b9a5b963b9b3a9b5967386869598b39873))).map Grid.toRows)
private def box30664_9_gram20_run0 : Option (Grid 12) := box30664_9_gram20_run0Rows.map Grid.ofRows
private theorem box30664_9_gram20_run0_eq : (box30664_9_gram19_left.bind (run row30664Orientation.signs 17 0xb3877386b876b8a586a586959873a863a6b9a5b963b9b3a9b5967386869598b39873)) = box30664_9_gram20_run0 := by decide +kernel

private theorem box30664_9_gram20_run : box30664_9_gram19_left.bind (run row30664Orientation.signs 17 0xb3877386b876b8a586a586959873a863a6b9a5b963b9b3a9b5967386869598b39873) = box30664_9_gram20_run0 :=
  box30664_9_gram20_run0_eq

def box30664_9_gram20 : Tree 12 := .close 17 0xb3877386b876b8a586a586959873a863a6b9a5b963b9b3a9b5967386869598b39873
private theorem box30664_9_gram20_checked : box30664_9_gram20.checkToFrom row30664Orientation.signs (fun _ => false) box30664_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box30664_9_gram20_run (by decide +kernel)

private def box30664_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram19_right.bind (run row30664Orientation.signs 16 0xb2878276b8a586a5829598a3a8639872a6b9a5b963b9b3a997b692b652b6b596))).map Grid.toRows)
private def box30664_9_gram21_run0 : Option (Grid 12) := box30664_9_gram21_run0Rows.map Grid.ofRows
private theorem box30664_9_gram21_run0_eq : (box30664_9_gram19_right.bind (run row30664Orientation.signs 16 0xb2878276b8a586a5829598a3a8639872a6b9a5b963b9b3a997b692b652b6b596)) = box30664_9_gram21_run0 := by decide +kernel

private theorem box30664_9_gram21_run : box30664_9_gram19_right.bind (run row30664Orientation.signs 16 0xb2878276b8a586a5829598a3a8639872a6b9a5b963b9b3a997b692b652b6b596) = box30664_9_gram21_run0 :=
  box30664_9_gram21_run0_eq

def box30664_9_gram21 : Tree 12 := .close 16 0xb2878276b8a586a5829598a3a8639872a6b9a5b963b9b3a997b692b652b6b596
private theorem box30664_9_gram21_checked : box30664_9_gram21.checkToFrom row30664Orientation.signs (fun _ => false) box30664_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box30664_9_gram21_run (by decide +kernel)

def box30664_9_gram19 : Tree 12 := .split 12 0x86a5a863a5927386a2b5987297b673b692b652b6b2768276 9 11 (-199882044382758) box30664_9_gram20 box30664_9_gram21
private theorem box30664_9_gram19_checked : box30664_9_gram19.checkToFrom row30664Orientation.signs (fun _ => false) box30664_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box30664_9_gram19_run box30664_9_gram19_left_eq box30664_9_gram19_right_eq box30664_9_gram20_checked box30664_9_gram21_checked

private def box30664_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram18_right.bind (run row30664Orientation.signs 27 0xb287b8a58295a893a592529098709850a23032b6a2b580b3a0937062b052a05290526052504154927092409242b797b692b652b6b276))).map Grid.toRows)
private def box30664_9_gram22_run0 : Option (Grid 12) := box30664_9_gram22_run0Rows.map Grid.ofRows
private theorem box30664_9_gram22_run0_eq : (box30664_9_gram18_right.bind (run row30664Orientation.signs 27 0xb287b8a58295a893a592529098709850a23032b6a2b580b3a0937062b052a05290526052504154927092409242b797b692b652b6b276)) = box30664_9_gram22_run0 := by decide +kernel

private theorem box30664_9_gram22_run : box30664_9_gram18_right.bind (run row30664Orientation.signs 27 0xb287b8a58295a893a592529098709850a23032b6a2b580b3a0937062b052a05290526052504154927092409242b797b692b652b6b276) = box30664_9_gram22_run0 :=
  box30664_9_gram22_run0_eq

def box30664_9_gram22 : Tree 12 := .close 27 0xb287b8a58295a893a592529098709850a23032b6a2b580b3a0937062b052a05290526052504154927092409242b797b692b652b6b276
private theorem box30664_9_gram22_checked : box30664_9_gram22.checkToFrom row30664Orientation.signs (fun _ => false) box30664_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box30664_9_gram22_run (by decide +kernel)

def box30664_9_gram18 : Tree 12 := .split 11 0xb47373b663a9a6b586a582a5a6b9a5b9b3a952b6b596 6 7 (106214206428787) box30664_9_gram19 box30664_9_gram22
private theorem box30664_9_gram18_checked : box30664_9_gram18.checkToFrom row30664Orientation.signs (fun _ => false) box30664_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box30664_9_gram18_run box30664_9_gram18_left_eq box30664_9_gram18_right_eq box30664_9_gram19_checked box30664_9_gram22_checked

private def box30664_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram17_right.bind (run row30664Orientation.signs 27 0xb287b8a58295a893a59398535290532050415492529053b832b6504154ba63a95092409294baa6b9a5b9b3a942b792b652b6b596b492))).map Grid.toRows)
private def box30664_9_gram23_run0 : Option (Grid 12) := box30664_9_gram23_run0Rows.map Grid.ofRows
private theorem box30664_9_gram23_run0_eq : (box30664_9_gram17_right.bind (run row30664Orientation.signs 27 0xb287b8a58295a893a59398535290532050415492529053b832b6504154ba63a95092409294baa6b9a5b9b3a942b792b652b6b596b492)) = box30664_9_gram23_run0 := by decide +kernel

private theorem box30664_9_gram23_run : box30664_9_gram17_right.bind (run row30664Orientation.signs 27 0xb287b8a58295a893a59398535290532050415492529053b832b6504154ba63a95092409294baa6b9a5b9b3a942b792b652b6b596b492) = box30664_9_gram23_run0 :=
  box30664_9_gram23_run0_eq

def box30664_9_gram23 : Tree 12 := .close 27 0xb287b8a58295a893a59398535290532050415492529053b832b6504154ba63a95092409294baa6b9a5b9b3a942b792b652b6b596b492
private theorem box30664_9_gram23_checked : box30664_9_gram23.checkToFrom row30664Orientation.signs (fun _ => false) box30664_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box30664_9_gram23_run (by decide +kernel)

def box30664_9_gram17 : Tree 12 := .split 5 0xa2b5a2b652b6b2765276 9 11 (-191173538836875) box30664_9_gram18 box30664_9_gram23
private theorem box30664_9_gram17_checked : box30664_9_gram17.checkToFrom row30664Orientation.signs (fun _ => false) box30664_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box30664_9_gram17_run box30664_9_gram17_left_eq box30664_9_gram17_right_eq box30664_9_gram18_checked box30664_9_gram23_checked

def box30664_9_gram5 : Tree 12 := .split 2 0x75b6b596 6 7 (94839057151026) box30664_9_gram6 box30664_9_gram17
private theorem box30664_9_gram5_checked : box30664_9_gram5.checkToFrom row30664Orientation.signs (fun _ => false) box30664_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box30664_9_gram5_run box30664_9_gram5_left_eq box30664_9_gram5_right_eq box30664_9_gram6_checked box30664_9_gram17_checked

private def box30664_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram4_right.bind (run row30664Orientation.signs 31 0x312073b632b68695b1a4a19471942194a192409194ba63a953b8a2b6529698b5a6b5b195a2942194b4926092219094bab3a9a5b898b697b692b6b596b492))).map Grid.toRows)
private def box30664_9_gram24_run0 : Option (Grid 12) := box30664_9_gram24_run0Rows.map Grid.ofRows
private theorem box30664_9_gram24_run0_eq : (box30664_9_gram4_right.bind (run row30664Orientation.signs 31 0x312073b632b68695b1a4a19471942194a192409194ba63a953b8a2b6529698b5a6b5b195a2942194b4926092219094bab3a9a5b898b697b692b6b596b492)) = box30664_9_gram24_run0 := by decide +kernel

private theorem box30664_9_gram24_run : box30664_9_gram4_right.bind (run row30664Orientation.signs 31 0x312073b632b68695b1a4a19471942194a192409194ba63a953b8a2b6529698b5a6b5b195a2942194b4926092219094bab3a9a5b898b697b692b6b596b492) = box30664_9_gram24_run0 :=
  box30664_9_gram24_run0_eq

private def box30664_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_9_gram24_run0 0 0 6 7 (94839057151026) false).map Grid.toRows)
private def box30664_9_gram24_left : Option (Grid 12) := box30664_9_gram24_leftRows.map Grid.ofRows
private theorem box30664_9_gram24_left_eq : splitChild? row30664Orientation.signs box30664_9_gram24_run0 0 0 6 7 (94839057151026) false = box30664_9_gram24_left := by decide +kernel

private def box30664_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_9_gram24_run0 0 0 6 7 (94839057151026) true).map Grid.toRows)
private def box30664_9_gram24_right : Option (Grid 12) := box30664_9_gram24_rightRows.map Grid.ofRows
private theorem box30664_9_gram24_right_eq : splitChild? row30664Orientation.signs box30664_9_gram24_run0 0 0 6 7 (94839057151026) true = box30664_9_gram24_right := by decide +kernel

private def box30664_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram24_left.bind (run row30664Orientation.signs 32 0x847284514251542181b02190b8708270b170b150b83070b882b780b7b08780b5b8a582957194709480b350a3a593a0937093b0739073549270929152b052905253b142914091504197315290219091203120521054ba73b632b6a0b571942194709450b3a593b173b0739073b19270924092b06253b1429140915041973121909120312054ba63a953b8a6b5b8a5719421947094a593b17390736073b1927092409253b14291b0914091973121907194b0947094b1739073b192719270924092b062409197312190319771947094978390737092973197b673b67386b276))).map Grid.toRows)
private def box30664_9_gram25_run0 : Option (Grid 12) := box30664_9_gram25_run0Rows.map Grid.ofRows
private theorem box30664_9_gram25_run0_eq : (box30664_9_gram24_left.bind (run row30664Orientation.signs 32 0x847284514251542181b02190b8708270b170b150b83070b882b780b7b08780b5b8a582957194709480b350a3a593a0937093b0739073549270929152b052905253b142914091504197315290219091203120521054ba73b632b6a0b571942194709450b3a593b173b0739073b19270924092b06253b1429140915041973121909120312054ba63a953b8a6b5b8a5719421947094a593b17390736073b1927092409253b14291b0914091973121907194b0947094b1739073b192719270924092b062409197312190319771947094978390737092973197b673b67386b276)) = box30664_9_gram25_run0 := by decide +kernel

private def box30664_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram25_run0.bind (run row30664Orientation.signs 32 0x847284514251542181b02190b8708270b170b150b83070b882b780b7b08780b5b8a582957194709480b350a3a593a0937093b0739073549270929152b052905253b142914091504197315290219091203120521054ba73b632b6a0b571942194709450b3a593b173b0739073b19270924092b06253b1429140915041973121909120312054ba63a953b8a6b5b8a5719421947094a593b17390736073b192))).map Grid.toRows)
private def box30664_9_gram25_run32 : Option (Grid 12) := box30664_9_gram25_run32Rows.map Grid.ofRows
private theorem box30664_9_gram25_run32_eq : (box30664_9_gram25_run0.bind (run row30664Orientation.signs 32 0x847284514251542181b02190b8708270b170b150b83070b882b780b7b08780b5b8a582957194709480b350a3a593a0937093b0739073549270929152b052905253b142914091504197315290219091203120521054ba73b632b6a0b571942194709450b3a593b173b0739073b19270924092b06253b1429140915041973121909120312054ba63a953b8a6b5b8a5719421947094a593b17390736073b192)) = box30664_9_gram25_run32 := by decide +kernel

private def box30664_9_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram25_run32.bind (run row30664Orientation.signs 32 0x847284514251542181b02190b8708270b170b150b83070b882b780b7b08780b5b8a582957194709480b350a3a593a0937093b0739073549270929152b052905253b142914091504197315290219091203120521054ba73b632b6a0b57194))).map Grid.toRows)
private def box30664_9_gram25_run64 : Option (Grid 12) := box30664_9_gram25_run64Rows.map Grid.ofRows
private theorem box30664_9_gram25_run64_eq : (box30664_9_gram25_run32.bind (run row30664Orientation.signs 32 0x847284514251542181b02190b8708270b170b150b83070b882b780b7b08780b5b8a582957194709480b350a3a593a0937093b0739073549270929152b052905253b142914091504197315290219091203120521054ba73b632b6a0b57194)) = box30664_9_gram25_run64 := by decide +kernel

private def box30664_9_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram25_run64.bind (run row30664Orientation.signs 15 0x847284514251542181b02190b8708270b170b150b83070b882b780b7b087))).map Grid.toRows)
private def box30664_9_gram25_run96 : Option (Grid 12) := box30664_9_gram25_run96Rows.map Grid.ofRows
private theorem box30664_9_gram25_run96_eq : (box30664_9_gram25_run64.bind (run row30664Orientation.signs 15 0x847284514251542181b02190b8708270b170b150b83070b882b780b7b087)) = box30664_9_gram25_run96 := by decide +kernel

private theorem box30664_9_gram25_run : box30664_9_gram24_left.bind (run row30664Orientation.signs 111 0x847284514251542181b02190b8708270b170b150b83070b882b780b7b08780b5b8a582957194709480b350a3a593a0937093b0739073549270929152b052905253b142914091504197315290219091203120521054ba73b632b6a0b571942194709450b3a593b173b0739073b19270924092b06253b1429140915041973121909120312054ba63a953b8a6b5b8a5719421947094a593b17390736073b1927092409253b14291b0914091973121907194b0947094b1739073b192719270924092b062409197312190319771947094978390737092973197b673b67386b276) = box30664_9_gram25_run96 :=
  run_from_eq row30664Orientation.signs 32 79 0x847284514251542181b02190b8708270b170b150b83070b882b780b7b08780b5b8a582957194709480b350a3a593a0937093b0739073549270929152b052905253b142914091504197315290219091203120521054ba73b632b6a0b571942194709450b3a593b173b0739073b19270924092b06253b1429140915041973121909120312054ba63a953b8a6b5b8a5719421947094a593b17390736073b1927092409253b14291b0914091973121907194b0947094b1739073b192719270924092b062409197312190319771947094978390737092973197b673b67386b276 box30664_9_gram25_run0_eq (run_from_eq row30664Orientation.signs 32 47 0x847284514251542181b02190b8708270b170b150b83070b882b780b7b08780b5b8a582957194709480b350a3a593a0937093b0739073549270929152b052905253b142914091504197315290219091203120521054ba73b632b6a0b571942194709450b3a593b173b0739073b19270924092b06253b1429140915041973121909120312054ba63a953b8a6b5b8a5719421947094a593b17390736073b192 box30664_9_gram25_run32_eq (run_from_eq row30664Orientation.signs 32 15 0x847284514251542181b02190b8708270b170b150b83070b882b780b7b08780b5b8a582957194709480b350a3a593a0937093b0739073549270929152b052905253b142914091504197315290219091203120521054ba73b632b6a0b57194 box30664_9_gram25_run64_eq (box30664_9_gram25_run96_eq)))

def box30664_9_gram25 : Tree 12 := .close 111 0x847284514251542181b02190b8708270b170b150b83070b882b780b7b08780b5b8a582957194709480b350a3a593a0937093b0739073549270929152b052905253b142914091504197315290219091203120521054ba73b632b6a0b571942194709450b3a593b173b0739073b19270924092b06253b1429140915041973121909120312054ba63a953b8a6b5b8a5719421947094a593b17390736073b1927092409253b14291b0914091973121907194b0947094b1739073b192719270924092b062409197312190319771947094978390737092973197b673b67386b276
private theorem box30664_9_gram25_checked : box30664_9_gram25.checkToFrom row30664Orientation.signs (fun _ => false) box30664_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box30664_9_gram25_run (by decide +kernel)

private def box30664_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram24_right.bind (run row30664Orientation.signs 30 0x3195916561b3b1539143614353b14391912031206497437631b5b1a4a1942194a193b153b492b1929742914242912190312064b742b792b632b6b276))).map Grid.toRows)
private def box30664_9_gram26_run0 : Option (Grid 12) := box30664_9_gram26_run0Rows.map Grid.ofRows
private theorem box30664_9_gram26_run0_eq : (box30664_9_gram24_right.bind (run row30664Orientation.signs 30 0x3195916561b3b1539143614353b14391912031206497437631b5b1a4a1942194a193b153b492b1929742914242912190312064b742b792b632b6b276)) = box30664_9_gram26_run0 := by decide +kernel

private theorem box30664_9_gram26_run : box30664_9_gram24_right.bind (run row30664Orientation.signs 30 0x3195916561b3b1539143614353b14391912031206497437631b5b1a4a1942194a193b153b492b1929742914242912190312064b742b792b632b6b276) = box30664_9_gram26_run0 :=
  box30664_9_gram26_run0_eq

def box30664_9_gram26 : Tree 12 := .close 30 0x3195916561b3b1539143614353b14391912031206497437631b5b1a4a1942194a193b153b492b1929742914242912190312064b742b792b632b6b276
private theorem box30664_9_gram26_checked : box30664_9_gram26.checkToFrom row30664Orientation.signs (fun _ => false) box30664_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box30664_9_gram26_run (by decide +kernel)

def box30664_9_gram24 : Tree 12 := .split 31 0x312073b632b68695b1a4a19471942194a192409194ba63a953b8a2b6529698b5a6b5b195a2942194b4926092219094bab3a9a5b898b697b692b6b596b492 6 7 (94839057151026) box30664_9_gram25 box30664_9_gram26
private theorem box30664_9_gram24_checked : box30664_9_gram24.checkToFrom row30664Orientation.signs (fun _ => false) box30664_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box30664_9_gram24_run box30664_9_gram24_left_eq box30664_9_gram24_right_eq box30664_9_gram25_checked box30664_9_gram26_checked

def box30664_9_gram4 : Tree 12 := .split 1 0xb276 9 11 (-173756527745110) box30664_9_gram5 box30664_9_gram24
private theorem box30664_9_gram4_checked : box30664_9_gram4.checkToFrom row30664Orientation.signs (fun _ => false) box30664_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box30664_9_gram4_run box30664_9_gram4_left_eq box30664_9_gram4_right_eq box30664_9_gram5_checked box30664_9_gram24_checked

def box30664_9_gram2 : Tree 12 := .split 0 0x0 6 7 (72088758595503) box30664_9_gram3 box30664_9_gram4
private theorem box30664_9_gram2_checked : box30664_9_gram2.checkToFrom row30664Orientation.signs (fun _ => false) box30664_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box30664_9_gram2_run box30664_9_gram2_left_eq box30664_9_gram2_right_eq box30664_9_gram3_checked box30664_9_gram4_checked

private def box30664_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram1_right.bind (run row30664Orientation.signs 32 0xb531b130312053b9b3a932b6b59631b5b985b1a4a1942194a193b153b053b19250412190312094ba54ba53b9b3a963a9a5b892b632b6b596b3a5b985b294b1942194b094b492b0924092409194baa6b953b963a953a892b6b596a596b985b2949853b492a6b953b9b596b294))).map Grid.toRows)
private def box30664_9_gram27_run0 : Option (Grid 12) := box30664_9_gram27_run0Rows.map Grid.ofRows
private theorem box30664_9_gram27_run0_eq : (box30664_9_gram1_right.bind (run row30664Orientation.signs 32 0xb531b130312053b9b3a932b6b59631b5b985b1a4a1942194a193b153b053b19250412190312094ba54ba53b9b3a963a9a5b892b632b6b596b3a5b985b294b1942194b094b492b0924092409194baa6b953b963a953a892b6b596a596b985b2949853b492a6b953b9b596b294)) = box30664_9_gram27_run0 := by decide +kernel

private def box30664_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_9_gram27_run0.bind (run row30664Orientation.signs 22 0xb531b130312053b9b3a932b6b59631b5b985b1a4a1942194a193b153b053b19250412190312094ba54ba53b9))).map Grid.toRows)
private def box30664_9_gram27_run32 : Option (Grid 12) := box30664_9_gram27_run32Rows.map Grid.ofRows
private theorem box30664_9_gram27_run32_eq : (box30664_9_gram27_run0.bind (run row30664Orientation.signs 22 0xb531b130312053b9b3a932b6b59631b5b985b1a4a1942194a193b153b053b19250412190312094ba54ba53b9)) = box30664_9_gram27_run32 := by decide +kernel

private theorem box30664_9_gram27_run : box30664_9_gram1_right.bind (run row30664Orientation.signs 54 0xb531b130312053b9b3a932b6b59631b5b985b1a4a1942194a193b153b053b19250412190312094ba54ba53b9b3a963a9a5b892b632b6b596b3a5b985b294b1942194b094b492b0924092409194baa6b953b963a953a892b6b596a596b985b2949853b492a6b953b9b596b294) = box30664_9_gram27_run32 :=
  run_from_eq row30664Orientation.signs 32 22 0xb531b130312053b9b3a932b6b59631b5b985b1a4a1942194a193b153b053b19250412190312094ba54ba53b9b3a963a9a5b892b632b6b596b3a5b985b294b1942194b094b492b0924092409194baa6b953b963a953a892b6b596a596b985b2949853b492a6b953b9b596b294 box30664_9_gram27_run0_eq (box30664_9_gram27_run32_eq)

def box30664_9_gram27 : Tree 12 := .close 54 0xb531b130312053b9b3a932b6b59631b5b985b1a4a1942194a193b153b053b19250412190312094ba54ba53b9b3a963a9a5b892b632b6b596b3a5b985b294b1942194b094b492b0924092409194baa6b953b963a953a892b6b596a596b985b2949853b492a6b953b9b596b294
private theorem box30664_9_gram27_checked : box30664_9_gram27.checkToFrom row30664Orientation.signs (fun _ => false) box30664_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box30664_9_gram27_run (by decide +kernel)

def box30664_9_gram1 : Tree 12 := .split 0 0x0 9 11 (-138922505561579) box30664_9_gram2 box30664_9_gram27
theorem box30664_9_gram1_checked : box30664_9_gram1.checkToFrom row30664Orientation.signs (fun _ => false) box30664_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box30664_9_gram1_run box30664_9_gram1_left_eq box30664_9_gram1_right_eq box30664_9_gram2_checked box30664_9_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
