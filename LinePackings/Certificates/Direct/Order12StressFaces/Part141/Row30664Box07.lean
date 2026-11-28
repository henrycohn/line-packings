module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30664 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30664_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30664Pattern row30664Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box30664_7_start : Option (Grid 12) := box30664_7_startRows.map Grid.ofRows
private theorem box30664_7_start_eq : (some (angleStart row30664Pattern row30664Cuts (207482242207841, 207851678114774))) = box30664_7_start := by decide +kernel

private def box30664_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_start.bind (run row30664Orientation.signs 7 0xb9a6a6b853b82194a6b340924091))).map Grid.toRows)
private def box30664_7_gram0_run0 : Option (Grid 12) := box30664_7_gram0_run0Rows.map Grid.ofRows
private theorem box30664_7_gram0_run0_eq : (box30664_7_start.bind (run row30664Orientation.signs 7 0xb9a6a6b853b82194a6b340924091)) = box30664_7_gram0_run0 := by decide +kernel

private theorem box30664_7_gram0_run : box30664_7_start.bind (run row30664Orientation.signs 7 0xb9a6a6b853b82194a6b340924091) = box30664_7_gram0_run0 :=
  box30664_7_gram0_run0_eq

private def box30664_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_7_gram0_run0 0 0 6 7 (116128698489512) false).map Grid.toRows)
private def box30664_7_gram0_left : Option (Grid 12) := box30664_7_gram0_leftRows.map Grid.ofRows
private theorem box30664_7_gram0_left_eq : splitChild? row30664Orientation.signs box30664_7_gram0_run0 0 0 6 7 (116128698489512) false = box30664_7_gram0_left := by decide +kernel

private def box30664_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_7_gram0_run0 0 0 6 7 (116128698489512) true).map Grid.toRows)
private def box30664_7_gram0_right : Option (Grid 12) := box30664_7_gram0_rightRows.map Grid.ofRows
private theorem box30664_7_gram0_right_eq : splitChild? row30664Orientation.signs box30664_7_gram0_run0 0 0 6 7 (116128698489512) true = box30664_7_gram0_right := by decide +kernel

private def box30664_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram0_left.bind (run row30664Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30664_7_gram1_run0 : Option (Grid 12) := box30664_7_gram1_run0Rows.map Grid.ofRows
private theorem box30664_7_gram1_run0_eq : (box30664_7_gram0_left.bind (run row30664Orientation.signs 1 0xb276)) = box30664_7_gram1_run0 := by decide +kernel

private theorem box30664_7_gram1_run : box30664_7_gram0_left.bind (run row30664Orientation.signs 1 0xb276) = box30664_7_gram1_run0 :=
  box30664_7_gram1_run0_eq

private def box30664_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_7_gram1_run0 0 0 9 11 (-145597312110286) false).map Grid.toRows)
private def box30664_7_gram1_left : Option (Grid 12) := box30664_7_gram1_leftRows.map Grid.ofRows
private theorem box30664_7_gram1_left_eq : splitChild? row30664Orientation.signs box30664_7_gram1_run0 0 0 9 11 (-145597312110286) false = box30664_7_gram1_left := by decide +kernel

private def box30664_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_7_gram1_run0 0 0 9 11 (-145597312110286) true).map Grid.toRows)
private def box30664_7_gram1_right : Option (Grid 12) := box30664_7_gram1_rightRows.map Grid.ofRows
private theorem box30664_7_gram1_right_eq : splitChild? row30664Orientation.signs box30664_7_gram1_run0 0 0 9 11 (-145597312110286) true = box30664_7_gram1_right := by decide +kernel

private def box30664_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram1_left.bind (run row30664Orientation.signs 1 0xb596))).map Grid.toRows)
private def box30664_7_gram2_run0 : Option (Grid 12) := box30664_7_gram2_run0Rows.map Grid.ofRows
private theorem box30664_7_gram2_run0_eq : (box30664_7_gram1_left.bind (run row30664Orientation.signs 1 0xb596)) = box30664_7_gram2_run0 := by decide +kernel

private theorem box30664_7_gram2_run : box30664_7_gram1_left.bind (run row30664Orientation.signs 1 0xb596) = box30664_7_gram2_run0 :=
  box30664_7_gram2_run0_eq

private def box30664_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_7_gram2_run0 0 0 6 7 (70267208676881) false).map Grid.toRows)
private def box30664_7_gram2_left : Option (Grid 12) := box30664_7_gram2_leftRows.map Grid.ofRows
private theorem box30664_7_gram2_left_eq : splitChild? row30664Orientation.signs box30664_7_gram2_run0 0 0 6 7 (70267208676881) false = box30664_7_gram2_left := by decide +kernel

private def box30664_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_7_gram2_run0 0 0 6 7 (70267208676881) true).map Grid.toRows)
private def box30664_7_gram2_right : Option (Grid 12) := box30664_7_gram2_rightRows.map Grid.ofRows
private theorem box30664_7_gram2_right_eq : splitChild? row30664Orientation.signs box30664_7_gram2_run0 0 0 6 7 (70267208676881) true = box30664_7_gram2_right := by decide +kernel

private def box30664_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram2_left.bind (run row30664Orientation.signs 32 0x967575a4a764a7b3a6b3758375b254a2a59264515421213053ba53b832b761973197219797b673b692b652b6b5967386b876b376a2b571a4a7b3b9a3a793867376b254a2a592a192219063b773b692b652b6b5967386b376b276a2b5b9a3907376b2a592703263b732b797b673b652b67386b376b2763276a2b5219476b263b773b692b652b673865286b376b276827676b27386b27676b282b6b27664729762))).map Grid.toRows)
private def box30664_7_gram3_run0 : Option (Grid 12) := box30664_7_gram3_run0Rows.map Grid.ofRows
private theorem box30664_7_gram3_run0_eq : (box30664_7_gram2_left.bind (run row30664Orientation.signs 32 0x967575a4a764a7b3a6b3758375b254a2a59264515421213053ba53b832b761973197219797b673b692b652b6b5967386b876b376a2b571a4a7b3b9a3a793867376b254a2a592a192219063b773b692b652b6b5967386b376b276a2b5b9a3907376b2a592703263b732b797b673b652b67386b376b2763276a2b5219476b263b773b692b652b673865286b376b276827676b27386b27676b282b6b27664729762)) = box30664_7_gram3_run0 := by decide +kernel

private def box30664_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram3_run0.bind (run row30664Orientation.signs 32 0x967575a4a764a7b3a6b3758375b254a2a59264515421213053ba53b832b761973197219797b673b692b652b6b5967386b876b376a2b571a4a7b3b9a3a793867376b254a2a592a192219063b773b692b652b6b5967386b376b276a2b5b9a39073))).map Grid.toRows)
private def box30664_7_gram3_run32 : Option (Grid 12) := box30664_7_gram3_run32Rows.map Grid.ofRows
private theorem box30664_7_gram3_run32_eq : (box30664_7_gram3_run0.bind (run row30664Orientation.signs 32 0x967575a4a764a7b3a6b3758375b254a2a59264515421213053ba53b832b761973197219797b673b692b652b6b5967386b876b376a2b571a4a7b3b9a3a793867376b254a2a592a192219063b773b692b652b6b5967386b376b276a2b5b9a39073)) = box30664_7_gram3_run32 := by decide +kernel

private def box30664_7_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram3_run32.bind (run row30664Orientation.signs 16 0x967575a4a764a7b3a6b3758375b254a2a59264515421213053ba53b832b76197))).map Grid.toRows)
private def box30664_7_gram3_run64 : Option (Grid 12) := box30664_7_gram3_run64Rows.map Grid.ofRows
private theorem box30664_7_gram3_run64_eq : (box30664_7_gram3_run32.bind (run row30664Orientation.signs 16 0x967575a4a764a7b3a6b3758375b254a2a59264515421213053ba53b832b76197)) = box30664_7_gram3_run64 := by decide +kernel

private theorem box30664_7_gram3_run : box30664_7_gram2_left.bind (run row30664Orientation.signs 80 0x967575a4a764a7b3a6b3758375b254a2a59264515421213053ba53b832b761973197219797b673b692b652b6b5967386b876b376a2b571a4a7b3b9a3a793867376b254a2a592a192219063b773b692b652b6b5967386b376b276a2b5b9a3907376b2a592703263b732b797b673b652b67386b376b2763276a2b5219476b263b773b692b652b673865286b376b276827676b27386b27676b282b6b27664729762) = box30664_7_gram3_run64 :=
  run_from_eq row30664Orientation.signs 32 48 0x967575a4a764a7b3a6b3758375b254a2a59264515421213053ba53b832b761973197219797b673b692b652b6b5967386b876b376a2b571a4a7b3b9a3a793867376b254a2a592a192219063b773b692b652b6b5967386b376b276a2b5b9a3907376b2a592703263b732b797b673b652b67386b376b2763276a2b5219476b263b773b692b652b673865286b376b276827676b27386b27676b282b6b27664729762 box30664_7_gram3_run0_eq (run_from_eq row30664Orientation.signs 32 16 0x967575a4a764a7b3a6b3758375b254a2a59264515421213053ba53b832b761973197219797b673b692b652b6b5967386b876b376a2b571a4a7b3b9a3a793867376b254a2a592a192219063b773b692b652b6b5967386b376b276a2b5b9a39073 box30664_7_gram3_run32_eq (box30664_7_gram3_run64_eq))

def box30664_7_gram3 : Tree 12 := .close 80 0x967575a4a764a7b3a6b3758375b254a2a59264515421213053ba53b832b761973197219797b673b692b652b6b5967386b876b376a2b571a4a7b3b9a3a793867376b254a2a592a192219063b773b692b652b6b5967386b376b276a2b5b9a3907376b2a592703263b732b797b673b652b67386b376b2763276a2b5219476b263b773b692b652b673865286b376b276827676b27386b27676b282b6b27664729762
private theorem box30664_7_gram3_checked : box30664_7_gram3.checkToFrom row30664Orientation.signs (fun _ => false) box30664_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box30664_7_gram3_run (by decide +kernel)

private theorem box30664_7_gram4_run : box30664_7_gram2_right.bind (run row30664Orientation.signs 0 0x0) = box30664_7_gram2_right :=
  run_from_zero row30664Orientation.signs 0 box30664_7_gram2_right

private def box30664_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_7_gram2_right 0 0 9 11 (-176724495112530) false).map Grid.toRows)
private def box30664_7_gram4_left : Option (Grid 12) := box30664_7_gram4_leftRows.map Grid.ofRows
private theorem box30664_7_gram4_left_eq : splitChild? row30664Orientation.signs box30664_7_gram2_right 0 0 9 11 (-176724495112530) false = box30664_7_gram4_left := by decide +kernel

private def box30664_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_7_gram2_right 0 0 9 11 (-176724495112530) true).map Grid.toRows)
private def box30664_7_gram4_right : Option (Grid 12) := box30664_7_gram4_rightRows.map Grid.ofRows
private theorem box30664_7_gram4_right_eq : splitChild? row30664Orientation.signs box30664_7_gram2_right 0 0 9 11 (-176724495112530) true = box30664_7_gram4_right := by decide +kernel

private def box30664_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram4_left.bind (run row30664Orientation.signs 4 0x9853b3a975b6b596))).map Grid.toRows)
private def box30664_7_gram5_run0 : Option (Grid 12) := box30664_7_gram5_run0Rows.map Grid.ofRows
private theorem box30664_7_gram5_run0_eq : (box30664_7_gram4_left.bind (run row30664Orientation.signs 4 0x9853b3a975b6b596)) = box30664_7_gram5_run0 := by decide +kernel

private theorem box30664_7_gram5_run : box30664_7_gram4_left.bind (run row30664Orientation.signs 4 0x9853b3a975b6b596) = box30664_7_gram5_run0 :=
  box30664_7_gram5_run0_eq

private def box30664_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_7_gram5_run0 0 0 6 7 (93197953583196) false).map Grid.toRows)
private def box30664_7_gram5_left : Option (Grid 12) := box30664_7_gram5_leftRows.map Grid.ofRows
private theorem box30664_7_gram5_left_eq : splitChild? row30664Orientation.signs box30664_7_gram5_run0 0 0 6 7 (93197953583196) false = box30664_7_gram5_left := by decide +kernel

private def box30664_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_7_gram5_run0 0 0 6 7 (93197953583196) true).map Grid.toRows)
private def box30664_7_gram5_right : Option (Grid 12) := box30664_7_gram5_rightRows.map Grid.ofRows
private theorem box30664_7_gram5_right_eq : splitChild? row30664Orientation.signs box30664_7_gram5_run0 0 0 6 7 (93197953583196) true = box30664_7_gram5_right := by decide +kernel

private def box30664_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram5_left.bind (run row30664Orientation.signs 5 0x529797b675b673b6b276))).map Grid.toRows)
private def box30664_7_gram6_run0 : Option (Grid 12) := box30664_7_gram6_run0Rows.map Grid.ofRows
private theorem box30664_7_gram6_run0_eq : (box30664_7_gram5_left.bind (run row30664Orientation.signs 5 0x529797b675b673b6b276)) = box30664_7_gram6_run0 := by decide +kernel

private theorem box30664_7_gram6_run : box30664_7_gram5_left.bind (run row30664Orientation.signs 5 0x529797b675b673b6b276) = box30664_7_gram6_run0 :=
  box30664_7_gram6_run0_eq

private def box30664_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_7_gram6_run0 0 0 9 11 (-192288086613652) false).map Grid.toRows)
private def box30664_7_gram6_left : Option (Grid 12) := box30664_7_gram6_leftRows.map Grid.ofRows
private theorem box30664_7_gram6_left_eq : splitChild? row30664Orientation.signs box30664_7_gram6_run0 0 0 9 11 (-192288086613652) false = box30664_7_gram6_left := by decide +kernel

private def box30664_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_7_gram6_run0 0 0 9 11 (-192288086613652) true).map Grid.toRows)
private def box30664_7_gram6_right : Option (Grid 12) := box30664_7_gram6_rightRows.map Grid.ofRows
private theorem box30664_7_gram6_right_eq : splitChild? row30664Orientation.signs box30664_7_gram6_run0 0 0 9 11 (-192288086613652) true = box30664_7_gram6_right := by decide +kernel

private def box30664_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram6_left.bind (run row30664Orientation.signs 32 0x63b7b38773b6738686a576b38673b863a86363b773b6738686a576b3a86363b7738686a576b3a86373b6738686a5a593a86363a953b6a6b586a56395a593a863a6b9b3a953b6b596))).map Grid.toRows)
private def box30664_7_gram7_run0 : Option (Grid 12) := box30664_7_gram7_run0Rows.map Grid.ofRows
private theorem box30664_7_gram7_run0_eq : (box30664_7_gram6_left.bind (run row30664Orientation.signs 32 0x63b7b38773b6738686a576b38673b863a86363b773b6738686a576b3a86363b7738686a576b3a86373b6738686a5a593a86363a953b6a6b586a56395a593a863a6b9b3a953b6b596)) = box30664_7_gram7_run0 := by decide +kernel

private def box30664_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram7_run0.bind (run row30664Orientation.signs 4 0x63b7b38773b67386))).map Grid.toRows)
private def box30664_7_gram7_run32 : Option (Grid 12) := box30664_7_gram7_run32Rows.map Grid.ofRows
private theorem box30664_7_gram7_run32_eq : (box30664_7_gram7_run0.bind (run row30664Orientation.signs 4 0x63b7b38773b67386)) = box30664_7_gram7_run32 := by decide +kernel

private theorem box30664_7_gram7_run : box30664_7_gram6_left.bind (run row30664Orientation.signs 36 0x63b7b38773b6738686a576b38673b863a86363b773b6738686a576b3a86363b7738686a576b3a86373b6738686a5a593a86363a953b6a6b586a56395a593a863a6b9b3a953b6b596) = box30664_7_gram7_run32 :=
  run_from_eq row30664Orientation.signs 32 4 0x63b7b38773b6738686a576b38673b863a86363b773b6738686a576b3a86363b7738686a576b3a86373b6738686a5a593a86363a953b6a6b586a56395a593a863a6b9b3a953b6b596 box30664_7_gram7_run0_eq (box30664_7_gram7_run32_eq)

def box30664_7_gram7 : Tree 12 := .close 36 0x63b7b38773b6738686a576b38673b863a86363b773b6738686a576b3a86363b7738686a576b3a86373b6738686a5a593a86363a953b6a6b586a56395a593a863a6b9b3a953b6b596
private theorem box30664_7_gram7_checked : box30664_7_gram7.checkToFrom row30664Orientation.signs (fun _ => false) box30664_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box30664_7_gram7_run (by decide +kernel)

private def box30664_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram6_right.bind (run row30664Orientation.signs 32 0x54212130321054ba3197328797b673b6738682957194219476b3b49094ba52a882b797b673b67386b8a586a582a5869576b3a863b0525041b49063a973b67386a8b598b5a6b5a2b5b8a586a5a8634092b0524091504194ba54baa6b9a5b963b9b3a9b49797b692b652b6b596))).map Grid.toRows)
private def box30664_7_gram8_run0 : Option (Grid 12) := box30664_7_gram8_run0Rows.map Grid.ofRows
private theorem box30664_7_gram8_run0_eq : (box30664_7_gram6_right.bind (run row30664Orientation.signs 32 0x54212130321054ba3197328797b673b6738682957194219476b3b49094ba52a882b797b673b67386b8a586a582a5869576b3a863b0525041b49063a973b67386a8b598b5a6b5a2b5b8a586a5a8634092b0524091504194ba54baa6b9a5b963b9b3a9b49797b692b652b6b596)) = box30664_7_gram8_run0 := by decide +kernel

private def box30664_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram8_run0.bind (run row30664Orientation.signs 22 0x54212130321054ba3197328797b673b6738682957194219476b3b49094ba52a882b797b673b67386b8a586a5))).map Grid.toRows)
private def box30664_7_gram8_run32 : Option (Grid 12) := box30664_7_gram8_run32Rows.map Grid.ofRows
private theorem box30664_7_gram8_run32_eq : (box30664_7_gram8_run0.bind (run row30664Orientation.signs 22 0x54212130321054ba3197328797b673b6738682957194219476b3b49094ba52a882b797b673b67386b8a586a5)) = box30664_7_gram8_run32 := by decide +kernel

private theorem box30664_7_gram8_run : box30664_7_gram6_right.bind (run row30664Orientation.signs 54 0x54212130321054ba3197328797b673b6738682957194219476b3b49094ba52a882b797b673b67386b8a586a582a5869576b3a863b0525041b49063a973b67386a8b598b5a6b5a2b5b8a586a5a8634092b0524091504194ba54baa6b9a5b963b9b3a9b49797b692b652b6b596) = box30664_7_gram8_run32 :=
  run_from_eq row30664Orientation.signs 32 22 0x54212130321054ba3197328797b673b6738682957194219476b3b49094ba52a882b797b673b67386b8a586a582a5869576b3a863b0525041b49063a973b67386a8b598b5a6b5a2b5b8a586a5a8634092b0524091504194ba54baa6b9a5b963b9b3a9b49797b692b652b6b596 box30664_7_gram8_run0_eq (box30664_7_gram8_run32_eq)

def box30664_7_gram8 : Tree 12 := .close 54 0x54212130321054ba3197328797b673b6738682957194219476b3b49094ba52a882b797b673b67386b8a586a582a5869576b3a863b0525041b49063a973b67386a8b598b5a6b5a2b5b8a586a5a8634092b0524091504194ba54baa6b9a5b963b9b3a9b49797b692b652b6b596
private theorem box30664_7_gram8_checked : box30664_7_gram8.checkToFrom row30664Orientation.signs (fun _ => false) box30664_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box30664_7_gram8_run (by decide +kernel)

def box30664_7_gram6 : Tree 12 := .split 5 0x529797b675b673b6b276 9 11 (-192288086613652) box30664_7_gram7 box30664_7_gram8
private theorem box30664_7_gram6_checked : box30664_7_gram6.checkToFrom row30664Orientation.signs (fun _ => false) box30664_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box30664_7_gram6_run box30664_7_gram6_left_eq box30664_7_gram6_right_eq box30664_7_gram7_checked box30664_7_gram8_checked

private def box30664_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram5_right.bind (run row30664Orientation.signs 4 0x439797b6b2765276))).map Grid.toRows)
private def box30664_7_gram9_run0 : Option (Grid 12) := box30664_7_gram9_run0Rows.map Grid.ofRows
private theorem box30664_7_gram9_run0_eq : (box30664_7_gram5_right.bind (run row30664Orientation.signs 4 0x439797b6b2765276)) = box30664_7_gram9_run0 := by decide +kernel

private theorem box30664_7_gram9_run : box30664_7_gram5_right.bind (run row30664Orientation.signs 4 0x439797b6b2765276) = box30664_7_gram9_run0 :=
  box30664_7_gram9_run0_eq

private def box30664_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_7_gram9_run0 0 0 9 11 (-192288086613652) false).map Grid.toRows)
private def box30664_7_gram9_left : Option (Grid 12) := box30664_7_gram9_leftRows.map Grid.ofRows
private theorem box30664_7_gram9_left_eq : splitChild? row30664Orientation.signs box30664_7_gram9_run0 0 0 9 11 (-192288086613652) false = box30664_7_gram9_left := by decide +kernel

private def box30664_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_7_gram9_run0 0 0 9 11 (-192288086613652) true).map Grid.toRows)
private def box30664_7_gram9_right : Option (Grid 12) := box30664_7_gram9_rightRows.map Grid.ofRows
private theorem box30664_7_gram9_right_eq : splitChild? row30664Orientation.signs box30664_7_gram9_run0 0 0 9 11 (-192288086613652) true = box30664_7_gram9_right := by decide +kernel

private def box30664_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram9_left.bind (run row30664Orientation.signs 32 0x7531312032b73197538797b675b673b632b67386b27686a586957194219476b375839873a86363b742b797b673b692b67386b27686a576b3b473a86363a973b6738698b5a6b586a5a593a86363a973b653b6a6b586a56395a593a863a6b963b9b3a953b6b596))).map Grid.toRows)
private def box30664_7_gram10_run0 : Option (Grid 12) := box30664_7_gram10_run0Rows.map Grid.ofRows
private theorem box30664_7_gram10_run0_eq : (box30664_7_gram9_left.bind (run row30664Orientation.signs 32 0x7531312032b73197538797b675b673b632b67386b27686a586957194219476b375839873a86363b742b797b673b692b67386b27686a576b3b473a86363a973b6738698b5a6b586a5a593a86363a973b653b6a6b586a56395a593a863a6b963b9b3a953b6b596)) = box30664_7_gram10_run0 := by decide +kernel

private def box30664_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram10_run0.bind (run row30664Orientation.signs 19 0x7531312032b73197538797b675b673b632b67386b27686a586957194219476b375839873a863))).map Grid.toRows)
private def box30664_7_gram10_run32 : Option (Grid 12) := box30664_7_gram10_run32Rows.map Grid.ofRows
private theorem box30664_7_gram10_run32_eq : (box30664_7_gram10_run0.bind (run row30664Orientation.signs 19 0x7531312032b73197538797b675b673b632b67386b27686a586957194219476b375839873a863)) = box30664_7_gram10_run32 := by decide +kernel

private theorem box30664_7_gram10_run : box30664_7_gram9_left.bind (run row30664Orientation.signs 51 0x7531312032b73197538797b675b673b632b67386b27686a586957194219476b375839873a86363b742b797b673b692b67386b27686a576b3b473a86363a973b6738698b5a6b586a5a593a86363a973b653b6a6b586a56395a593a863a6b963b9b3a953b6b596) = box30664_7_gram10_run32 :=
  run_from_eq row30664Orientation.signs 32 19 0x7531312032b73197538797b675b673b632b67386b27686a586957194219476b375839873a86363b742b797b673b692b67386b27686a576b3b473a86363a973b6738698b5a6b586a5a593a86363a973b653b6a6b586a56395a593a863a6b963b9b3a953b6b596 box30664_7_gram10_run0_eq (box30664_7_gram10_run32_eq)

def box30664_7_gram10 : Tree 12 := .close 51 0x7531312032b73197538797b675b673b632b67386b27686a586957194219476b375839873a86363b742b797b673b692b67386b27686a576b3b473a86363a973b6738698b5a6b586a5a593a86363a973b653b6a6b586a56395a593a863a6b963b9b3a953b6b596
private theorem box30664_7_gram10_checked : box30664_7_gram10.checkToFrom row30664Orientation.signs (fun _ => false) box30664_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box30664_7_gram10_run (by decide +kernel)

private def box30664_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram9_right.bind (run row30664Orientation.signs 32 0xb08780b5b8a5709480b3a863b053b043b0529052439140915041312063a953b832b643a6a6b586a521947092409294ba54baa6b9a5b963b9b3a964b742b7649797b692b652b6b596b492))).map Grid.toRows)
private def box30664_7_gram11_run0 : Option (Grid 12) := box30664_7_gram11_run0Rows.map Grid.ofRows
private theorem box30664_7_gram11_run0_eq : (box30664_7_gram9_right.bind (run row30664Orientation.signs 32 0xb08780b5b8a5709480b3a863b053b043b0529052439140915041312063a953b832b643a6a6b586a521947092409294ba54baa6b9a5b963b9b3a964b742b7649797b692b652b6b596b492)) = box30664_7_gram11_run0 := by decide +kernel

private def box30664_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram11_run0.bind (run row30664Orientation.signs 5 0xb08780b5b8a5709480b3))).map Grid.toRows)
private def box30664_7_gram11_run32 : Option (Grid 12) := box30664_7_gram11_run32Rows.map Grid.ofRows
private theorem box30664_7_gram11_run32_eq : (box30664_7_gram11_run0.bind (run row30664Orientation.signs 5 0xb08780b5b8a5709480b3)) = box30664_7_gram11_run32 := by decide +kernel

private theorem box30664_7_gram11_run : box30664_7_gram9_right.bind (run row30664Orientation.signs 37 0xb08780b5b8a5709480b3a863b053b043b0529052439140915041312063a953b832b643a6a6b586a521947092409294ba54baa6b9a5b963b9b3a964b742b7649797b692b652b6b596b492) = box30664_7_gram11_run32 :=
  run_from_eq row30664Orientation.signs 32 5 0xb08780b5b8a5709480b3a863b053b043b0529052439140915041312063a953b832b643a6a6b586a521947092409294ba54baa6b9a5b963b9b3a964b742b7649797b692b652b6b596b492 box30664_7_gram11_run0_eq (box30664_7_gram11_run32_eq)

def box30664_7_gram11 : Tree 12 := .close 37 0xb08780b5b8a5709480b3a863b053b043b0529052439140915041312063a953b832b643a6a6b586a521947092409294ba54baa6b9a5b963b9b3a964b742b7649797b692b652b6b596b492
private theorem box30664_7_gram11_checked : box30664_7_gram11.checkToFrom row30664Orientation.signs (fun _ => false) box30664_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box30664_7_gram11_run (by decide +kernel)

def box30664_7_gram9 : Tree 12 := .split 4 0x439797b6b2765276 9 11 (-192288086613652) box30664_7_gram10 box30664_7_gram11
private theorem box30664_7_gram9_checked : box30664_7_gram9.checkToFrom row30664Orientation.signs (fun _ => false) box30664_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box30664_7_gram9_run box30664_7_gram9_left_eq box30664_7_gram9_right_eq box30664_7_gram10_checked box30664_7_gram11_checked

def box30664_7_gram5 : Tree 12 := .split 4 0x9853b3a975b6b596 6 7 (93197953583196) box30664_7_gram6 box30664_7_gram9
private theorem box30664_7_gram5_checked : box30664_7_gram5.checkToFrom row30664Orientation.signs (fun _ => false) box30664_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box30664_7_gram5_run box30664_7_gram5_left_eq box30664_7_gram5_right_eq box30664_7_gram6_checked box30664_7_gram9_checked

private def box30664_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram4_right.bind (run row30664Orientation.signs 32 0xa093a0539052523152905320321031b5a0b5b1a4a194219450b3a193b153b053b152b0525041532091203120521032b6b496b09521946492b1924092b06242919041504194ba54ba63a953b8a6b5b8a5b1956094b49264924092219094bab3a9a5b864b792b6b596b492))).map Grid.toRows)
private def box30664_7_gram12_run0 : Option (Grid 12) := box30664_7_gram12_run0Rows.map Grid.ofRows
private theorem box30664_7_gram12_run0_eq : (box30664_7_gram4_right.bind (run row30664Orientation.signs 32 0xa093a0539052523152905320321031b5a0b5b1a4a194219450b3a193b153b053b152b0525041532091203120521032b6b496b09521946492b1924092b06242919041504194ba54ba63a953b8a6b5b8a5b1956094b49264924092219094bab3a9a5b864b792b6b596b492)) = box30664_7_gram12_run0 := by decide +kernel

private def box30664_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram12_run0.bind (run row30664Orientation.signs 21 0xa093a0539052523152905320321031b5a0b5b1a4a194219450b3a193b153b053b152b052504153209120))).map Grid.toRows)
private def box30664_7_gram12_run32 : Option (Grid 12) := box30664_7_gram12_run32Rows.map Grid.ofRows
private theorem box30664_7_gram12_run32_eq : (box30664_7_gram12_run0.bind (run row30664Orientation.signs 21 0xa093a0539052523152905320321031b5a0b5b1a4a194219450b3a193b153b053b152b052504153209120)) = box30664_7_gram12_run32 := by decide +kernel

private theorem box30664_7_gram12_run : box30664_7_gram4_right.bind (run row30664Orientation.signs 53 0xa093a0539052523152905320321031b5a0b5b1a4a194219450b3a193b153b053b152b0525041532091203120521032b6b496b09521946492b1924092b06242919041504194ba54ba63a953b8a6b5b8a5b1956094b49264924092219094bab3a9a5b864b792b6b596b492) = box30664_7_gram12_run32 :=
  run_from_eq row30664Orientation.signs 32 21 0xa093a0539052523152905320321031b5a0b5b1a4a194219450b3a193b153b053b152b0525041532091203120521032b6b496b09521946492b1924092b06242919041504194ba54ba63a953b8a6b5b8a5b1956094b49264924092219094bab3a9a5b864b792b6b596b492 box30664_7_gram12_run0_eq (box30664_7_gram12_run32_eq)

def box30664_7_gram12 : Tree 12 := .close 53 0xa093a0539052523152905320321031b5a0b5b1a4a194219450b3a193b153b053b152b0525041532091203120521032b6b496b09521946492b1924092b06242919041504194ba54ba63a953b8a6b5b8a5b1956094b49264924092219094bab3a9a5b864b792b6b596b492
private theorem box30664_7_gram12_checked : box30664_7_gram12.checkToFrom row30664Orientation.signs (fun _ => false) box30664_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box30664_7_gram12_run (by decide +kernel)

def box30664_7_gram4 : Tree 12 := .split 0 0x0 9 11 (-176724495112530) box30664_7_gram5 box30664_7_gram12
private theorem box30664_7_gram4_checked : box30664_7_gram4.checkToFrom row30664Orientation.signs (fun _ => false) box30664_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box30664_7_gram4_run box30664_7_gram4_left_eq box30664_7_gram4_right_eq box30664_7_gram5_checked box30664_7_gram12_checked

def box30664_7_gram2 : Tree 12 := .split 1 0xb596 6 7 (70267208676881) box30664_7_gram3 box30664_7_gram4
private theorem box30664_7_gram2_checked : box30664_7_gram2.checkToFrom row30664Orientation.signs (fun _ => false) box30664_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box30664_7_gram2_run box30664_7_gram2_left_eq box30664_7_gram2_right_eq box30664_7_gram3_checked box30664_7_gram4_checked

private def box30664_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram1_right.bind (run row30664Orientation.signs 32 0x3194918481643164815481b361b364a38463b153614364924392b1924391429143512190312094ba84ba64ba54ba53b9a5b853a892b632b6b59698b5b985b2942194b49294bab3a963a992b6b596b985b194a6b998b6b596b492))).map Grid.toRows)
private def box30664_7_gram13_run0 : Option (Grid 12) := box30664_7_gram13_run0Rows.map Grid.ofRows
private theorem box30664_7_gram13_run0_eq : (box30664_7_gram1_right.bind (run row30664Orientation.signs 32 0x3194918481643164815481b361b364a38463b153614364924392b1924391429143512190312094ba84ba64ba54ba53b9a5b853a892b632b6b59698b5b985b2942194b49294bab3a963a992b6b596b985b194a6b998b6b596b492)) = box30664_7_gram13_run0 := by decide +kernel

private def box30664_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram13_run0.bind (run row30664Orientation.signs 13 0x3194918481643164815481b361b364a38463b153614364924392))).map Grid.toRows)
private def box30664_7_gram13_run32 : Option (Grid 12) := box30664_7_gram13_run32Rows.map Grid.ofRows
private theorem box30664_7_gram13_run32_eq : (box30664_7_gram13_run0.bind (run row30664Orientation.signs 13 0x3194918481643164815481b361b364a38463b153614364924392)) = box30664_7_gram13_run32 := by decide +kernel

private theorem box30664_7_gram13_run : box30664_7_gram1_right.bind (run row30664Orientation.signs 45 0x3194918481643164815481b361b364a38463b153614364924392b1924391429143512190312094ba84ba64ba54ba53b9a5b853a892b632b6b59698b5b985b2942194b49294bab3a963a992b6b596b985b194a6b998b6b596b492) = box30664_7_gram13_run32 :=
  run_from_eq row30664Orientation.signs 32 13 0x3194918481643164815481b361b364a38463b153614364924392b1924391429143512190312094ba84ba64ba54ba53b9a5b853a892b632b6b59698b5b985b2942194b49294bab3a963a992b6b596b985b194a6b998b6b596b492 box30664_7_gram13_run0_eq (box30664_7_gram13_run32_eq)

def box30664_7_gram13 : Tree 12 := .close 45 0x3194918481643164815481b361b364a38463b153614364924392b1924391429143512190312094ba84ba64ba54ba53b9a5b853a892b632b6b59698b5b985b2942194b49294bab3a963a992b6b596b985b194a6b998b6b596b492
private theorem box30664_7_gram13_checked : box30664_7_gram13.checkToFrom row30664Orientation.signs (fun _ => false) box30664_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box30664_7_gram13_run (by decide +kernel)

def box30664_7_gram1 : Tree 12 := .split 1 0xb276 9 11 (-145597312110286) box30664_7_gram2 box30664_7_gram13
private theorem box30664_7_gram1_checked : box30664_7_gram1.checkToFrom row30664Orientation.signs (fun _ => false) box30664_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30664_7_gram1_run box30664_7_gram1_left_eq box30664_7_gram1_right_eq box30664_7_gram2_checked box30664_7_gram13_checked

private def box30664_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram0_right.bind (run row30664Orientation.signs 3 0x64b7b47373b6))).map Grid.toRows)
private def box30664_7_gram14_run0 : Option (Grid 12) := box30664_7_gram14_run0Rows.map Grid.ofRows
private theorem box30664_7_gram14_run0_eq : (box30664_7_gram0_right.bind (run row30664Orientation.signs 3 0x64b7b47373b6)) = box30664_7_gram14_run0 := by decide +kernel

private theorem box30664_7_gram14_run : box30664_7_gram0_right.bind (run row30664Orientation.signs 3 0x64b7b47373b6) = box30664_7_gram14_run0 :=
  box30664_7_gram14_run0_eq

private def box30664_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_7_gram14_run0 0 0 9 11 (-145597312110286) false).map Grid.toRows)
private def box30664_7_gram14_left : Option (Grid 12) := box30664_7_gram14_leftRows.map Grid.ofRows
private theorem box30664_7_gram14_left_eq : splitChild? row30664Orientation.signs box30664_7_gram14_run0 0 0 9 11 (-145597312110286) false = box30664_7_gram14_left := by decide +kernel

private def box30664_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_7_gram14_run0 0 0 9 11 (-145597312110286) true).map Grid.toRows)
private def box30664_7_gram14_right : Option (Grid 12) := box30664_7_gram14_rightRows.map Grid.ofRows
private theorem box30664_7_gram14_right_eq : splitChild? row30664Orientation.signs box30664_7_gram14_run0 0 0 9 11 (-145597312110286) true = box30664_7_gram14_right := by decide +kernel

private def box30664_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram14_left.bind (run row30664Orientation.signs 3 0x719297b6b596))).map Grid.toRows)
private def box30664_7_gram15_run0 : Option (Grid 12) := box30664_7_gram15_run0Rows.map Grid.ofRows
private theorem box30664_7_gram15_run0_eq : (box30664_7_gram14_left.bind (run row30664Orientation.signs 3 0x719297b6b596)) = box30664_7_gram15_run0 := by decide +kernel

private theorem box30664_7_gram15_run : box30664_7_gram14_left.bind (run row30664Orientation.signs 3 0x719297b6b596) = box30664_7_gram15_run0 :=
  box30664_7_gram15_run0_eq

private def box30664_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_7_gram15_run0 0 0 6 7 (161990188302143) false).map Grid.toRows)
private def box30664_7_gram15_left : Option (Grid 12) := box30664_7_gram15_leftRows.map Grid.ofRows
private theorem box30664_7_gram15_left_eq : splitChild? row30664Orientation.signs box30664_7_gram15_run0 0 0 6 7 (161990188302143) false = box30664_7_gram15_left := by decide +kernel

private def box30664_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_7_gram15_run0 0 0 6 7 (161990188302143) true).map Grid.toRows)
private def box30664_7_gram15_right : Option (Grid 12) := box30664_7_gram15_rightRows.map Grid.ofRows
private theorem box30664_7_gram15_right_eq : splitChild? row30664Orientation.signs box30664_7_gram15_run0 0 0 6 7 (161990188302143) true = box30664_7_gram15_right := by decide +kernel

private def box30664_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram15_left.bind (run row30664Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30664_7_gram16_run0 : Option (Grid 12) := box30664_7_gram16_run0Rows.map Grid.ofRows
private theorem box30664_7_gram16_run0_eq : (box30664_7_gram15_left.bind (run row30664Orientation.signs 1 0xb276)) = box30664_7_gram16_run0 := by decide +kernel

private theorem box30664_7_gram16_run : box30664_7_gram15_left.bind (run row30664Orientation.signs 1 0xb276) = box30664_7_gram16_run0 :=
  box30664_7_gram16_run0_eq

private def box30664_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_7_gram16_run0 0 0 9 11 (-176724495112530) false).map Grid.toRows)
private def box30664_7_gram16_left : Option (Grid 12) := box30664_7_gram16_leftRows.map Grid.ofRows
private theorem box30664_7_gram16_left_eq : splitChild? row30664Orientation.signs box30664_7_gram16_run0 0 0 9 11 (-176724495112530) false = box30664_7_gram16_left := by decide +kernel

private def box30664_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_7_gram16_run0 0 0 9 11 (-176724495112530) true).map Grid.toRows)
private def box30664_7_gram16_right : Option (Grid 12) := box30664_7_gram16_rightRows.map Grid.ofRows
private theorem box30664_7_gram16_right_eq : splitChild? row30664Orientation.signs box30664_7_gram16_run0 0 0 9 11 (-176724495112530) true = box30664_7_gram16_right := by decide +kernel

private def box30664_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram16_left.bind (run row30664Orientation.signs 16 0x504154bab4a7a7b5b072a7b67194a6b37092a6b9b3a997b675b6b596b195b093))).map Grid.toRows)
private def box30664_7_gram17_run0 : Option (Grid 12) := box30664_7_gram17_run0Rows.map Grid.ofRows
private theorem box30664_7_gram17_run0_eq : (box30664_7_gram16_left.bind (run row30664Orientation.signs 16 0x504154bab4a7a7b5b072a7b67194a6b37092a6b9b3a997b675b6b596b195b093)) = box30664_7_gram17_run0 := by decide +kernel

private theorem box30664_7_gram17_run : box30664_7_gram16_left.bind (run row30664Orientation.signs 16 0x504154bab4a7a7b5b072a7b67194a6b37092a6b9b3a997b675b6b596b195b093) = box30664_7_gram17_run0 :=
  box30664_7_gram17_run0_eq

private def box30664_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_7_gram17_run0 0 0 6 7 (139059443395827) false).map Grid.toRows)
private def box30664_7_gram17_left : Option (Grid 12) := box30664_7_gram17_leftRows.map Grid.ofRows
private theorem box30664_7_gram17_left_eq : splitChild? row30664Orientation.signs box30664_7_gram17_run0 0 0 6 7 (139059443395827) false = box30664_7_gram17_left := by decide +kernel

private def box30664_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_7_gram17_run0 0 0 6 7 (139059443395827) true).map Grid.toRows)
private def box30664_7_gram17_right : Option (Grid 12) := box30664_7_gram17_rightRows.map Grid.ofRows
private theorem box30664_7_gram17_right_eq : splitChild? row30664Orientation.signs box30664_7_gram17_run0 0 0 6 7 (139059443395827) true = box30664_7_gram17_right := by decide +kernel

private def box30664_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram17_left.bind (run row30664Orientation.signs 24 0x104242514051219042b72194549250924092b45294529152542152902190504142b7b4925492409242b792b652b6b276))).map Grid.toRows)
private def box30664_7_gram18_run0 : Option (Grid 12) := box30664_7_gram18_run0Rows.map Grid.ofRows
private theorem box30664_7_gram18_run0_eq : (box30664_7_gram17_left.bind (run row30664Orientation.signs 24 0x104242514051219042b72194549250924092b45294529152542152902190504142b7b4925492409242b792b652b6b276)) = box30664_7_gram18_run0 := by decide +kernel

private theorem box30664_7_gram18_run : box30664_7_gram17_left.bind (run row30664Orientation.signs 24 0x104242514051219042b72194549250924092b45294529152542152902190504142b7b4925492409242b792b652b6b276) = box30664_7_gram18_run0 :=
  box30664_7_gram18_run0_eq

def box30664_7_gram18 : Tree 12 := .close 24 0x104242514051219042b72194549250924092b45294529152542152902190504142b7b4925492409242b792b652b6b276
private theorem box30664_7_gram18_checked : box30664_7_gram18.checkToFrom row30664Orientation.signs (fun _ => false) box30664_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box30664_7_gram18_run (by decide +kernel)

private def box30664_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram17_right.bind (run row30664Orientation.signs 24 0x921092b621b5b2659165b17461b371929152615252b131b021b57194b174b1927192b092b052219097b692b652b6b276))).map Grid.toRows)
private def box30664_7_gram19_run0 : Option (Grid 12) := box30664_7_gram19_run0Rows.map Grid.ofRows
private theorem box30664_7_gram19_run0_eq : (box30664_7_gram17_right.bind (run row30664Orientation.signs 24 0x921092b621b5b2659165b17461b371929152615252b131b021b57194b174b1927192b092b052219097b692b652b6b276)) = box30664_7_gram19_run0 := by decide +kernel

private theorem box30664_7_gram19_run : box30664_7_gram17_right.bind (run row30664Orientation.signs 24 0x921092b621b5b2659165b17461b371929152615252b131b021b57194b174b1927192b092b052219097b692b652b6b276) = box30664_7_gram19_run0 :=
  box30664_7_gram19_run0_eq

def box30664_7_gram19 : Tree 12 := .close 24 0x921092b621b5b2659165b17461b371929152615252b131b021b57194b174b1927192b092b052219097b692b652b6b276
private theorem box30664_7_gram19_checked : box30664_7_gram19.checkToFrom row30664Orientation.signs (fun _ => false) box30664_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box30664_7_gram19_run (by decide +kernel)

def box30664_7_gram17 : Tree 12 := .split 16 0x504154bab4a7a7b5b072a7b67194a6b37092a6b9b3a997b675b6b596b195b093 6 7 (139059443395827) box30664_7_gram18 box30664_7_gram19
private theorem box30664_7_gram17_checked : box30664_7_gram17.checkToFrom row30664Orientation.signs (fun _ => false) box30664_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box30664_7_gram17_run box30664_7_gram17_left_eq box30664_7_gram17_right_eq box30664_7_gram18_checked box30664_7_gram19_checked

private def box30664_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram16_right.bind (run row30664Orientation.signs 32 0x906550b3b053b0726072706250414021219054ba53b853a842b792b6b2942194b09470946094b093b492409242914091219094bab3a9a5b864b742b7649797b692b6b596b294b492))).map Grid.toRows)
private def box30664_7_gram20_run0 : Option (Grid 12) := box30664_7_gram20_run0Rows.map Grid.ofRows
private theorem box30664_7_gram20_run0_eq : (box30664_7_gram16_right.bind (run row30664Orientation.signs 32 0x906550b3b053b0726072706250414021219054ba53b853a842b792b6b2942194b09470946094b093b492409242914091219094bab3a9a5b864b742b7649797b692b6b596b294b492)) = box30664_7_gram20_run0 := by decide +kernel

private def box30664_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram20_run0.bind (run row30664Orientation.signs 4 0x906550b3b053b072))).map Grid.toRows)
private def box30664_7_gram20_run32 : Option (Grid 12) := box30664_7_gram20_run32Rows.map Grid.ofRows
private theorem box30664_7_gram20_run32_eq : (box30664_7_gram20_run0.bind (run row30664Orientation.signs 4 0x906550b3b053b072)) = box30664_7_gram20_run32 := by decide +kernel

private theorem box30664_7_gram20_run : box30664_7_gram16_right.bind (run row30664Orientation.signs 36 0x906550b3b053b0726072706250414021219054ba53b853a842b792b6b2942194b09470946094b093b492409242914091219094bab3a9a5b864b742b7649797b692b6b596b294b492) = box30664_7_gram20_run32 :=
  run_from_eq row30664Orientation.signs 32 4 0x906550b3b053b0726072706250414021219054ba53b853a842b792b6b2942194b09470946094b093b492409242914091219094bab3a9a5b864b742b7649797b692b6b596b294b492 box30664_7_gram20_run0_eq (box30664_7_gram20_run32_eq)

def box30664_7_gram20 : Tree 12 := .close 36 0x906550b3b053b0726072706250414021219054ba53b853a842b792b6b2942194b09470946094b093b492409242914091219094bab3a9a5b864b742b7649797b692b6b596b294b492
private theorem box30664_7_gram20_checked : box30664_7_gram20.checkToFrom row30664Orientation.signs (fun _ => false) box30664_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box30664_7_gram20_run (by decide +kernel)

def box30664_7_gram16 : Tree 12 := .split 1 0xb276 9 11 (-176724495112530) box30664_7_gram17 box30664_7_gram20
private theorem box30664_7_gram16_checked : box30664_7_gram16.checkToFrom row30664Orientation.signs (fun _ => false) box30664_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box30664_7_gram16_run box30664_7_gram16_left_eq box30664_7_gram16_right_eq box30664_7_gram17_checked box30664_7_gram20_checked

private def box30664_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram15_right.bind (run row30664Orientation.signs 32 0xb043b05252b1b25140515041219021975097409752b643a6b276527671b576959175b1a4b0a4a1947194a674a1749764926494a271927062219063a9a6b764b7a2b7b4a764a7a697b27671b57695b1759175a075a7b497a4b1a4a1946094a17460727062504194ba64b754b7b4a7a7b5a7947194609464b797b675b6b49664736072))).map Grid.toRows)
private def box30664_7_gram21_run0 : Option (Grid 12) := box30664_7_gram21_run0Rows.map Grid.ofRows
private theorem box30664_7_gram21_run0_eq : (box30664_7_gram15_right.bind (run row30664Orientation.signs 32 0xb043b05252b1b25140515041219021975097409752b643a6b276527671b576959175b1a4b0a4a1947194a674a1749764926494a271927062219063a9a6b764b7a2b7b4a764a7a697b27671b57695b1759175a075a7b497a4b1a4a1946094a17460727062504194ba64b754b7b4a7a7b5a7947194609464b797b675b6b49664736072)) = box30664_7_gram21_run0 := by decide +kernel

private def box30664_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram21_run0.bind (run row30664Orientation.signs 32 0xb043b05252b1b25140515041219021975097409752b643a6b276527671b576959175b1a4b0a4a1947194a674a1749764926494a271927062219063a9a6b764b7a2b7))).map Grid.toRows)
private def box30664_7_gram21_run32 : Option (Grid 12) := box30664_7_gram21_run32Rows.map Grid.ofRows
private theorem box30664_7_gram21_run32_eq : (box30664_7_gram21_run0.bind (run row30664Orientation.signs 32 0xb043b05252b1b25140515041219021975097409752b643a6b276527671b576959175b1a4b0a4a1947194a674a1749764926494a271927062219063a9a6b764b7a2b7)) = box30664_7_gram21_run32 := by decide +kernel

private def box30664_7_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram21_run32.bind (run row30664Orientation.signs 1 0xb043))).map Grid.toRows)
private def box30664_7_gram21_run64 : Option (Grid 12) := box30664_7_gram21_run64Rows.map Grid.ofRows
private theorem box30664_7_gram21_run64_eq : (box30664_7_gram21_run32.bind (run row30664Orientation.signs 1 0xb043)) = box30664_7_gram21_run64 := by decide +kernel

private theorem box30664_7_gram21_run : box30664_7_gram15_right.bind (run row30664Orientation.signs 65 0xb043b05252b1b25140515041219021975097409752b643a6b276527671b576959175b1a4b0a4a1947194a674a1749764926494a271927062219063a9a6b764b7a2b7b4a764a7a697b27671b57695b1759175a075a7b497a4b1a4a1946094a17460727062504194ba64b754b7b4a7a7b5a7947194609464b797b675b6b49664736072) = box30664_7_gram21_run64 :=
  run_from_eq row30664Orientation.signs 32 33 0xb043b05252b1b25140515041219021975097409752b643a6b276527671b576959175b1a4b0a4a1947194a674a1749764926494a271927062219063a9a6b764b7a2b7b4a764a7a697b27671b57695b1759175a075a7b497a4b1a4a1946094a17460727062504194ba64b754b7b4a7a7b5a7947194609464b797b675b6b49664736072 box30664_7_gram21_run0_eq (run_from_eq row30664Orientation.signs 32 1 0xb043b05252b1b25140515041219021975097409752b643a6b276527671b576959175b1a4b0a4a1947194a674a1749764926494a271927062219063a9a6b764b7a2b7 box30664_7_gram21_run32_eq (box30664_7_gram21_run64_eq))

def box30664_7_gram21 : Tree 12 := .close 65 0xb043b05252b1b25140515041219021975097409752b643a6b276527671b576959175b1a4b0a4a1947194a674a1749764926494a271927062219063a9a6b764b7a2b7b4a764a7a697b27671b57695b1759175a075a7b497a4b1a4a1946094a17460727062504194ba64b754b7b4a7a7b5a7947194609464b797b675b6b49664736072
private theorem box30664_7_gram21_checked : box30664_7_gram21.checkToFrom row30664Orientation.signs (fun _ => false) box30664_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box30664_7_gram21_run (by decide +kernel)

def box30664_7_gram15 : Tree 12 := .split 3 0x719297b6b596 6 7 (161990188302143) box30664_7_gram16 box30664_7_gram21
private theorem box30664_7_gram15_checked : box30664_7_gram15.checkToFrom row30664Orientation.signs (fun _ => false) box30664_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box30664_7_gram15_run box30664_7_gram15_left_eq box30664_7_gram15_right_eq box30664_7_gram16_checked box30664_7_gram21_checked

private def box30664_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram14_right.bind (run row30664Orientation.signs 32 0x5342439142914351534154312190312094ba54ba53b943b9a5b852a882b7b4a782a74397a29797b673b6a2b692b682b632b6b596a7b5b8a5b985b2942194a7649764a264a893768394ba64baa6b9b3a963a9a5b8649797b675b692b6b5968695b98598b39853b492a6b953b9b596b294b492))).map Grid.toRows)
private def box30664_7_gram22_run0 : Option (Grid 12) := box30664_7_gram22_run0Rows.map Grid.ofRows
private theorem box30664_7_gram22_run0_eq : (box30664_7_gram14_right.bind (run row30664Orientation.signs 32 0x5342439142914351534154312190312094ba54ba53b943b9a5b852a882b7b4a782a74397a29797b673b6a2b692b682b632b6b596a7b5b8a5b985b2942194a7649764a264a893768394ba64baa6b9b3a963a9a5b8649797b675b692b6b5968695b98598b39853b492a6b953b9b596b294b492)) = box30664_7_gram22_run0 := by decide +kernel

private def box30664_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_7_gram22_run0.bind (run row30664Orientation.signs 25 0x5342439142914351534154312190312094ba54ba53b943b9a5b852a882b7b4a782a74397a29797b673b6a2b692b682b632b6))).map Grid.toRows)
private def box30664_7_gram22_run32 : Option (Grid 12) := box30664_7_gram22_run32Rows.map Grid.ofRows
private theorem box30664_7_gram22_run32_eq : (box30664_7_gram22_run0.bind (run row30664Orientation.signs 25 0x5342439142914351534154312190312094ba54ba53b943b9a5b852a882b7b4a782a74397a29797b673b6a2b692b682b632b6)) = box30664_7_gram22_run32 := by decide +kernel

private theorem box30664_7_gram22_run : box30664_7_gram14_right.bind (run row30664Orientation.signs 57 0x5342439142914351534154312190312094ba54ba53b943b9a5b852a882b7b4a782a74397a29797b673b6a2b692b682b632b6b596a7b5b8a5b985b2942194a7649764a264a893768394ba64baa6b9b3a963a9a5b8649797b675b692b6b5968695b98598b39853b492a6b953b9b596b294b492) = box30664_7_gram22_run32 :=
  run_from_eq row30664Orientation.signs 32 25 0x5342439142914351534154312190312094ba54ba53b943b9a5b852a882b7b4a782a74397a29797b673b6a2b692b682b632b6b596a7b5b8a5b985b2942194a7649764a264a893768394ba64baa6b9b3a963a9a5b8649797b675b692b6b5968695b98598b39853b492a6b953b9b596b294b492 box30664_7_gram22_run0_eq (box30664_7_gram22_run32_eq)

def box30664_7_gram22 : Tree 12 := .close 57 0x5342439142914351534154312190312094ba54ba53b943b9a5b852a882b7b4a782a74397a29797b673b6a2b692b682b632b6b596a7b5b8a5b985b2942194a7649764a264a893768394ba64baa6b9b3a963a9a5b8649797b675b692b6b5968695b98598b39853b492a6b953b9b596b294b492
private theorem box30664_7_gram22_checked : box30664_7_gram22.checkToFrom row30664Orientation.signs (fun _ => false) box30664_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box30664_7_gram22_run (by decide +kernel)

def box30664_7_gram14 : Tree 12 := .split 3 0x64b7b47373b6 9 11 (-145597312110286) box30664_7_gram15 box30664_7_gram22
private theorem box30664_7_gram14_checked : box30664_7_gram14.checkToFrom row30664Orientation.signs (fun _ => false) box30664_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30664_7_gram14_run box30664_7_gram14_left_eq box30664_7_gram14_right_eq box30664_7_gram15_checked box30664_7_gram22_checked

def box30664_7_gram0 : Tree 12 := .split 7 0xb9a6a6b853b82194a6b340924091 6 7 (116128698489512) box30664_7_gram1 box30664_7_gram14
private theorem box30664_7_gram0_checked : box30664_7_gram0.checkToFrom row30664Orientation.signs (fun _ => false) box30664_7_start = true :=
  Tree.checkToFrom_split_eq box30664_7_gram0_run box30664_7_gram0_left_eq box30664_7_gram0_right_eq box30664_7_gram1_checked box30664_7_gram14_checked

def box30664_7 : CoherenceTree 12 := .box box30664_7_gram0

theorem box30664_7_checked : box30664_7.withAngles row30664Pattern row30664Orientation.signs row30664Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30664Pattern) (s := row30664Orientation.signs) (cuts := row30664Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box30664_7_gram0)
    box30664_7_start_eq box30664_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
