module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30664 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30664_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30664Pattern row30664Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box30664_6_start : Option (Grid 12) := box30664_6_startRows.map Grid.ofRows
private theorem box30664_6_start_eq : (some (angleStart row30664Pattern row30664Cuts (207112806300908, 207482242207841))) = box30664_6_start := by decide +kernel

private def box30664_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_start.bind (run row30664Orientation.signs 8 0xb9a698537042a6b853b8219440924091))).map Grid.toRows)
private def box30664_6_gram0_run0 : Option (Grid 12) := box30664_6_gram0_run0Rows.map Grid.ofRows
private theorem box30664_6_gram0_run0_eq : (box30664_6_start.bind (run row30664Orientation.signs 8 0xb9a698537042a6b853b8219440924091)) = box30664_6_gram0_run0 := by decide +kernel

private theorem box30664_6_gram0_run : box30664_6_start.bind (run row30664Orientation.signs 8 0xb9a698537042a6b853b8219440924091) = box30664_6_gram0_run0 :=
  box30664_6_gram0_run0_eq

private def box30664_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_6_gram0_run0 0 0 6 7 (115399824534877) false).map Grid.toRows)
private def box30664_6_gram0_left : Option (Grid 12) := box30664_6_gram0_leftRows.map Grid.ofRows
private theorem box30664_6_gram0_left_eq : splitChild? row30664Orientation.signs box30664_6_gram0_run0 0 0 6 7 (115399824534877) false = box30664_6_gram0_left := by decide +kernel

private def box30664_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_6_gram0_run0 0 0 6 7 (115399824534877) true).map Grid.toRows)
private def box30664_6_gram0_right : Option (Grid 12) := box30664_6_gram0_rightRows.map Grid.ofRows
private theorem box30664_6_gram0_right_eq : splitChild? row30664Orientation.signs box30664_6_gram0_run0 0 0 6 7 (115399824534877) true = box30664_6_gram0_right := by decide +kernel

private def box30664_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram0_left.bind (run row30664Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30664_6_gram1_run0 : Option (Grid 12) := box30664_6_gram1_run0Rows.map Grid.ofRows
private theorem box30664_6_gram1_run0_eq : (box30664_6_gram0_left.bind (run row30664Orientation.signs 1 0xb276)) = box30664_6_gram1_run0 := by decide +kernel

private theorem box30664_6_gram1_run : box30664_6_gram0_left.bind (run row30664Orientation.signs 1 0xb276) = box30664_6_gram1_run0 :=
  box30664_6_gram1_run0_eq

private def box30664_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_6_gram1_run0 0 0 9 11 (-148673163481991) false).map Grid.toRows)
private def box30664_6_gram1_left : Option (Grid 12) := box30664_6_gram1_leftRows.map Grid.ofRows
private theorem box30664_6_gram1_left_eq : splitChild? row30664Orientation.signs box30664_6_gram1_run0 0 0 9 11 (-148673163481991) false = box30664_6_gram1_left := by decide +kernel

private def box30664_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_6_gram1_run0 0 0 9 11 (-148673163481991) true).map Grid.toRows)
private def box30664_6_gram1_right : Option (Grid 12) := box30664_6_gram1_rightRows.map Grid.ofRows
private theorem box30664_6_gram1_right_eq : splitChild? row30664Orientation.signs box30664_6_gram1_run0 0 0 9 11 (-148673163481991) true = box30664_6_gram1_right := by decide +kernel

private def box30664_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram1_left.bind (run row30664Orientation.signs 1 0xb596))).map Grid.toRows)
private def box30664_6_gram2_run0 : Option (Grid 12) := box30664_6_gram2_run0Rows.map Grid.ofRows
private theorem box30664_6_gram2_run0_eq : (box30664_6_gram1_left.bind (run row30664Orientation.signs 1 0xb596)) = box30664_6_gram2_run0 := by decide +kernel

private theorem box30664_6_gram2_run : box30664_6_gram1_left.bind (run row30664Orientation.signs 1 0xb596) = box30664_6_gram2_run0 :=
  box30664_6_gram2_run0_eq

private def box30664_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_6_gram2_run0 0 0 6 7 (69358615698395) false).map Grid.toRows)
private def box30664_6_gram2_left : Option (Grid 12) := box30664_6_gram2_leftRows.map Grid.ofRows
private theorem box30664_6_gram2_left_eq : splitChild? row30664Orientation.signs box30664_6_gram2_run0 0 0 6 7 (69358615698395) false = box30664_6_gram2_left := by decide +kernel

private def box30664_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_6_gram2_run0 0 0 6 7 (69358615698395) true).map Grid.toRows)
private def box30664_6_gram2_right : Option (Grid 12) := box30664_6_gram2_rightRows.map Grid.ofRows
private theorem box30664_6_gram2_right_eq : splitChild? row30664Orientation.signs box30664_6_gram2_run0 0 0 6 7 (69358615698395) true = box30664_6_gram2_right := by decide +kernel

private def box30664_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram2_left.bind (run row30664Orientation.signs 32 0x7321713021303120321032b73197219797b673b692b6738671a4a7b370b3b9a3a793867376b2a192b0525041219063b773b692b67386b376b276a2b5b9a3907376b25492703263b732b797b673b692b652b67386b376b276327676b273865286b276827676b282b6b2769762))).map Grid.toRows)
private def box30664_6_gram3_run0 : Option (Grid 12) := box30664_6_gram3_run0Rows.map Grid.ofRows
private theorem box30664_6_gram3_run0_eq : (box30664_6_gram2_left.bind (run row30664Orientation.signs 32 0x7321713021303120321032b73197219797b673b692b6738671a4a7b370b3b9a3a793867376b2a192b0525041219063b773b692b67386b376b276a2b5b9a3907376b25492703263b732b797b673b692b652b67386b376b276327676b273865286b276827676b282b6b2769762)) = box30664_6_gram3_run0 := by decide +kernel

private def box30664_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram3_run0.bind (run row30664Orientation.signs 22 0x7321713021303120321032b73197219797b673b692b6738671a4a7b370b3b9a3a793867376b2a192b0525041))).map Grid.toRows)
private def box30664_6_gram3_run32 : Option (Grid 12) := box30664_6_gram3_run32Rows.map Grid.ofRows
private theorem box30664_6_gram3_run32_eq : (box30664_6_gram3_run0.bind (run row30664Orientation.signs 22 0x7321713021303120321032b73197219797b673b692b6738671a4a7b370b3b9a3a793867376b2a192b0525041)) = box30664_6_gram3_run32 := by decide +kernel

private theorem box30664_6_gram3_run : box30664_6_gram2_left.bind (run row30664Orientation.signs 54 0x7321713021303120321032b73197219797b673b692b6738671a4a7b370b3b9a3a793867376b2a192b0525041219063b773b692b67386b376b276a2b5b9a3907376b25492703263b732b797b673b692b652b67386b376b276327676b273865286b276827676b282b6b2769762) = box30664_6_gram3_run32 :=
  run_from_eq row30664Orientation.signs 32 22 0x7321713021303120321032b73197219797b673b692b6738671a4a7b370b3b9a3a793867376b2a192b0525041219063b773b692b67386b376b276a2b5b9a3907376b25492703263b732b797b673b692b652b67386b376b276327676b273865286b276827676b282b6b2769762 box30664_6_gram3_run0_eq (box30664_6_gram3_run32_eq)

def box30664_6_gram3 : Tree 12 := .close 54 0x7321713021303120321032b73197219797b673b692b6738671a4a7b370b3b9a3a793867376b2a192b0525041219063b773b692b67386b376b276a2b5b9a3907376b25492703263b732b797b673b692b652b67386b376b276327676b273865286b276827676b282b6b2769762
private theorem box30664_6_gram3_checked : box30664_6_gram3.checkToFrom row30664Orientation.signs (fun _ => false) box30664_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box30664_6_gram3_run (by decide +kernel)

private theorem box30664_6_gram4_run : box30664_6_gram2_right.bind (run row30664Orientation.signs 0 0x0) = box30664_6_gram2_right :=
  run_from_zero row30664Orientation.signs 0 box30664_6_gram2_right

private def box30664_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_6_gram2_right 0 0 9 11 (-178077702844916) false).map Grid.toRows)
private def box30664_6_gram4_left : Option (Grid 12) := box30664_6_gram4_leftRows.map Grid.ofRows
private theorem box30664_6_gram4_left_eq : splitChild? row30664Orientation.signs box30664_6_gram2_right 0 0 9 11 (-178077702844916) false = box30664_6_gram4_left := by decide +kernel

private def box30664_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_6_gram2_right 0 0 9 11 (-178077702844916) true).map Grid.toRows)
private def box30664_6_gram4_right : Option (Grid 12) := box30664_6_gram4_rightRows.map Grid.ofRows
private theorem box30664_6_gram4_right_eq : splitChild? row30664Orientation.signs box30664_6_gram2_right 0 0 9 11 (-178077702844916) true = box30664_6_gram4_right := by decide +kernel

private def box30664_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram4_left.bind (run row30664Orientation.signs 5 0xb072b3a975b6b596b195))).map Grid.toRows)
private def box30664_6_gram5_run0 : Option (Grid 12) := box30664_6_gram5_run0Rows.map Grid.ofRows
private theorem box30664_6_gram5_run0_eq : (box30664_6_gram4_left.bind (run row30664Orientation.signs 5 0xb072b3a975b6b596b195)) = box30664_6_gram5_run0 := by decide +kernel

private theorem box30664_6_gram5_run : box30664_6_gram4_left.bind (run row30664Orientation.signs 5 0xb072b3a975b6b596b195) = box30664_6_gram5_run0 :=
  box30664_6_gram5_run0_eq

private def box30664_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_6_gram5_run0 0 0 6 7 (92379220116636) false).map Grid.toRows)
private def box30664_6_gram5_left : Option (Grid 12) := box30664_6_gram5_leftRows.map Grid.ofRows
private theorem box30664_6_gram5_left_eq : splitChild? row30664Orientation.signs box30664_6_gram5_run0 0 0 6 7 (92379220116636) false = box30664_6_gram5_left := by decide +kernel

private def box30664_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_6_gram5_run0 0 0 6 7 (92379220116636) true).map Grid.toRows)
private def box30664_6_gram5_right : Option (Grid 12) := box30664_6_gram5_rightRows.map Grid.ofRows
private theorem box30664_6_gram5_right_eq : splitChild? row30664Orientation.signs box30664_6_gram5_run0 0 0 6 7 (92379220116636) true = box30664_6_gram5_right := by decide +kernel

private def box30664_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram5_left.bind (run row30664Orientation.signs 13 0xb0525041a2b5549252b65276719497b675b673b692b6b2766472))).map Grid.toRows)
private def box30664_6_gram6_run0 : Option (Grid 12) := box30664_6_gram6_run0Rows.map Grid.ofRows
private theorem box30664_6_gram6_run0_eq : (box30664_6_gram5_left.bind (run row30664Orientation.signs 13 0xb0525041a2b5549252b65276719497b675b673b692b6b2766472)) = box30664_6_gram6_run0 := by decide +kernel

private theorem box30664_6_gram6_run : box30664_6_gram5_left.bind (run row30664Orientation.signs 13 0xb0525041a2b5549252b65276719497b675b673b692b6b2766472) = box30664_6_gram6_run0 :=
  box30664_6_gram6_run0_eq

private def box30664_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_6_gram6_run0 0 0 9 11 (-192779972526379) false).map Grid.toRows)
private def box30664_6_gram6_left : Option (Grid 12) := box30664_6_gram6_leftRows.map Grid.ofRows
private theorem box30664_6_gram6_left_eq : splitChild? row30664Orientation.signs box30664_6_gram6_run0 0 0 9 11 (-192779972526379) false = box30664_6_gram6_left := by decide +kernel

private def box30664_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_6_gram6_run0 0 0 9 11 (-192779972526379) true).map Grid.toRows)
private def box30664_6_gram6_right : Option (Grid 12) := box30664_6_gram6_rightRows.map Grid.ofRows
private theorem box30664_6_gram6_right_eq : splitChild? row30664Orientation.signs box30664_6_gram6_run0 0 0 9 11 (-192779972526379) true = box30664_6_gram6_right := by decide +kernel

private def box30664_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram6_left.bind (run row30664Orientation.signs 32 0x8643847264724391425194212130312086b782b732b7649742973197219797b673b692b643a673868476b276b8a586a571a4a7b376b3a593a863645163b773b653b6a786738686a563958295a165a593a863985354a25492a6b963b9b3a964974397619797b653b692b652b6b596))).map Grid.toRows)
private def box30664_6_gram7_run0 : Option (Grid 12) := box30664_6_gram7_run0Rows.map Grid.ofRows
private theorem box30664_6_gram7_run0_eq : (box30664_6_gram6_left.bind (run row30664Orientation.signs 32 0x8643847264724391425194212130312086b782b732b7649742973197219797b673b692b643a673868476b276b8a586a571a4a7b376b3a593a863645163b773b653b6a786738686a563958295a165a593a863985354a25492a6b963b9b3a964974397619797b653b692b652b6b596)) = box30664_6_gram7_run0 := by decide +kernel

private def box30664_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram7_run0.bind (run row30664Orientation.signs 23 0x8643847264724391425194212130312086b782b732b7649742973197219797b673b692b643a673868476b276b8a5))).map Grid.toRows)
private def box30664_6_gram7_run32 : Option (Grid 12) := box30664_6_gram7_run32Rows.map Grid.ofRows
private theorem box30664_6_gram7_run32_eq : (box30664_6_gram7_run0.bind (run row30664Orientation.signs 23 0x8643847264724391425194212130312086b782b732b7649742973197219797b673b692b643a673868476b276b8a5)) = box30664_6_gram7_run32 := by decide +kernel

private theorem box30664_6_gram7_run : box30664_6_gram6_left.bind (run row30664Orientation.signs 55 0x8643847264724391425194212130312086b782b732b7649742973197219797b673b692b643a673868476b276b8a586a571a4a7b376b3a593a863645163b773b653b6a786738686a563958295a165a593a863985354a25492a6b963b9b3a964974397619797b653b692b652b6b596) = box30664_6_gram7_run32 :=
  run_from_eq row30664Orientation.signs 32 23 0x8643847264724391425194212130312086b782b732b7649742973197219797b673b692b643a673868476b276b8a586a571a4a7b376b3a593a863645163b773b653b6a786738686a563958295a165a593a863985354a25492a6b963b9b3a964974397619797b653b692b652b6b596 box30664_6_gram7_run0_eq (box30664_6_gram7_run32_eq)

def box30664_6_gram7 : Tree 12 := .close 55 0x8643847264724391425194212130312086b782b732b7649742973197219797b673b692b643a673868476b276b8a586a571a4a7b376b3a593a863645163b773b653b6a786738686a563958295a165a593a863985354a25492a6b963b9b3a964974397619797b653b692b652b6b596
private theorem box30664_6_gram7_checked : box30664_6_gram7.checkToFrom row30664Orientation.signs (fun _ => false) box30664_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box30664_6_gram7_run (by decide +kernel)

private def box30664_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram6_right.bind (run row30664Orientation.signs 32 0x30b7b387b08773b67386b8a586a58695709476b380b370b39873b0739073a8638072b052409150419731312063a952a882b732b773b632b67386a8b5a6b5a2b5b8a586a582a5869571942194709498b3a8637092409294ba54baa6b9a5b963b9b3a997b692b6b596b490))).map Grid.toRows)
private def box30664_6_gram8_run0 : Option (Grid 12) := box30664_6_gram8_run0Rows.map Grid.ofRows
private theorem box30664_6_gram8_run0_eq : (box30664_6_gram6_right.bind (run row30664Orientation.signs 32 0x30b7b387b08773b67386b8a586a58695709476b380b370b39873b0739073a8638072b052409150419731312063a952a882b732b773b632b67386a8b5a6b5a2b5b8a586a582a5869571942194709498b3a8637092409294ba54baa6b9a5b963b9b3a997b692b6b596b490)) = box30664_6_gram8_run0 := by decide +kernel

private def box30664_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram8_run0.bind (run row30664Orientation.signs 21 0x30b7b387b08773b67386b8a586a58695709476b380b370b39873b0739073a8638072b052409150419731))).map Grid.toRows)
private def box30664_6_gram8_run32 : Option (Grid 12) := box30664_6_gram8_run32Rows.map Grid.ofRows
private theorem box30664_6_gram8_run32_eq : (box30664_6_gram8_run0.bind (run row30664Orientation.signs 21 0x30b7b387b08773b67386b8a586a58695709476b380b370b39873b0739073a8638072b052409150419731)) = box30664_6_gram8_run32 := by decide +kernel

private theorem box30664_6_gram8_run : box30664_6_gram6_right.bind (run row30664Orientation.signs 53 0x30b7b387b08773b67386b8a586a58695709476b380b370b39873b0739073a8638072b052409150419731312063a952a882b732b773b632b67386a8b5a6b5a2b5b8a586a582a5869571942194709498b3a8637092409294ba54baa6b9a5b963b9b3a997b692b6b596b490) = box30664_6_gram8_run32 :=
  run_from_eq row30664Orientation.signs 32 21 0x30b7b387b08773b67386b8a586a58695709476b380b370b39873b0739073a8638072b052409150419731312063a952a882b732b773b632b67386a8b5a6b5a2b5b8a586a582a5869571942194709498b3a8637092409294ba54baa6b9a5b963b9b3a997b692b6b596b490 box30664_6_gram8_run0_eq (box30664_6_gram8_run32_eq)

def box30664_6_gram8 : Tree 12 := .close 53 0x30b7b387b08773b67386b8a586a58695709476b380b370b39873b0739073a8638072b052409150419731312063a952a882b732b773b632b67386a8b5a6b5a2b5b8a586a582a5869571942194709498b3a8637092409294ba54baa6b9a5b963b9b3a997b692b6b596b490
private theorem box30664_6_gram8_checked : box30664_6_gram8.checkToFrom row30664Orientation.signs (fun _ => false) box30664_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box30664_6_gram8_run (by decide +kernel)

def box30664_6_gram6 : Tree 12 := .split 13 0xb0525041a2b5549252b65276719497b675b673b692b6b2766472 9 11 (-192779972526379) box30664_6_gram7 box30664_6_gram8
private theorem box30664_6_gram6_checked : box30664_6_gram6.checkToFrom row30664Orientation.signs (fun _ => false) box30664_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box30664_6_gram6_run box30664_6_gram6_left_eq box30664_6_gram6_right_eq box30664_6_gram7_checked box30664_6_gram8_checked

private def box30664_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram5_right.bind (run row30664Orientation.signs 32 0x32b6639554925092529053205092504154925290b17471925041219454924092529042b75041b43054924092b052504142b754924092b49042b7b0525041b490437654924092b052504164b742b7b47354924092219097b673b692b652b632b6b2765276))).map Grid.toRows)
private def box30664_6_gram9_run0 : Option (Grid 12) := box30664_6_gram9_run0Rows.map Grid.ofRows
private theorem box30664_6_gram9_run0_eq : (box30664_6_gram5_right.bind (run row30664Orientation.signs 32 0x32b6639554925092529053205092504154925290b17471925041219454924092529042b75041b43054924092b052504142b754924092b49042b7b0525041b490437654924092b052504164b742b7b47354924092219097b673b692b652b632b6b2765276)) = box30664_6_gram9_run0 := by decide +kernel

private def box30664_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram9_run0.bind (run row30664Orientation.signs 18 0x32b6639554925092529053205092504154925290b17471925041219454924092529042b7))).map Grid.toRows)
private def box30664_6_gram9_run32 : Option (Grid 12) := box30664_6_gram9_run32Rows.map Grid.ofRows
private theorem box30664_6_gram9_run32_eq : (box30664_6_gram9_run0.bind (run row30664Orientation.signs 18 0x32b6639554925092529053205092504154925290b17471925041219454924092529042b7)) = box30664_6_gram9_run32 := by decide +kernel

private theorem box30664_6_gram9_run : box30664_6_gram5_right.bind (run row30664Orientation.signs 50 0x32b6639554925092529053205092504154925290b17471925041219454924092529042b75041b43054924092b052504142b754924092b49042b7b0525041b490437654924092b052504164b742b7b47354924092219097b673b692b652b632b6b2765276) = box30664_6_gram9_run32 :=
  run_from_eq row30664Orientation.signs 32 18 0x32b6639554925092529053205092504154925290b17471925041219454924092529042b75041b43054924092b052504142b754924092b49042b7b0525041b490437654924092b052504164b742b7b47354924092219097b673b692b652b632b6b2765276 box30664_6_gram9_run0_eq (box30664_6_gram9_run32_eq)

private def box30664_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_6_gram9_run32 0 0 9 11 (-192779972526379) false).map Grid.toRows)
private def box30664_6_gram9_left : Option (Grid 12) := box30664_6_gram9_leftRows.map Grid.ofRows
private theorem box30664_6_gram9_left_eq : splitChild? row30664Orientation.signs box30664_6_gram9_run32 0 0 9 11 (-192779972526379) false = box30664_6_gram9_left := by decide +kernel

private def box30664_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_6_gram9_run32 0 0 9 11 (-192779972526379) true).map Grid.toRows)
private def box30664_6_gram9_right : Option (Grid 12) := box30664_6_gram9_rightRows.map Grid.ofRows
private theorem box30664_6_gram9_right_eq : splitChild? row30664Orientation.signs box30664_6_gram9_run32 0 0 9 11 (-192779972526379) true = box30664_6_gram9_right := by decide +kernel

private def box30664_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram9_left.bind (run row30664Orientation.signs 17 0xb3877386b876b8a586a576b3a86363b773b6738686a56395a593a863a6b953b6b596))).map Grid.toRows)
private def box30664_6_gram10_run0 : Option (Grid 12) := box30664_6_gram10_run0Rows.map Grid.ofRows
private theorem box30664_6_gram10_run0_eq : (box30664_6_gram9_left.bind (run row30664Orientation.signs 17 0xb3877386b876b8a586a576b3a86363b773b6738686a56395a593a863a6b953b6b596)) = box30664_6_gram10_run0 := by decide +kernel

private theorem box30664_6_gram10_run : box30664_6_gram9_left.bind (run row30664Orientation.signs 17 0xb3877386b876b8a586a576b3a86363b773b6738686a56395a593a863a6b953b6b596) = box30664_6_gram10_run0 :=
  box30664_6_gram10_run0_eq

def box30664_6_gram10 : Tree 12 := .close 17 0xb3877386b876b8a586a576b3a86363b773b6738686a56395a593a863a6b953b6b596
private theorem box30664_6_gram10_checked : box30664_6_gram10.checkToFrom row30664Orientation.signs (fun _ => false) box30664_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box30664_6_gram10_run (by decide +kernel)

private def box30664_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram9_right.bind (run row30664Orientation.signs 32 0xb18781b5b8a57194b174715481b3a893a5939853549271929452b152915242515241542121905320312094ba54baa5b9b3a953b897b675b692b652b632b6b596639550415320))).map Grid.toRows)
private def box30664_6_gram11_run0 : Option (Grid 12) := box30664_6_gram11_run0Rows.map Grid.ofRows
private theorem box30664_6_gram11_run0_eq : (box30664_6_gram9_right.bind (run row30664Orientation.signs 32 0xb18781b5b8a57194b174715481b3a893a5939853549271929452b152915242515241542121905320312094ba54baa5b9b3a953b897b675b692b652b632b6b596639550415320)) = box30664_6_gram11_run0 := by decide +kernel

private def box30664_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram11_run0.bind (run row30664Orientation.signs 3 0xb18781b5b8a5))).map Grid.toRows)
private def box30664_6_gram11_run32 : Option (Grid 12) := box30664_6_gram11_run32Rows.map Grid.ofRows
private theorem box30664_6_gram11_run32_eq : (box30664_6_gram11_run0.bind (run row30664Orientation.signs 3 0xb18781b5b8a5)) = box30664_6_gram11_run32 := by decide +kernel

private theorem box30664_6_gram11_run : box30664_6_gram9_right.bind (run row30664Orientation.signs 35 0xb18781b5b8a57194b174715481b3a893a5939853549271929452b152915242515241542121905320312094ba54baa5b9b3a953b897b675b692b652b632b6b596639550415320) = box30664_6_gram11_run32 :=
  run_from_eq row30664Orientation.signs 32 3 0xb18781b5b8a57194b174715481b3a893a5939853549271929452b152915242515241542121905320312094ba54baa5b9b3a953b897b675b692b652b632b6b596639550415320 box30664_6_gram11_run0_eq (box30664_6_gram11_run32_eq)

def box30664_6_gram11 : Tree 12 := .close 35 0xb18781b5b8a57194b174715481b3a893a5939853549271929452b152915242515241542121905320312094ba54baa5b9b3a953b897b675b692b652b632b6b596639550415320
private theorem box30664_6_gram11_checked : box30664_6_gram11.checkToFrom row30664Orientation.signs (fun _ => false) box30664_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box30664_6_gram11_run (by decide +kernel)

def box30664_6_gram9 : Tree 12 := .split 50 0x32b6639554925092529053205092504154925290b17471925041219454924092529042b75041b43054924092b052504142b754924092b49042b7b0525041b490437654924092b052504164b742b7b47354924092219097b673b692b652b632b6b2765276 9 11 (-192779972526379) box30664_6_gram10 box30664_6_gram11
private theorem box30664_6_gram9_checked : box30664_6_gram9.checkToFrom row30664Orientation.signs (fun _ => false) box30664_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box30664_6_gram9_run box30664_6_gram9_left_eq box30664_6_gram9_right_eq box30664_6_gram10_checked box30664_6_gram11_checked

def box30664_6_gram5 : Tree 12 := .split 5 0xb072b3a975b6b596b195 6 7 (92379220116636) box30664_6_gram6 box30664_6_gram9
private theorem box30664_6_gram5_checked : box30664_6_gram5.checkToFrom row30664Orientation.signs (fun _ => false) box30664_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box30664_6_gram5_run box30664_6_gram5_left_eq box30664_6_gram5_right_eq box30664_6_gram6_checked box30664_6_gram9_checked

private def box30664_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram4_right.bind (run row30664Orientation.signs 32 0xb05350b2b05250415290b2505320521032b6b0534092b06242919041504194ba54ba63a953b853a8a8b5a6b5b8a5b0946094b093b49264926092409242914091219094bab3a9a5b864b792b6b596b492))).map Grid.toRows)
private def box30664_6_gram12_run0 : Option (Grid 12) := box30664_6_gram12_run0Rows.map Grid.ofRows
private theorem box30664_6_gram12_run0_eq : (box30664_6_gram4_right.bind (run row30664Orientation.signs 32 0xb05350b2b05250415290b2505320521032b6b0534092b06242919041504194ba54ba63a953b853a8a8b5a6b5b8a5b0946094b093b49264926092409242914091219094bab3a9a5b864b792b6b596b492)) = box30664_6_gram12_run0 := by decide +kernel

private def box30664_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram12_run0.bind (run row30664Orientation.signs 8 0xb05350b2b05250415290b25053205210))).map Grid.toRows)
private def box30664_6_gram12_run32 : Option (Grid 12) := box30664_6_gram12_run32Rows.map Grid.ofRows
private theorem box30664_6_gram12_run32_eq : (box30664_6_gram12_run0.bind (run row30664Orientation.signs 8 0xb05350b2b05250415290b25053205210)) = box30664_6_gram12_run32 := by decide +kernel

private theorem box30664_6_gram12_run : box30664_6_gram4_right.bind (run row30664Orientation.signs 40 0xb05350b2b05250415290b2505320521032b6b0534092b06242919041504194ba54ba63a953b853a8a8b5a6b5b8a5b0946094b093b49264926092409242914091219094bab3a9a5b864b792b6b596b492) = box30664_6_gram12_run32 :=
  run_from_eq row30664Orientation.signs 32 8 0xb05350b2b05250415290b2505320521032b6b0534092b06242919041504194ba54ba63a953b853a8a8b5a6b5b8a5b0946094b093b49264926092409242914091219094bab3a9a5b864b792b6b596b492 box30664_6_gram12_run0_eq (box30664_6_gram12_run32_eq)

def box30664_6_gram12 : Tree 12 := .close 40 0xb05350b2b05250415290b2505320521032b6b0534092b06242919041504194ba54ba63a953b853a8a8b5a6b5b8a5b0946094b093b49264926092409242914091219094bab3a9a5b864b792b6b596b492
private theorem box30664_6_gram12_checked : box30664_6_gram12.checkToFrom row30664Orientation.signs (fun _ => false) box30664_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box30664_6_gram12_run (by decide +kernel)

def box30664_6_gram4 : Tree 12 := .split 0 0x0 9 11 (-178077702844916) box30664_6_gram5 box30664_6_gram12
private theorem box30664_6_gram4_checked : box30664_6_gram4.checkToFrom row30664Orientation.signs (fun _ => false) box30664_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box30664_6_gram4_run box30664_6_gram4_left_eq box30664_6_gram4_right_eq box30664_6_gram5_checked box30664_6_gram12_checked

def box30664_6_gram2 : Tree 12 := .split 1 0xb596 6 7 (69358615698395) box30664_6_gram3 box30664_6_gram4
private theorem box30664_6_gram2_checked : box30664_6_gram2.checkToFrom row30664Orientation.signs (fun _ => false) box30664_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box30664_6_gram2_run box30664_6_gram2_left_eq box30664_6_gram2_right_eq box30664_6_gram3_checked box30664_6_gram4_checked

private def box30664_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram1_right.bind (run row30664Orientation.signs 27 0x529092505230521053b892b632b6b596b8a5b985b2945041219094ba54bab3a963a9a5b892b6b596b98598b3b4924092a6b992b6b596))).map Grid.toRows)
private def box30664_6_gram13_run0 : Option (Grid 12) := box30664_6_gram13_run0Rows.map Grid.ofRows
private theorem box30664_6_gram13_run0_eq : (box30664_6_gram1_right.bind (run row30664Orientation.signs 27 0x529092505230521053b892b632b6b596b8a5b985b2945041219094ba54bab3a963a9a5b892b6b596b98598b3b4924092a6b992b6b596)) = box30664_6_gram13_run0 := by decide +kernel

private theorem box30664_6_gram13_run : box30664_6_gram1_right.bind (run row30664Orientation.signs 27 0x529092505230521053b892b632b6b596b8a5b985b2945041219094ba54bab3a963a9a5b892b6b596b98598b3b4924092a6b992b6b596) = box30664_6_gram13_run0 :=
  box30664_6_gram13_run0_eq

def box30664_6_gram13 : Tree 12 := .close 27 0x529092505230521053b892b632b6b596b8a5b985b2945041219094ba54bab3a963a9a5b892b6b596b98598b3b4924092a6b992b6b596
private theorem box30664_6_gram13_checked : box30664_6_gram13.checkToFrom row30664Orientation.signs (fun _ => false) box30664_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box30664_6_gram13_run (by decide +kernel)

def box30664_6_gram1 : Tree 12 := .split 1 0xb276 9 11 (-148673163481991) box30664_6_gram2 box30664_6_gram13
private theorem box30664_6_gram1_checked : box30664_6_gram1.checkToFrom row30664Orientation.signs (fun _ => false) box30664_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30664_6_gram1_run box30664_6_gram1_left_eq box30664_6_gram1_right_eq box30664_6_gram2_checked box30664_6_gram13_checked

private def box30664_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram0_right.bind (run row30664Orientation.signs 2 0xb47373b6))).map Grid.toRows)
private def box30664_6_gram14_run0 : Option (Grid 12) := box30664_6_gram14_run0Rows.map Grid.ofRows
private theorem box30664_6_gram14_run0_eq : (box30664_6_gram0_right.bind (run row30664Orientation.signs 2 0xb47373b6)) = box30664_6_gram14_run0 := by decide +kernel

private theorem box30664_6_gram14_run : box30664_6_gram0_right.bind (run row30664Orientation.signs 2 0xb47373b6) = box30664_6_gram14_run0 :=
  box30664_6_gram14_run0_eq

private def box30664_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_6_gram14_run0 0 0 9 11 (-148673163481991) false).map Grid.toRows)
private def box30664_6_gram14_left : Option (Grid 12) := box30664_6_gram14_leftRows.map Grid.ofRows
private theorem box30664_6_gram14_left_eq : splitChild? row30664Orientation.signs box30664_6_gram14_run0 0 0 9 11 (-148673163481991) false = box30664_6_gram14_left := by decide +kernel

private def box30664_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_6_gram14_run0 0 0 9 11 (-148673163481991) true).map Grid.toRows)
private def box30664_6_gram14_right : Option (Grid 12) := box30664_6_gram14_rightRows.map Grid.ofRows
private theorem box30664_6_gram14_right_eq : splitChild? row30664Orientation.signs box30664_6_gram14_run0 0 0 9 11 (-148673163481991) true = box30664_6_gram14_right := by decide +kernel

private def box30664_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram14_left.bind (run row30664Orientation.signs 8 0x64baa6b571947192709297b6b596b195))).map Grid.toRows)
private def box30664_6_gram15_run0 : Option (Grid 12) := box30664_6_gram15_run0Rows.map Grid.ofRows
private theorem box30664_6_gram15_run0_eq : (box30664_6_gram14_left.bind (run row30664Orientation.signs 8 0x64baa6b571947192709297b6b596b195)) = box30664_6_gram15_run0 := by decide +kernel

private theorem box30664_6_gram15_run : box30664_6_gram14_left.bind (run row30664Orientation.signs 8 0x64baa6b571947192709297b6b596b195) = box30664_6_gram15_run0 :=
  box30664_6_gram15_run0_eq

private def box30664_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_6_gram15_run0 0 0 6 7 (161441033371359) false).map Grid.toRows)
private def box30664_6_gram15_left : Option (Grid 12) := box30664_6_gram15_leftRows.map Grid.ofRows
private theorem box30664_6_gram15_left_eq : splitChild? row30664Orientation.signs box30664_6_gram15_run0 0 0 6 7 (161441033371359) false = box30664_6_gram15_left := by decide +kernel

private def box30664_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_6_gram15_run0 0 0 6 7 (161441033371359) true).map Grid.toRows)
private def box30664_6_gram15_right : Option (Grid 12) := box30664_6_gram15_rightRows.map Grid.ofRows
private theorem box30664_6_gram15_right_eq : splitChild? row30664Orientation.signs box30664_6_gram15_run0 0 0 6 7 (161441033371359) true = box30664_6_gram15_right := by decide +kernel

private def box30664_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram15_left.bind (run row30664Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30664_6_gram16_run0 : Option (Grid 12) := box30664_6_gram16_run0Rows.map Grid.ofRows
private theorem box30664_6_gram16_run0_eq : (box30664_6_gram15_left.bind (run row30664Orientation.signs 1 0xb276)) = box30664_6_gram16_run0 := by decide +kernel

private theorem box30664_6_gram16_run : box30664_6_gram15_left.bind (run row30664Orientation.signs 1 0xb276) = box30664_6_gram16_run0 :=
  box30664_6_gram16_run0_eq

private def box30664_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_6_gram16_run0 0 0 9 11 (-178077702844916) false).map Grid.toRows)
private def box30664_6_gram16_left : Option (Grid 12) := box30664_6_gram16_leftRows.map Grid.ofRows
private theorem box30664_6_gram16_left_eq : splitChild? row30664Orientation.signs box30664_6_gram16_run0 0 0 9 11 (-178077702844916) false = box30664_6_gram16_left := by decide +kernel

private def box30664_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_6_gram16_run0 0 0 9 11 (-178077702844916) true).map Grid.toRows)
private def box30664_6_gram16_right : Option (Grid 12) := box30664_6_gram16_rightRows.map Grid.ofRows
private theorem box30664_6_gram16_right_eq : splitChild? row30664Orientation.signs box30664_6_gram16_run0 0 0 9 11 (-178077702844916) true = box30664_6_gram16_right := by decide +kernel

private def box30664_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram16_left.bind (run row30664Orientation.signs 8 0xb4a7a7b5a7b6a6b5719497b675b6b596))).map Grid.toRows)
private def box30664_6_gram17_run0 : Option (Grid 12) := box30664_6_gram17_run0Rows.map Grid.ofRows
private theorem box30664_6_gram17_run0_eq : (box30664_6_gram16_left.bind (run row30664Orientation.signs 8 0xb4a7a7b5a7b6a6b5719497b675b6b596)) = box30664_6_gram17_run0 := by decide +kernel

private theorem box30664_6_gram17_run : box30664_6_gram16_left.bind (run row30664Orientation.signs 8 0xb4a7a7b5a7b6a6b5719497b675b6b596) = box30664_6_gram17_run0 :=
  box30664_6_gram17_run0_eq

private def box30664_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_6_gram17_run0 0 0 6 7 (138420428953118) false).map Grid.toRows)
private def box30664_6_gram17_left : Option (Grid 12) := box30664_6_gram17_leftRows.map Grid.ofRows
private theorem box30664_6_gram17_left_eq : splitChild? row30664Orientation.signs box30664_6_gram17_run0 0 0 6 7 (138420428953118) false = box30664_6_gram17_left := by decide +kernel

private def box30664_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_6_gram17_run0 0 0 6 7 (138420428953118) true).map Grid.toRows)
private def box30664_6_gram17_right : Option (Grid 12) := box30664_6_gram17_rightRows.map Grid.ofRows
private theorem box30664_6_gram17_right_eq : splitChild? row30664Orientation.signs box30664_6_gram17_run0 0 0 6 7 (138420428953118) true = box30664_6_gram17_right := by decide +kernel

private def box30664_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram17_left.bind (run row30664Orientation.signs 21 0x965454929452645252b1542142b764972194b174b49254927192b152219064b742b797b692b652b6b276))).map Grid.toRows)
private def box30664_6_gram18_run0 : Option (Grid 12) := box30664_6_gram18_run0Rows.map Grid.ofRows
private theorem box30664_6_gram18_run0_eq : (box30664_6_gram17_left.bind (run row30664Orientation.signs 21 0x965454929452645252b1542142b764972194b174b49254927192b152219064b742b797b692b652b6b276)) = box30664_6_gram18_run0 := by decide +kernel

private theorem box30664_6_gram18_run : box30664_6_gram17_left.bind (run row30664Orientation.signs 21 0x965454929452645252b1542142b764972194b174b49254927192b152219064b742b797b692b652b6b276) = box30664_6_gram18_run0 :=
  box30664_6_gram18_run0_eq

def box30664_6_gram18 : Tree 12 := .close 21 0x965454929452645252b1542142b764972194b174b49254927192b152219064b742b797b692b652b6b276
private theorem box30664_6_gram18_checked : box30664_6_gram18.checkToFrom row30664Orientation.signs (fun _ => false) box30664_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box30664_6_gram18_run (by decide +kernel)

private def box30664_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram17_right.bind (run row30664Orientation.signs 13 0xb572756252b1b25121b5b174b1927192219097b692b652b6b276))).map Grid.toRows)
private def box30664_6_gram19_run0 : Option (Grid 12) := box30664_6_gram19_run0Rows.map Grid.ofRows
private theorem box30664_6_gram19_run0_eq : (box30664_6_gram17_right.bind (run row30664Orientation.signs 13 0xb572756252b1b25121b5b174b1927192219097b692b652b6b276)) = box30664_6_gram19_run0 := by decide +kernel

private theorem box30664_6_gram19_run : box30664_6_gram17_right.bind (run row30664Orientation.signs 13 0xb572756252b1b25121b5b174b1927192219097b692b652b6b276) = box30664_6_gram19_run0 :=
  box30664_6_gram19_run0_eq

def box30664_6_gram19 : Tree 12 := .close 13 0xb572756252b1b25121b5b174b1927192219097b692b652b6b276
private theorem box30664_6_gram19_checked : box30664_6_gram19.checkToFrom row30664Orientation.signs (fun _ => false) box30664_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box30664_6_gram19_run (by decide +kernel)

def box30664_6_gram17 : Tree 12 := .split 8 0xb4a7a7b5a7b6a6b5719497b675b6b596 6 7 (138420428953118) box30664_6_gram18 box30664_6_gram19
private theorem box30664_6_gram17_checked : box30664_6_gram17.checkToFrom row30664Orientation.signs (fun _ => false) box30664_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box30664_6_gram17_run box30664_6_gram17_left_eq box30664_6_gram17_right_eq box30664_6_gram18_checked box30664_6_gram19_checked

private def box30664_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram16_right.bind (run row30664Orientation.signs 32 0x54314321219043203120321054ba32a953b842b7439773b6a2b692b6a6b531b5b294a2942194b174b492b192719242914091219094bab3a9a5b853b897b692b6b596b294b492))).map Grid.toRows)
private def box30664_6_gram20_run0 : Option (Grid 12) := box30664_6_gram20_run0Rows.map Grid.ofRows
private theorem box30664_6_gram20_run0_eq : (box30664_6_gram16_right.bind (run row30664Orientation.signs 32 0x54314321219043203120321054ba32a953b842b7439773b6a2b692b6a6b531b5b294a2942194b174b492b192719242914091219094bab3a9a5b853b897b692b6b596b294b492)) = box30664_6_gram20_run0 := by decide +kernel

private def box30664_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram20_run0.bind (run row30664Orientation.signs 3 0x543143212190))).map Grid.toRows)
private def box30664_6_gram20_run32 : Option (Grid 12) := box30664_6_gram20_run32Rows.map Grid.ofRows
private theorem box30664_6_gram20_run32_eq : (box30664_6_gram20_run0.bind (run row30664Orientation.signs 3 0x543143212190)) = box30664_6_gram20_run32 := by decide +kernel

private theorem box30664_6_gram20_run : box30664_6_gram16_right.bind (run row30664Orientation.signs 35 0x54314321219043203120321054ba32a953b842b7439773b6a2b692b6a6b531b5b294a2942194b174b492b192719242914091219094bab3a9a5b853b897b692b6b596b294b492) = box30664_6_gram20_run32 :=
  run_from_eq row30664Orientation.signs 32 3 0x54314321219043203120321054ba32a953b842b7439773b6a2b692b6a6b531b5b294a2942194b174b492b192719242914091219094bab3a9a5b853b897b692b6b596b294b492 box30664_6_gram20_run0_eq (box30664_6_gram20_run32_eq)

def box30664_6_gram20 : Tree 12 := .close 35 0x54314321219043203120321054ba32a953b842b7439773b6a2b692b6a6b531b5b294a2942194b174b492b192719242914091219094bab3a9a5b853b897b692b6b596b294b492
private theorem box30664_6_gram20_checked : box30664_6_gram20.checkToFrom row30664Orientation.signs (fun _ => false) box30664_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box30664_6_gram20_run (by decide +kernel)

def box30664_6_gram16 : Tree 12 := .split 1 0xb276 9 11 (-178077702844916) box30664_6_gram17 box30664_6_gram20
private theorem box30664_6_gram16_checked : box30664_6_gram16.checkToFrom row30664Orientation.signs (fun _ => false) box30664_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box30664_6_gram16_run box30664_6_gram16_left_eq box30664_6_gram16_right_eq box30664_6_gram17_checked box30664_6_gram20_checked

private def box30664_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram15_right.bind (run row30664Orientation.signs 30 0x907494a270626042405164b7a2b764a7a69750974097b27676956095a7b497a47062504154b7b4a7a7b56094647364b797b675b673b6b49664736072))).map Grid.toRows)
private def box30664_6_gram21_run0 : Option (Grid 12) := box30664_6_gram21_run0Rows.map Grid.ofRows
private theorem box30664_6_gram21_run0_eq : (box30664_6_gram15_right.bind (run row30664Orientation.signs 30 0x907494a270626042405164b7a2b764a7a69750974097b27676956095a7b497a47062504154b7b4a7a7b56094647364b797b675b673b6b49664736072)) = box30664_6_gram21_run0 := by decide +kernel

private theorem box30664_6_gram21_run : box30664_6_gram15_right.bind (run row30664Orientation.signs 30 0x907494a270626042405164b7a2b764a7a69750974097b27676956095a7b497a47062504154b7b4a7a7b56094647364b797b675b673b6b49664736072) = box30664_6_gram21_run0 :=
  box30664_6_gram21_run0_eq

def box30664_6_gram21 : Tree 12 := .close 30 0x907494a270626042405164b7a2b764a7a69750974097b27676956095a7b497a47062504154b7b4a7a7b56094647364b797b675b673b6b49664736072
private theorem box30664_6_gram21_checked : box30664_6_gram21.checkToFrom row30664Orientation.signs (fun _ => false) box30664_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box30664_6_gram21_run (by decide +kernel)

def box30664_6_gram15 : Tree 12 := .split 8 0x64baa6b571947192709297b6b596b195 6 7 (161441033371359) box30664_6_gram16 box30664_6_gram21
private theorem box30664_6_gram15_checked : box30664_6_gram15.checkToFrom row30664Orientation.signs (fun _ => false) box30664_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box30664_6_gram15_run box30664_6_gram15_left_eq box30664_6_gram15_right_eq box30664_6_gram16_checked box30664_6_gram21_checked

private def box30664_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_6_gram14_right.bind (run row30664Orientation.signs 20 0xb095b075b0627062504154baa5b875b875b6b596b8a56095b985b294504154baa5b8b59698b3b492))).map Grid.toRows)
private def box30664_6_gram22_run0 : Option (Grid 12) := box30664_6_gram22_run0Rows.map Grid.ofRows
private theorem box30664_6_gram22_run0_eq : (box30664_6_gram14_right.bind (run row30664Orientation.signs 20 0xb095b075b0627062504154baa5b875b875b6b596b8a56095b985b294504154baa5b8b59698b3b492)) = box30664_6_gram22_run0 := by decide +kernel

private theorem box30664_6_gram22_run : box30664_6_gram14_right.bind (run row30664Orientation.signs 20 0xb095b075b0627062504154baa5b875b875b6b596b8a56095b985b294504154baa5b8b59698b3b492) = box30664_6_gram22_run0 :=
  box30664_6_gram22_run0_eq

def box30664_6_gram22 : Tree 12 := .close 20 0xb095b075b0627062504154baa5b875b875b6b596b8a56095b985b294504154baa5b8b59698b3b492
private theorem box30664_6_gram22_checked : box30664_6_gram22.checkToFrom row30664Orientation.signs (fun _ => false) box30664_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box30664_6_gram22_run (by decide +kernel)

def box30664_6_gram14 : Tree 12 := .split 2 0xb47373b6 9 11 (-148673163481991) box30664_6_gram15 box30664_6_gram22
private theorem box30664_6_gram14_checked : box30664_6_gram14.checkToFrom row30664Orientation.signs (fun _ => false) box30664_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30664_6_gram14_run box30664_6_gram14_left_eq box30664_6_gram14_right_eq box30664_6_gram15_checked box30664_6_gram22_checked

def box30664_6_gram0 : Tree 12 := .split 8 0xb9a698537042a6b853b8219440924091 6 7 (115399824534877) box30664_6_gram1 box30664_6_gram14
private theorem box30664_6_gram0_checked : box30664_6_gram0.checkToFrom row30664Orientation.signs (fun _ => false) box30664_6_start = true :=
  Tree.checkToFrom_split_eq box30664_6_gram0_run box30664_6_gram0_left_eq box30664_6_gram0_right_eq box30664_6_gram1_checked box30664_6_gram14_checked

def box30664_6 : CoherenceTree 12 := .box box30664_6_gram0

theorem box30664_6_checked : box30664_6.withAngles row30664Pattern row30664Orientation.signs row30664Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30664Pattern) (s := row30664Orientation.signs) (cuts := row30664Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box30664_6_gram0)
    box30664_6_start_eq box30664_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
