module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12076 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12076_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12076Pattern row12076Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box12076_2_start : Option (Grid 12) := box12076_2_startRows.map Grid.ofRows
private theorem box12076_2_start_eq : (some (angleStart row12076Pattern row12076Cuts (204526754952379, 204896190859312))) = box12076_2_start := by decide +kernel

private def box12076_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_2_start.bind (run row12076Orientation.signs 8 0xa3b7b3a7a3b761302130603232606032))).map Grid.toRows)
private def box12076_2_gram0_run0 : Option (Grid 12) := box12076_2_gram0_run0Rows.map Grid.ofRows
private theorem box12076_2_gram0_run0_eq : (box12076_2_start.bind (run row12076Orientation.signs 8 0xa3b7b3a7a3b761302130603232606032)) = box12076_2_gram0_run0 := by decide +kernel

private theorem box12076_2_gram0_run : box12076_2_start.bind (run row12076Orientation.signs 8 0xa3b7b3a7a3b761302130603232606032) = box12076_2_gram0_run0 :=
  box12076_2_gram0_run0_eq

private def box12076_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_2_gram0_run0 0 0 6 10 (-110324860391599) false).map Grid.toRows)
private def box12076_2_gram0_left : Option (Grid 12) := box12076_2_gram0_leftRows.map Grid.ofRows
private theorem box12076_2_gram0_left_eq : splitChild? row12076Orientation.signs box12076_2_gram0_run0 0 0 6 10 (-110324860391599) false = box12076_2_gram0_left := by decide +kernel

private def box12076_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_2_gram0_run0 0 0 6 10 (-110324860391599) true).map Grid.toRows)
private def box12076_2_gram0_right : Option (Grid 12) := box12076_2_gram0_rightRows.map Grid.ofRows
private theorem box12076_2_gram0_right_eq : splitChild? row12076Orientation.signs box12076_2_gram0_run0 0 0 6 10 (-110324860391599) true = box12076_2_gram0_right := by decide +kernel

private def box12076_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_2_gram0_left.bind (run row12076Orientation.signs 6 0xa67376baa6b776baa6b776ba))).map Grid.toRows)
private def box12076_2_gram1_run0 : Option (Grid 12) := box12076_2_gram1_run0Rows.map Grid.ofRows
private theorem box12076_2_gram1_run0_eq : (box12076_2_gram0_left.bind (run row12076Orientation.signs 6 0xa67376baa6b776baa6b776ba)) = box12076_2_gram1_run0 := by decide +kernel

private theorem box12076_2_gram1_run : box12076_2_gram0_left.bind (run row12076Orientation.signs 6 0xa67376baa6b776baa6b776ba) = box12076_2_gram1_run0 :=
  box12076_2_gram1_run0_eq

def box12076_2_gram1 : Tree 12 := .close 6 0xa67376baa6b776baa6b776ba
private theorem box12076_2_gram1_checked : box12076_2_gram1.checkToFrom row12076Orientation.signs (fun _ => false) box12076_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box12076_2_gram1_run (by decide +kernel)

private theorem box12076_2_gram2_run : box12076_2_gram0_right.bind (run row12076Orientation.signs 0 0x0) = box12076_2_gram0_right :=
  run_from_zero row12076Orientation.signs 0 box12076_2_gram0_right

private def box12076_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_2_gram0_right 0 0 8 10 (-103993731781297) false).map Grid.toRows)
private def box12076_2_gram2_left : Option (Grid 12) := box12076_2_gram2_leftRows.map Grid.ofRows
private theorem box12076_2_gram2_left_eq : splitChild? row12076Orientation.signs box12076_2_gram0_right 0 0 8 10 (-103993731781297) false = box12076_2_gram2_left := by decide +kernel

private def box12076_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_2_gram0_right 0 0 8 10 (-103993731781297) true).map Grid.toRows)
private def box12076_2_gram2_right : Option (Grid 12) := box12076_2_gram2_rightRows.map Grid.ofRows
private theorem box12076_2_gram2_right_eq : splitChild? row12076Orientation.signs box12076_2_gram0_right 0 0 8 10 (-103993731781297) true = box12076_2_gram2_right := by decide +kernel

private theorem box12076_2_gram3_run : box12076_2_gram2_left.bind (run row12076Orientation.signs 0 0x0) = box12076_2_gram2_left :=
  run_from_zero row12076Orientation.signs 0 box12076_2_gram2_left

private def box12076_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_2_gram2_left 0 0 6 10 (-63039195157743) false).map Grid.toRows)
private def box12076_2_gram3_left : Option (Grid 12) := box12076_2_gram3_leftRows.map Grid.ofRows
private theorem box12076_2_gram3_left_eq : splitChild? row12076Orientation.signs box12076_2_gram2_left 0 0 6 10 (-63039195157743) false = box12076_2_gram3_left := by decide +kernel

private def box12076_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_2_gram2_left 0 0 6 10 (-63039195157743) true).map Grid.toRows)
private def box12076_2_gram3_right : Option (Grid 12) := box12076_2_gram3_rightRows.map Grid.ofRows
private theorem box12076_2_gram3_right_eq : splitChild? row12076Orientation.signs box12076_2_gram2_left 0 0 6 10 (-63039195157743) true = box12076_2_gram3_right := by decide +kernel

private def box12076_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_2_gram3_left.bind (run row12076Orientation.signs 4 0x63baa3b7b3a7a386))).map Grid.toRows)
private def box12076_2_gram4_run0 : Option (Grid 12) := box12076_2_gram4_run0Rows.map Grid.ofRows
private theorem box12076_2_gram4_run0_eq : (box12076_2_gram3_left.bind (run row12076Orientation.signs 4 0x63baa3b7b3a7a386)) = box12076_2_gram4_run0 := by decide +kernel

private theorem box12076_2_gram4_run : box12076_2_gram3_left.bind (run row12076Orientation.signs 4 0x63baa3b7b3a7a386) = box12076_2_gram4_run0 :=
  box12076_2_gram4_run0_eq

def box12076_2_gram4 : Tree 12 := .close 4 0x63baa3b7b3a7a386
private theorem box12076_2_gram4_checked : box12076_2_gram4.checkToFrom row12076Orientation.signs (fun _ => false) box12076_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box12076_2_gram4_run (by decide +kernel)

private def box12076_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_2_gram3_right.bind (run row12076Orientation.signs 1 0x76ba))).map Grid.toRows)
private def box12076_2_gram5_run0 : Option (Grid 12) := box12076_2_gram5_run0Rows.map Grid.ofRows
private theorem box12076_2_gram5_run0_eq : (box12076_2_gram3_right.bind (run row12076Orientation.signs 1 0x76ba)) = box12076_2_gram5_run0 := by decide +kernel

private theorem box12076_2_gram5_run : box12076_2_gram3_right.bind (run row12076Orientation.signs 1 0x76ba) = box12076_2_gram5_run0 :=
  box12076_2_gram5_run0_eq

private def box12076_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_2_gram5_run0 0 0 8 10 (-140793578988716) false).map Grid.toRows)
private def box12076_2_gram5_left : Option (Grid 12) := box12076_2_gram5_leftRows.map Grid.ofRows
private theorem box12076_2_gram5_left_eq : splitChild? row12076Orientation.signs box12076_2_gram5_run0 0 0 8 10 (-140793578988716) false = box12076_2_gram5_left := by decide +kernel

private def box12076_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_2_gram5_run0 0 0 8 10 (-140793578988716) true).map Grid.toRows)
private def box12076_2_gram5_right : Option (Grid 12) := box12076_2_gram5_rightRows.map Grid.ofRows
private theorem box12076_2_gram5_right_eq : splitChild? row12076Orientation.signs box12076_2_gram5_run0 0 0 8 10 (-140793578988716) true = box12076_2_gram5_right := by decide +kernel

private def box12076_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_2_gram5_left.bind (run row12076Orientation.signs 28 0x4320421043baa3b7b3a742a772a632a67295a28597a472b376a375a39783a683a863403143bab4a853a8a3b7b3a793a682a6a986a38687a4))).map Grid.toRows)
private def box12076_2_gram6_run0 : Option (Grid 12) := box12076_2_gram6_run0Rows.map Grid.ofRows
private theorem box12076_2_gram6_run0_eq : (box12076_2_gram5_left.bind (run row12076Orientation.signs 28 0x4320421043baa3b7b3a742a772a632a67295a28597a472b376a375a39783a683a863403143bab4a853a8a3b7b3a793a682a6a986a38687a4)) = box12076_2_gram6_run0 := by decide +kernel

private theorem box12076_2_gram6_run : box12076_2_gram5_left.bind (run row12076Orientation.signs 28 0x4320421043baa3b7b3a742a772a632a67295a28597a472b376a375a39783a683a863403143bab4a853a8a3b7b3a793a682a6a986a38687a4) = box12076_2_gram6_run0 :=
  box12076_2_gram6_run0_eq

def box12076_2_gram6 : Tree 12 := .close 28 0x4320421043baa3b7b3a742a772a632a67295a28597a472b376a375a39783a683a863403143bab4a853a8a3b7b3a793a682a6a986a38687a4
private theorem box12076_2_gram6_checked : box12076_2_gram6.checkToFrom row12076Orientation.signs (fun _ => false) box12076_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box12076_2_gram6_run (by decide +kernel)

private theorem box12076_2_gram7_run : box12076_2_gram5_right.bind (run row12076Orientation.signs 0 0x0) = box12076_2_gram5_right :=
  run_from_zero row12076Orientation.signs 0 box12076_2_gram5_right

private def box12076_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_2_gram5_right 0 0 6 10 (-39396362540815) false).map Grid.toRows)
private def box12076_2_gram7_left : Option (Grid 12) := box12076_2_gram7_leftRows.map Grid.ofRows
private theorem box12076_2_gram7_left_eq : splitChild? row12076Orientation.signs box12076_2_gram5_right 0 0 6 10 (-39396362540815) false = box12076_2_gram7_left := by decide +kernel

private def box12076_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_2_gram5_right 0 0 6 10 (-39396362540815) true).map Grid.toRows)
private def box12076_2_gram7_right : Option (Grid 12) := box12076_2_gram7_rightRows.map Grid.ofRows
private theorem box12076_2_gram7_right_eq : splitChild? row12076Orientation.signs box12076_2_gram5_right 0 0 6 10 (-39396362540815) true = box12076_2_gram7_right := by decide +kernel

private def box12076_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_2_gram7_left.bind (run row12076Orientation.signs 5 0x63a7a386a67376baa386))).map Grid.toRows)
private def box12076_2_gram8_run0 : Option (Grid 12) := box12076_2_gram8_run0Rows.map Grid.ofRows
private theorem box12076_2_gram8_run0_eq : (box12076_2_gram7_left.bind (run row12076Orientation.signs 5 0x63a7a386a67376baa386)) = box12076_2_gram8_run0 := by decide +kernel

private theorem box12076_2_gram8_run : box12076_2_gram7_left.bind (run row12076Orientation.signs 5 0x63a7a386a67376baa386) = box12076_2_gram8_run0 :=
  box12076_2_gram8_run0_eq

def box12076_2_gram8 : Tree 12 := .close 5 0x63a7a386a67376baa386
private theorem box12076_2_gram8_checked : box12076_2_gram8.checkToFrom row12076Orientation.signs (fun _ => false) box12076_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box12076_2_gram8_run (by decide +kernel)

private def box12076_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_2_gram7_right.bind (run row12076Orientation.signs 12 0x65a3403153a893a6a3764376a28597a476ba64a982a6a986))).map Grid.toRows)
private def box12076_2_gram9_run0 : Option (Grid 12) := box12076_2_gram9_run0Rows.map Grid.ofRows
private theorem box12076_2_gram9_run0_eq : (box12076_2_gram7_right.bind (run row12076Orientation.signs 12 0x65a3403153a893a6a3764376a28597a476ba64a982a6a986)) = box12076_2_gram9_run0 := by decide +kernel

private theorem box12076_2_gram9_run : box12076_2_gram7_right.bind (run row12076Orientation.signs 12 0x65a3403153a893a6a3764376a28597a476ba64a982a6a986) = box12076_2_gram9_run0 :=
  box12076_2_gram9_run0_eq

private def box12076_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_2_gram9_run0 0 0 8 10 (-122393655385007) false).map Grid.toRows)
private def box12076_2_gram9_left : Option (Grid 12) := box12076_2_gram9_leftRows.map Grid.ofRows
private theorem box12076_2_gram9_left_eq : splitChild? row12076Orientation.signs box12076_2_gram9_run0 0 0 8 10 (-122393655385007) false = box12076_2_gram9_left := by decide +kernel

private def box12076_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_2_gram9_run0 0 0 8 10 (-122393655385007) true).map Grid.toRows)
private def box12076_2_gram9_right : Option (Grid 12) := box12076_2_gram9_rightRows.map Grid.ofRows
private theorem box12076_2_gram9_right_eq : splitChild? row12076Orientation.signs box12076_2_gram9_run0 0 0 8 10 (-122393655385007) true = box12076_2_gram9_right := by decide +kernel

private def box12076_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_2_gram9_left.bind (run row12076Orientation.signs 9 0x21a661a4a19491a2a192213032a6a986a285))).map Grid.toRows)
private def box12076_2_gram10_run0 : Option (Grid 12) := box12076_2_gram10_run0Rows.map Grid.ofRows
private theorem box12076_2_gram10_run0_eq : (box12076_2_gram9_left.bind (run row12076Orientation.signs 9 0x21a661a4a19491a2a192213032a6a986a285)) = box12076_2_gram10_run0 := by decide +kernel

private theorem box12076_2_gram10_run : box12076_2_gram9_left.bind (run row12076Orientation.signs 9 0x21a661a4a19491a2a192213032a6a986a285) = box12076_2_gram10_run0 :=
  box12076_2_gram10_run0_eq

def box12076_2_gram10 : Tree 12 := .close 9 0x21a661a4a19491a2a192213032a6a986a285
private theorem box12076_2_gram10_checked : box12076_2_gram10.checkToFrom row12076Orientation.signs (fun _ => false) box12076_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box12076_2_gram10_run (by decide +kernel)

private def box12076_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_2_gram9_right.bind (run row12076Orientation.signs 32 0x61949174617461a297416130213060a770a6a085a19491a25062603232602130a120a085a074607470645062603240313260431060744031431043a697834031431087ba64a965a897a6a98640314310))).map Grid.toRows)
private def box12076_2_gram11_run0 : Option (Grid 12) := box12076_2_gram11_run0Rows.map Grid.ofRows
private theorem box12076_2_gram11_run0_eq : (box12076_2_gram9_right.bind (run row12076Orientation.signs 32 0x61949174617461a297416130213060a770a6a085a19491a25062603232602130a120a085a074607470645062603240313260431060744031431043a697834031431087ba64a965a897a6a98640314310)) = box12076_2_gram11_run0 := by decide +kernel

private def box12076_2_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_2_gram11_run0.bind (run row12076Orientation.signs 8 0x61949174617461a297416130213060a7))).map Grid.toRows)
private def box12076_2_gram11_run32 : Option (Grid 12) := box12076_2_gram11_run32Rows.map Grid.ofRows
private theorem box12076_2_gram11_run32_eq : (box12076_2_gram11_run0.bind (run row12076Orientation.signs 8 0x61949174617461a297416130213060a7)) = box12076_2_gram11_run32 := by decide +kernel

private theorem box12076_2_gram11_run : box12076_2_gram9_right.bind (run row12076Orientation.signs 40 0x61949174617461a297416130213060a770a6a085a19491a25062603232602130a120a085a074607470645062603240313260431060744031431043a697834031431087ba64a965a897a6a98640314310) = box12076_2_gram11_run32 :=
  run_from_eq row12076Orientation.signs 32 8 0x61949174617461a297416130213060a770a6a085a19491a25062603232602130a120a085a074607470645062603240313260431060744031431043a697834031431087ba64a965a897a6a98640314310 box12076_2_gram11_run0_eq (box12076_2_gram11_run32_eq)

def box12076_2_gram11 : Tree 12 := .close 40 0x61949174617461a297416130213060a770a6a085a19491a25062603232602130a120a085a074607470645062603240313260431060744031431043a697834031431087ba64a965a897a6a98640314310
private theorem box12076_2_gram11_checked : box12076_2_gram11.checkToFrom row12076Orientation.signs (fun _ => false) box12076_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box12076_2_gram11_run (by decide +kernel)

def box12076_2_gram9 : Tree 12 := .split 12 0x65a3403153a893a6a3764376a28597a476ba64a982a6a986 8 10 (-122393655385007) box12076_2_gram10 box12076_2_gram11
private theorem box12076_2_gram9_checked : box12076_2_gram9.checkToFrom row12076Orientation.signs (fun _ => false) box12076_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box12076_2_gram9_run box12076_2_gram9_left_eq box12076_2_gram9_right_eq box12076_2_gram10_checked box12076_2_gram11_checked

def box12076_2_gram7 : Tree 12 := .split 0 0x0 6 10 (-39396362540815) box12076_2_gram8 box12076_2_gram9
private theorem box12076_2_gram7_checked : box12076_2_gram7.checkToFrom row12076Orientation.signs (fun _ => false) box12076_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box12076_2_gram7_run box12076_2_gram7_left_eq box12076_2_gram7_right_eq box12076_2_gram8_checked box12076_2_gram9_checked

def box12076_2_gram5 : Tree 12 := .split 1 0x76ba 8 10 (-140793578988716) box12076_2_gram6 box12076_2_gram7
private theorem box12076_2_gram5_checked : box12076_2_gram5.checkToFrom row12076Orientation.signs (fun _ => false) box12076_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box12076_2_gram5_run box12076_2_gram5_left_eq box12076_2_gram5_right_eq box12076_2_gram6_checked box12076_2_gram7_checked

def box12076_2_gram3 : Tree 12 := .split 0 0x0 6 10 (-63039195157743) box12076_2_gram4 box12076_2_gram5
private theorem box12076_2_gram3_checked : box12076_2_gram3.checkToFrom row12076Orientation.signs (fun _ => false) box12076_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box12076_2_gram3_run box12076_2_gram3_left_eq box12076_2_gram3_right_eq box12076_2_gram4_checked box12076_2_gram5_checked

private theorem box12076_2_gram12_run : box12076_2_gram2_right.bind (run row12076Orientation.signs 0 0x0) = box12076_2_gram2_right :=
  run_from_zero row12076Orientation.signs 0 box12076_2_gram2_right

private def box12076_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_2_gram2_right 0 0 6 10 (-63039195157743) false).map Grid.toRows)
private def box12076_2_gram12_left : Option (Grid 12) := box12076_2_gram12_leftRows.map Grid.ofRows
private theorem box12076_2_gram12_left_eq : splitChild? row12076Orientation.signs box12076_2_gram2_right 0 0 6 10 (-63039195157743) false = box12076_2_gram12_left := by decide +kernel

private def box12076_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_2_gram2_right 0 0 6 10 (-63039195157743) true).map Grid.toRows)
private def box12076_2_gram12_right : Option (Grid 12) := box12076_2_gram12_rightRows.map Grid.ofRows
private theorem box12076_2_gram12_right_eq : splitChild? row12076Orientation.signs box12076_2_gram2_right 0 0 6 10 (-63039195157743) true = box12076_2_gram12_right := by decide +kernel

private def box12076_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_2_gram12_left.bind (run row12076Orientation.signs 32 0x4376607470636032403164703260431043766074706360324031647032604310403143104376607470636032403164703260431043766074706360324031647032604310437660744031647043104376706360324031647032604310607440314310403143104031b3a6a3764376706376ba))).map Grid.toRows)
private def box12076_2_gram13_run0 : Option (Grid 12) := box12076_2_gram13_run0Rows.map Grid.ofRows
private theorem box12076_2_gram13_run0_eq : (box12076_2_gram12_left.bind (run row12076Orientation.signs 32 0x4376607470636032403164703260431043766074706360324031647032604310403143104376607470636032403164703260431043766074706360324031647032604310437660744031647043104376706360324031647032604310607440314310403143104031b3a6a3764376706376ba)) = box12076_2_gram13_run0 := by decide +kernel

private def box12076_2_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_2_gram13_run0.bind (run row12076Orientation.signs 25 0x4376607470636032403164703260431043766074706360324031647032604310403143104376607470636032403164703260))).map Grid.toRows)
private def box12076_2_gram13_run32 : Option (Grid 12) := box12076_2_gram13_run32Rows.map Grid.ofRows
private theorem box12076_2_gram13_run32_eq : (box12076_2_gram13_run0.bind (run row12076Orientation.signs 25 0x4376607470636032403164703260431043766074706360324031647032604310403143104376607470636032403164703260)) = box12076_2_gram13_run32 := by decide +kernel

private theorem box12076_2_gram13_run : box12076_2_gram12_left.bind (run row12076Orientation.signs 57 0x4376607470636032403164703260431043766074706360324031647032604310403143104376607470636032403164703260431043766074706360324031647032604310437660744031647043104376706360324031647032604310607440314310403143104031b3a6a3764376706376ba) = box12076_2_gram13_run32 :=
  run_from_eq row12076Orientation.signs 32 25 0x4376607470636032403164703260431043766074706360324031647032604310403143104376607470636032403164703260431043766074706360324031647032604310437660744031647043104376706360324031647032604310607440314310403143104031b3a6a3764376706376ba box12076_2_gram13_run0_eq (box12076_2_gram13_run32_eq)

private def box12076_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_2_gram13_run32 0 0 8 10 (-59873630852592) false).map Grid.toRows)
private def box12076_2_gram13_left : Option (Grid 12) := box12076_2_gram13_leftRows.map Grid.ofRows
private theorem box12076_2_gram13_left_eq : splitChild? row12076Orientation.signs box12076_2_gram13_run32 0 0 8 10 (-59873630852592) false = box12076_2_gram13_left := by decide +kernel

private def box12076_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_2_gram13_run32 0 0 8 10 (-59873630852592) true).map Grid.toRows)
private def box12076_2_gram13_right : Option (Grid 12) := box12076_2_gram13_rightRows.map Grid.ofRows
private theorem box12076_2_gram13_right_eq : splitChild? row12076Orientation.signs box12076_2_gram13_run32 0 0 8 10 (-59873630852592) true = box12076_2_gram13_right := by decide +kernel

private theorem box12076_2_gram14_run : box12076_2_gram13_left.bind (run row12076Orientation.signs 0 0x0) = box12076_2_gram13_left :=
  run_from_zero row12076Orientation.signs 0 box12076_2_gram13_left

private def box12076_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_2_gram13_left 0 0 6 10 (-86682027774671) false).map Grid.toRows)
private def box12076_2_gram14_left : Option (Grid 12) := box12076_2_gram14_leftRows.map Grid.ofRows
private theorem box12076_2_gram14_left_eq : splitChild? row12076Orientation.signs box12076_2_gram13_left 0 0 6 10 (-86682027774671) false = box12076_2_gram14_left := by decide +kernel

private def box12076_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_2_gram13_left 0 0 6 10 (-86682027774671) true).map Grid.toRows)
private def box12076_2_gram14_right : Option (Grid 12) := box12076_2_gram14_rightRows.map Grid.ofRows
private theorem box12076_2_gram14_right_eq : splitChild? row12076Orientation.signs box12076_2_gram13_left 0 0 6 10 (-86682027774671) true = box12076_2_gram14_right := by decide +kernel

private def box12076_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_2_gram14_left.bind (run row12076Orientation.signs 13 0xa96464a36473a963a95376ba63a853a8a3b7b3a7b3a693a6a376))).map Grid.toRows)
private def box12076_2_gram15_run0 : Option (Grid 12) := box12076_2_gram15_run0Rows.map Grid.ofRows
private theorem box12076_2_gram15_run0_eq : (box12076_2_gram14_left.bind (run row12076Orientation.signs 13 0xa96464a36473a963a95376ba63a853a8a3b7b3a7b3a693a6a376)) = box12076_2_gram15_run0 := by decide +kernel

private theorem box12076_2_gram15_run : box12076_2_gram14_left.bind (run row12076Orientation.signs 13 0xa96464a36473a963a95376ba63a853a8a3b7b3a7b3a693a6a376) = box12076_2_gram15_run0 :=
  box12076_2_gram15_run0_eq

def box12076_2_gram15 : Tree 12 := .close 13 0xa96464a36473a963a95376ba63a853a8a3b7b3a7b3a693a6a376
private theorem box12076_2_gram15_checked : box12076_2_gram15.checkToFrom row12076Orientation.signs (fun _ => false) box12076_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box12076_2_gram15_run (by decide +kernel)

private def box12076_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_2_gram14_right.bind (run row12076Orientation.signs 18 0xb3a7b3a6a386a376a69464a36470431076ba64a963a8a3b7b3a7b3a6a986a37640314310))).map Grid.toRows)
private def box12076_2_gram16_run0 : Option (Grid 12) := box12076_2_gram16_run0Rows.map Grid.ofRows
private theorem box12076_2_gram16_run0_eq : (box12076_2_gram14_right.bind (run row12076Orientation.signs 18 0xb3a7b3a6a386a376a69464a36470431076ba64a963a8a3b7b3a7b3a6a986a37640314310)) = box12076_2_gram16_run0 := by decide +kernel

private theorem box12076_2_gram16_run : box12076_2_gram14_right.bind (run row12076Orientation.signs 18 0xb3a7b3a6a386a376a69464a36470431076ba64a963a8a3b7b3a7b3a6a986a37640314310) = box12076_2_gram16_run0 :=
  box12076_2_gram16_run0_eq

def box12076_2_gram16 : Tree 12 := .close 18 0xb3a7b3a6a386a376a69464a36470431076ba64a963a8a3b7b3a7b3a6a986a37640314310
private theorem box12076_2_gram16_checked : box12076_2_gram16.checkToFrom row12076Orientation.signs (fun _ => false) box12076_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box12076_2_gram16_run (by decide +kernel)

def box12076_2_gram14 : Tree 12 := .split 0 0x0 6 10 (-86682027774671) box12076_2_gram15 box12076_2_gram16
private theorem box12076_2_gram14_checked : box12076_2_gram14.checkToFrom row12076Orientation.signs (fun _ => false) box12076_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box12076_2_gram14_run box12076_2_gram14_left_eq box12076_2_gram14_right_eq box12076_2_gram15_checked box12076_2_gram16_checked

private def box12076_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_2_gram13_right.bind (run row12076Orientation.signs 32 0x6431649061406130632064986098809643766095906590a450926032403184a065908490958032604310a0b86498609890b68496b0964376609590a46074706350926032403184a0659064703260b9504310a0b865a790b64376a0b5b095b0859085b9a490a4607470635092906260324031b48064703260431075a88496437690a4a0746074b06340316470431087ba64a9a9864376a085607487a3706360324031647032604310))).map Grid.toRows)
private def box12076_2_gram17_run0 : Option (Grid 12) := box12076_2_gram17_run0Rows.map Grid.ofRows
private theorem box12076_2_gram17_run0_eq : (box12076_2_gram13_right.bind (run row12076Orientation.signs 32 0x6431649061406130632064986098809643766095906590a450926032403184a065908490958032604310a0b86498609890b68496b0964376609590a46074706350926032403184a0659064703260b9504310a0b865a790b64376a0b5b095b0859085b9a490a4607470635092906260324031b48064703260431075a88496437690a4a0746074b06340316470431087ba64a9a9864376a085607487a3706360324031647032604310)) = box12076_2_gram17_run0 := by decide +kernel

private def box12076_2_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_2_gram17_run0.bind (run row12076Orientation.signs 32 0x6431649061406130632064986098809643766095906590a450926032403184a065908490958032604310a0b86498609890b68496b0964376609590a46074706350926032403184a0659064703260b9504310a0b865a790b64376a0b5b095b0859085b9a490a46074))).map Grid.toRows)
private def box12076_2_gram17_run32 : Option (Grid 12) := box12076_2_gram17_run32Rows.map Grid.ofRows
private theorem box12076_2_gram17_run32_eq : (box12076_2_gram17_run0.bind (run row12076Orientation.signs 32 0x6431649061406130632064986098809643766095906590a450926032403184a065908490958032604310a0b86498609890b68496b0964376609590a46074706350926032403184a0659064703260b9504310a0b865a790b64376a0b5b095b0859085b9a490a46074)) = box12076_2_gram17_run32 := by decide +kernel

private def box12076_2_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_2_gram17_run32.bind (run row12076Orientation.signs 20 0x6431649061406130632064986098809643766095906590a450926032403184a06590849095803260))).map Grid.toRows)
private def box12076_2_gram17_run64 : Option (Grid 12) := box12076_2_gram17_run64Rows.map Grid.ofRows
private theorem box12076_2_gram17_run64_eq : (box12076_2_gram17_run32.bind (run row12076Orientation.signs 20 0x6431649061406130632064986098809643766095906590a450926032403184a06590849095803260)) = box12076_2_gram17_run64 := by decide +kernel

private theorem box12076_2_gram17_run : box12076_2_gram13_right.bind (run row12076Orientation.signs 84 0x6431649061406130632064986098809643766095906590a450926032403184a065908490958032604310a0b86498609890b68496b0964376609590a46074706350926032403184a0659064703260b9504310a0b865a790b64376a0b5b095b0859085b9a490a4607470635092906260324031b48064703260431075a88496437690a4a0746074b06340316470431087ba64a9a9864376a085607487a3706360324031647032604310) = box12076_2_gram17_run64 :=
  run_from_eq row12076Orientation.signs 32 52 0x6431649061406130632064986098809643766095906590a450926032403184a065908490958032604310a0b86498609890b68496b0964376609590a46074706350926032403184a0659064703260b9504310a0b865a790b64376a0b5b095b0859085b9a490a4607470635092906260324031b48064703260431075a88496437690a4a0746074b06340316470431087ba64a9a9864376a085607487a3706360324031647032604310 box12076_2_gram17_run0_eq (run_from_eq row12076Orientation.signs 32 20 0x6431649061406130632064986098809643766095906590a450926032403184a065908490958032604310a0b86498609890b68496b0964376609590a46074706350926032403184a0659064703260b9504310a0b865a790b64376a0b5b095b0859085b9a490a46074 box12076_2_gram17_run32_eq (box12076_2_gram17_run64_eq))

def box12076_2_gram17 : Tree 12 := .close 84 0x6431649061406130632064986098809643766095906590a450926032403184a065908490958032604310a0b86498609890b68496b0964376609590a46074706350926032403184a0659064703260b9504310a0b865a790b64376a0b5b095b0859085b9a490a4607470635092906260324031b48064703260431075a88496437690a4a0746074b06340316470431087ba64a9a9864376a085607487a3706360324031647032604310
private theorem box12076_2_gram17_checked : box12076_2_gram17.checkToFrom row12076Orientation.signs (fun _ => false) box12076_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box12076_2_gram17_run (by decide +kernel)

def box12076_2_gram13 : Tree 12 := .split 57 0x4376607470636032403164703260431043766074706360324031647032604310403143104376607470636032403164703260431043766074706360324031647032604310437660744031647043104376706360324031647032604310607440314310403143104031b3a6a3764376706376ba 8 10 (-59873630852592) box12076_2_gram14 box12076_2_gram17
private theorem box12076_2_gram13_checked : box12076_2_gram13.checkToFrom row12076Orientation.signs (fun _ => false) box12076_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box12076_2_gram13_run box12076_2_gram13_left_eq box12076_2_gram13_right_eq box12076_2_gram14_checked box12076_2_gram17_checked

private theorem box12076_2_gram18_run : box12076_2_gram12_right.bind (run row12076Orientation.signs 0 0x0) = box12076_2_gram12_right :=
  run_from_zero row12076Orientation.signs 0 box12076_2_gram12_right

private def box12076_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_2_gram12_right 0 0 8 10 (-59873630852592) false).map Grid.toRows)
private def box12076_2_gram18_left : Option (Grid 12) := box12076_2_gram18_leftRows.map Grid.ofRows
private theorem box12076_2_gram18_left_eq : splitChild? row12076Orientation.signs box12076_2_gram12_right 0 0 8 10 (-59873630852592) false = box12076_2_gram18_left := by decide +kernel

private def box12076_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_2_gram12_right 0 0 8 10 (-59873630852592) true).map Grid.toRows)
private def box12076_2_gram18_right : Option (Grid 12) := box12076_2_gram18_rightRows.map Grid.ofRows
private theorem box12076_2_gram18_right_eq : splitChild? row12076Orientation.signs box12076_2_gram12_right 0 0 8 10 (-59873630852592) true = box12076_2_gram18_right := by decide +kernel

private def box12076_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_2_gram18_left.bind (run row12076Orientation.signs 1 0x87ba))).map Grid.toRows)
private def box12076_2_gram19_run0 : Option (Grid 12) := box12076_2_gram19_run0Rows.map Grid.ofRows
private theorem box12076_2_gram19_run0_eq : (box12076_2_gram18_left.bind (run row12076Orientation.signs 1 0x87ba)) = box12076_2_gram19_run0 := by decide +kernel

private theorem box12076_2_gram19_run : box12076_2_gram18_left.bind (run row12076Orientation.signs 1 0x87ba) = box12076_2_gram19_run0 :=
  box12076_2_gram19_run0_eq

private def box12076_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_2_gram19_run0 0 0 6 10 (-39396362540815) false).map Grid.toRows)
private def box12076_2_gram19_left : Option (Grid 12) := box12076_2_gram19_leftRows.map Grid.ofRows
private theorem box12076_2_gram19_left_eq : splitChild? row12076Orientation.signs box12076_2_gram19_run0 0 0 6 10 (-39396362540815) false = box12076_2_gram19_left := by decide +kernel

private def box12076_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_2_gram19_run0 0 0 6 10 (-39396362540815) true).map Grid.toRows)
private def box12076_2_gram19_right : Option (Grid 12) := box12076_2_gram19_rightRows.map Grid.ofRows
private theorem box12076_2_gram19_right_eq : splitChild? row12076Orientation.signs box12076_2_gram19_run0 0 0 6 10 (-39396362540815) true = box12076_2_gram19_right := by decide +kernel

private def box12076_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_2_gram19_left.bind (run row12076Orientation.signs 30 0x10323261632121306120321061972197729591a461a4607475a397839172403197a687a693a643a672a6a376a17661a4726397ba76ba64a9b9a6a986))).map Grid.toRows)
private def box12076_2_gram20_run0 : Option (Grid 12) := box12076_2_gram20_run0Rows.map Grid.ofRows
private theorem box12076_2_gram20_run0_eq : (box12076_2_gram19_left.bind (run row12076Orientation.signs 30 0x10323261632121306120321061972197729591a461a4607475a397839172403197a687a693a643a672a6a376a17661a4726397ba76ba64a9b9a6a986)) = box12076_2_gram20_run0 := by decide +kernel

private theorem box12076_2_gram20_run : box12076_2_gram19_left.bind (run row12076Orientation.signs 30 0x10323261632121306120321061972197729591a461a4607475a397839172403197a687a693a643a672a6a376a17661a4726397ba76ba64a9b9a6a986) = box12076_2_gram20_run0 :=
  box12076_2_gram20_run0_eq

def box12076_2_gram20 : Tree 12 := .close 30 0x10323261632121306120321061972197729591a461a4607475a397839172403197a687a693a643a672a6a376a17661a4726397ba76ba64a9b9a6a986
private theorem box12076_2_gram20_checked : box12076_2_gram20.checkToFrom row12076Orientation.signs (fun _ => false) box12076_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box12076_2_gram20_run (by decide +kernel)

private def box12076_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_2_gram19_right.bind (run row12076Orientation.signs 32 0x10646143604364714361403161a743a6a376a1647640a19491726032403132607230613021304310607470647263603240313260431060746032403132604310607440314310403197a643a6a37661a497ba76ba64a9b9a6a986))).map Grid.toRows)
private def box12076_2_gram21_run0 : Option (Grid 12) := box12076_2_gram21_run0Rows.map Grid.ofRows
private theorem box12076_2_gram21_run0_eq : (box12076_2_gram19_right.bind (run row12076Orientation.signs 32 0x10646143604364714361403161a743a6a376a1647640a19491726032403132607230613021304310607470647263603240313260431060746032403132604310607440314310403197a643a6a37661a497ba76ba64a9b9a6a986)) = box12076_2_gram21_run0 := by decide +kernel

private def box12076_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_2_gram21_run0.bind (run row12076Orientation.signs 13 0x10646143604364714361403161a743a6a376a1647640a1949172))).map Grid.toRows)
private def box12076_2_gram21_run32 : Option (Grid 12) := box12076_2_gram21_run32Rows.map Grid.ofRows
private theorem box12076_2_gram21_run32_eq : (box12076_2_gram21_run0.bind (run row12076Orientation.signs 13 0x10646143604364714361403161a743a6a376a1647640a1949172)) = box12076_2_gram21_run32 := by decide +kernel

private theorem box12076_2_gram21_run : box12076_2_gram19_right.bind (run row12076Orientation.signs 45 0x10646143604364714361403161a743a6a376a1647640a19491726032403132607230613021304310607470647263603240313260431060746032403132604310607440314310403197a643a6a37661a497ba76ba64a9b9a6a986) = box12076_2_gram21_run32 :=
  run_from_eq row12076Orientation.signs 32 13 0x10646143604364714361403161a743a6a376a1647640a19491726032403132607230613021304310607470647263603240313260431060746032403132604310607440314310403197a643a6a37661a497ba76ba64a9b9a6a986 box12076_2_gram21_run0_eq (box12076_2_gram21_run32_eq)

def box12076_2_gram21 : Tree 12 := .close 45 0x10646143604364714361403161a743a6a376a1647640a19491726032403132607230613021304310607470647263603240313260431060746032403132604310607440314310403197a643a6a37661a497ba76ba64a9b9a6a986
private theorem box12076_2_gram21_checked : box12076_2_gram21.checkToFrom row12076Orientation.signs (fun _ => false) box12076_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box12076_2_gram21_run (by decide +kernel)

def box12076_2_gram19 : Tree 12 := .split 1 0x87ba 6 10 (-39396362540815) box12076_2_gram20 box12076_2_gram21
private theorem box12076_2_gram19_checked : box12076_2_gram19.checkToFrom row12076Orientation.signs (fun _ => false) box12076_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box12076_2_gram19_run box12076_2_gram19_left_eq box12076_2_gram19_right_eq box12076_2_gram20_checked box12076_2_gram21_checked

private def box12076_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_2_gram18_right.bind (run row12076Orientation.signs 2 0x64a9a986))).map Grid.toRows)
private def box12076_2_gram22_run0 : Option (Grid 12) := box12076_2_gram22_run0Rows.map Grid.ofRows
private theorem box12076_2_gram22_run0_eq : (box12076_2_gram18_right.bind (run row12076Orientation.signs 2 0x64a9a986)) = box12076_2_gram22_run0 := by decide +kernel

private theorem box12076_2_gram22_run : box12076_2_gram18_right.bind (run row12076Orientation.signs 2 0x64a9a986) = box12076_2_gram22_run0 :=
  box12076_2_gram22_run0_eq

private def box12076_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_2_gram22_run0 0 0 6 10 (-39396362540815) false).map Grid.toRows)
private def box12076_2_gram22_left : Option (Grid 12) := box12076_2_gram22_leftRows.map Grid.ofRows
private theorem box12076_2_gram22_left_eq : splitChild? row12076Orientation.signs box12076_2_gram22_run0 0 0 6 10 (-39396362540815) false = box12076_2_gram22_left := by decide +kernel

private def box12076_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_2_gram22_run0 0 0 6 10 (-39396362540815) true).map Grid.toRows)
private def box12076_2_gram22_right : Option (Grid 12) := box12076_2_gram22_rightRows.map Grid.ofRows
private theorem box12076_2_gram22_right_eq : splitChild? row12076Orientation.signs box12076_2_gram22_run0 0 0 6 10 (-39396362540815) true = box12076_2_gram22_right := by decide +kernel

private def box12076_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_2_gram22_left.bind (run row12076Orientation.signs 5 0x304143a6a37676ba64a9))).map Grid.toRows)
private def box12076_2_gram23_run0 : Option (Grid 12) := box12076_2_gram23_run0Rows.map Grid.ofRows
private theorem box12076_2_gram23_run0_eq : (box12076_2_gram22_left.bind (run row12076Orientation.signs 5 0x304143a6a37676ba64a9)) = box12076_2_gram23_run0 := by decide +kernel

private theorem box12076_2_gram23_run : box12076_2_gram22_left.bind (run row12076Orientation.signs 5 0x304143a6a37676ba64a9) = box12076_2_gram23_run0 :=
  box12076_2_gram23_run0_eq

def box12076_2_gram23 : Tree 12 := .close 5 0x304143a6a37676ba64a9
private theorem box12076_2_gram23_checked : box12076_2_gram23.checkToFrom row12076Orientation.signs (fun _ => false) box12076_2_gram22_left = true :=
  Tree.checkToFrom_close_eq box12076_2_gram23_run (by decide +kernel)

private def box12076_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_2_gram22_right.bind (run row12076Orientation.signs 9 0x61949174617497ba76ba64a9b9a6a986a964))).map Grid.toRows)
private def box12076_2_gram24_run0 : Option (Grid 12) := box12076_2_gram24_run0Rows.map Grid.ofRows
private theorem box12076_2_gram24_run0_eq : (box12076_2_gram22_right.bind (run row12076Orientation.signs 9 0x61949174617497ba76ba64a9b9a6a986a964)) = box12076_2_gram24_run0 := by decide +kernel

private theorem box12076_2_gram24_run : box12076_2_gram22_right.bind (run row12076Orientation.signs 9 0x61949174617497ba76ba64a9b9a6a986a964) = box12076_2_gram24_run0 :=
  box12076_2_gram24_run0_eq

def box12076_2_gram24 : Tree 12 := .close 9 0x61949174617497ba76ba64a9b9a6a986a964
private theorem box12076_2_gram24_checked : box12076_2_gram24.checkToFrom row12076Orientation.signs (fun _ => false) box12076_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box12076_2_gram24_run (by decide +kernel)

def box12076_2_gram22 : Tree 12 := .split 2 0x64a9a986 6 10 (-39396362540815) box12076_2_gram23 box12076_2_gram24
private theorem box12076_2_gram22_checked : box12076_2_gram22.checkToFrom row12076Orientation.signs (fun _ => false) box12076_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box12076_2_gram22_run box12076_2_gram22_left_eq box12076_2_gram22_right_eq box12076_2_gram23_checked box12076_2_gram24_checked

def box12076_2_gram18 : Tree 12 := .split 0 0x0 8 10 (-59873630852592) box12076_2_gram19 box12076_2_gram22
private theorem box12076_2_gram18_checked : box12076_2_gram18.checkToFrom row12076Orientation.signs (fun _ => false) box12076_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box12076_2_gram18_run box12076_2_gram18_left_eq box12076_2_gram18_right_eq box12076_2_gram19_checked box12076_2_gram22_checked

def box12076_2_gram12 : Tree 12 := .split 0 0x0 6 10 (-63039195157743) box12076_2_gram13 box12076_2_gram18
private theorem box12076_2_gram12_checked : box12076_2_gram12.checkToFrom row12076Orientation.signs (fun _ => false) box12076_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box12076_2_gram12_run box12076_2_gram12_left_eq box12076_2_gram12_right_eq box12076_2_gram13_checked box12076_2_gram18_checked

def box12076_2_gram2 : Tree 12 := .split 0 0x0 8 10 (-103993731781297) box12076_2_gram3 box12076_2_gram12
private theorem box12076_2_gram2_checked : box12076_2_gram2.checkToFrom row12076Orientation.signs (fun _ => false) box12076_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box12076_2_gram2_run box12076_2_gram2_left_eq box12076_2_gram2_right_eq box12076_2_gram3_checked box12076_2_gram12_checked

def box12076_2_gram0 : Tree 12 := .split 8 0xa3b7b3a7a3b761302130603232606032 6 10 (-110324860391599) box12076_2_gram1 box12076_2_gram2
private theorem box12076_2_gram0_checked : box12076_2_gram0.checkToFrom row12076Orientation.signs (fun _ => false) box12076_2_start = true :=
  Tree.checkToFrom_split_eq box12076_2_gram0_run box12076_2_gram0_left_eq box12076_2_gram0_right_eq box12076_2_gram1_checked box12076_2_gram2_checked

def box12076_2 : CoherenceTree 12 := .box box12076_2_gram0

theorem box12076_2_checked : box12076_2.withAngles row12076Pattern row12076Orientation.signs row12076Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12076Pattern) (s := row12076Orientation.signs) (cuts := row12076Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box12076_2_gram0)
    box12076_2_start_eq box12076_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
