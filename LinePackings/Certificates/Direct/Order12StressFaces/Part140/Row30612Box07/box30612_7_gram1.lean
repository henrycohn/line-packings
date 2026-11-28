module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box07.Bounds

/-! # Gram checks for row 30612 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30612_7_gram1_run : box30612_7_gram0_left.bind (run row30612Orientation.signs 0 0x0) = box30612_7_gram0_left :=
  run_from_zero row30612Orientation.signs 0 box30612_7_gram0_left

private def box30612_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram0_left 0 0 8 9 (83207867686214) false).map Grid.toRows)
private def box30612_7_gram1_left : Option (Grid 12) := box30612_7_gram1_leftRows.map Grid.ofRows
private theorem box30612_7_gram1_left_eq : splitChild? row30612Orientation.signs box30612_7_gram0_left 0 0 8 9 (83207867686214) false = box30612_7_gram1_left := by decide +kernel

private def box30612_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram0_left 0 0 8 9 (83207867686214) true).map Grid.toRows)
private def box30612_7_gram1_right : Option (Grid 12) := box30612_7_gram1_rightRows.map Grid.ofRows
private theorem box30612_7_gram1_right_eq : splitChild? row30612Orientation.signs box30612_7_gram0_left 0 0 8 9 (83207867686214) true = box30612_7_gram1_right := by decide +kernel

private def box30612_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram1_left.bind (run row30612Orientation.signs 1 0x8693))).map Grid.toRows)
private def box30612_7_gram2_run0 : Option (Grid 12) := box30612_7_gram2_run0Rows.map Grid.ofRows
private theorem box30612_7_gram2_run0_eq : (box30612_7_gram1_left.bind (run row30612Orientation.signs 1 0x8693)) = box30612_7_gram2_run0 := by decide +kernel

private theorem box30612_7_gram2_run : box30612_7_gram1_left.bind (run row30612Orientation.signs 1 0x8693) = box30612_7_gram2_run0 :=
  box30612_7_gram2_run0_eq

private def box30612_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram2_run0 0 0 8 10 (-154265582206281) false).map Grid.toRows)
private def box30612_7_gram2_left : Option (Grid 12) := box30612_7_gram2_leftRows.map Grid.ofRows
private theorem box30612_7_gram2_left_eq : splitChild? row30612Orientation.signs box30612_7_gram2_run0 0 0 8 10 (-154265582206281) false = box30612_7_gram2_left := by decide +kernel

private def box30612_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram2_run0 0 0 8 10 (-154265582206281) true).map Grid.toRows)
private def box30612_7_gram2_right : Option (Grid 12) := box30612_7_gram2_rightRows.map Grid.ofRows
private theorem box30612_7_gram2_right_eq : splitChild? row30612Orientation.signs box30612_7_gram2_run0 0 0 8 10 (-154265582206281) true = box30612_7_gram2_right := by decide +kernel

private def box30612_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram2_left.bind (run row30612Orientation.signs 1 0xb3a8))).map Grid.toRows)
private def box30612_7_gram3_run0 : Option (Grid 12) := box30612_7_gram3_run0Rows.map Grid.ofRows
private theorem box30612_7_gram3_run0_eq : (box30612_7_gram2_left.bind (run row30612Orientation.signs 1 0xb3a8)) = box30612_7_gram3_run0 := by decide +kernel

private theorem box30612_7_gram3_run : box30612_7_gram2_left.bind (run row30612Orientation.signs 1 0xb3a8) = box30612_7_gram3_run0 :=
  box30612_7_gram3_run0_eq

def box30612_7_gram3 : Tree 12 := .close 1 0xb3a8
private theorem box30612_7_gram3_checked : box30612_7_gram3.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box30612_7_gram3_run (by decide +kernel)

private theorem box30612_7_gram4_run : box30612_7_gram2_right.bind (run row30612Orientation.signs 0 0x0) = box30612_7_gram2_right :=
  run_from_zero row30612Orientation.signs 0 box30612_7_gram2_right

private def box30612_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram2_right 0 0 8 9 (61953910649058) false).map Grid.toRows)
private def box30612_7_gram4_left : Option (Grid 12) := box30612_7_gram4_leftRows.map Grid.ofRows
private theorem box30612_7_gram4_left_eq : splitChild? row30612Orientation.signs box30612_7_gram2_right 0 0 8 9 (61953910649058) false = box30612_7_gram4_left := by decide +kernel

private def box30612_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram2_right 0 0 8 9 (61953910649058) true).map Grid.toRows)
private def box30612_7_gram4_right : Option (Grid 12) := box30612_7_gram4_rightRows.map Grid.ofRows
private theorem box30612_7_gram4_right_eq : splitChild? row30612Orientation.signs box30612_7_gram2_right 0 0 8 9 (61953910649058) true = box30612_7_gram4_right := by decide +kernel

private def box30612_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram4_left.bind (run row30612Orientation.signs 1 0xb983))).map Grid.toRows)
private def box30612_7_gram5_run0 : Option (Grid 12) := box30612_7_gram5_run0Rows.map Grid.ofRows
private theorem box30612_7_gram5_run0_eq : (box30612_7_gram4_left.bind (run row30612Orientation.signs 1 0xb983)) = box30612_7_gram5_run0 := by decide +kernel

private theorem box30612_7_gram5_run : box30612_7_gram4_left.bind (run row30612Orientation.signs 1 0xb983) = box30612_7_gram5_run0 :=
  box30612_7_gram5_run0_eq

def box30612_7_gram5 : Tree 12 := .close 1 0xb983
private theorem box30612_7_gram5_checked : box30612_7_gram5.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box30612_7_gram5_run (by decide +kernel)

private def box30612_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram4_right.bind (run row30612Orientation.signs 1 0xb398))).map Grid.toRows)
private def box30612_7_gram6_run0 : Option (Grid 12) := box30612_7_gram6_run0Rows.map Grid.ofRows
private theorem box30612_7_gram6_run0_eq : (box30612_7_gram4_right.bind (run row30612Orientation.signs 1 0xb398)) = box30612_7_gram6_run0 := by decide +kernel

private theorem box30612_7_gram6_run : box30612_7_gram4_right.bind (run row30612Orientation.signs 1 0xb398) = box30612_7_gram6_run0 :=
  box30612_7_gram6_run0_eq

private def box30612_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram6_run0 0 0 8 10 (-134772893282540) false).map Grid.toRows)
private def box30612_7_gram6_left : Option (Grid 12) := box30612_7_gram6_leftRows.map Grid.ofRows
private theorem box30612_7_gram6_left_eq : splitChild? row30612Orientation.signs box30612_7_gram6_run0 0 0 8 10 (-134772893282540) false = box30612_7_gram6_left := by decide +kernel

private def box30612_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram6_run0 0 0 8 10 (-134772893282540) true).map Grid.toRows)
private def box30612_7_gram6_right : Option (Grid 12) := box30612_7_gram6_rightRows.map Grid.ofRows
private theorem box30612_7_gram6_right_eq : splitChild? row30612Orientation.signs box30612_7_gram6_run0 0 0 8 10 (-134772893282540) true = box30612_7_gram6_right := by decide +kernel

private def box30612_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram6_left.bind (run row30612Orientation.signs 18 0x863186212130312031b82186b185326581a486a385a3a163865353ba53a8a39885a782a7))).map Grid.toRows)
private def box30612_7_gram7_run0 : Option (Grid 12) := box30612_7_gram7_run0Rows.map Grid.ofRows
private theorem box30612_7_gram7_run0_eq : (box30612_7_gram6_left.bind (run row30612Orientation.signs 18 0x863186212130312031b82186b185326581a486a385a3a163865353ba53a8a39885a782a7)) = box30612_7_gram7_run0 := by decide +kernel

private theorem box30612_7_gram7_run : box30612_7_gram6_left.bind (run row30612Orientation.signs 18 0x863186212130312031b82186b185326581a486a385a3a163865353ba53a8a39885a782a7) = box30612_7_gram7_run0 :=
  box30612_7_gram7_run0_eq

def box30612_7_gram7 : Tree 12 := .close 18 0x863186212130312031b82186b185326581a486a385a3a163865353ba53a8a39885a782a7
private theorem box30612_7_gram7_checked : box30612_7_gram7.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box30612_7_gram7_run (by decide +kernel)

private def box30612_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram6_right.bind (run row30612Orientation.signs 9 0x8063806186a781a4a163764374a873a8a398))).map Grid.toRows)
private def box30612_7_gram8_run0 : Option (Grid 12) := box30612_7_gram8_run0Rows.map Grid.ofRows
private theorem box30612_7_gram8_run0_eq : (box30612_7_gram6_right.bind (run row30612Orientation.signs 9 0x8063806186a781a4a163764374a873a8a398)) = box30612_7_gram8_run0 := by decide +kernel

private theorem box30612_7_gram8_run : box30612_7_gram6_right.bind (run row30612Orientation.signs 9 0x8063806186a781a4a163764374a873a8a398) = box30612_7_gram8_run0 :=
  box30612_7_gram8_run0_eq

private def box30612_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram8_run0 0 0 8 9 (72580889167636) false).map Grid.toRows)
private def box30612_7_gram8_left : Option (Grid 12) := box30612_7_gram8_leftRows.map Grid.ofRows
private theorem box30612_7_gram8_left_eq : splitChild? row30612Orientation.signs box30612_7_gram8_run0 0 0 8 9 (72580889167636) false = box30612_7_gram8_left := by decide +kernel

private def box30612_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram8_run0 0 0 8 9 (72580889167636) true).map Grid.toRows)
private def box30612_7_gram8_right : Option (Grid 12) := box30612_7_gram8_rightRows.map Grid.ofRows
private theorem box30612_7_gram8_right_eq : splitChild? row30612Orientation.signs box30612_7_gram8_run0 0 0 8 9 (72580889167636) true = box30612_7_gram8_right := by decide +kernel

private def box30612_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram8_left.bind (run row30612Orientation.signs 2 0xb983b398))).map Grid.toRows)
private def box30612_7_gram9_run0 : Option (Grid 12) := box30612_7_gram9_run0Rows.map Grid.ofRows
private theorem box30612_7_gram9_run0_eq : (box30612_7_gram8_left.bind (run row30612Orientation.signs 2 0xb983b398)) = box30612_7_gram9_run0 := by decide +kernel

private theorem box30612_7_gram9_run : box30612_7_gram8_left.bind (run row30612Orientation.signs 2 0xb983b398) = box30612_7_gram9_run0 :=
  box30612_7_gram9_run0_eq

def box30612_7_gram9 : Tree 12 := .close 2 0xb983b398
private theorem box30612_7_gram9_checked : box30612_7_gram9.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box30612_7_gram9_run (by decide +kernel)

private def box30612_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram8_right.bind (run row30612Orientation.signs 32 0x80969083605250718061863171b0316050b786a7b17581a471a4a184b0837083a16370b2605276815071806171b0816031b850b78097b17571a4a184b0939083708370b2b0729072806171908160b09380939083708370b290728061816071608097b0839083708370b2806186b9918681a471a4b6a3b0938093a16390729130a3879083708370b2806186b9739881a4b683b083a16373b9b798a398))).map Grid.toRows)
private def box30612_7_gram10_run0 : Option (Grid 12) := box30612_7_gram10_run0Rows.map Grid.ofRows
private theorem box30612_7_gram10_run0_eq : (box30612_7_gram8_right.bind (run row30612Orientation.signs 32 0x80969083605250718061863171b0316050b786a7b17581a471a4a184b0837083a16370b2605276815071806171b0816031b850b78097b17571a4a184b0939083708370b2b0729072806171908160b09380939083708370b290728061816071608097b0839083708370b2806186b9918681a471a4b6a3b0938093a16390729130a3879083708370b2806186b9739881a4b683b083a16373b9b798a398)) = box30612_7_gram10_run0 := by decide +kernel

private def box30612_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram10_run0.bind (run row30612Orientation.signs 32 0x80969083605250718061863171b0316050b786a7b17581a471a4a184b0837083a16370b2605276815071806171b0816031b850b78097b17571a4a184b0939083708370b2b0729072806171908160b09380939083708370b290728061))).map Grid.toRows)
private def box30612_7_gram10_run32 : Option (Grid 12) := box30612_7_gram10_run32Rows.map Grid.ofRows
private theorem box30612_7_gram10_run32_eq : (box30612_7_gram10_run0.bind (run row30612Orientation.signs 32 0x80969083605250718061863171b0316050b786a7b17581a471a4a184b0837083a16370b2605276815071806171b0816031b850b78097b17571a4a184b0939083708370b2b0729072806171908160b09380939083708370b290728061)) = box30612_7_gram10_run32 := by decide +kernel

private def box30612_7_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram10_run32.bind (run row30612Orientation.signs 14 0x80969083605250718061863171b0316050b786a7b17581a471a4a184))).map Grid.toRows)
private def box30612_7_gram10_run64 : Option (Grid 12) := box30612_7_gram10_run64Rows.map Grid.ofRows
private theorem box30612_7_gram10_run64_eq : (box30612_7_gram10_run32.bind (run row30612Orientation.signs 14 0x80969083605250718061863171b0316050b786a7b17581a471a4a184)) = box30612_7_gram10_run64 := by decide +kernel

private theorem box30612_7_gram10_run : box30612_7_gram8_right.bind (run row30612Orientation.signs 78 0x80969083605250718061863171b0316050b786a7b17581a471a4a184b0837083a16370b2605276815071806171b0816031b850b78097b17571a4a184b0939083708370b2b0729072806171908160b09380939083708370b290728061816071608097b0839083708370b2806186b9918681a471a4b6a3b0938093a16390729130a3879083708370b2806186b9739881a4b683b083a16373b9b798a398) = box30612_7_gram10_run64 :=
  run_from_eq row30612Orientation.signs 32 46 0x80969083605250718061863171b0316050b786a7b17581a471a4a184b0837083a16370b2605276815071806171b0816031b850b78097b17571a4a184b0939083708370b2b0729072806171908160b09380939083708370b290728061816071608097b0839083708370b2806186b9918681a471a4b6a3b0938093a16390729130a3879083708370b2806186b9739881a4b683b083a16373b9b798a398 box30612_7_gram10_run0_eq (run_from_eq row30612Orientation.signs 32 14 0x80969083605250718061863171b0316050b786a7b17581a471a4a184b0837083a16370b2605276815071806171b0816031b850b78097b17571a4a184b0939083708370b2b0729072806171908160b09380939083708370b290728061 box30612_7_gram10_run32_eq (box30612_7_gram10_run64_eq))

def box30612_7_gram10 : Tree 12 := .close 78 0x80969083605250718061863171b0316050b786a7b17581a471a4a184b0837083a16370b2605276815071806171b0816031b850b78097b17571a4a184b0939083708370b2b0729072806171908160b09380939083708370b290728061816071608097b0839083708370b2806186b9918681a471a4b6a3b0938093a16390729130a3879083708370b2806186b9739881a4b683b083a16373b9b798a398
private theorem box30612_7_gram10_checked : box30612_7_gram10.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box30612_7_gram10_run (by decide +kernel)

def box30612_7_gram8 : Tree 12 := .split 9 0x8063806186a781a4a163764374a873a8a398 8 9 (72580889167636) box30612_7_gram9 box30612_7_gram10
private theorem box30612_7_gram8_checked : box30612_7_gram8.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box30612_7_gram8_run box30612_7_gram8_left_eq box30612_7_gram8_right_eq box30612_7_gram9_checked box30612_7_gram10_checked

def box30612_7_gram6 : Tree 12 := .split 1 0xb398 8 10 (-134772893282540) box30612_7_gram7 box30612_7_gram8
private theorem box30612_7_gram6_checked : box30612_7_gram6.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box30612_7_gram6_run box30612_7_gram6_left_eq box30612_7_gram6_right_eq box30612_7_gram7_checked box30612_7_gram8_checked

def box30612_7_gram4 : Tree 12 := .split 0 0x0 8 9 (61953910649058) box30612_7_gram5 box30612_7_gram6
private theorem box30612_7_gram4_checked : box30612_7_gram4.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box30612_7_gram4_run box30612_7_gram4_left_eq box30612_7_gram4_right_eq box30612_7_gram5_checked box30612_7_gram6_checked

def box30612_7_gram2 : Tree 12 := .split 1 0x8693 8 10 (-154265582206281) box30612_7_gram3 box30612_7_gram4
private theorem box30612_7_gram2_checked : box30612_7_gram2.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box30612_7_gram2_run box30612_7_gram2_left_eq box30612_7_gram2_right_eq box30612_7_gram3_checked box30612_7_gram4_checked

private def box30612_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram1_right.bind (run row30612Orientation.signs 4 0x95a874a885a7a897))).map Grid.toRows)
private def box30612_7_gram11_run0 : Option (Grid 12) := box30612_7_gram11_run0Rows.map Grid.ofRows
private theorem box30612_7_gram11_run0_eq : (box30612_7_gram1_right.bind (run row30612Orientation.signs 4 0x95a874a885a7a897)) = box30612_7_gram11_run0 := by decide +kernel

private theorem box30612_7_gram11_run : box30612_7_gram1_right.bind (run row30612Orientation.signs 4 0x95a874a885a7a897) = box30612_7_gram11_run0 :=
  box30612_7_gram11_run0_eq

private def box30612_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram11_run0 0 0 8 9 (110422620399966) false).map Grid.toRows)
private def box30612_7_gram11_left : Option (Grid 12) := box30612_7_gram11_leftRows.map Grid.ofRows
private theorem box30612_7_gram11_left_eq : splitChild? row30612Orientation.signs box30612_7_gram11_run0 0 0 8 9 (110422620399966) false = box30612_7_gram11_left := by decide +kernel

private def box30612_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram11_run0 0 0 8 9 (110422620399966) true).map Grid.toRows)
private def box30612_7_gram11_right : Option (Grid 12) := box30612_7_gram11_rightRows.map Grid.ofRows
private theorem box30612_7_gram11_right_eq : splitChild? row30612Orientation.signs box30612_7_gram11_run0 0 0 8 9 (110422620399966) true = box30612_7_gram11_right := by decide +kernel

private def box30612_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram11_left.bind (run row30612Orientation.signs 32 0x82b932b950a995b842a8b298a09886a785a754a782a7a287a08792a6a596b2a5a295b0938093908395a2a892749270929482908275628061423085b982b932b995b886a785a782a742a7a28792a6a596b2a5a2958093908370b276a295a2749294829082708275628061423085b982b932b995b886a785a782a742a7a28792a6a596b2a5a2958093b08376a295a29082756285b982b995b885a782a7a28792a6a596b2a5a295809376a295a290827562806185b982b995b885a782a7a28792a6a596a295806376a2756285b982b995b895a886a785a7a28792a6a596a29576a285b982b995b895a885a7a28792a6a596a29585b982b995b895a885a7a28792a6a596a29585b982b995b895a885a7a28792a6a596a29585b982b995b895a885a792a6a59685b995b895a885a7a287a59681a4a16385b982b986a995b8b398a398))).map Grid.toRows)
private def box30612_7_gram12_run0 : Option (Grid 12) := box30612_7_gram12_run0Rows.map Grid.ofRows
private theorem box30612_7_gram12_run0_eq : (box30612_7_gram11_left.bind (run row30612Orientation.signs 32 0x82b932b950a995b842a8b298a09886a785a754a782a7a287a08792a6a596b2a5a295b0938093908395a2a892749270929482908275628061423085b982b932b995b886a785a782a742a7a28792a6a596b2a5a2958093908370b276a295a2749294829082708275628061423085b982b932b995b886a785a782a742a7a28792a6a596b2a5a2958093b08376a295a29082756285b982b995b885a782a7a28792a6a596b2a5a295809376a295a290827562806185b982b995b885a782a7a28792a6a596a295806376a2756285b982b995b895a886a785a7a28792a6a596a29576a285b982b995b895a885a7a28792a6a596a29585b982b995b895a885a7a28792a6a596a29585b982b995b895a885a7a28792a6a596a29585b982b995b895a885a792a6a59685b995b895a885a7a287a59681a4a16385b982b986a995b8b398a398)) = box30612_7_gram12_run0 := by decide +kernel

private def box30612_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram12_run0.bind (run row30612Orientation.signs 32 0x82b932b950a995b842a8b298a09886a785a754a782a7a287a08792a6a596b2a5a295b0938093908395a2a892749270929482908275628061423085b982b932b995b886a785a782a742a7a28792a6a596b2a5a2958093908370b276a295a2749294829082708275628061423085b982b932b995b886a785a782a742a7a28792a6a596b2a5a2958093b08376a295a29082756285b982b995b885a782a7a28792a6a596b2a5a295809376a295a290827562806185b982b995b885a782a7a28792a6a596a295806376a2756285b982b995b895a886a785a7a28792a6a596a29576a285b982b995b895a885a7a28792a6a596a29585b982b995b895a885a7a28792a6))).map Grid.toRows)
private def box30612_7_gram12_run32 : Option (Grid 12) := box30612_7_gram12_run32Rows.map Grid.ofRows
private theorem box30612_7_gram12_run32_eq : (box30612_7_gram12_run0.bind (run row30612Orientation.signs 32 0x82b932b950a995b842a8b298a09886a785a754a782a7a287a08792a6a596b2a5a295b0938093908395a2a892749270929482908275628061423085b982b932b995b886a785a782a742a7a28792a6a596b2a5a2958093908370b276a295a2749294829082708275628061423085b982b932b995b886a785a782a742a7a28792a6a596b2a5a2958093b08376a295a29082756285b982b995b885a782a7a28792a6a596b2a5a295809376a295a290827562806185b982b995b885a782a7a28792a6a596a295806376a2756285b982b995b895a886a785a7a28792a6a596a29576a285b982b995b895a885a7a28792a6a596a29585b982b995b895a885a7a28792a6)) = box30612_7_gram12_run32 := by decide +kernel

private def box30612_7_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram12_run32.bind (run row30612Orientation.signs 32 0x82b932b950a995b842a8b298a09886a785a754a782a7a287a08792a6a596b2a5a295b0938093908395a2a892749270929482908275628061423085b982b932b995b886a785a782a742a7a28792a6a596b2a5a2958093908370b276a295a2749294829082708275628061423085b982b932b995b886a785a782a742a7a28792a6a596b2a5a2958093b08376a295a29082756285b982b995b885a782a7a28792a6a596b2a5a295809376a295a290827562806185b982b995b885a782a7a28792a6))).map Grid.toRows)
private def box30612_7_gram12_run64 : Option (Grid 12) := box30612_7_gram12_run64Rows.map Grid.ofRows
private theorem box30612_7_gram12_run64_eq : (box30612_7_gram12_run32.bind (run row30612Orientation.signs 32 0x82b932b950a995b842a8b298a09886a785a754a782a7a287a08792a6a596b2a5a295b0938093908395a2a892749270929482908275628061423085b982b932b995b886a785a782a742a7a28792a6a596b2a5a2958093908370b276a295a2749294829082708275628061423085b982b932b995b886a785a782a742a7a28792a6a596b2a5a2958093b08376a295a29082756285b982b995b885a782a7a28792a6a596b2a5a295809376a295a290827562806185b982b995b885a782a7a28792a6)) = box30612_7_gram12_run64 := by decide +kernel

private def box30612_7_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram12_run64.bind (run row30612Orientation.signs 32 0x82b932b950a995b842a8b298a09886a785a754a782a7a287a08792a6a596b2a5a295b0938093908395a2a892749270929482908275628061423085b982b932b995b886a785a782a742a7a28792a6a596b2a5a2958093908370b276a295a2749294829082708275628061423085b982b932b995b886a785a782a742a7a28792a6))).map Grid.toRows)
private def box30612_7_gram12_run96 : Option (Grid 12) := box30612_7_gram12_run96Rows.map Grid.ofRows
private theorem box30612_7_gram12_run96_eq : (box30612_7_gram12_run64.bind (run row30612Orientation.signs 32 0x82b932b950a995b842a8b298a09886a785a754a782a7a287a08792a6a596b2a5a295b0938093908395a2a892749270929482908275628061423085b982b932b995b886a785a782a742a7a28792a6a596b2a5a2958093908370b276a295a2749294829082708275628061423085b982b932b995b886a785a782a742a7a28792a6)) = box30612_7_gram12_run96 := by decide +kernel

private def box30612_7_gram12_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram12_run96.bind (run row30612Orientation.signs 32 0x82b932b950a995b842a8b298a09886a785a754a782a7a287a08792a6a596b2a5a295b0938093908395a2a892749270929482908275628061423085b982b932b9))).map Grid.toRows)
private def box30612_7_gram12_run128 : Option (Grid 12) := box30612_7_gram12_run128Rows.map Grid.ofRows
private theorem box30612_7_gram12_run128_eq : (box30612_7_gram12_run96.bind (run row30612Orientation.signs 32 0x82b932b950a995b842a8b298a09886a785a754a782a7a287a08792a6a596b2a5a295b0938093908395a2a892749270929482908275628061423085b982b932b9)) = box30612_7_gram12_run128 := by decide +kernel

private theorem box30612_7_gram12_run : box30612_7_gram11_left.bind (run row30612Orientation.signs 160 0x82b932b950a995b842a8b298a09886a785a754a782a7a287a08792a6a596b2a5a295b0938093908395a2a892749270929482908275628061423085b982b932b995b886a785a782a742a7a28792a6a596b2a5a2958093908370b276a295a2749294829082708275628061423085b982b932b995b886a785a782a742a7a28792a6a596b2a5a2958093b08376a295a29082756285b982b995b885a782a7a28792a6a596b2a5a295809376a295a290827562806185b982b995b885a782a7a28792a6a596a295806376a2756285b982b995b895a886a785a7a28792a6a596a29576a285b982b995b895a885a7a28792a6a596a29585b982b995b895a885a7a28792a6a596a29585b982b995b895a885a7a28792a6a596a29585b982b995b895a885a792a6a59685b995b895a885a7a287a59681a4a16385b982b986a995b8b398a398) = box30612_7_gram12_run128 :=
  run_from_eq row30612Orientation.signs 32 128 0x82b932b950a995b842a8b298a09886a785a754a782a7a287a08792a6a596b2a5a295b0938093908395a2a892749270929482908275628061423085b982b932b995b886a785a782a742a7a28792a6a596b2a5a2958093908370b276a295a2749294829082708275628061423085b982b932b995b886a785a782a742a7a28792a6a596b2a5a2958093b08376a295a29082756285b982b995b885a782a7a28792a6a596b2a5a295809376a295a290827562806185b982b995b885a782a7a28792a6a596a295806376a2756285b982b995b895a886a785a7a28792a6a596a29576a285b982b995b895a885a7a28792a6a596a29585b982b995b895a885a7a28792a6a596a29585b982b995b895a885a7a28792a6a596a29585b982b995b895a885a792a6a59685b995b895a885a7a287a59681a4a16385b982b986a995b8b398a398 box30612_7_gram12_run0_eq (run_from_eq row30612Orientation.signs 32 96 0x82b932b950a995b842a8b298a09886a785a754a782a7a287a08792a6a596b2a5a295b0938093908395a2a892749270929482908275628061423085b982b932b995b886a785a782a742a7a28792a6a596b2a5a2958093908370b276a295a2749294829082708275628061423085b982b932b995b886a785a782a742a7a28792a6a596b2a5a2958093b08376a295a29082756285b982b995b885a782a7a28792a6a596b2a5a295809376a295a290827562806185b982b995b885a782a7a28792a6a596a295806376a2756285b982b995b895a886a785a7a28792a6a596a29576a285b982b995b895a885a7a28792a6a596a29585b982b995b895a885a7a28792a6 box30612_7_gram12_run32_eq (run_from_eq row30612Orientation.signs 32 64 0x82b932b950a995b842a8b298a09886a785a754a782a7a287a08792a6a596b2a5a295b0938093908395a2a892749270929482908275628061423085b982b932b995b886a785a782a742a7a28792a6a596b2a5a2958093908370b276a295a2749294829082708275628061423085b982b932b995b886a785a782a742a7a28792a6a596b2a5a2958093b08376a295a29082756285b982b995b885a782a7a28792a6a596b2a5a295809376a295a290827562806185b982b995b885a782a7a28792a6 box30612_7_gram12_run64_eq (run_from_eq row30612Orientation.signs 32 32 0x82b932b950a995b842a8b298a09886a785a754a782a7a287a08792a6a596b2a5a295b0938093908395a2a892749270929482908275628061423085b982b932b995b886a785a782a742a7a28792a6a596b2a5a2958093908370b276a295a2749294829082708275628061423085b982b932b995b886a785a782a742a7a28792a6 box30612_7_gram12_run96_eq (box30612_7_gram12_run128_eq))))

private def box30612_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram12_run128 0 0 8 10 (-135043034648320) false).map Grid.toRows)
private def box30612_7_gram12_left : Option (Grid 12) := box30612_7_gram12_leftRows.map Grid.ofRows
private theorem box30612_7_gram12_left_eq : splitChild? row30612Orientation.signs box30612_7_gram12_run128 0 0 8 10 (-135043034648320) false = box30612_7_gram12_left := by decide +kernel

private def box30612_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram12_run128 0 0 8 10 (-135043034648320) true).map Grid.toRows)
private def box30612_7_gram12_right : Option (Grid 12) := box30612_7_gram12_rightRows.map Grid.ofRows
private theorem box30612_7_gram12_right_eq : splitChild? row30612Orientation.signs box30612_7_gram12_run128 0 0 8 10 (-135043034648320) true = box30612_7_gram12_right := by decide +kernel

private def box30612_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram12_left.bind (run row30612Orientation.signs 9 0x10a4a184a08440b28092b482a84281604230))).map Grid.toRows)
private def box30612_7_gram13_run0 : Option (Grid 12) := box30612_7_gram13_run0Rows.map Grid.ofRows
private theorem box30612_7_gram13_run0_eq : (box30612_7_gram12_left.bind (run row30612Orientation.signs 9 0x10a4a184a08440b28092b482a84281604230)) = box30612_7_gram13_run0 := by decide +kernel

private theorem box30612_7_gram13_run : box30612_7_gram12_left.bind (run row30612Orientation.signs 9 0x10a4a184a08440b28092b482a84281604230) = box30612_7_gram13_run0 :=
  box30612_7_gram13_run0_eq

def box30612_7_gram13 : Tree 12 := .close 9 0x10a4a184a08440b28092b482a84281604230
private theorem box30612_7_gram13_checked : box30612_7_gram13.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box30612_7_gram13_run (by decide +kernel)

private def box30612_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram12_right.bind (run row30612Orientation.signs 11 0x10a4a184a084809340b2b48290828061405181604230))).map Grid.toRows)
private def box30612_7_gram14_run0 : Option (Grid 12) := box30612_7_gram14_run0Rows.map Grid.ofRows
private theorem box30612_7_gram14_run0_eq : (box30612_7_gram12_right.bind (run row30612Orientation.signs 11 0x10a4a184a084809340b2b48290828061405181604230)) = box30612_7_gram14_run0 := by decide +kernel

private theorem box30612_7_gram14_run : box30612_7_gram12_right.bind (run row30612Orientation.signs 11 0x10a4a184a084809340b2b48290828061405181604230) = box30612_7_gram14_run0 :=
  box30612_7_gram14_run0_eq

def box30612_7_gram14 : Tree 12 := .close 11 0x10a4a184a084809340b2b48290828061405181604230
private theorem box30612_7_gram14_checked : box30612_7_gram14.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box30612_7_gram14_run (by decide +kernel)

def box30612_7_gram12 : Tree 12 := .split 160 0x82b932b950a995b842a8b298a09886a785a754a782a7a287a08792a6a596b2a5a295b0938093908395a2a892749270929482908275628061423085b982b932b995b886a785a782a742a7a28792a6a596b2a5a2958093908370b276a295a2749294829082708275628061423085b982b932b995b886a785a782a742a7a28792a6a596b2a5a2958093b08376a295a29082756285b982b995b885a782a7a28792a6a596b2a5a295809376a295a290827562806185b982b995b885a782a7a28792a6a596a295806376a2756285b982b995b895a886a785a7a28792a6a596a29576a285b982b995b895a885a7a28792a6a596a29585b982b995b895a885a7a28792a6a596a29585b982b995b895a885a7a28792a6a596a29585b982b995b895a885a792a6a59685b995b895a885a7a287a59681a4a16385b982b986a995b8b398a398 8 10 (-135043034648320) box30612_7_gram13 box30612_7_gram14
private theorem box30612_7_gram12_checked : box30612_7_gram12.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box30612_7_gram12_run box30612_7_gram12_left_eq box30612_7_gram12_right_eq box30612_7_gram13_checked box30612_7_gram14_checked

private def box30612_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram11_right.bind (run row30612Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30612_7_gram15_run0 : Option (Grid 12) := box30612_7_gram15_run0Rows.map Grid.ofRows
private theorem box30612_7_gram15_run0_eq : (box30612_7_gram11_right.bind (run row30612Orientation.signs 1 0xa098)) = box30612_7_gram15_run0 := by decide +kernel

private theorem box30612_7_gram15_run : box30612_7_gram11_right.bind (run row30612Orientation.signs 1 0xa098) = box30612_7_gram15_run0 :=
  box30612_7_gram15_run0_eq

def box30612_7_gram15 : Tree 12 := .close 1 0xa098
private theorem box30612_7_gram15_checked : box30612_7_gram15.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box30612_7_gram15_run (by decide +kernel)

def box30612_7_gram11 : Tree 12 := .split 4 0x95a874a885a7a897 8 9 (110422620399966) box30612_7_gram12 box30612_7_gram15
private theorem box30612_7_gram11_checked : box30612_7_gram11.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box30612_7_gram11_run box30612_7_gram11_left_eq box30612_7_gram11_right_eq box30612_7_gram12_checked box30612_7_gram15_checked

def box30612_7_gram1 : Tree 12 := .split 0 0x0 8 9 (83207867686214) box30612_7_gram2 box30612_7_gram11
theorem box30612_7_gram1_checked : box30612_7_gram1.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30612_7_gram1_run box30612_7_gram1_left_eq box30612_7_gram1_right_eq box30612_7_gram2_checked box30612_7_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
