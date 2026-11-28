module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30308 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30308_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30308Pattern row30308Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box30308_3_start : Option (Grid 12) := box30308_3_startRows.map Grid.ofRows
private theorem box30308_3_start_eq : (some (angleStart row30308Pattern row30308Cuts (204896190859312, 205265626766245))) = box30308_3_start := by decide +kernel

private def box30308_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_3_start.bind (run row30308Orientation.signs 4 0xb194a27691a46572))).map Grid.toRows)
private def box30308_3_gram0_run0 : Option (Grid 12) := box30308_3_gram0_run0Rows.map Grid.ofRows
private theorem box30308_3_gram0_run0_eq : (box30308_3_start.bind (run row30308Orientation.signs 4 0xb194a27691a46572)) = box30308_3_gram0_run0 := by decide +kernel

private theorem box30308_3_gram0_run : box30308_3_start.bind (run row30308Orientation.signs 4 0xb194a27691a46572) = box30308_3_gram0_run0 :=
  box30308_3_gram0_run0_eq

private def box30308_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_3_gram0_run0 0 0 7 11 (111039001635210) false).map Grid.toRows)
private def box30308_3_gram0_left : Option (Grid 12) := box30308_3_gram0_leftRows.map Grid.ofRows
private theorem box30308_3_gram0_left_eq : splitChild? row30308Orientation.signs box30308_3_gram0_run0 0 0 7 11 (111039001635210) false = box30308_3_gram0_left := by decide +kernel

private def box30308_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_3_gram0_run0 0 0 7 11 (111039001635210) true).map Grid.toRows)
private def box30308_3_gram0_right : Option (Grid 12) := box30308_3_gram0_rightRows.map Grid.ofRows
private theorem box30308_3_gram0_right_eq : splitChild? row30308Orientation.signs box30308_3_gram0_run0 0 0 7 11 (111039001635210) true = box30308_3_gram0_right := by decide +kernel

private def box30308_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_3_gram0_left.bind (run row30308Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30308_3_gram1_run0 : Option (Grid 12) := box30308_3_gram1_run0Rows.map Grid.ofRows
private theorem box30308_3_gram1_run0_eq : (box30308_3_gram0_left.bind (run row30308Orientation.signs 1 0xb276)) = box30308_3_gram1_run0 := by decide +kernel

private theorem box30308_3_gram1_run : box30308_3_gram0_left.bind (run row30308Orientation.signs 1 0xb276) = box30308_3_gram1_run0 :=
  box30308_3_gram1_run0_eq

private def box30308_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_3_gram1_run0 0 0 10 11 (113378073571005) false).map Grid.toRows)
private def box30308_3_gram1_left : Option (Grid 12) := box30308_3_gram1_leftRows.map Grid.ofRows
private theorem box30308_3_gram1_left_eq : splitChild? row30308Orientation.signs box30308_3_gram1_run0 0 0 10 11 (113378073571005) false = box30308_3_gram1_left := by decide +kernel

private def box30308_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_3_gram1_run0 0 0 10 11 (113378073571005) true).map Grid.toRows)
private def box30308_3_gram1_right : Option (Grid 12) := box30308_3_gram1_rightRows.map Grid.ofRows
private theorem box30308_3_gram1_right_eq : splitChild? row30308Orientation.signs box30308_3_gram1_run0 0 0 10 11 (113378073571005) true = box30308_3_gram1_right := by decide +kernel

private def box30308_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_3_gram1_left.bind (run row30308Orientation.signs 3 0xa3b8b4a8b1a8))).map Grid.toRows)
private def box30308_3_gram2_run0 : Option (Grid 12) := box30308_3_gram2_run0Rows.map Grid.ofRows
private theorem box30308_3_gram2_run0_eq : (box30308_3_gram1_left.bind (run row30308Orientation.signs 3 0xa3b8b4a8b1a8)) = box30308_3_gram2_run0 := by decide +kernel

private theorem box30308_3_gram2_run : box30308_3_gram1_left.bind (run row30308Orientation.signs 3 0xa3b8b4a8b1a8) = box30308_3_gram2_run0 :=
  box30308_3_gram2_run0_eq

private def box30308_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_3_gram2_run0 0 0 7 11 (63933633395926) false).map Grid.toRows)
private def box30308_3_gram2_left : Option (Grid 12) := box30308_3_gram2_leftRows.map Grid.ofRows
private theorem box30308_3_gram2_left_eq : splitChild? row30308Orientation.signs box30308_3_gram2_run0 0 0 7 11 (63933633395926) false = box30308_3_gram2_left := by decide +kernel

private def box30308_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_3_gram2_run0 0 0 7 11 (63933633395926) true).map Grid.toRows)
private def box30308_3_gram2_right : Option (Grid 12) := box30308_3_gram2_rightRows.map Grid.ofRows
private theorem box30308_3_gram2_right_eq : splitChild? row30308Orientation.signs box30308_3_gram2_run0 0 0 7 11 (63933633395926) true = box30308_3_gram2_right := by decide +kernel

private def box30308_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_3_gram2_left.bind (run row30308Orientation.signs 12 0x31b2b13221303120321021ba31a9a3b793b7a2b732b7b276))).map Grid.toRows)
private def box30308_3_gram3_run0 : Option (Grid 12) := box30308_3_gram3_run0Rows.map Grid.ofRows
private theorem box30308_3_gram3_run0_eq : (box30308_3_gram2_left.bind (run row30308Orientation.signs 12 0x31b2b13221303120321021ba31a9a3b793b7a2b732b7b276)) = box30308_3_gram3_run0 := by decide +kernel

private theorem box30308_3_gram3_run : box30308_3_gram2_left.bind (run row30308Orientation.signs 12 0x31b2b13221303120321021ba31a9a3b793b7a2b732b7b276) = box30308_3_gram3_run0 :=
  box30308_3_gram3_run0_eq

def box30308_3_gram3 : Tree 12 := .close 12 0x31b2b13221303120321021ba31a9a3b793b7a2b732b7b276
private theorem box30308_3_gram3_checked : box30308_3_gram3.checkToFrom row30308Orientation.signs (fun _ => false) box30308_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box30308_3_gram3_run (by decide +kernel)

private def box30308_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_3_gram2_right.bind (run row30308Orientation.signs 25 0x724174b94276217471b3b4726472425121bab1a931a964b842b7b1a4b194548386ba43ba42b9b4a99276ba9374b996b793b7))).map Grid.toRows)
private def box30308_3_gram4_run0 : Option (Grid 12) := box30308_3_gram4_run0Rows.map Grid.ofRows
private theorem box30308_3_gram4_run0_eq : (box30308_3_gram2_right.bind (run row30308Orientation.signs 25 0x724174b94276217471b3b4726472425121bab1a931a964b842b7b1a4b194548386ba43ba42b9b4a99276ba9374b996b793b7)) = box30308_3_gram4_run0 := by decide +kernel

private theorem box30308_3_gram4_run : box30308_3_gram2_right.bind (run row30308Orientation.signs 25 0x724174b94276217471b3b4726472425121bab1a931a964b842b7b1a4b194548386ba43ba42b9b4a99276ba9374b996b793b7) = box30308_3_gram4_run0 :=
  box30308_3_gram4_run0_eq

def box30308_3_gram4 : Tree 12 := .close 25 0x724174b94276217471b3b4726472425121bab1a931a964b842b7b1a4b194548386ba43ba42b9b4a99276ba9374b996b793b7
private theorem box30308_3_gram4_checked : box30308_3_gram4.checkToFrom row30308Orientation.signs (fun _ => false) box30308_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box30308_3_gram4_run (by decide +kernel)

def box30308_3_gram2 : Tree 12 := .split 3 0xa3b8b4a8b1a8 7 11 (63933633395926) box30308_3_gram3 box30308_3_gram4
private theorem box30308_3_gram2_checked : box30308_3_gram2.checkToFrom row30308Orientation.signs (fun _ => false) box30308_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box30308_3_gram2_run box30308_3_gram2_left_eq box30308_3_gram2_right_eq box30308_3_gram3_checked box30308_3_gram4_checked

private def box30308_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_3_gram1_right.bind (run row30308Orientation.signs 1 0xa2b6))).map Grid.toRows)
private def box30308_3_gram5_run0 : Option (Grid 12) := box30308_3_gram5_run0Rows.map Grid.ofRows
private theorem box30308_3_gram5_run0_eq : (box30308_3_gram1_right.bind (run row30308Orientation.signs 1 0xa2b6)) = box30308_3_gram5_run0 := by decide +kernel

private theorem box30308_3_gram5_run : box30308_3_gram1_right.bind (run row30308Orientation.signs 1 0xa2b6) = box30308_3_gram5_run0 :=
  box30308_3_gram5_run0_eq

private def box30308_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_3_gram5_run0 0 0 7 11 (63933633395926) false).map Grid.toRows)
private def box30308_3_gram5_left : Option (Grid 12) := box30308_3_gram5_leftRows.map Grid.ofRows
private theorem box30308_3_gram5_left_eq : splitChild? row30308Orientation.signs box30308_3_gram5_run0 0 0 7 11 (63933633395926) false = box30308_3_gram5_left := by decide +kernel

private def box30308_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_3_gram5_run0 0 0 7 11 (63933633395926) true).map Grid.toRows)
private def box30308_3_gram5_right : Option (Grid 12) := box30308_3_gram5_rightRows.map Grid.ofRows
private theorem box30308_3_gram5_right_eq : splitChild? row30308Orientation.signs box30308_3_gram5_run0 0 0 7 11 (63933633395926) true = box30308_3_gram5_right := by decide +kernel

private def box30308_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_3_gram5_left.bind (run row30308Orientation.signs 10 0x32707032327070323270927696b793b732b7b276))).map Grid.toRows)
private def box30308_3_gram6_run0 : Option (Grid 12) := box30308_3_gram6_run0Rows.map Grid.ofRows
private theorem box30308_3_gram6_run0_eq : (box30308_3_gram5_left.bind (run row30308Orientation.signs 10 0x32707032327070323270927696b793b732b7b276)) = box30308_3_gram6_run0 := by decide +kernel

private theorem box30308_3_gram6_run : box30308_3_gram5_left.bind (run row30308Orientation.signs 10 0x32707032327070323270927696b793b732b7b276) = box30308_3_gram6_run0 :=
  box30308_3_gram6_run0_eq

private def box30308_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_3_gram6_run0 0 0 10 11 (159321850168625) false).map Grid.toRows)
private def box30308_3_gram6_left : Option (Grid 12) := box30308_3_gram6_leftRows.map Grid.ofRows
private theorem box30308_3_gram6_left_eq : splitChild? row30308Orientation.signs box30308_3_gram6_run0 0 0 10 11 (159321850168625) false = box30308_3_gram6_left := by decide +kernel

private def box30308_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_3_gram6_run0 0 0 10 11 (159321850168625) true).map Grid.toRows)
private def box30308_3_gram6_right : Option (Grid 12) := box30308_3_gram6_rightRows.map Grid.ofRows
private theorem box30308_3_gram6_right_eq : splitChild? row30308Orientation.signs box30308_3_gram6_run0 0 0 10 11 (159321850168625) true = box30308_3_gram6_right := by decide +kernel

private def box30308_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_3_gram6_left.bind (run row30308Orientation.signs 3 0x21bab1a5b5a6))).map Grid.toRows)
private def box30308_3_gram7_run0 : Option (Grid 12) := box30308_3_gram7_run0Rows.map Grid.ofRows
private theorem box30308_3_gram7_run0_eq : (box30308_3_gram6_left.bind (run row30308Orientation.signs 3 0x21bab1a5b5a6)) = box30308_3_gram7_run0 := by decide +kernel

private theorem box30308_3_gram7_run : box30308_3_gram6_left.bind (run row30308Orientation.signs 3 0x21bab1a5b5a6) = box30308_3_gram7_run0 :=
  box30308_3_gram7_run0_eq

private def box30308_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_3_gram7_run0 0 0 7 11 (40380949276284) false).map Grid.toRows)
private def box30308_3_gram7_left : Option (Grid 12) := box30308_3_gram7_leftRows.map Grid.ofRows
private theorem box30308_3_gram7_left_eq : splitChild? row30308Orientation.signs box30308_3_gram7_run0 0 0 7 11 (40380949276284) false = box30308_3_gram7_left := by decide +kernel

private def box30308_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_3_gram7_run0 0 0 7 11 (40380949276284) true).map Grid.toRows)
private def box30308_3_gram7_right : Option (Grid 12) := box30308_3_gram7_rightRows.map Grid.ofRows
private theorem box30308_3_gram7_right_eq : splitChild? row30308Orientation.signs box30308_3_gram7_run0 0 0 7 11 (40380949276284) true = box30308_3_gram7_right := by decide +kernel

private def box30308_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_3_gram7_left.bind (run row30308Orientation.signs 24 0x31b232702130b12031a9b3a8b197b07671b2b0627032603293a1a3912130312031a921a9a3b793b763b792b732b7b276))).map Grid.toRows)
private def box30308_3_gram8_run0 : Option (Grid 12) := box30308_3_gram8_run0Rows.map Grid.ofRows
private theorem box30308_3_gram8_run0_eq : (box30308_3_gram7_left.bind (run row30308Orientation.signs 24 0x31b232702130b12031a9b3a8b197b07671b2b0627032603293a1a3912130312031a921a9a3b793b763b792b732b7b276)) = box30308_3_gram8_run0 := by decide +kernel

private theorem box30308_3_gram8_run : box30308_3_gram7_left.bind (run row30308Orientation.signs 24 0x31b232702130b12031a9b3a8b197b07671b2b0627032603293a1a3912130312031a921a9a3b793b763b792b732b7b276) = box30308_3_gram8_run0 :=
  box30308_3_gram8_run0_eq

def box30308_3_gram8 : Tree 12 := .close 24 0x31b232702130b12031a9b3a8b197b07671b2b0627032603293a1a3912130312031a921a9a3b793b763b792b732b7b276
private theorem box30308_3_gram8_checked : box30308_3_gram8.checkToFrom row30308Orientation.signs (fun _ => false) box30308_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box30308_3_gram8_run (by decide +kernel)

private def box30308_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_3_gram7_right.bind (run row30308Orientation.signs 10 0x917371b231b22130312031a9b3a8a3b793b732b7))).map Grid.toRows)
private def box30308_3_gram9_run0 : Option (Grid 12) := box30308_3_gram9_run0Rows.map Grid.ofRows
private theorem box30308_3_gram9_run0_eq : (box30308_3_gram7_right.bind (run row30308Orientation.signs 10 0x917371b231b22130312031a9b3a8a3b793b732b7)) = box30308_3_gram9_run0 := by decide +kernel

private theorem box30308_3_gram9_run : box30308_3_gram7_right.bind (run row30308Orientation.signs 10 0x917371b231b22130312031a9b3a8a3b793b732b7) = box30308_3_gram9_run0 :=
  box30308_3_gram9_run0_eq

def box30308_3_gram9 : Tree 12 := .close 10 0x917371b231b22130312031a9b3a8a3b793b732b7
private theorem box30308_3_gram9_checked : box30308_3_gram9.checkToFrom row30308Orientation.signs (fun _ => false) box30308_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box30308_3_gram9_run (by decide +kernel)

def box30308_3_gram7 : Tree 12 := .split 3 0x21bab1a5b5a6 7 11 (40380949276284) box30308_3_gram8 box30308_3_gram9
private theorem box30308_3_gram7_checked : box30308_3_gram7.checkToFrom row30308Orientation.signs (fun _ => false) box30308_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box30308_3_gram7_run box30308_3_gram7_left_eq box30308_3_gram7_right_eq box30308_3_gram8_checked box30308_3_gram9_checked

private def box30308_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_3_gram6_right.bind (run row30308Orientation.signs 32 0x53a7b18421b3b1838153a391312031a953a7b18421b3b183815393a1a391312031a953a7b18421b3b183815393a1a391312031a953a7b18421b3815393a1a3913120b18421b38153312031a953a7b18421b3815393a1a391312031a953a7b18421b3815393a1a391312031a953a7b18421b3815393a1a391312031a953a7b18421b3815393a1a391312031a921b3312054b8b5a621b365a293a1312086bab4a9b1a931a921a9a3b7a2b6))).map Grid.toRows)
private def box30308_3_gram10_run0 : Option (Grid 12) := box30308_3_gram10_run0Rows.map Grid.ofRows
private theorem box30308_3_gram10_run0_eq : (box30308_3_gram6_right.bind (run row30308Orientation.signs 32 0x53a7b18421b3b1838153a391312031a953a7b18421b3b183815393a1a391312031a953a7b18421b3b183815393a1a391312031a953a7b18421b3815393a1a3913120b18421b38153312031a953a7b18421b3815393a1a391312031a953a7b18421b3815393a1a391312031a953a7b18421b3815393a1a391312031a953a7b18421b3815393a1a391312031a921b3312054b8b5a621b365a293a1312086bab4a9b1a931a921a9a3b7a2b6)) = box30308_3_gram10_run0 := by decide +kernel

private def box30308_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_3_gram10_run0.bind (run row30308Orientation.signs 32 0x53a7b18421b3b1838153a391312031a953a7b18421b3b183815393a1a391312031a953a7b18421b3b183815393a1a391312031a953a7b18421b3815393a1a3913120b18421b38153312031a953a7b18421b3815393a1a391312031a953a7b18421b3815393a1a3913120))).map Grid.toRows)
private def box30308_3_gram10_run32 : Option (Grid 12) := box30308_3_gram10_run32Rows.map Grid.ofRows
private theorem box30308_3_gram10_run32_eq : (box30308_3_gram10_run0.bind (run row30308Orientation.signs 32 0x53a7b18421b3b1838153a391312031a953a7b18421b3b183815393a1a391312031a953a7b18421b3b183815393a1a391312031a953a7b18421b3815393a1a3913120b18421b38153312031a953a7b18421b3815393a1a391312031a953a7b18421b3815393a1a3913120)) = box30308_3_gram10_run32 := by decide +kernel

private def box30308_3_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_3_gram10_run32.bind (run row30308Orientation.signs 21 0x53a7b18421b3b1838153a391312031a953a7b18421b3b183815393a1a391312031a953a7b18421b3b183))).map Grid.toRows)
private def box30308_3_gram10_run64 : Option (Grid 12) := box30308_3_gram10_run64Rows.map Grid.ofRows
private theorem box30308_3_gram10_run64_eq : (box30308_3_gram10_run32.bind (run row30308Orientation.signs 21 0x53a7b18421b3b1838153a391312031a953a7b18421b3b183815393a1a391312031a953a7b18421b3b183)) = box30308_3_gram10_run64 := by decide +kernel

private theorem box30308_3_gram10_run : box30308_3_gram6_right.bind (run row30308Orientation.signs 85 0x53a7b18421b3b1838153a391312031a953a7b18421b3b183815393a1a391312031a953a7b18421b3b183815393a1a391312031a953a7b18421b3815393a1a3913120b18421b38153312031a953a7b18421b3815393a1a391312031a953a7b18421b3815393a1a391312031a953a7b18421b3815393a1a391312031a953a7b18421b3815393a1a391312031a921b3312054b8b5a621b365a293a1312086bab4a9b1a931a921a9a3b7a2b6) = box30308_3_gram10_run64 :=
  run_from_eq row30308Orientation.signs 32 53 0x53a7b18421b3b1838153a391312031a953a7b18421b3b183815393a1a391312031a953a7b18421b3b183815393a1a391312031a953a7b18421b3815393a1a3913120b18421b38153312031a953a7b18421b3815393a1a391312031a953a7b18421b3815393a1a391312031a953a7b18421b3815393a1a391312031a953a7b18421b3815393a1a391312031a921b3312054b8b5a621b365a293a1312086bab4a9b1a931a921a9a3b7a2b6 box30308_3_gram10_run0_eq (run_from_eq row30308Orientation.signs 32 21 0x53a7b18421b3b1838153a391312031a953a7b18421b3b183815393a1a391312031a953a7b18421b3b183815393a1a391312031a953a7b18421b3815393a1a3913120b18421b38153312031a953a7b18421b3815393a1a391312031a953a7b18421b3815393a1a3913120 box30308_3_gram10_run32_eq (box30308_3_gram10_run64_eq))

private def box30308_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_3_gram10_run64 0 0 7 11 (40380949276284) false).map Grid.toRows)
private def box30308_3_gram10_left : Option (Grid 12) := box30308_3_gram10_leftRows.map Grid.ofRows
private theorem box30308_3_gram10_left_eq : splitChild? row30308Orientation.signs box30308_3_gram10_run64 0 0 7 11 (40380949276284) false = box30308_3_gram10_left := by decide +kernel

private def box30308_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_3_gram10_run64 0 0 7 11 (40380949276284) true).map Grid.toRows)
private def box30308_3_gram10_right : Option (Grid 12) := box30308_3_gram10_rightRows.map Grid.ofRows
private theorem box30308_3_gram10_right_eq : splitChild? row30308Orientation.signs box30308_3_gram10_run64 0 0 7 11 (40380949276284) true = box30308_3_gram10_right := by decide +kernel

private def box30308_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_3_gram10_left.bind (run row30308Orientation.signs 26 0xb482b43242a14391a2914251a931823021303120321042b931a993b792b732b7a2b682b6b27621b3b183815393a1a39180313120))).map Grid.toRows)
private def box30308_3_gram11_run0 : Option (Grid 12) := box30308_3_gram11_run0Rows.map Grid.ofRows
private theorem box30308_3_gram11_run0_eq : (box30308_3_gram10_left.bind (run row30308Orientation.signs 26 0xb482b43242a14391a2914251a931823021303120321042b931a993b792b732b7a2b682b6b27621b3b183815393a1a39180313120)) = box30308_3_gram11_run0 := by decide +kernel

private theorem box30308_3_gram11_run : box30308_3_gram10_left.bind (run row30308Orientation.signs 26 0xb482b43242a14391a2914251a931823021303120321042b931a993b792b732b7a2b682b6b27621b3b183815393a1a39180313120) = box30308_3_gram11_run0 :=
  box30308_3_gram11_run0_eq

def box30308_3_gram11 : Tree 12 := .close 26 0xb482b43242a14391a2914251a931823021303120321042b931a993b792b732b7a2b682b6b27621b3b183815393a1a39180313120
private theorem box30308_3_gram11_checked : box30308_3_gram11.checkToFrom row30308Orientation.signs (fun _ => false) box30308_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box30308_3_gram11_run (by decide +kernel)

private def box30308_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_3_gram10_right.bind (run row30308Orientation.signs 1 0xb397))).map Grid.toRows)
private def box30308_3_gram12_run0 : Option (Grid 12) := box30308_3_gram12_run0Rows.map Grid.ofRows
private theorem box30308_3_gram12_run0_eq : (box30308_3_gram10_right.bind (run row30308Orientation.signs 1 0xb397)) = box30308_3_gram12_run0 := by decide +kernel

private theorem box30308_3_gram12_run : box30308_3_gram10_right.bind (run row30308Orientation.signs 1 0xb397) = box30308_3_gram12_run0 :=
  box30308_3_gram12_run0_eq

def box30308_3_gram12 : Tree 12 := .close 1 0xb397
private theorem box30308_3_gram12_checked : box30308_3_gram12.checkToFrom row30308Orientation.signs (fun _ => false) box30308_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box30308_3_gram12_run (by decide +kernel)

def box30308_3_gram10 : Tree 12 := .split 85 0x53a7b18421b3b1838153a391312031a953a7b18421b3b183815393a1a391312031a953a7b18421b3b183815393a1a391312031a953a7b18421b3815393a1a3913120b18421b38153312031a953a7b18421b3815393a1a391312031a953a7b18421b3815393a1a391312031a953a7b18421b3815393a1a391312031a953a7b18421b3815393a1a391312031a921b3312054b8b5a621b365a293a1312086bab4a9b1a931a921a9a3b7a2b6 7 11 (40380949276284) box30308_3_gram11 box30308_3_gram12
private theorem box30308_3_gram10_checked : box30308_3_gram10.checkToFrom row30308Orientation.signs (fun _ => false) box30308_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box30308_3_gram10_run box30308_3_gram10_left_eq box30308_3_gram10_right_eq box30308_3_gram11_checked box30308_3_gram12_checked

def box30308_3_gram6 : Tree 12 := .split 10 0x32707032327070323270927696b793b732b7b276 10 11 (159321850168625) box30308_3_gram7 box30308_3_gram10
private theorem box30308_3_gram6_checked : box30308_3_gram6.checkToFrom row30308Orientation.signs (fun _ => false) box30308_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box30308_3_gram6_run box30308_3_gram6_left_eq box30308_3_gram6_right_eq box30308_3_gram7_checked box30308_3_gram10_checked

private def box30308_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_3_gram5_right.bind (run row30308Orientation.signs 27 0x913292a1923121303120321021a9a2b632b5b253321031a921a993b7b597927695b3b593b5739573b3a896b7a3b793b7b5a7b2a6ba76))).map Grid.toRows)
private def box30308_3_gram13_run0 : Option (Grid 12) := box30308_3_gram13_run0Rows.map Grid.ofRows
private theorem box30308_3_gram13_run0_eq : (box30308_3_gram5_right.bind (run row30308Orientation.signs 27 0x913292a1923121303120321021a9a2b632b5b253321031a921a993b7b597927695b3b593b5739573b3a896b7a3b793b7b5a7b2a6ba76)) = box30308_3_gram13_run0 := by decide +kernel

private theorem box30308_3_gram13_run : box30308_3_gram5_right.bind (run row30308Orientation.signs 27 0x913292a1923121303120321021a9a2b632b5b253321031a921a993b7b597927695b3b593b5739573b3a896b7a3b793b7b5a7b2a6ba76) = box30308_3_gram13_run0 :=
  box30308_3_gram13_run0_eq

def box30308_3_gram13 : Tree 12 := .close 27 0x913292a1923121303120321021a9a2b632b5b253321031a921a993b7b597927695b3b593b5739573b3a896b7a3b793b7b5a7b2a6ba76
private theorem box30308_3_gram13_checked : box30308_3_gram13.checkToFrom row30308Orientation.signs (fun _ => false) box30308_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box30308_3_gram13_run (by decide +kernel)

def box30308_3_gram5 : Tree 12 := .split 1 0xa2b6 7 11 (63933633395926) box30308_3_gram6 box30308_3_gram13
private theorem box30308_3_gram5_checked : box30308_3_gram5.checkToFrom row30308Orientation.signs (fun _ => false) box30308_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box30308_3_gram5_run box30308_3_gram5_left_eq box30308_3_gram5_right_eq box30308_3_gram6_checked box30308_3_gram13_checked

def box30308_3_gram1 : Tree 12 := .split 1 0xb276 10 11 (113378073571005) box30308_3_gram2 box30308_3_gram5
private theorem box30308_3_gram1_checked : box30308_3_gram1.checkToFrom row30308Orientation.signs (fun _ => false) box30308_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box30308_3_gram1_run box30308_3_gram1_left_eq box30308_3_gram1_right_eq box30308_3_gram2_checked box30308_3_gram5_checked

private def box30308_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_3_gram0_right.bind (run row30308Orientation.signs 1 0xb397))).map Grid.toRows)
private def box30308_3_gram14_run0 : Option (Grid 12) := box30308_3_gram14_run0Rows.map Grid.ofRows
private theorem box30308_3_gram14_run0_eq : (box30308_3_gram0_right.bind (run row30308Orientation.signs 1 0xb397)) = box30308_3_gram14_run0 := by decide +kernel

private theorem box30308_3_gram14_run : box30308_3_gram0_right.bind (run row30308Orientation.signs 1 0xb397) = box30308_3_gram14_run0 :=
  box30308_3_gram14_run0_eq

def box30308_3_gram14 : Tree 12 := .close 1 0xb397
private theorem box30308_3_gram14_checked : box30308_3_gram14.checkToFrom row30308Orientation.signs (fun _ => false) box30308_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box30308_3_gram14_run (by decide +kernel)

def box30308_3_gram0 : Tree 12 := .split 4 0xb194a27691a46572 7 11 (111039001635210) box30308_3_gram1 box30308_3_gram14
private theorem box30308_3_gram0_checked : box30308_3_gram0.checkToFrom row30308Orientation.signs (fun _ => false) box30308_3_start = true :=
  Tree.checkToFrom_split_eq box30308_3_gram0_run box30308_3_gram0_left_eq box30308_3_gram0_right_eq box30308_3_gram1_checked box30308_3_gram14_checked

def box30308_3 : CoherenceTree 12 := .box box30308_3_gram0

theorem box30308_3_checked : box30308_3.withAngles row30308Pattern row30308Orientation.signs row30308Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30308Pattern) (s := row30308Orientation.signs) (cuts := row30308Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box30308_3_gram0)
    box30308_3_start_eq box30308_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
