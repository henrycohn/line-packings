module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14457 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14457_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14457Pattern row14457Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box14457_10_start : Option (Grid 12) := box14457_10_startRows.map Grid.ofRows
private theorem box14457_10_start_eq : (some (angleStart row14457Pattern row14457Cuts (207482242207841, 207851678114774))) = box14457_10_start := by decide +kernel

private def box14457_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_start.bind (run row14457Orientation.signs 7 0xb097b041b697b19743814081a071))).map Grid.toRows)
private def box14457_10_gram0_run0 : Option (Grid 12) := box14457_10_gram0_run0Rows.map Grid.ofRows
private theorem box14457_10_gram0_run0_eq : (box14457_10_start.bind (run row14457Orientation.signs 7 0xb097b041b697b19743814081a071)) = box14457_10_gram0_run0 := by decide +kernel

private theorem box14457_10_gram0_run : box14457_10_start.bind (run row14457Orientation.signs 7 0xb097b041b697b19743814081a071) = box14457_10_gram0_run0 :=
  box14457_10_gram0_run0_eq

private def box14457_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_10_gram0_run0 0 0 4 7 (-109802709267842) false).map Grid.toRows)
private def box14457_10_gram0_left : Option (Grid 12) := box14457_10_gram0_leftRows.map Grid.ofRows
private theorem box14457_10_gram0_left_eq : splitChild? row14457Orientation.signs box14457_10_gram0_run0 0 0 4 7 (-109802709267842) false = box14457_10_gram0_left := by decide +kernel

private def box14457_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_10_gram0_run0 0 0 4 7 (-109802709267842) true).map Grid.toRows)
private def box14457_10_gram0_right : Option (Grid 12) := box14457_10_gram0_rightRows.map Grid.ofRows
private theorem box14457_10_gram0_right_eq : splitChild? row14457Orientation.signs box14457_10_gram0_run0 0 0 4 7 (-109802709267842) true = box14457_10_gram0_right := by decide +kernel

private def box14457_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram0_left.bind (run row14457Orientation.signs 7 0xb840804384904310649740818490))).map Grid.toRows)
private def box14457_10_gram1_run0 : Option (Grid 12) := box14457_10_gram1_run0Rows.map Grid.ofRows
private theorem box14457_10_gram1_run0_eq : (box14457_10_gram0_left.bind (run row14457Orientation.signs 7 0xb840804384904310649740818490)) = box14457_10_gram1_run0 := by decide +kernel

private theorem box14457_10_gram1_run : box14457_10_gram0_left.bind (run row14457Orientation.signs 7 0xb840804384904310649740818490) = box14457_10_gram1_run0 :=
  box14457_10_gram1_run0_eq

private def box14457_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_10_gram1_run0 0 0 3 4 (83455281519238) false).map Grid.toRows)
private def box14457_10_gram1_left : Option (Grid 12) := box14457_10_gram1_leftRows.map Grid.ofRows
private theorem box14457_10_gram1_left_eq : splitChild? row14457Orientation.signs box14457_10_gram1_run0 0 0 3 4 (83455281519238) false = box14457_10_gram1_left := by decide +kernel

private def box14457_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_10_gram1_run0 0 0 3 4 (83455281519238) true).map Grid.toRows)
private def box14457_10_gram1_right : Option (Grid 12) := box14457_10_gram1_rightRows.map Grid.ofRows
private theorem box14457_10_gram1_right_eq : splitChild? row14457Orientation.signs box14457_10_gram1_run0 0 0 3 4 (83455281519238) true = box14457_10_gram1_right := by decide +kernel

private def box14457_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram1_left.bind (run row14457Orientation.signs 28 0x6493748360324381408184903260421021306098b097819386439143904380436032438140813260a8b76094ba7464938193748391438043))).map Grid.toRows)
private def box14457_10_gram2_run0 : Option (Grid 12) := box14457_10_gram2_run0Rows.map Grid.ofRows
private theorem box14457_10_gram2_run0_eq : (box14457_10_gram1_left.bind (run row14457Orientation.signs 28 0x6493748360324381408184903260421021306098b097819386439143904380436032438140813260a8b76094ba7464938193748391438043)) = box14457_10_gram2_run0 := by decide +kernel

private theorem box14457_10_gram2_run : box14457_10_gram1_left.bind (run row14457Orientation.signs 28 0x6493748360324381408184903260421021306098b097819386439143904380436032438140813260a8b76094ba7464938193748391438043) = box14457_10_gram2_run0 :=
  box14457_10_gram2_run0_eq

private def box14457_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_10_gram2_run0 0 0 4 7 (-134181510491914) false).map Grid.toRows)
private def box14457_10_gram2_left : Option (Grid 12) := box14457_10_gram2_leftRows.map Grid.ofRows
private theorem box14457_10_gram2_left_eq : splitChild? row14457Orientation.signs box14457_10_gram2_run0 0 0 4 7 (-134181510491914) false = box14457_10_gram2_left := by decide +kernel

private def box14457_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_10_gram2_run0 0 0 4 7 (-134181510491914) true).map Grid.toRows)
private def box14457_10_gram2_right : Option (Grid 12) := box14457_10_gram2_rightRows.map Grid.ofRows
private theorem box14457_10_gram2_right_eq : splitChild? row14457Orientation.signs box14457_10_gram2_run0 0 0 4 7 (-134181510491914) true = box14457_10_gram2_right := by decide +kernel

private def box14457_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram2_left.bind (run row14457Orientation.signs 32 0x42a6a896a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130a3b7b3a742a6a896a3b4b3a4a184a084a971a8713240a2304210a3b7b3a742a6a896a3b4b3a4a184a084a971a871a2302130b3a7a896a3b4a184a084a971a871a896a184a971a871a184a871b840a8966094a1848643a971a871b041a9b7b3a7b1a76497a3b4ba74))).map Grid.toRows)
private def box14457_10_gram3_run0 : Option (Grid 12) := box14457_10_gram3_run0Rows.map Grid.ofRows
private theorem box14457_10_gram3_run0_eq : (box14457_10_gram2_left.bind (run row14457Orientation.signs 32 0x42a6a896a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130a3b7b3a742a6a896a3b4b3a4a184a084a971a8713240a2304210a3b7b3a742a6a896a3b4b3a4a184a084a971a871a2302130b3a7a896a3b4a184a084a971a871a896a184a971a871a184a871b840a8966094a1848643a971a871b041a9b7b3a7b1a76497a3b4ba74)) = box14457_10_gram3_run0 := by decide +kernel

private def box14457_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram3_run0.bind (run row14457Orientation.signs 32 0x42a6a896a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130a3b7b3a742a6a896a3b4b3a4a184a084a971a8713240a2304210a3b7b3a742a6a896a3b4b3a4a184))).map Grid.toRows)
private def box14457_10_gram3_run32 : Option (Grid 12) := box14457_10_gram3_run32Rows.map Grid.ofRows
private theorem box14457_10_gram3_run32_eq : (box14457_10_gram3_run0.bind (run row14457Orientation.signs 32 0x42a6a896a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130a3b7b3a742a6a896a3b4b3a4a184a084a971a8713240a2304210a3b7b3a742a6a896a3b4b3a4a184)) = box14457_10_gram3_run32 := by decide +kernel

private def box14457_10_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram3_run32.bind (run row14457Orientation.signs 32 0x42a6a896a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240))).map Grid.toRows)
private def box14457_10_gram3_run64 : Option (Grid 12) := box14457_10_gram3_run64Rows.map Grid.ofRows
private theorem box14457_10_gram3_run64_eq : (box14457_10_gram3_run32.bind (run row14457Orientation.signs 32 0x42a6a896a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240)) = box14457_10_gram3_run64 := by decide +kernel

private def box14457_10_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram3_run64.bind (run row14457Orientation.signs 4 0x42a6a896a084a971))).map Grid.toRows)
private def box14457_10_gram3_run96 : Option (Grid 12) := box14457_10_gram3_run96Rows.map Grid.ofRows
private theorem box14457_10_gram3_run96_eq : (box14457_10_gram3_run64.bind (run row14457Orientation.signs 4 0x42a6a896a084a971)) = box14457_10_gram3_run96 := by decide +kernel

private theorem box14457_10_gram3_run : box14457_10_gram2_left.bind (run row14457Orientation.signs 100 0x42a6a896a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130a3b7b3a742a6a896a3b4b3a4a184a084a971a8713240a2304210a3b7b3a742a6a896a3b4b3a4a184a084a971a871a2302130b3a7a896a3b4a184a084a971a871a896a184a971a871a184a871b840a8966094a1848643a971a871b041a9b7b3a7b1a76497a3b4ba74) = box14457_10_gram3_run96 :=
  run_from_eq row14457Orientation.signs 32 68 0x42a6a896a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130a3b7b3a742a6a896a3b4b3a4a184a084a971a8713240a2304210a3b7b3a742a6a896a3b4b3a4a184a084a971a871a2302130b3a7a896a3b4a184a084a971a871a896a184a971a871a184a871b840a8966094a1848643a971a871b041a9b7b3a7b1a76497a3b4ba74 box14457_10_gram3_run0_eq (run_from_eq row14457Orientation.signs 32 36 0x42a6a896a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130a3b7b3a742a6a896a3b4b3a4a184a084a971a8713240a2304210a3b7b3a742a6a896a3b4b3a4a184 box14457_10_gram3_run32_eq (run_from_eq row14457Orientation.signs 32 4 0x42a6a896a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240 box14457_10_gram3_run64_eq (box14457_10_gram3_run96_eq)))

private def box14457_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_10_gram3_run96 0 0 4 7 (-146370911103950) false).map Grid.toRows)
private def box14457_10_gram3_left : Option (Grid 12) := box14457_10_gram3_leftRows.map Grid.ofRows
private theorem box14457_10_gram3_left_eq : splitChild? row14457Orientation.signs box14457_10_gram3_run96 0 0 4 7 (-146370911103950) false = box14457_10_gram3_left := by decide +kernel

private def box14457_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_10_gram3_run96 0 0 4 7 (-146370911103950) true).map Grid.toRows)
private def box14457_10_gram3_right : Option (Grid 12) := box14457_10_gram3_rightRows.map Grid.ofRows
private theorem box14457_10_gram3_right_eq : splitChild? row14457Orientation.signs box14457_10_gram3_run96 0 0 4 7 (-146370911103950) true = box14457_10_gram3_right := by decide +kernel

private def box14457_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram3_left.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_10_gram4_run0 : Option (Grid 12) := box14457_10_gram4_run0Rows.map Grid.ofRows
private theorem box14457_10_gram4_run0_eq : (box14457_10_gram3_left.bind (run row14457Orientation.signs 1 0x7043)) = box14457_10_gram4_run0 := by decide +kernel

private theorem box14457_10_gram4_run : box14457_10_gram3_left.bind (run row14457Orientation.signs 1 0x7043) = box14457_10_gram4_run0 :=
  box14457_10_gram4_run0_eq

def box14457_10_gram4 : Tree 12 := .close 1 0x7043
private theorem box14457_10_gram4_checked : box14457_10_gram4.checkToFrom row14457Orientation.signs (fun _ => false) box14457_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box14457_10_gram4_run (by decide +kernel)

private def box14457_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram3_right.bind (run row14457Orientation.signs 32 0x312021b992b632b6b285b3a4b1a4a184b632a8b0b940b840824032404210a3b742a6a896b285a0b4b3a4b062a971b8408240a23021304210a9b7a3b7b1a792a642a6b285a3b4b6a4b3a4a184a084ba74a874b07482403240a23021304210))).map Grid.toRows)
private def box14457_10_gram5_run0 : Option (Grid 12) := box14457_10_gram5_run0Rows.map Grid.ofRows
private theorem box14457_10_gram5_run0_eq : (box14457_10_gram3_right.bind (run row14457Orientation.signs 32 0x312021b992b632b6b285b3a4b1a4a184b632a8b0b940b840824032404210a3b742a6a896b285a0b4b3a4b062a971b8408240a23021304210a9b7a3b7b1a792a642a6b285a3b4b6a4b3a4a184a084ba74a874b07482403240a23021304210)) = box14457_10_gram5_run0 := by decide +kernel

private def box14457_10_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram5_run0.bind (run row14457Orientation.signs 15 0x312021b992b632b6b285b3a4b1a4a184b632a8b0b940b840824032404210))).map Grid.toRows)
private def box14457_10_gram5_run32 : Option (Grid 12) := box14457_10_gram5_run32Rows.map Grid.ofRows
private theorem box14457_10_gram5_run32_eq : (box14457_10_gram5_run0.bind (run row14457Orientation.signs 15 0x312021b992b632b6b285b3a4b1a4a184b632a8b0b940b840824032404210)) = box14457_10_gram5_run32 := by decide +kernel

private theorem box14457_10_gram5_run : box14457_10_gram3_right.bind (run row14457Orientation.signs 47 0x312021b992b632b6b285b3a4b1a4a184b632a8b0b940b840824032404210a3b742a6a896b285a0b4b3a4b062a971b8408240a23021304210a9b7a3b7b1a792a642a6b285a3b4b6a4b3a4a184a084ba74a874b07482403240a23021304210) = box14457_10_gram5_run32 :=
  run_from_eq row14457Orientation.signs 32 15 0x312021b992b632b6b285b3a4b1a4a184b632a8b0b940b840824032404210a3b742a6a896b285a0b4b3a4b062a971b8408240a23021304210a9b7a3b7b1a792a642a6b285a3b4b6a4b3a4a184a084ba74a874b07482403240a23021304210 box14457_10_gram5_run0_eq (box14457_10_gram5_run32_eq)

def box14457_10_gram5 : Tree 12 := .close 47 0x312021b992b632b6b285b3a4b1a4a184b632a8b0b940b840824032404210a3b742a6a896b285a0b4b3a4b062a971b8408240a23021304210a9b7a3b7b1a792a642a6b285a3b4b6a4b3a4a184a084ba74a874b07482403240a23021304210
private theorem box14457_10_gram5_checked : box14457_10_gram5.checkToFrom row14457Orientation.signs (fun _ => false) box14457_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box14457_10_gram5_run (by decide +kernel)

def box14457_10_gram3 : Tree 12 := .split 100 0x42a6a896a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130421042a6a896a184a084a971a8713240a2302130a3b7b3a742a6a896a3b4b3a4a184a084a971a8713240a2304210a3b7b3a742a6a896a3b4b3a4a184a084a971a871a2302130b3a7a896a3b4a184a084a971a871a896a184a971a871a184a871b840a8966094a1848643a971a871b041a9b7b3a7b1a76497a3b4ba74 4 7 (-146370911103950) box14457_10_gram4 box14457_10_gram5
private theorem box14457_10_gram3_checked : box14457_10_gram3.checkToFrom row14457Orientation.signs (fun _ => false) box14457_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box14457_10_gram3_run box14457_10_gram3_left_eq box14457_10_gram3_right_eq box14457_10_gram4_checked box14457_10_gram5_checked

private def box14457_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram2_right.bind (run row14457Orientation.signs 1 0xa871))).map Grid.toRows)
private def box14457_10_gram6_run0 : Option (Grid 12) := box14457_10_gram6_run0Rows.map Grid.ofRows
private theorem box14457_10_gram6_run0_eq : (box14457_10_gram2_right.bind (run row14457Orientation.signs 1 0xa871)) = box14457_10_gram6_run0 := by decide +kernel

private theorem box14457_10_gram6_run : box14457_10_gram2_right.bind (run row14457Orientation.signs 1 0xa871) = box14457_10_gram6_run0 :=
  box14457_10_gram6_run0_eq

private def box14457_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_10_gram6_run0 0 0 4 7 (-121992109879878) false).map Grid.toRows)
private def box14457_10_gram6_left : Option (Grid 12) := box14457_10_gram6_leftRows.map Grid.ofRows
private theorem box14457_10_gram6_left_eq : splitChild? row14457Orientation.signs box14457_10_gram6_run0 0 0 4 7 (-121992109879878) false = box14457_10_gram6_left := by decide +kernel

private def box14457_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_10_gram6_run0 0 0 4 7 (-121992109879878) true).map Grid.toRows)
private def box14457_10_gram6_right : Option (Grid 12) := box14457_10_gram6_rightRows.map Grid.ofRows
private theorem box14457_10_gram6_right_eq : splitChild? row14457Orientation.signs box14457_10_gram6_run0 0 0 4 7 (-121992109879878) true = box14457_10_gram6_right := by decide +kernel

private def box14457_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram6_left.bind (run row14457Orientation.signs 24 0xb920b0a792b6b285a0b470b4b0628290b62092b692a6b285824042a6b940b840a230a9b7a3b4b6a4a084ba74a874b074))).map Grid.toRows)
private def box14457_10_gram7_run0 : Option (Grid 12) := box14457_10_gram7_run0Rows.map Grid.ofRows
private theorem box14457_10_gram7_run0_eq : (box14457_10_gram6_left.bind (run row14457Orientation.signs 24 0xb920b0a792b6b285a0b470b4b0628290b62092b692a6b285824042a6b940b840a230a9b7a3b4b6a4a084ba74a874b074)) = box14457_10_gram7_run0 := by decide +kernel

private theorem box14457_10_gram7_run : box14457_10_gram6_left.bind (run row14457Orientation.signs 24 0xb920b0a792b6b285a0b470b4b0628290b62092b692a6b285824042a6b940b840a230a9b7a3b4b6a4a084ba74a874b074) = box14457_10_gram7_run0 :=
  box14457_10_gram7_run0_eq

def box14457_10_gram7 : Tree 12 := .close 24 0xb920b0a792b6b285a0b470b4b0628290b62092b692a6b285824042a6b940b840a230a9b7a3b4b6a4a084ba74a874b074
private theorem box14457_10_gram7_checked : box14457_10_gram7.checkToFrom row14457Orientation.signs (fun _ => false) box14457_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box14457_10_gram7_run (by decide +kernel)

private def box14457_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram6_right.bind (run row14457Orientation.signs 28 0x908595b250b2b092b96292b0b290b62092b692a6b285b9a4a9748240a9b742a64281a260b940a23082b5a0b4b8a4b6a4a384ba74a874b074))).map Grid.toRows)
private def box14457_10_gram8_run0 : Option (Grid 12) := box14457_10_gram8_run0Rows.map Grid.ofRows
private theorem box14457_10_gram8_run0_eq : (box14457_10_gram6_right.bind (run row14457Orientation.signs 28 0x908595b250b2b092b96292b0b290b62092b692a6b285b9a4a9748240a9b742a64281a260b940a23082b5a0b4b8a4b6a4a384ba74a874b074)) = box14457_10_gram8_run0 := by decide +kernel

private theorem box14457_10_gram8_run : box14457_10_gram6_right.bind (run row14457Orientation.signs 28 0x908595b250b2b092b96292b0b290b62092b692a6b285b9a4a9748240a9b742a64281a260b940a23082b5a0b4b8a4b6a4a384ba74a874b074) = box14457_10_gram8_run0 :=
  box14457_10_gram8_run0_eq

def box14457_10_gram8 : Tree 12 := .close 28 0x908595b250b2b092b96292b0b290b62092b692a6b285b9a4a9748240a9b742a64281a260b940a23082b5a0b4b8a4b6a4a384ba74a874b074
private theorem box14457_10_gram8_checked : box14457_10_gram8.checkToFrom row14457Orientation.signs (fun _ => false) box14457_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box14457_10_gram8_run (by decide +kernel)

def box14457_10_gram6 : Tree 12 := .split 1 0xa871 4 7 (-121992109879878) box14457_10_gram7 box14457_10_gram8
private theorem box14457_10_gram6_checked : box14457_10_gram6.checkToFrom row14457Orientation.signs (fun _ => false) box14457_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box14457_10_gram6_run box14457_10_gram6_left_eq box14457_10_gram6_right_eq box14457_10_gram7_checked box14457_10_gram8_checked

def box14457_10_gram2 : Tree 12 := .split 28 0x6493748360324381408184903260421021306098b097819386439143904380436032438140813260a8b76094ba7464938193748391438043 4 7 (-134181510491914) box14457_10_gram3 box14457_10_gram6
private theorem box14457_10_gram2_checked : box14457_10_gram2.checkToFrom row14457Orientation.signs (fun _ => false) box14457_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box14457_10_gram2_run box14457_10_gram2_left_eq box14457_10_gram2_right_eq box14457_10_gram3_checked box14457_10_gram6_checked

private def box14457_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram1_right.bind (run row14457Orientation.signs 32 0x609481939143b043804360324081849032604310609481939143804360324081431081939143804340818490326043108193914380434081431081939143804340818490))).map Grid.toRows)
private def box14457_10_gram9_run0 : Option (Grid 12) := box14457_10_gram9_run0Rows.map Grid.ofRows
private theorem box14457_10_gram9_run0_eq : (box14457_10_gram1_right.bind (run row14457Orientation.signs 32 0x609481939143b043804360324081849032604310609481939143804360324081431081939143804340818490326043108193914380434081431081939143804340818490)) = box14457_10_gram9_run0 := by decide +kernel

private def box14457_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram9_run0.bind (run row14457Orientation.signs 2 0x60948193))).map Grid.toRows)
private def box14457_10_gram9_run32 : Option (Grid 12) := box14457_10_gram9_run32Rows.map Grid.ofRows
private theorem box14457_10_gram9_run32_eq : (box14457_10_gram9_run0.bind (run row14457Orientation.signs 2 0x60948193)) = box14457_10_gram9_run32 := by decide +kernel

private theorem box14457_10_gram9_run : box14457_10_gram1_right.bind (run row14457Orientation.signs 34 0x609481939143b043804360324081849032604310609481939143804360324081431081939143804340818490326043108193914380434081431081939143804340818490) = box14457_10_gram9_run32 :=
  run_from_eq row14457Orientation.signs 32 2 0x609481939143b043804360324081849032604310609481939143804360324081431081939143804340818490326043108193914380434081431081939143804340818490 box14457_10_gram9_run0_eq (box14457_10_gram9_run32_eq)

private def box14457_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_10_gram9_run32 0 0 4 7 (-126965999231400) false).map Grid.toRows)
private def box14457_10_gram9_left : Option (Grid 12) := box14457_10_gram9_leftRows.map Grid.ofRows
private theorem box14457_10_gram9_left_eq : splitChild? row14457Orientation.signs box14457_10_gram9_run32 0 0 4 7 (-126965999231400) false = box14457_10_gram9_left := by decide +kernel

private def box14457_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_10_gram9_run32 0 0 4 7 (-126965999231400) true).map Grid.toRows)
private def box14457_10_gram9_right : Option (Grid 12) := box14457_10_gram9_rightRows.map Grid.ofRows
private theorem box14457_10_gram9_right_eq : splitChild? row14457Orientation.signs box14457_10_gram9_run32 0 0 4 7 (-126965999231400) true = box14457_10_gram9_right := by decide +kernel

private def box14457_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram9_left.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_10_gram10_run0 : Option (Grid 12) := box14457_10_gram10_run0Rows.map Grid.ofRows
private theorem box14457_10_gram10_run0_eq : (box14457_10_gram9_left.bind (run row14457Orientation.signs 1 0x7043)) = box14457_10_gram10_run0 := by decide +kernel

private theorem box14457_10_gram10_run : box14457_10_gram9_left.bind (run row14457Orientation.signs 1 0x7043) = box14457_10_gram10_run0 :=
  box14457_10_gram10_run0_eq

def box14457_10_gram10 : Tree 12 := .close 1 0x7043
private theorem box14457_10_gram10_checked : box14457_10_gram10.checkToFrom row14457Orientation.signs (fun _ => false) box14457_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box14457_10_gram10_run (by decide +kernel)

private def box14457_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram9_right.bind (run row14457Orientation.signs 32 0x42313240423132402130431042a6a0b440813240a230431042a6a0b4a374b0748193914380434081a230431081939143804340814310a0b4a374b07481939143804340814310819391438043408143108193914380434081849043108193914380434081431081939143804340818490431042108193914380434081849021304310a8b7b6a476a4ba74819391438043408184903260b8404310))).map Grid.toRows)
private def box14457_10_gram11_run0 : Option (Grid 12) := box14457_10_gram11_run0Rows.map Grid.ofRows
private theorem box14457_10_gram11_run0_eq : (box14457_10_gram9_right.bind (run row14457Orientation.signs 32 0x42313240423132402130431042a6a0b440813240a230431042a6a0b4a374b0748193914380434081a230431081939143804340814310a0b4a374b07481939143804340814310819391438043408143108193914380434081849043108193914380434081431081939143804340818490431042108193914380434081849021304310a8b7b6a476a4ba74819391438043408184903260b8404310)) = box14457_10_gram11_run0 := by decide +kernel

private def box14457_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram11_run0.bind (run row14457Orientation.signs 32 0x42313240423132402130431042a6a0b440813240a230431042a6a0b4a374b0748193914380434081a230431081939143804340814310a0b4a374b074819391438043408143108193914380434081431081939143804340818490))).map Grid.toRows)
private def box14457_10_gram11_run32 : Option (Grid 12) := box14457_10_gram11_run32Rows.map Grid.ofRows
private theorem box14457_10_gram11_run32_eq : (box14457_10_gram11_run0.bind (run row14457Orientation.signs 32 0x42313240423132402130431042a6a0b440813240a230431042a6a0b4a374b0748193914380434081a230431081939143804340814310a0b4a374b074819391438043408143108193914380434081431081939143804340818490)) = box14457_10_gram11_run32 := by decide +kernel

private def box14457_10_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram11_run32.bind (run row14457Orientation.signs 13 0x42313240423132402130431042a6a0b440813240a230431042a6))).map Grid.toRows)
private def box14457_10_gram11_run64 : Option (Grid 12) := box14457_10_gram11_run64Rows.map Grid.ofRows
private theorem box14457_10_gram11_run64_eq : (box14457_10_gram11_run32.bind (run row14457Orientation.signs 13 0x42313240423132402130431042a6a0b440813240a230431042a6)) = box14457_10_gram11_run64 := by decide +kernel

private theorem box14457_10_gram11_run : box14457_10_gram9_right.bind (run row14457Orientation.signs 77 0x42313240423132402130431042a6a0b440813240a230431042a6a0b4a374b0748193914380434081a230431081939143804340814310a0b4a374b07481939143804340814310819391438043408143108193914380434081849043108193914380434081431081939143804340818490431042108193914380434081849021304310a8b7b6a476a4ba74819391438043408184903260b8404310) = box14457_10_gram11_run64 :=
  run_from_eq row14457Orientation.signs 32 45 0x42313240423132402130431042a6a0b440813240a230431042a6a0b4a374b0748193914380434081a230431081939143804340814310a0b4a374b07481939143804340814310819391438043408143108193914380434081849043108193914380434081431081939143804340818490431042108193914380434081849021304310a8b7b6a476a4ba74819391438043408184903260b8404310 box14457_10_gram11_run0_eq (run_from_eq row14457Orientation.signs 32 13 0x42313240423132402130431042a6a0b440813240a230431042a6a0b4a374b0748193914380434081a230431081939143804340814310a0b4a374b074819391438043408143108193914380434081431081939143804340818490 box14457_10_gram11_run32_eq (box14457_10_gram11_run64_eq))

private def box14457_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_10_gram11_run64 0 0 3 4 (96231323161783) false).map Grid.toRows)
private def box14457_10_gram11_left : Option (Grid 12) := box14457_10_gram11_leftRows.map Grid.ofRows
private theorem box14457_10_gram11_left_eq : splitChild? row14457Orientation.signs box14457_10_gram11_run64 0 0 3 4 (96231323161783) false = box14457_10_gram11_left := by decide +kernel

private def box14457_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_10_gram11_run64 0 0 3 4 (96231323161783) true).map Grid.toRows)
private def box14457_10_gram11_right : Option (Grid 12) := box14457_10_gram11_rightRows.map Grid.ofRows
private theorem box14457_10_gram11_right_eq : splitChild? row14457Orientation.signs box14457_10_gram11_run64 0 0 3 4 (96231323161783) true = box14457_10_gram11_right := by decide +kernel

private def box14457_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram11_left.bind (run row14457Orientation.signs 32 0x4092423192b042b0b290b94021303210219792b6b285b6a47263b092b632643276a1423192b06180b940b84082403240213072b96098619792b692a642a6b285b8a4a184b0747263a843b0439043603276a14081a97142316180b940b84082403240a230213042a6a0b46194a184a874b374a374b0748493819386439143b04390438043423140313240a2302130))).map Grid.toRows)
private def box14457_10_gram12_run0 : Option (Grid 12) := box14457_10_gram12_run0Rows.map Grid.ofRows
private theorem box14457_10_gram12_run0_eq : (box14457_10_gram11_left.bind (run row14457Orientation.signs 32 0x4092423192b042b0b290b94021303210219792b6b285b6a47263b092b632643276a1423192b06180b940b84082403240213072b96098619792b692a642a6b285b8a4a184b0747263a843b0439043603276a14081a97142316180b940b84082403240a230213042a6a0b46194a184a874b374a374b0748493819386439143b04390438043423140313240a2302130)) = box14457_10_gram12_run0 := by decide +kernel

private def box14457_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram12_run0.bind (run row14457Orientation.signs 32 0x4092423192b042b0b290b94021303210219792b6b285b6a47263b092b632643276a1423192b06180b940b84082403240213072b96098619792b692a642a6b285b8a4a184b0747263a843b0439043))).map Grid.toRows)
private def box14457_10_gram12_run32 : Option (Grid 12) := box14457_10_gram12_run32Rows.map Grid.ofRows
private theorem box14457_10_gram12_run32_eq : (box14457_10_gram12_run0.bind (run row14457Orientation.signs 32 0x4092423192b042b0b290b94021303210219792b6b285b6a47263b092b632643276a1423192b06180b940b84082403240213072b96098619792b692a642a6b285b8a4a184b0747263a843b0439043)) = box14457_10_gram12_run32 := by decide +kernel

private def box14457_10_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram12_run32.bind (run row14457Orientation.signs 7 0x4092423192b042b0b290b9402130))).map Grid.toRows)
private def box14457_10_gram12_run64 : Option (Grid 12) := box14457_10_gram12_run64Rows.map Grid.ofRows
private theorem box14457_10_gram12_run64_eq : (box14457_10_gram12_run32.bind (run row14457Orientation.signs 7 0x4092423192b042b0b290b9402130)) = box14457_10_gram12_run64 := by decide +kernel

private theorem box14457_10_gram12_run : box14457_10_gram11_left.bind (run row14457Orientation.signs 71 0x4092423192b042b0b290b94021303210219792b6b285b6a47263b092b632643276a1423192b06180b940b84082403240213072b96098619792b692a642a6b285b8a4a184b0747263a843b0439043603276a14081a97142316180b940b84082403240a230213042a6a0b46194a184a874b374a374b0748493819386439143b04390438043423140313240a2302130) = box14457_10_gram12_run64 :=
  run_from_eq row14457Orientation.signs 32 39 0x4092423192b042b0b290b94021303210219792b6b285b6a47263b092b632643276a1423192b06180b940b84082403240213072b96098619792b692a642a6b285b8a4a184b0747263a843b0439043603276a14081a97142316180b940b84082403240a230213042a6a0b46194a184a874b374a374b0748493819386439143b04390438043423140313240a2302130 box14457_10_gram12_run0_eq (run_from_eq row14457Orientation.signs 32 7 0x4092423192b042b0b290b94021303210219792b6b285b6a47263b092b632643276a1423192b06180b940b84082403240213072b96098619792b692a642a6b285b8a4a184b0747263a843b0439043 box14457_10_gram12_run32_eq (box14457_10_gram12_run64_eq))

def box14457_10_gram12 : Tree 12 := .close 71 0x4092423192b042b0b290b94021303210219792b6b285b6a47263b092b632643276a1423192b06180b940b84082403240213072b96098619792b692a642a6b285b8a4a184b0747263a843b0439043603276a14081a97142316180b940b84082403240a230213042a6a0b46194a184a874b374a374b0748493819386439143b04390438043423140313240a2302130
private theorem box14457_10_gram12_checked : box14457_10_gram12.checkToFrom row14457Orientation.signs (fun _ => false) box14457_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box14457_10_gram12_run (by decide +kernel)

private def box14457_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram11_right.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_10_gram13_run0 : Option (Grid 12) := box14457_10_gram13_run0Rows.map Grid.ofRows
private theorem box14457_10_gram13_run0_eq : (box14457_10_gram11_right.bind (run row14457Orientation.signs 1 0x7043)) = box14457_10_gram13_run0 := by decide +kernel

private theorem box14457_10_gram13_run : box14457_10_gram11_right.bind (run row14457Orientation.signs 1 0x7043) = box14457_10_gram13_run0 :=
  box14457_10_gram13_run0_eq

def box14457_10_gram13 : Tree 12 := .close 1 0x7043
private theorem box14457_10_gram13_checked : box14457_10_gram13.checkToFrom row14457Orientation.signs (fun _ => false) box14457_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box14457_10_gram13_run (by decide +kernel)

def box14457_10_gram11 : Tree 12 := .split 77 0x42313240423132402130431042a6a0b440813240a230431042a6a0b4a374b0748193914380434081a230431081939143804340814310a0b4a374b07481939143804340814310819391438043408143108193914380434081849043108193914380434081431081939143804340818490431042108193914380434081849021304310a8b7b6a476a4ba74819391438043408184903260b8404310 3 4 (96231323161783) box14457_10_gram12 box14457_10_gram13
private theorem box14457_10_gram11_checked : box14457_10_gram11.checkToFrom row14457Orientation.signs (fun _ => false) box14457_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box14457_10_gram11_run box14457_10_gram11_left_eq box14457_10_gram11_right_eq box14457_10_gram12_checked box14457_10_gram13_checked

def box14457_10_gram9 : Tree 12 := .split 34 0x609481939143b043804360324081849032604310609481939143804360324081431081939143804340818490326043108193914380434081431081939143804340818490 4 7 (-126965999231400) box14457_10_gram10 box14457_10_gram11
private theorem box14457_10_gram9_checked : box14457_10_gram9.checkToFrom row14457Orientation.signs (fun _ => false) box14457_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box14457_10_gram9_run box14457_10_gram9_left_eq box14457_10_gram9_right_eq box14457_10_gram10_checked box14457_10_gram11_checked

def box14457_10_gram1 : Tree 12 := .split 7 0xb840804384904310649740818490 3 4 (83455281519238) box14457_10_gram2 box14457_10_gram9
private theorem box14457_10_gram1_checked : box14457_10_gram1.checkToFrom row14457Orientation.signs (fun _ => false) box14457_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box14457_10_gram1_run box14457_10_gram1_left_eq box14457_10_gram1_right_eq box14457_10_gram2_checked box14457_10_gram9_checked

private def box14457_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram0_right.bind (run row14457Orientation.signs 10 0x40818490804360324310a8b7ba7440818490b840))).map Grid.toRows)
private def box14457_10_gram14_run0 : Option (Grid 12) := box14457_10_gram14_run0Rows.map Grid.ofRows
private theorem box14457_10_gram14_run0_eq : (box14457_10_gram0_right.bind (run row14457Orientation.signs 10 0x40818490804360324310a8b7ba7440818490b840)) = box14457_10_gram14_run0 := by decide +kernel

private theorem box14457_10_gram14_run : box14457_10_gram0_right.bind (run row14457Orientation.signs 10 0x40818490804360324310a8b7ba7440818490b840) = box14457_10_gram14_run0 :=
  box14457_10_gram14_run0_eq

private def box14457_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_10_gram14_run0 0 0 3 4 (83455281519238) false).map Grid.toRows)
private def box14457_10_gram14_left : Option (Grid 12) := box14457_10_gram14_leftRows.map Grid.ofRows
private theorem box14457_10_gram14_left_eq : splitChild? row14457Orientation.signs box14457_10_gram14_run0 0 0 3 4 (83455281519238) false = box14457_10_gram14_left := by decide +kernel

private def box14457_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_10_gram14_run0 0 0 3 4 (83455281519238) true).map Grid.toRows)
private def box14457_10_gram14_right : Option (Grid 12) := box14457_10_gram14_rightRows.map Grid.ofRows
private theorem box14457_10_gram14_right_eq : splitChild? row14457Orientation.signs box14457_10_gram14_run0 0 0 3 4 (83455281519238) true = box14457_10_gram14_right := by decide +kernel

private def box14457_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram14_left.bind (run row14457Orientation.signs 32 0x724142b072904290213072b992b6b28572634263b632b8408240324042a6a296b285b6a4b09276a142814081b34192b084908240213092a642a682b5b285b84082403240a230421042a6a3946194a084a874b074649381939143438140818490a2302130a296a1b4b9a4a394a084a974a874b174819391439043804343814081a871849032606098a9b7b1a7ba748193768374838643914390438043))).map Grid.toRows)
private def box14457_10_gram15_run0 : Option (Grid 12) := box14457_10_gram15_run0Rows.map Grid.ofRows
private theorem box14457_10_gram15_run0_eq : (box14457_10_gram14_left.bind (run row14457Orientation.signs 32 0x724142b072904290213072b992b6b28572634263b632b8408240324042a6a296b285b6a4b09276a142814081b34192b084908240213092a642a682b5b285b84082403240a230421042a6a3946194a084a874b074649381939143438140818490a2302130a296a1b4b9a4a394a084a974a874b174819391439043804343814081a871849032606098a9b7b1a7ba748193768374838643914390438043)) = box14457_10_gram15_run0 := by decide +kernel

private def box14457_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram15_run0.bind (run row14457Orientation.signs 32 0x724142b072904290213072b992b6b28572634263b632b8408240324042a6a296b285b6a4b09276a142814081b34192b084908240213092a642a682b5b285b84082403240a230421042a6a3946194a084a874b0746493819391434381))).map Grid.toRows)
private def box14457_10_gram15_run32 : Option (Grid 12) := box14457_10_gram15_run32Rows.map Grid.ofRows
private theorem box14457_10_gram15_run32_eq : (box14457_10_gram15_run0.bind (run row14457Orientation.signs 32 0x724142b072904290213072b992b6b28572634263b632b8408240324042a6a296b285b6a4b09276a142814081b34192b084908240213092a642a682b5b285b84082403240a230421042a6a3946194a084a874b0746493819391434381)) = box14457_10_gram15_run32 := by decide +kernel

private def box14457_10_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram15_run32.bind (run row14457Orientation.signs 14 0x724142b072904290213072b992b6b28572634263b632b84082403240))).map Grid.toRows)
private def box14457_10_gram15_run64 : Option (Grid 12) := box14457_10_gram15_run64Rows.map Grid.ofRows
private theorem box14457_10_gram15_run64_eq : (box14457_10_gram15_run32.bind (run row14457Orientation.signs 14 0x724142b072904290213072b992b6b28572634263b632b84082403240)) = box14457_10_gram15_run64 := by decide +kernel

private theorem box14457_10_gram15_run : box14457_10_gram14_left.bind (run row14457Orientation.signs 78 0x724142b072904290213072b992b6b28572634263b632b8408240324042a6a296b285b6a4b09276a142814081b34192b084908240213092a642a682b5b285b84082403240a230421042a6a3946194a084a874b074649381939143438140818490a2302130a296a1b4b9a4a394a084a974a874b174819391439043804343814081a871849032606098a9b7b1a7ba748193768374838643914390438043) = box14457_10_gram15_run64 :=
  run_from_eq row14457Orientation.signs 32 46 0x724142b072904290213072b992b6b28572634263b632b8408240324042a6a296b285b6a4b09276a142814081b34192b084908240213092a642a682b5b285b84082403240a230421042a6a3946194a084a874b074649381939143438140818490a2302130a296a1b4b9a4a394a084a974a874b174819391439043804343814081a871849032606098a9b7b1a7ba748193768374838643914390438043 box14457_10_gram15_run0_eq (run_from_eq row14457Orientation.signs 32 14 0x724142b072904290213072b992b6b28572634263b632b8408240324042a6a296b285b6a4b09276a142814081b34192b084908240213092a642a682b5b285b84082403240a230421042a6a3946194a084a874b0746493819391434381 box14457_10_gram15_run32_eq (box14457_10_gram15_run64_eq))

def box14457_10_gram15 : Tree 12 := .close 78 0x724142b072904290213072b992b6b28572634263b632b8408240324042a6a296b285b6a4b09276a142814081b34192b084908240213092a642a682b5b285b84082403240a230421042a6a3946194a084a874b074649381939143438140818490a2302130a296a1b4b9a4a394a084a974a874b174819391439043804343814081a871849032606098a9b7b1a7ba748193768374838643914390438043
private theorem box14457_10_gram15_checked : box14457_10_gram15.checkToFrom row14457Orientation.signs (fun _ => false) box14457_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box14457_10_gram15_run (by decide +kernel)

private def box14457_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram14_right.bind (run row14457Orientation.signs 28 0x4081849081939143804343104081849081939143804340818490431080434081849043108193914380434081849043104081819391438043))).map Grid.toRows)
private def box14457_10_gram16_run0 : Option (Grid 12) := box14457_10_gram16_run0Rows.map Grid.ofRows
private theorem box14457_10_gram16_run0_eq : (box14457_10_gram14_right.bind (run row14457Orientation.signs 28 0x4081849081939143804343104081849081939143804340818490431080434081849043108193914380434081849043104081819391438043)) = box14457_10_gram16_run0 := by decide +kernel

private theorem box14457_10_gram16_run : box14457_10_gram14_right.bind (run row14457Orientation.signs 28 0x4081849081939143804343104081849081939143804340818490431080434081849043108193914380434081849043104081819391438043) = box14457_10_gram16_run0 :=
  box14457_10_gram16_run0_eq

private def box14457_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_10_gram16_run0 0 0 4 7 (-83988246803248) false).map Grid.toRows)
private def box14457_10_gram16_left : Option (Grid 12) := box14457_10_gram16_leftRows.map Grid.ofRows
private theorem box14457_10_gram16_left_eq : splitChild? row14457Orientation.signs box14457_10_gram16_run0 0 0 4 7 (-83988246803248) false = box14457_10_gram16_left := by decide +kernel

private def box14457_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_10_gram16_run0 0 0 4 7 (-83988246803248) true).map Grid.toRows)
private def box14457_10_gram16_right : Option (Grid 12) := box14457_10_gram16_rightRows.map Grid.ofRows
private theorem box14457_10_gram16_right_eq : splitChild? row14457Orientation.signs box14457_10_gram16_run0 0 0 4 7 (-83988246803248) true = box14457_10_gram16_right := by decide +kernel

private def box14457_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram16_left.bind (run row14457Orientation.signs 2 0xa9b7ba74))).map Grid.toRows)
private def box14457_10_gram17_run0 : Option (Grid 12) := box14457_10_gram17_run0Rows.map Grid.ofRows
private theorem box14457_10_gram17_run0_eq : (box14457_10_gram16_left.bind (run row14457Orientation.signs 2 0xa9b7ba74)) = box14457_10_gram17_run0 := by decide +kernel

private theorem box14457_10_gram17_run : box14457_10_gram16_left.bind (run row14457Orientation.signs 2 0xa9b7ba74) = box14457_10_gram17_run0 :=
  box14457_10_gram17_run0_eq

private def box14457_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_10_gram17_run0 0 0 4 7 (-96895478035545) false).map Grid.toRows)
private def box14457_10_gram17_left : Option (Grid 12) := box14457_10_gram17_leftRows.map Grid.ofRows
private theorem box14457_10_gram17_left_eq : splitChild? row14457Orientation.signs box14457_10_gram17_run0 0 0 4 7 (-96895478035545) false = box14457_10_gram17_left := by decide +kernel

private def box14457_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_10_gram17_run0 0 0 4 7 (-96895478035545) true).map Grid.toRows)
private def box14457_10_gram17_right : Option (Grid 12) := box14457_10_gram17_rightRows.map Grid.ofRows
private theorem box14457_10_gram17_right_eq : splitChild? row14457Orientation.signs box14457_10_gram17_run0 0 0 4 7 (-96895478035545) true = box14457_10_gram17_right := by decide +kernel

private def box14457_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram17_left.bind (run row14457Orientation.signs 32 0x209440939243904292b042904280324042b992a682b5b2854231b2908290b8403240a2302130421042b992a6a09440813260a230213060b9b9a4b6a4a394a094ba74a974b074649381939143804332604310))).map Grid.toRows)
private def box14457_10_gram18_run0 : Option (Grid 12) := box14457_10_gram18_run0Rows.map Grid.ofRows
private theorem box14457_10_gram18_run0_eq : (box14457_10_gram17_left.bind (run row14457Orientation.signs 32 0x209440939243904292b042904280324042b992a682b5b2854231b2908290b8403240a2302130421042b992a6a09440813260a230213060b9b9a4b6a4a394a094ba74a974b074649381939143804332604310)) = box14457_10_gram18_run0 := by decide +kernel

private def box14457_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram18_run0.bind (run row14457Orientation.signs 9 0x209440939243904292b042904280324042b9))).map Grid.toRows)
private def box14457_10_gram18_run32 : Option (Grid 12) := box14457_10_gram18_run32Rows.map Grid.ofRows
private theorem box14457_10_gram18_run32_eq : (box14457_10_gram18_run0.bind (run row14457Orientation.signs 9 0x209440939243904292b042904280324042b9)) = box14457_10_gram18_run32 := by decide +kernel

private theorem box14457_10_gram18_run : box14457_10_gram17_left.bind (run row14457Orientation.signs 41 0x209440939243904292b042904280324042b992a682b5b2854231b2908290b8403240a2302130421042b992a6a09440813260a230213060b9b9a4b6a4a394a094ba74a974b074649381939143804332604310) = box14457_10_gram18_run32 :=
  run_from_eq row14457Orientation.signs 32 9 0x209440939243904292b042904280324042b992a682b5b2854231b2908290b8403240a2302130421042b992a6a09440813260a230213060b9b9a4b6a4a394a094ba74a974b074649381939143804332604310 box14457_10_gram18_run0_eq (box14457_10_gram18_run32_eq)

def box14457_10_gram18 : Tree 12 := .close 41 0x209440939243904292b042904280324042b992a682b5b2854231b2908290b8403240a2302130421042b992a6a09440813260a230213060b9b9a4b6a4a394a094ba74a974b074649381939143804332604310
private theorem box14457_10_gram18_checked : box14457_10_gram18.checkToFrom row14457Orientation.signs (fun _ => false) box14457_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box14457_10_gram18_run (by decide +kernel)

private def box14457_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram17_right.bind (run row14457Orientation.signs 23 0x409290429231423142b0b290213042103210219792a6b074a2307230213072b9b9a4a394a0947094a97491743260))).map Grid.toRows)
private def box14457_10_gram19_run0 : Option (Grid 12) := box14457_10_gram19_run0Rows.map Grid.ofRows
private theorem box14457_10_gram19_run0_eq : (box14457_10_gram17_right.bind (run row14457Orientation.signs 23 0x409290429231423142b0b290213042103210219792a6b074a2307230213072b9b9a4a394a0947094a97491743260)) = box14457_10_gram19_run0 := by decide +kernel

private theorem box14457_10_gram19_run : box14457_10_gram17_right.bind (run row14457Orientation.signs 23 0x409290429231423142b0b290213042103210219792a6b074a2307230213072b9b9a4a394a0947094a97491743260) = box14457_10_gram19_run0 :=
  box14457_10_gram19_run0_eq

def box14457_10_gram19 : Tree 12 := .close 23 0x409290429231423142b0b290213042103210219792a6b074a2307230213072b9b9a4a394a0947094a97491743260
private theorem box14457_10_gram19_checked : box14457_10_gram19.checkToFrom row14457Orientation.signs (fun _ => false) box14457_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box14457_10_gram19_run (by decide +kernel)

def box14457_10_gram17 : Tree 12 := .split 2 0xa9b7ba74 4 7 (-96895478035545) box14457_10_gram18 box14457_10_gram19
private theorem box14457_10_gram17_checked : box14457_10_gram17.checkToFrom row14457Orientation.signs (fun _ => false) box14457_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box14457_10_gram17_run box14457_10_gram17_left_eq box14457_10_gram17_right_eq box14457_10_gram18_checked box14457_10_gram19_checked

private def box14457_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_10_gram16_right.bind (run row14457Orientation.signs 5 0x84738743874184904310))).map Grid.toRows)
private def box14457_10_gram20_run0 : Option (Grid 12) := box14457_10_gram20_run0Rows.map Grid.ofRows
private theorem box14457_10_gram20_run0_eq : (box14457_10_gram16_right.bind (run row14457Orientation.signs 5 0x84738743874184904310)) = box14457_10_gram20_run0 := by decide +kernel

private theorem box14457_10_gram20_run : box14457_10_gram16_right.bind (run row14457Orientation.signs 5 0x84738743874184904310) = box14457_10_gram20_run0 :=
  box14457_10_gram20_run0_eq

def box14457_10_gram20 : Tree 12 := .close 5 0x84738743874184904310
private theorem box14457_10_gram20_checked : box14457_10_gram20.checkToFrom row14457Orientation.signs (fun _ => false) box14457_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box14457_10_gram20_run (by decide +kernel)

def box14457_10_gram16 : Tree 12 := .split 28 0x4081849081939143804343104081849081939143804340818490431080434081849043108193914380434081849043104081819391438043 4 7 (-83988246803248) box14457_10_gram17 box14457_10_gram20
private theorem box14457_10_gram16_checked : box14457_10_gram16.checkToFrom row14457Orientation.signs (fun _ => false) box14457_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box14457_10_gram16_run box14457_10_gram16_left_eq box14457_10_gram16_right_eq box14457_10_gram17_checked box14457_10_gram20_checked

def box14457_10_gram14 : Tree 12 := .split 10 0x40818490804360324310a8b7ba7440818490b840 3 4 (83455281519238) box14457_10_gram15 box14457_10_gram16
private theorem box14457_10_gram14_checked : box14457_10_gram14.checkToFrom row14457Orientation.signs (fun _ => false) box14457_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box14457_10_gram14_run box14457_10_gram14_left_eq box14457_10_gram14_right_eq box14457_10_gram15_checked box14457_10_gram16_checked

def box14457_10_gram0 : Tree 12 := .split 7 0xb097b041b697b19743814081a071 4 7 (-109802709267842) box14457_10_gram1 box14457_10_gram14
private theorem box14457_10_gram0_checked : box14457_10_gram0.checkToFrom row14457Orientation.signs (fun _ => false) box14457_10_start = true :=
  Tree.checkToFrom_split_eq box14457_10_gram0_run box14457_10_gram0_left_eq box14457_10_gram0_right_eq box14457_10_gram1_checked box14457_10_gram14_checked

def box14457_10 : CoherenceTree 12 := .box box14457_10_gram0

theorem box14457_10_checked : box14457_10.withAngles row14457Pattern row14457Orientation.signs row14457Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14457Pattern) (s := row14457Orientation.signs) (cuts := row14457Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box14457_10_gram0)
    box14457_10_start_eq box14457_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
