module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27688 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27688_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27688Pattern row27688Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27688_3_start : Option (Grid 12) := box27688_3_startRows.map Grid.ofRows
private theorem box27688_3_start_eq : (some (angleStart row27688Pattern row27688Cuts (204896190859312, 205265626766245))) = box27688_3_start := by decide +kernel

private def box27688_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_start.bind (run row27688Orientation.signs 10 0x8051508376b2805173a8b276438597b450845481))).map Grid.toRows)
private def box27688_3_gram0_run0 : Option (Grid 12) := box27688_3_gram0_run0Rows.map Grid.ofRows
private theorem box27688_3_gram0_run0_eq : (box27688_3_start.bind (run row27688Orientation.signs 10 0x8051508376b2805173a8b276438597b450845481)) = box27688_3_gram0_run0 := by decide +kernel

private theorem box27688_3_gram0_run : box27688_3_start.bind (run row27688Orientation.signs 10 0x8051508376b2805173a8b276438597b450845481) = box27688_3_gram0_run0 :=
  box27688_3_gram0_run0_eq

private def box27688_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram0_run0 0 0 1 7 (-111046945961444) false).map Grid.toRows)
private def box27688_3_gram0_left : Option (Grid 12) := box27688_3_gram0_leftRows.map Grid.ofRows
private theorem box27688_3_gram0_left_eq : splitChild? row27688Orientation.signs box27688_3_gram0_run0 0 0 1 7 (-111046945961444) false = box27688_3_gram0_left := by decide +kernel

private def box27688_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram0_run0 0 0 1 7 (-111046945961444) true).map Grid.toRows)
private def box27688_3_gram0_right : Option (Grid 12) := box27688_3_gram0_rightRows.map Grid.ofRows
private theorem box27688_3_gram0_right_eq : splitChild? row27688Orientation.signs box27688_3_gram0_run0 0 0 1 7 (-111046945961444) true = box27688_3_gram0_right := by decide +kernel

private def box27688_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram0_left.bind (run row27688Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27688_3_gram1_run0 : Option (Grid 12) := box27688_3_gram1_run0Rows.map Grid.ofRows
private theorem box27688_3_gram1_run0_eq : (box27688_3_gram0_left.bind (run row27688Orientation.signs 1 0x7341)) = box27688_3_gram1_run0 := by decide +kernel

private theorem box27688_3_gram1_run : box27688_3_gram0_left.bind (run row27688Orientation.signs 1 0x7341) = box27688_3_gram1_run0 :=
  box27688_3_gram1_run0_eq

private def box27688_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram1_run0 0 0 3 7 (66733146024877) false).map Grid.toRows)
private def box27688_3_gram1_left : Option (Grid 12) := box27688_3_gram1_leftRows.map Grid.ofRows
private theorem box27688_3_gram1_left_eq : splitChild? row27688Orientation.signs box27688_3_gram1_run0 0 0 3 7 (66733146024877) false = box27688_3_gram1_left := by decide +kernel

private def box27688_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram1_run0 0 0 3 7 (66733146024877) true).map Grid.toRows)
private def box27688_3_gram1_right : Option (Grid 12) := box27688_3_gram1_rightRows.map Grid.ofRows
private theorem box27688_3_gram1_right_eq : splitChild? row27688Orientation.signs box27688_3_gram1_run0 0 0 3 7 (66733146024877) true = box27688_3_gram1_right := by decide +kernel

private theorem box27688_3_gram2_run : box27688_3_gram1_left.bind (run row27688Orientation.signs 0 0x0) = box27688_3_gram1_left :=
  run_from_zero row27688Orientation.signs 0 box27688_3_gram1_left

private def box27688_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram1_left 0 0 1 7 (-156258198424724) false).map Grid.toRows)
private def box27688_3_gram2_left : Option (Grid 12) := box27688_3_gram2_leftRows.map Grid.ofRows
private theorem box27688_3_gram2_left_eq : splitChild? row27688Orientation.signs box27688_3_gram1_left 0 0 1 7 (-156258198424724) false = box27688_3_gram2_left := by decide +kernel

private def box27688_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram1_left 0 0 1 7 (-156258198424724) true).map Grid.toRows)
private def box27688_3_gram2_right : Option (Grid 12) := box27688_3_gram2_rightRows.map Grid.ofRows
private theorem box27688_3_gram2_right_eq : splitChild? row27688Orientation.signs box27688_3_gram1_left 0 0 1 7 (-156258198424724) true = box27688_3_gram2_right := by decide +kernel

private def box27688_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram2_left.bind (run row27688Orientation.signs 8 0x321021a7a287a1877194917382713271))).map Grid.toRows)
private def box27688_3_gram3_run0 : Option (Grid 12) := box27688_3_gram3_run0Rows.map Grid.ofRows
private theorem box27688_3_gram3_run0_eq : (box27688_3_gram2_left.bind (run row27688Orientation.signs 8 0x321021a7a287a1877194917382713271)) = box27688_3_gram3_run0 := by decide +kernel

private theorem box27688_3_gram3_run : box27688_3_gram2_left.bind (run row27688Orientation.signs 8 0x321021a7a287a1877194917382713271) = box27688_3_gram3_run0 :=
  box27688_3_gram3_run0_eq

def box27688_3_gram3 : Tree 12 := .close 8 0x321021a7a287a1877194917382713271
private theorem box27688_3_gram3_checked : box27688_3_gram3.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box27688_3_gram3_run (by decide +kernel)

private theorem box27688_3_gram4_run : box27688_3_gram2_right.bind (run row27688Orientation.signs 0 0x0) = box27688_3_gram2_right :=
  run_from_zero row27688Orientation.signs 0 box27688_3_gram2_right

private def box27688_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram2_right 0 0 3 7 (41780705590759) false).map Grid.toRows)
private def box27688_3_gram4_left : Option (Grid 12) := box27688_3_gram4_leftRows.map Grid.ofRows
private theorem box27688_3_gram4_left_eq : splitChild? row27688Orientation.signs box27688_3_gram2_right 0 0 3 7 (41780705590759) false = box27688_3_gram4_left := by decide +kernel

private def box27688_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram2_right 0 0 3 7 (41780705590759) true).map Grid.toRows)
private def box27688_3_gram4_right : Option (Grid 12) := box27688_3_gram4_rightRows.map Grid.ofRows
private theorem box27688_3_gram4_right_eq : splitChild? row27688Orientation.signs box27688_3_gram2_right 0 0 3 7 (41780705590759) true = box27688_3_gram4_right := by decide +kernel

private def box27688_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram4_left.bind (run row27688Orientation.signs 5 0x2173321021733210a387))).map Grid.toRows)
private def box27688_3_gram5_run0 : Option (Grid 12) := box27688_3_gram5_run0Rows.map Grid.ofRows
private theorem box27688_3_gram5_run0_eq : (box27688_3_gram4_left.bind (run row27688Orientation.signs 5 0x2173321021733210a387)) = box27688_3_gram5_run0 := by decide +kernel

private theorem box27688_3_gram5_run : box27688_3_gram4_left.bind (run row27688Orientation.signs 5 0x2173321021733210a387) = box27688_3_gram5_run0 :=
  box27688_3_gram5_run0_eq

private def box27688_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram5_run0 0 0 1 7 (-133652572193084) false).map Grid.toRows)
private def box27688_3_gram5_left : Option (Grid 12) := box27688_3_gram5_leftRows.map Grid.ofRows
private theorem box27688_3_gram5_left_eq : splitChild? row27688Orientation.signs box27688_3_gram5_run0 0 0 1 7 (-133652572193084) false = box27688_3_gram5_left := by decide +kernel

private def box27688_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram5_run0 0 0 1 7 (-133652572193084) true).map Grid.toRows)
private def box27688_3_gram5_right : Option (Grid 12) := box27688_3_gram5_rightRows.map Grid.ofRows
private theorem box27688_3_gram5_right_eq : splitChild? row27688Orientation.signs box27688_3_gram5_run0 0 0 1 7 (-133652572193084) true = box27688_3_gram5_right := by decide +kernel

private def box27688_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram5_left.bind (run row27688Orientation.signs 32 0xb174b7a3b321a321b49021a7b497b397b27632a5b1a5b0739073a172b062a352a1526052b13297402130321052b652a3b193b573b273907321303210b397974021303210a287a18791745083917321738073b0728271327170313210))).map Grid.toRows)
private def box27688_3_gram6_run0 : Option (Grid 12) := box27688_3_gram6_run0Rows.map Grid.ofRows
private theorem box27688_3_gram6_run0_eq : (box27688_3_gram5_left.bind (run row27688Orientation.signs 32 0xb174b7a3b321a321b49021a7b497b397b27632a5b1a5b0739073a172b062a352a1526052b13297402130321052b652a3b193b573b273907321303210b397974021303210a287a18791745083917321738073b0728271327170313210)) = box27688_3_gram6_run0 := by decide +kernel

private def box27688_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram6_run0.bind (run row27688Orientation.signs 14 0xb174b7a3b321a321b49021a7b497b397b27632a5b1a5b0739073a172))).map Grid.toRows)
private def box27688_3_gram6_run32 : Option (Grid 12) := box27688_3_gram6_run32Rows.map Grid.ofRows
private theorem box27688_3_gram6_run32_eq : (box27688_3_gram6_run0.bind (run row27688Orientation.signs 14 0xb174b7a3b321a321b49021a7b497b397b27632a5b1a5b0739073a172)) = box27688_3_gram6_run32 := by decide +kernel

private theorem box27688_3_gram6_run : box27688_3_gram5_left.bind (run row27688Orientation.signs 46 0xb174b7a3b321a321b49021a7b497b397b27632a5b1a5b0739073a172b062a352a1526052b13297402130321052b652a3b193b573b273907321303210b397974021303210a287a18791745083917321738073b0728271327170313210) = box27688_3_gram6_run32 :=
  run_from_eq row27688Orientation.signs 32 14 0xb174b7a3b321a321b49021a7b497b397b27632a5b1a5b0739073a172b062a352a1526052b13297402130321052b652a3b193b573b273907321303210b397974021303210a287a18791745083917321738073b0728271327170313210 box27688_3_gram6_run0_eq (box27688_3_gram6_run32_eq)

def box27688_3_gram6 : Tree 12 := .close 46 0xb174b7a3b321a321b49021a7b497b397b27632a5b1a5b0739073a172b062a352a1526052b13297402130321052b652a3b193b573b273907321303210b397974021303210a287a18791745083917321738073b0728271327170313210
private theorem box27688_3_gram6_checked : box27688_3_gram6.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box27688_3_gram6_run (by decide +kernel)

private def box27688_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram5_right.bind (run row27688Orientation.signs 7 0xb39797404031a187437175417031))).map Grid.toRows)
private def box27688_3_gram7_run0 : Option (Grid 12) := box27688_3_gram7_run0Rows.map Grid.ofRows
private theorem box27688_3_gram7_run0_eq : (box27688_3_gram5_right.bind (run row27688Orientation.signs 7 0xb39797404031a187437175417031)) = box27688_3_gram7_run0 := by decide +kernel

private theorem box27688_3_gram7_run : box27688_3_gram5_right.bind (run row27688Orientation.signs 7 0xb39797404031a187437175417031) = box27688_3_gram7_run0 :=
  box27688_3_gram7_run0_eq

private def box27688_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram7_run0 0 0 3 7 (29304485373700) false).map Grid.toRows)
private def box27688_3_gram7_left : Option (Grid 12) := box27688_3_gram7_leftRows.map Grid.ofRows
private theorem box27688_3_gram7_left_eq : splitChild? row27688Orientation.signs box27688_3_gram7_run0 0 0 3 7 (29304485373700) false = box27688_3_gram7_left := by decide +kernel

private def box27688_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram7_run0 0 0 3 7 (29304485373700) true).map Grid.toRows)
private def box27688_3_gram7_right : Option (Grid 12) := box27688_3_gram7_rightRows.map Grid.ofRows
private theorem box27688_3_gram7_right_eq : splitChild? row27688Orientation.signs box27688_3_gram7_run0 0 0 3 7 (29304485373700) true = box27688_3_gram7_right := by decide +kernel

private def box27688_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram7_left.bind (run row27688Orientation.signs 26 0xa15221b052b6b1a5b265b573b2735273b173b073b753b39752b6b1a5b37575a3b573b273a17332709740b397a387b09390737031))).map Grid.toRows)
private def box27688_3_gram8_run0 : Option (Grid 12) := box27688_3_gram8_run0Rows.map Grid.ofRows
private theorem box27688_3_gram8_run0_eq : (box27688_3_gram7_left.bind (run row27688Orientation.signs 26 0xa15221b052b6b1a5b265b573b2735273b173b073b753b39752b6b1a5b37575a3b573b273a17332709740b397a387b09390737031)) = box27688_3_gram8_run0 := by decide +kernel

private theorem box27688_3_gram8_run : box27688_3_gram7_left.bind (run row27688Orientation.signs 26 0xa15221b052b6b1a5b265b573b2735273b173b073b753b39752b6b1a5b37575a3b573b273a17332709740b397a387b09390737031) = box27688_3_gram8_run0 :=
  box27688_3_gram8_run0_eq

def box27688_3_gram8 : Tree 12 := .close 26 0xa15221b052b6b1a5b265b573b2735273b173b073b753b39752b6b1a5b37575a3b573b273a17332709740b397a387b09390737031
private theorem box27688_3_gram8_checked : box27688_3_gram8.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box27688_3_gram8_run (by decide +kernel)

private def box27688_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram7_right.bind (run row27688Orientation.signs 14 0xb973b75373a8b397b375a375b5a375a3b573974053a7a38775317031))).map Grid.toRows)
private def box27688_3_gram9_run0 : Option (Grid 12) := box27688_3_gram9_run0Rows.map Grid.ofRows
private theorem box27688_3_gram9_run0_eq : (box27688_3_gram7_right.bind (run row27688Orientation.signs 14 0xb973b75373a8b397b375a375b5a375a3b573974053a7a38775317031)) = box27688_3_gram9_run0 := by decide +kernel

private theorem box27688_3_gram9_run : box27688_3_gram7_right.bind (run row27688Orientation.signs 14 0xb973b75373a8b397b375a375b5a375a3b573974053a7a38775317031) = box27688_3_gram9_run0 :=
  box27688_3_gram9_run0_eq

def box27688_3_gram9 : Tree 12 := .close 14 0xb973b75373a8b397b375a375b5a375a3b573974053a7a38775317031
private theorem box27688_3_gram9_checked : box27688_3_gram9.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box27688_3_gram9_run (by decide +kernel)

def box27688_3_gram7 : Tree 12 := .split 7 0xb39797404031a187437175417031 3 7 (29304485373700) box27688_3_gram8 box27688_3_gram9
private theorem box27688_3_gram7_checked : box27688_3_gram7.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box27688_3_gram7_run box27688_3_gram7_left_eq box27688_3_gram7_right_eq box27688_3_gram8_checked box27688_3_gram9_checked

def box27688_3_gram5 : Tree 12 := .split 5 0x2173321021733210a387 1 7 (-133652572193084) box27688_3_gram6 box27688_3_gram7
private theorem box27688_3_gram5_checked : box27688_3_gram5.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box27688_3_gram5_run box27688_3_gram5_left_eq box27688_3_gram5_right_eq box27688_3_gram6_checked box27688_3_gram7_checked

private def box27688_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram4_right.bind (run row27688Orientation.signs 4 0x53a7a38775837531))).map Grid.toRows)
private def box27688_3_gram10_run0 : Option (Grid 12) := box27688_3_gram10_run0Rows.map Grid.ofRows
private theorem box27688_3_gram10_run0_eq : (box27688_3_gram4_right.bind (run row27688Orientation.signs 4 0x53a7a38775837531)) = box27688_3_gram10_run0 := by decide +kernel

private theorem box27688_3_gram10_run : box27688_3_gram4_right.bind (run row27688Orientation.signs 4 0x53a7a38775837531) = box27688_3_gram10_run0 :=
  box27688_3_gram10_run0_eq

def box27688_3_gram10 : Tree 12 := .close 4 0x53a7a38775837531
private theorem box27688_3_gram10_checked : box27688_3_gram10.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box27688_3_gram10_run (by decide +kernel)

def box27688_3_gram4 : Tree 12 := .split 0 0x0 3 7 (41780705590759) box27688_3_gram5 box27688_3_gram10
private theorem box27688_3_gram4_checked : box27688_3_gram4.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box27688_3_gram4_run box27688_3_gram4_left_eq box27688_3_gram4_right_eq box27688_3_gram5_checked box27688_3_gram10_checked

def box27688_3_gram2 : Tree 12 := .split 0 0x0 1 7 (-156258198424724) box27688_3_gram3 box27688_3_gram4
private theorem box27688_3_gram2_checked : box27688_3_gram2.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27688_3_gram2_run box27688_3_gram2_left_eq box27688_3_gram2_right_eq box27688_3_gram3_checked box27688_3_gram4_checked

private def box27688_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram1_right.bind (run row27688Orientation.signs 5 0x73207310708332717031))).map Grid.toRows)
private def box27688_3_gram11_run0 : Option (Grid 12) := box27688_3_gram11_run0Rows.map Grid.ofRows
private theorem box27688_3_gram11_run0_eq : (box27688_3_gram1_right.bind (run row27688Orientation.signs 5 0x73207310708332717031)) = box27688_3_gram11_run0 := by decide +kernel

private theorem box27688_3_gram11_run : box27688_3_gram1_right.bind (run row27688Orientation.signs 5 0x73207310708332717031) = box27688_3_gram11_run0 :=
  box27688_3_gram11_run0_eq

def box27688_3_gram11 : Tree 12 := .close 5 0x73207310708332717031
private theorem box27688_3_gram11_checked : box27688_3_gram11.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box27688_3_gram11_run (by decide +kernel)

def box27688_3_gram1 : Tree 12 := .split 1 0x7341 3 7 (66733146024877) box27688_3_gram2 box27688_3_gram11
private theorem box27688_3_gram1_checked : box27688_3_gram1.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27688_3_gram1_run box27688_3_gram1_left_eq box27688_3_gram1_right_eq box27688_3_gram2_checked box27688_3_gram11_checked

private def box27688_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram0_right.bind (run row27688Orientation.signs 2 0xa1877541))).map Grid.toRows)
private def box27688_3_gram12_run0 : Option (Grid 12) := box27688_3_gram12_run0Rows.map Grid.ofRows
private theorem box27688_3_gram12_run0_eq : (box27688_3_gram0_right.bind (run row27688Orientation.signs 2 0xa1877541)) = box27688_3_gram12_run0 := by decide +kernel

private theorem box27688_3_gram12_run : box27688_3_gram0_right.bind (run row27688Orientation.signs 2 0xa1877541) = box27688_3_gram12_run0 :=
  box27688_3_gram12_run0_eq

private def box27688_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram12_run0 0 0 3 7 (95205771870564) false).map Grid.toRows)
private def box27688_3_gram12_left : Option (Grid 12) := box27688_3_gram12_leftRows.map Grid.ofRows
private theorem box27688_3_gram12_left_eq : splitChild? row27688Orientation.signs box27688_3_gram12_run0 0 0 3 7 (95205771870564) false = box27688_3_gram12_left := by decide +kernel

private def box27688_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram12_run0 0 0 3 7 (95205771870564) true).map Grid.toRows)
private def box27688_3_gram12_right : Option (Grid 12) := box27688_3_gram12_rightRows.map Grid.ofRows
private theorem box27688_3_gram12_right_eq : splitChild? row27688Orientation.signs box27688_3_gram12_run0 0 0 3 7 (95205771870564) true = box27688_3_gram12_right := by decide +kernel

private theorem box27688_3_gram13_run : box27688_3_gram12_left.bind (run row27688Orientation.signs 0 0x0) = box27688_3_gram12_left :=
  run_from_zero row27688Orientation.signs 0 box27688_3_gram12_left

private def box27688_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram12_left 0 0 1 7 (-63937605559043) false).map Grid.toRows)
private def box27688_3_gram13_left : Option (Grid 12) := box27688_3_gram13_leftRows.map Grid.ofRows
private theorem box27688_3_gram13_left_eq : splitChild? row27688Orientation.signs box27688_3_gram12_left 0 0 1 7 (-63937605559043) false = box27688_3_gram13_left := by decide +kernel

private def box27688_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram12_left 0 0 1 7 (-63937605559043) true).map Grid.toRows)
private def box27688_3_gram13_right : Option (Grid 12) := box27688_3_gram13_rightRows.map Grid.ofRows
private theorem box27688_3_gram13_right_eq : splitChild? row27688Orientation.signs box27688_3_gram12_left 0 0 1 7 (-63937605559043) true = box27688_3_gram13_right := by decide +kernel

private theorem box27688_3_gram14_run : box27688_3_gram13_left.bind (run row27688Orientation.signs 0 0x0) = box27688_3_gram13_left :=
  run_from_zero row27688Orientation.signs 0 box27688_3_gram13_left

private def box27688_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram13_left 0 0 3 7 (56017018513603) false).map Grid.toRows)
private def box27688_3_gram14_left : Option (Grid 12) := box27688_3_gram14_leftRows.map Grid.ofRows
private theorem box27688_3_gram14_left_eq : splitChild? row27688Orientation.signs box27688_3_gram13_left 0 0 3 7 (56017018513603) false = box27688_3_gram14_left := by decide +kernel

private def box27688_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram13_left 0 0 3 7 (56017018513603) true).map Grid.toRows)
private def box27688_3_gram14_right : Option (Grid 12) := box27688_3_gram14_rightRows.map Grid.ofRows
private theorem box27688_3_gram14_right_eq : splitChild? row27688Orientation.signs box27688_3_gram13_left 0 0 3 7 (56017018513603) true = box27688_3_gram14_right := by decide +kernel

private theorem box27688_3_gram15_run : box27688_3_gram14_left.bind (run row27688Orientation.signs 0 0x0) = box27688_3_gram14_left :=
  run_from_zero row27688Orientation.signs 0 box27688_3_gram14_left

private def box27688_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram14_left 0 0 1 7 (-87492275760244) false).map Grid.toRows)
private def box27688_3_gram15_left : Option (Grid 12) := box27688_3_gram15_leftRows.map Grid.ofRows
private theorem box27688_3_gram15_left_eq : splitChild? row27688Orientation.signs box27688_3_gram14_left 0 0 1 7 (-87492275760244) false = box27688_3_gram15_left := by decide +kernel

private def box27688_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram14_left 0 0 1 7 (-87492275760244) true).map Grid.toRows)
private def box27688_3_gram15_right : Option (Grid 12) := box27688_3_gram15_rightRows.map Grid.ofRows
private theorem box27688_3_gram15_right_eq : splitChild? row27688Orientation.signs box27688_3_gram14_left 0 0 1 7 (-87492275760244) true = box27688_3_gram15_right := by decide +kernel

private def box27688_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram15_left.bind (run row27688Orientation.signs 1 0xa187))).map Grid.toRows)
private def box27688_3_gram16_run0 : Option (Grid 12) := box27688_3_gram16_run0Rows.map Grid.ofRows
private theorem box27688_3_gram16_run0_eq : (box27688_3_gram15_left.bind (run row27688Orientation.signs 1 0xa187)) = box27688_3_gram16_run0 := by decide +kernel

private theorem box27688_3_gram16_run : box27688_3_gram15_left.bind (run row27688Orientation.signs 1 0xa187) = box27688_3_gram16_run0 :=
  box27688_3_gram16_run0_eq

private def box27688_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram16_run0 0 0 3 7 (36422641835122) false).map Grid.toRows)
private def box27688_3_gram16_left : Option (Grid 12) := box27688_3_gram16_leftRows.map Grid.ofRows
private theorem box27688_3_gram16_left_eq : splitChild? row27688Orientation.signs box27688_3_gram16_run0 0 0 3 7 (36422641835122) false = box27688_3_gram16_left := by decide +kernel

private def box27688_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram16_run0 0 0 3 7 (36422641835122) true).map Grid.toRows)
private def box27688_3_gram16_right : Option (Grid 12) := box27688_3_gram16_rightRows.map Grid.ofRows
private theorem box27688_3_gram16_right_eq : splitChild? row27688Orientation.signs box27688_3_gram16_run0 0 0 3 7 (36422641835122) true = box27688_3_gram16_right := by decide +kernel

private def box27688_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram16_left.bind (run row27688Orientation.signs 4 0xb1a5b57375a3a387))).map Grid.toRows)
private def box27688_3_gram17_run0 : Option (Grid 12) := box27688_3_gram17_run0Rows.map Grid.ofRows
private theorem box27688_3_gram17_run0_eq : (box27688_3_gram16_left.bind (run row27688Orientation.signs 4 0xb1a5b57375a3a387)) = box27688_3_gram17_run0 := by decide +kernel

private theorem box27688_3_gram17_run : box27688_3_gram16_left.bind (run row27688Orientation.signs 4 0xb1a5b57375a3a387) = box27688_3_gram17_run0 :=
  box27688_3_gram17_run0_eq

private def box27688_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram17_run0 0 0 1 7 (-99269610860844) false).map Grid.toRows)
private def box27688_3_gram17_left : Option (Grid 12) := box27688_3_gram17_leftRows.map Grid.ofRows
private theorem box27688_3_gram17_left_eq : splitChild? row27688Orientation.signs box27688_3_gram17_run0 0 0 1 7 (-99269610860844) false = box27688_3_gram17_left := by decide +kernel

private def box27688_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram17_run0 0 0 1 7 (-99269610860844) true).map Grid.toRows)
private def box27688_3_gram17_right : Option (Grid 12) := box27688_3_gram17_rightRows.map Grid.ofRows
private theorem box27688_3_gram17_right_eq : splitChild? row27688Orientation.signs box27688_3_gram17_run0 0 0 1 7 (-99269610860844) true = box27688_3_gram17_right := by decide +kernel

private def box27688_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram17_left.bind (run row27688Orientation.signs 11 0xa15252b6b573b273b397974021734031327043717031))).map Grid.toRows)
private def box27688_3_gram18_run0 : Option (Grid 12) := box27688_3_gram18_run0Rows.map Grid.ofRows
private theorem box27688_3_gram18_run0_eq : (box27688_3_gram17_left.bind (run row27688Orientation.signs 11 0xa15252b6b573b273b397974021734031327043717031)) = box27688_3_gram18_run0 := by decide +kernel

private theorem box27688_3_gram18_run : box27688_3_gram17_left.bind (run row27688Orientation.signs 11 0xa15252b6b573b273b397974021734031327043717031) = box27688_3_gram18_run0 :=
  box27688_3_gram18_run0_eq

def box27688_3_gram18 : Tree 12 := .close 11 0xa15252b6b573b273b397974021734031327043717031
private theorem box27688_3_gram18_checked : box27688_3_gram18.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box27688_3_gram18_run (by decide +kernel)

private def box27688_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram17_right.bind (run row27688Orientation.signs 7 0x974091404031b375758143717031))).map Grid.toRows)
private def box27688_3_gram19_run0 : Option (Grid 12) := box27688_3_gram19_run0Rows.map Grid.ofRows
private theorem box27688_3_gram19_run0_eq : (box27688_3_gram17_right.bind (run row27688Orientation.signs 7 0x974091404031b375758143717031)) = box27688_3_gram19_run0 := by decide +kernel

private theorem box27688_3_gram19_run : box27688_3_gram17_right.bind (run row27688Orientation.signs 7 0x974091404031b375758143717031) = box27688_3_gram19_run0 :=
  box27688_3_gram19_run0_eq

private def box27688_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram19_run0 0 0 3 7 (26625453495882) false).map Grid.toRows)
private def box27688_3_gram19_left : Option (Grid 12) := box27688_3_gram19_leftRows.map Grid.ofRows
private theorem box27688_3_gram19_left_eq : splitChild? row27688Orientation.signs box27688_3_gram19_run0 0 0 3 7 (26625453495882) false = box27688_3_gram19_left := by decide +kernel

private def box27688_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram19_run0 0 0 3 7 (26625453495882) true).map Grid.toRows)
private def box27688_3_gram19_right : Option (Grid 12) := box27688_3_gram19_rightRows.map Grid.ofRows
private theorem box27688_3_gram19_right_eq : splitChild? row27688Orientation.signs box27688_3_gram19_run0 0 0 3 7 (26625453495882) true = box27688_3_gram19_right := by decide +kernel

private def box27688_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram19_left.bind (run row27688Orientation.signs 19 0x71b991b7b1a571a5a175753252b6b273b57132709740b197a187b1a5b173a173914343717031))).map Grid.toRows)
private def box27688_3_gram20_run0 : Option (Grid 12) := box27688_3_gram20_run0Rows.map Grid.ofRows
private theorem box27688_3_gram20_run0_eq : (box27688_3_gram19_left.bind (run row27688Orientation.signs 19 0x71b991b7b1a571a5a175753252b6b273b57132709740b197a187b1a5b173a173914343717031)) = box27688_3_gram20_run0 := by decide +kernel

private theorem box27688_3_gram20_run : box27688_3_gram19_left.bind (run row27688Orientation.signs 19 0x71b991b7b1a571a5a175753252b6b273b57132709740b197a187b1a5b173a173914343717031) = box27688_3_gram20_run0 :=
  box27688_3_gram20_run0_eq

def box27688_3_gram20 : Tree 12 := .close 19 0x71b991b7b1a571a5a175753252b6b273b57132709740b197a187b1a5b173a173914343717031
private theorem box27688_3_gram20_checked : box27688_3_gram20.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box27688_3_gram20_run (by decide +kernel)

private def box27688_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram19_right.bind (run row27688Orientation.signs 13 0x7352537152b675a352a3b573b273a27375813270a38781737031))).map Grid.toRows)
private def box27688_3_gram21_run0 : Option (Grid 12) := box27688_3_gram21_run0Rows.map Grid.ofRows
private theorem box27688_3_gram21_run0_eq : (box27688_3_gram19_right.bind (run row27688Orientation.signs 13 0x7352537152b675a352a3b573b273a27375813270a38781737031)) = box27688_3_gram21_run0 := by decide +kernel

private theorem box27688_3_gram21_run : box27688_3_gram19_right.bind (run row27688Orientation.signs 13 0x7352537152b675a352a3b573b273a27375813270a38781737031) = box27688_3_gram21_run0 :=
  box27688_3_gram21_run0_eq

def box27688_3_gram21 : Tree 12 := .close 13 0x7352537152b675a352a3b573b273a27375813270a38781737031
private theorem box27688_3_gram21_checked : box27688_3_gram21.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box27688_3_gram21_run (by decide +kernel)

def box27688_3_gram19 : Tree 12 := .split 7 0x974091404031b375758143717031 3 7 (26625453495882) box27688_3_gram20 box27688_3_gram21
private theorem box27688_3_gram19_checked : box27688_3_gram19.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box27688_3_gram19_run box27688_3_gram19_left_eq box27688_3_gram19_right_eq box27688_3_gram20_checked box27688_3_gram21_checked

def box27688_3_gram17 : Tree 12 := .split 4 0xb1a5b57375a3a387 1 7 (-99269610860844) box27688_3_gram18 box27688_3_gram19
private theorem box27688_3_gram17_checked : box27688_3_gram17.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box27688_3_gram17_run box27688_3_gram17_left_eq box27688_3_gram17_right_eq box27688_3_gram18_checked box27688_3_gram19_checked

private def box27688_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram16_right.bind (run row27688Orientation.signs 32 0xb562b571b27175415431213043b932b7b397b475b375b175b265b174735475a3b493527354717541534154313270974043b952b6b475b3754375705475a3b573547153715431403143b9b475b375437575a3b57354715371b3a975a3a973b397a3877031))).map Grid.toRows)
private def box27688_3_gram22_run0 : Option (Grid 12) := box27688_3_gram22_run0Rows.map Grid.ofRows
private theorem box27688_3_gram22_run0_eq : (box27688_3_gram16_right.bind (run row27688Orientation.signs 32 0xb562b571b27175415431213043b932b7b397b475b375b175b265b174735475a3b493527354717541534154313270974043b952b6b475b3754375705475a3b573547153715431403143b9b475b375437575a3b57354715371b3a975a3a973b397a3877031)) = box27688_3_gram22_run0 := by decide +kernel

private def box27688_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram22_run0.bind (run row27688Orientation.signs 18 0xb562b571b27175415431213043b932b7b397b475b375b175b265b174735475a3b4935273))).map Grid.toRows)
private def box27688_3_gram22_run32 : Option (Grid 12) := box27688_3_gram22_run32Rows.map Grid.ofRows
private theorem box27688_3_gram22_run32_eq : (box27688_3_gram22_run0.bind (run row27688Orientation.signs 18 0xb562b571b27175415431213043b932b7b397b475b375b175b265b174735475a3b4935273)) = box27688_3_gram22_run32 := by decide +kernel

private theorem box27688_3_gram22_run : box27688_3_gram16_right.bind (run row27688Orientation.signs 50 0xb562b571b27175415431213043b932b7b397b475b375b175b265b174735475a3b493527354717541534154313270974043b952b6b475b3754375705475a3b573547153715431403143b9b475b375437575a3b57354715371b3a975a3a973b397a3877031) = box27688_3_gram22_run32 :=
  run_from_eq row27688Orientation.signs 32 18 0xb562b571b27175415431213043b932b7b397b475b375b175b265b174735475a3b493527354717541534154313270974043b952b6b475b3754375705475a3b573547153715431403143b9b475b375437575a3b57354715371b3a975a3a973b397a3877031 box27688_3_gram22_run0_eq (box27688_3_gram22_run32_eq)

def box27688_3_gram22 : Tree 12 := .close 50 0xb562b571b27175415431213043b932b7b397b475b375b175b265b174735475a3b493527354717541534154313270974043b952b6b475b3754375705475a3b573547153715431403143b9b475b375437575a3b57354715371b3a975a3a973b397a3877031
private theorem box27688_3_gram22_checked : box27688_3_gram22.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box27688_3_gram22_run (by decide +kernel)

def box27688_3_gram16 : Tree 12 := .split 1 0xa187 3 7 (36422641835122) box27688_3_gram17 box27688_3_gram22
private theorem box27688_3_gram16_checked : box27688_3_gram16.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box27688_3_gram16_run box27688_3_gram16_left_eq box27688_3_gram16_right_eq box27688_3_gram17_checked box27688_3_gram22_checked

private def box27688_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram15_right.bind (run row27688Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27688_3_gram23_run0 : Option (Grid 12) := box27688_3_gram23_run0Rows.map Grid.ofRows
private theorem box27688_3_gram23_run0_eq : (box27688_3_gram15_right.bind (run row27688Orientation.signs 1 0x7541)) = box27688_3_gram23_run0 := by decide +kernel

private theorem box27688_3_gram23_run : box27688_3_gram15_right.bind (run row27688Orientation.signs 1 0x7541) = box27688_3_gram23_run0 :=
  box27688_3_gram23_run0_eq

private def box27688_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram23_run0 0 0 3 7 (36422641835122) false).map Grid.toRows)
private def box27688_3_gram23_left : Option (Grid 12) := box27688_3_gram23_leftRows.map Grid.ofRows
private theorem box27688_3_gram23_left_eq : splitChild? row27688Orientation.signs box27688_3_gram23_run0 0 0 3 7 (36422641835122) false = box27688_3_gram23_left := by decide +kernel

private def box27688_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram23_run0 0 0 3 7 (36422641835122) true).map Grid.toRows)
private def box27688_3_gram23_right : Option (Grid 12) := box27688_3_gram23_rightRows.map Grid.ofRows
private theorem box27688_3_gram23_right_eq : splitChild? row27688Orientation.signs box27688_3_gram23_run0 0 0 3 7 (36422641835122) true = box27688_3_gram23_right := by decide +kernel

private def box27688_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram23_left.bind (run row27688Orientation.signs 7 0xb3757581b0a7a087817380737031))).map Grid.toRows)
private def box27688_3_gram24_run0 : Option (Grid 12) := box27688_3_gram24_run0Rows.map Grid.ofRows
private theorem box27688_3_gram24_run0_eq : (box27688_3_gram23_left.bind (run row27688Orientation.signs 7 0xb3757581b0a7a087817380737031)) = box27688_3_gram24_run0 := by decide +kernel

private theorem box27688_3_gram24_run : box27688_3_gram23_left.bind (run row27688Orientation.signs 7 0xb3757581b0a7a087817380737031) = box27688_3_gram24_run0 :=
  box27688_3_gram24_run0_eq

private def box27688_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram24_run0 0 0 1 7 (-75714940659644) false).map Grid.toRows)
private def box27688_3_gram24_left : Option (Grid 12) := box27688_3_gram24_leftRows.map Grid.ofRows
private theorem box27688_3_gram24_left_eq : splitChild? row27688Orientation.signs box27688_3_gram24_run0 0 0 1 7 (-75714940659644) false = box27688_3_gram24_left := by decide +kernel

private def box27688_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram24_run0 0 0 1 7 (-75714940659644) true).map Grid.toRows)
private def box27688_3_gram24_right : Option (Grid 12) := box27688_3_gram24_rightRows.map Grid.ofRows
private theorem box27688_3_gram24_right_eq : splitChild? row27688Orientation.signs box27688_3_gram24_run0 0 0 1 7 (-75714940659644) true = box27688_3_gram24_right := by decide +kernel

private def box27688_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram24_left.bind (run row27688Orientation.signs 26 0xa175753252b6b273b571b394b174b490b072b175b26552b6b573b2735273b173b07340313270a187b375b493b573537143717031))).map Grid.toRows)
private def box27688_3_gram25_run0 : Option (Grid 12) := box27688_3_gram25_run0Rows.map Grid.ofRows
private theorem box27688_3_gram25_run0_eq : (box27688_3_gram24_left.bind (run row27688Orientation.signs 26 0xa175753252b6b273b571b394b174b490b072b175b26552b6b573b2735273b173b07340313270a187b375b493b573537143717031)) = box27688_3_gram25_run0 := by decide +kernel

private theorem box27688_3_gram25_run : box27688_3_gram24_left.bind (run row27688Orientation.signs 26 0xa175753252b6b273b571b394b174b490b072b175b26552b6b573b2735273b173b07340313270a187b375b493b573537143717031) = box27688_3_gram25_run0 :=
  box27688_3_gram25_run0_eq

def box27688_3_gram25 : Tree 12 := .close 26 0xa175753252b6b273b571b394b174b490b072b175b26552b6b573b2735273b173b07340313270a187b375b493b573537143717031
private theorem box27688_3_gram25_checked : box27688_3_gram25.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box27688_3_gram25_run (by decide +kernel)

private def box27688_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram24_right.bind (run row27688Orientation.signs 12 0x71535372753252b6b573b27352733270b375758153717031))).map Grid.toRows)
private def box27688_3_gram26_run0 : Option (Grid 12) := box27688_3_gram26_run0Rows.map Grid.ofRows
private theorem box27688_3_gram26_run0_eq : (box27688_3_gram24_right.bind (run row27688Orientation.signs 12 0x71535372753252b6b573b27352733270b375758153717031)) = box27688_3_gram26_run0 := by decide +kernel

private theorem box27688_3_gram26_run : box27688_3_gram24_right.bind (run row27688Orientation.signs 12 0x71535372753252b6b573b27352733270b375758153717031) = box27688_3_gram26_run0 :=
  box27688_3_gram26_run0_eq

def box27688_3_gram26 : Tree 12 := .close 12 0x71535372753252b6b573b27352733270b375758153717031
private theorem box27688_3_gram26_checked : box27688_3_gram26.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box27688_3_gram26_run (by decide +kernel)

def box27688_3_gram24 : Tree 12 := .split 7 0xb3757581b0a7a087817380737031 1 7 (-75714940659644) box27688_3_gram25 box27688_3_gram26
private theorem box27688_3_gram24_checked : box27688_3_gram24.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram23_left = true :=
  Tree.checkToFrom_split_eq box27688_3_gram24_run box27688_3_gram24_left_eq box27688_3_gram24_right_eq box27688_3_gram25_checked box27688_3_gram26_checked

private def box27688_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram23_right.bind (run row27688Orientation.signs 18 0x32a73275a253537252b675a3b573b27352735371b3a9b37575a3a973b5733270a3877031))).map Grid.toRows)
private def box27688_3_gram27_run0 : Option (Grid 12) := box27688_3_gram27_run0Rows.map Grid.ofRows
private theorem box27688_3_gram27_run0_eq : (box27688_3_gram23_right.bind (run row27688Orientation.signs 18 0x32a73275a253537252b675a3b573b27352735371b3a9b37575a3a973b5733270a3877031)) = box27688_3_gram27_run0 := by decide +kernel

private theorem box27688_3_gram27_run : box27688_3_gram23_right.bind (run row27688Orientation.signs 18 0x32a73275a253537252b675a3b573b27352735371b3a9b37575a3a973b5733270a3877031) = box27688_3_gram27_run0 :=
  box27688_3_gram27_run0_eq

def box27688_3_gram27 : Tree 12 := .close 18 0x32a73275a253537252b675a3b573b27352735371b3a9b37575a3a973b5733270a3877031
private theorem box27688_3_gram27_checked : box27688_3_gram27.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram23_right = true :=
  Tree.checkToFrom_close_eq box27688_3_gram27_run (by decide +kernel)

def box27688_3_gram23 : Tree 12 := .split 1 0x7541 3 7 (36422641835122) box27688_3_gram24 box27688_3_gram27
private theorem box27688_3_gram23_checked : box27688_3_gram23.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box27688_3_gram23_run box27688_3_gram23_left_eq box27688_3_gram23_right_eq box27688_3_gram24_checked box27688_3_gram27_checked

def box27688_3_gram15 : Tree 12 := .split 0 0x0 1 7 (-87492275760244) box27688_3_gram16 box27688_3_gram23
private theorem box27688_3_gram15_checked : box27688_3_gram15.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box27688_3_gram15_run box27688_3_gram15_left_eq box27688_3_gram15_right_eq box27688_3_gram16_checked box27688_3_gram23_checked

private def box27688_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram14_right.bind (run row27688Orientation.signs 21 0x312032b721b7b3a7b27676b5b7a5b1a573857185a175b5a37583b5738573b3a7a3875387738575a3a387))).map Grid.toRows)
private def box27688_3_gram28_run0 : Option (Grid 12) := box27688_3_gram28_run0Rows.map Grid.ofRows
private theorem box27688_3_gram28_run0_eq : (box27688_3_gram14_right.bind (run row27688Orientation.signs 21 0x312032b721b7b3a7b27676b5b7a5b1a573857185a175b5a37583b5738573b3a7a3875387738575a3a387)) = box27688_3_gram28_run0 := by decide +kernel

private theorem box27688_3_gram28_run : box27688_3_gram14_right.bind (run row27688Orientation.signs 21 0x312032b721b7b3a7b27676b5b7a5b1a573857185a175b5a37583b5738573b3a7a3875387738575a3a387) = box27688_3_gram28_run0 :=
  box27688_3_gram28_run0_eq

def box27688_3_gram28 : Tree 12 := .close 21 0x312032b721b7b3a7b27676b5b7a5b1a573857185a175b5a37583b5738573b3a7a3875387738575a3a387
private theorem box27688_3_gram28_checked : box27688_3_gram28.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box27688_3_gram28_run (by decide +kernel)

def box27688_3_gram14 : Tree 12 := .split 0 0x0 3 7 (56017018513603) box27688_3_gram15 box27688_3_gram28
private theorem box27688_3_gram14_checked : box27688_3_gram14.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box27688_3_gram14_run box27688_3_gram14_left_eq box27688_3_gram14_right_eq box27688_3_gram15_checked box27688_3_gram28_checked

private def box27688_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram13_right.bind (run row27688Orientation.signs 32 0x63b943b964b795b6b375617597b4b184b084b0727632b571b49096402130321063b964b764858675b265b184b0845273217376b2b072607276b1b571705150314031b49096402130321043b964b752b6648573858675b3756175b265b184b084b2735273217376b2b072607276b19671b57153717051503140318621b49091402130321043b964b77385b3756175b265b184b084527391732173825376b2b07253714371705150314031b4902130321043b97385b375b26597b4b08452732173b0725371437170515031b49021303210b265b0845273217391438672b07261524031b4902130321043b97385b375b265b08452732173b072537143718271705150314031b49082702130321043b97385b375b265b08452732173b072537143717051803150314031b4902130321043b97385b375b26552732173b073b0725471537143717051503140313270213043b973857185b375b265b083508352735481b87185715371437170515031327052b673857185b3754375b1758175857153717051b5a7738571857581857154717541))).map Grid.toRows)
private def box27688_3_gram29_run0 : Option (Grid 12) := box27688_3_gram29_run0Rows.map Grid.ofRows
private theorem box27688_3_gram29_run0_eq : (box27688_3_gram13_right.bind (run row27688Orientation.signs 32 0x63b943b964b795b6b375617597b4b184b084b0727632b571b49096402130321063b964b764858675b265b184b0845273217376b2b072607276b1b571705150314031b49096402130321043b964b752b6648573858675b3756175b265b184b084b2735273217376b2b072607276b19671b57153717051503140318621b49091402130321043b964b77385b3756175b265b184b084527391732173825376b2b07253714371705150314031b4902130321043b97385b375b26597b4b08452732173b0725371437170515031b49021303210b265b0845273217391438672b07261524031b4902130321043b97385b375b265b08452732173b072537143718271705150314031b49082702130321043b97385b375b265b08452732173b072537143717051803150314031b4902130321043b97385b375b26552732173b073b0725471537143717051503140313270213043b973857185b375b265b083508352735481b87185715371437170515031327052b673857185b3754375b1758175857153717051b5a7738571857581857154717541)) = box27688_3_gram29_run0 := by decide +kernel

private def box27688_3_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram29_run0.bind (run row27688Orientation.signs 32 0x63b943b964b795b6b375617597b4b184b084b0727632b571b49096402130321063b964b764858675b265b184b0845273217376b2b072607276b1b571705150314031b49096402130321043b964b752b6648573858675b3756175b265b184b084b2735273217376b2b072607276b19671b57153717051503140318621b49091402130321043b964b77385b3756175b265b184b084527391732173825376b2b07253714371705150314031b4902130321043b97385b375b26597b4b08452732173b0725371437170515031b49021303210b265b0845273217391438672b07261524031b4902130321043b97385b375b265b08452732173b072537143718271705150314031b49082702130321043b97385b375b265b08452732173b072537143717051803150314031b4902130321043b97385b375b26552732173b073b0725471537143717051503140313270213043b9))).map Grid.toRows)
private def box27688_3_gram29_run32 : Option (Grid 12) := box27688_3_gram29_run32Rows.map Grid.ofRows
private theorem box27688_3_gram29_run32_eq : (box27688_3_gram29_run0.bind (run row27688Orientation.signs 32 0x63b943b964b795b6b375617597b4b184b084b0727632b571b49096402130321063b964b764858675b265b184b0845273217376b2b072607276b1b571705150314031b49096402130321043b964b752b6648573858675b3756175b265b184b084b2735273217376b2b072607276b19671b57153717051503140318621b49091402130321043b964b77385b3756175b265b184b084527391732173825376b2b07253714371705150314031b4902130321043b97385b375b26597b4b08452732173b0725371437170515031b49021303210b265b0845273217391438672b07261524031b4902130321043b97385b375b265b08452732173b072537143718271705150314031b49082702130321043b97385b375b265b08452732173b072537143717051803150314031b4902130321043b97385b375b26552732173b073b0725471537143717051503140313270213043b9)) = box27688_3_gram29_run32 := by decide +kernel

private def box27688_3_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram29_run32.bind (run row27688Orientation.signs 32 0x63b943b964b795b6b375617597b4b184b084b0727632b571b49096402130321063b964b764858675b265b184b0845273217376b2b072607276b1b571705150314031b49096402130321043b964b752b6648573858675b3756175b265b184b084b2735273217376b2b072607276b19671b57153717051503140318621b49091402130321043b964b77385b3756175b265b184b084527391732173825376b2b07253714371705150314031b4902130321043b97385b375b26597b4b08452732173b0725371437170515031b49021303210b265b0845273217391438672b07261524031b4902130321043b97385b375b265b08452732173b072537143718271705150314031b49082702130321043b97385))).map Grid.toRows)
private def box27688_3_gram29_run64 : Option (Grid 12) := box27688_3_gram29_run64Rows.map Grid.ofRows
private theorem box27688_3_gram29_run64_eq : (box27688_3_gram29_run32.bind (run row27688Orientation.signs 32 0x63b943b964b795b6b375617597b4b184b084b0727632b571b49096402130321063b964b764858675b265b184b0845273217376b2b072607276b1b571705150314031b49096402130321043b964b752b6648573858675b3756175b265b184b084b2735273217376b2b072607276b19671b57153717051503140318621b49091402130321043b964b77385b3756175b265b184b084527391732173825376b2b07253714371705150314031b4902130321043b97385b375b26597b4b08452732173b0725371437170515031b49021303210b265b0845273217391438672b07261524031b4902130321043b97385b375b265b08452732173b072537143718271705150314031b49082702130321043b97385)) = box27688_3_gram29_run64 := by decide +kernel

private def box27688_3_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram29_run64.bind (run row27688Orientation.signs 32 0x63b943b964b795b6b375617597b4b184b084b0727632b571b49096402130321063b964b764858675b265b184b0845273217376b2b072607276b1b571705150314031b49096402130321043b964b752b6648573858675b3756175b265b184b084b2735273217376b2b072607276b19671b57153717051503140318621b49091402130321043b964b77385b3756175b265b184b084527391732173825376b2b07253714371705150314031b4902130321043b97385b375b26597b4b08452732173b0725371437170515031b49021303210))).map Grid.toRows)
private def box27688_3_gram29_run96 : Option (Grid 12) := box27688_3_gram29_run96Rows.map Grid.ofRows
private theorem box27688_3_gram29_run96_eq : (box27688_3_gram29_run64.bind (run row27688Orientation.signs 32 0x63b943b964b795b6b375617597b4b184b084b0727632b571b49096402130321063b964b764858675b265b184b0845273217376b2b072607276b1b571705150314031b49096402130321043b964b752b6648573858675b3756175b265b184b084b2735273217376b2b072607276b19671b57153717051503140318621b49091402130321043b964b77385b3756175b265b184b084527391732173825376b2b07253714371705150314031b4902130321043b97385b375b26597b4b08452732173b0725371437170515031b49021303210)) = box27688_3_gram29_run96 := by decide +kernel

private def box27688_3_gram29_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram29_run96.bind (run row27688Orientation.signs 32 0x63b943b964b795b6b375617597b4b184b084b0727632b571b49096402130321063b964b764858675b265b184b0845273217376b2b072607276b1b571705150314031b49096402130321043b964b752b6648573858675b3756175b265b184b084b2735273217376b2b072607276b19671b57153717051503140318621b49091402130321043b964b77385b3756175b265))).map Grid.toRows)
private def box27688_3_gram29_run128 : Option (Grid 12) := box27688_3_gram29_run128Rows.map Grid.ofRows
private theorem box27688_3_gram29_run128_eq : (box27688_3_gram29_run96.bind (run row27688Orientation.signs 32 0x63b943b964b795b6b375617597b4b184b084b0727632b571b49096402130321063b964b764858675b265b184b0845273217376b2b072607276b1b571705150314031b49096402130321043b964b752b6648573858675b3756175b265b184b084b2735273217376b2b072607276b19671b57153717051503140318621b49091402130321043b964b77385b3756175b265)) = box27688_3_gram29_run128 := by decide +kernel

private def box27688_3_gram29_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram29_run128.bind (run row27688Orientation.signs 32 0x63b943b964b795b6b375617597b4b184b084b0727632b571b49096402130321063b964b764858675b265b184b0845273217376b2b072607276b1b571705150314031b49096402130321043b964b752b6))).map Grid.toRows)
private def box27688_3_gram29_run160 : Option (Grid 12) := box27688_3_gram29_run160Rows.map Grid.ofRows
private theorem box27688_3_gram29_run160_eq : (box27688_3_gram29_run128.bind (run row27688Orientation.signs 32 0x63b943b964b795b6b375617597b4b184b084b0727632b571b49096402130321063b964b764858675b265b184b0845273217376b2b072607276b1b571705150314031b49096402130321043b964b752b6)) = box27688_3_gram29_run160 := by decide +kernel

private def box27688_3_gram29_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram29_run160.bind (run row27688Orientation.signs 8 0x63b943b964b795b6b375617597b4b184))).map Grid.toRows)
private def box27688_3_gram29_run192 : Option (Grid 12) := box27688_3_gram29_run192Rows.map Grid.ofRows
private theorem box27688_3_gram29_run192_eq : (box27688_3_gram29_run160.bind (run row27688Orientation.signs 8 0x63b943b964b795b6b375617597b4b184)) = box27688_3_gram29_run192 := by decide +kernel

private theorem box27688_3_gram29_run : box27688_3_gram13_right.bind (run row27688Orientation.signs 200 0x63b943b964b795b6b375617597b4b184b084b0727632b571b49096402130321063b964b764858675b265b184b0845273217376b2b072607276b1b571705150314031b49096402130321043b964b752b6648573858675b3756175b265b184b084b2735273217376b2b072607276b19671b57153717051503140318621b49091402130321043b964b77385b3756175b265b184b084527391732173825376b2b07253714371705150314031b4902130321043b97385b375b26597b4b08452732173b0725371437170515031b49021303210b265b0845273217391438672b07261524031b4902130321043b97385b375b265b08452732173b072537143718271705150314031b49082702130321043b97385b375b265b08452732173b072537143717051803150314031b4902130321043b97385b375b26552732173b073b0725471537143717051503140313270213043b973857185b375b265b083508352735481b87185715371437170515031327052b673857185b3754375b1758175857153717051b5a7738571857581857154717541) = box27688_3_gram29_run192 :=
  run_from_eq row27688Orientation.signs 32 168 0x63b943b964b795b6b375617597b4b184b084b0727632b571b49096402130321063b964b764858675b265b184b0845273217376b2b072607276b1b571705150314031b49096402130321043b964b752b6648573858675b3756175b265b184b084b2735273217376b2b072607276b19671b57153717051503140318621b49091402130321043b964b77385b3756175b265b184b084527391732173825376b2b07253714371705150314031b4902130321043b97385b375b26597b4b08452732173b0725371437170515031b49021303210b265b0845273217391438672b07261524031b4902130321043b97385b375b265b08452732173b072537143718271705150314031b49082702130321043b97385b375b265b08452732173b072537143717051803150314031b4902130321043b97385b375b26552732173b073b0725471537143717051503140313270213043b973857185b375b265b083508352735481b87185715371437170515031327052b673857185b3754375b1758175857153717051b5a7738571857581857154717541 box27688_3_gram29_run0_eq (run_from_eq row27688Orientation.signs 32 136 0x63b943b964b795b6b375617597b4b184b084b0727632b571b49096402130321063b964b764858675b265b184b0845273217376b2b072607276b1b571705150314031b49096402130321043b964b752b6648573858675b3756175b265b184b084b2735273217376b2b072607276b19671b57153717051503140318621b49091402130321043b964b77385b3756175b265b184b084527391732173825376b2b07253714371705150314031b4902130321043b97385b375b26597b4b08452732173b0725371437170515031b49021303210b265b0845273217391438672b07261524031b4902130321043b97385b375b265b08452732173b072537143718271705150314031b49082702130321043b97385b375b265b08452732173b072537143717051803150314031b4902130321043b97385b375b26552732173b073b0725471537143717051503140313270213043b9 box27688_3_gram29_run32_eq (run_from_eq row27688Orientation.signs 32 104 0x63b943b964b795b6b375617597b4b184b084b0727632b571b49096402130321063b964b764858675b265b184b0845273217376b2b072607276b1b571705150314031b49096402130321043b964b752b6648573858675b3756175b265b184b084b2735273217376b2b072607276b19671b57153717051503140318621b49091402130321043b964b77385b3756175b265b184b084527391732173825376b2b07253714371705150314031b4902130321043b97385b375b26597b4b08452732173b0725371437170515031b49021303210b265b0845273217391438672b07261524031b4902130321043b97385b375b265b08452732173b072537143718271705150314031b49082702130321043b97385 box27688_3_gram29_run64_eq (run_from_eq row27688Orientation.signs 32 72 0x63b943b964b795b6b375617597b4b184b084b0727632b571b49096402130321063b964b764858675b265b184b0845273217376b2b072607276b1b571705150314031b49096402130321043b964b752b6648573858675b3756175b265b184b084b2735273217376b2b072607276b19671b57153717051503140318621b49091402130321043b964b77385b3756175b265b184b084527391732173825376b2b07253714371705150314031b4902130321043b97385b375b26597b4b08452732173b0725371437170515031b49021303210 box27688_3_gram29_run96_eq (run_from_eq row27688Orientation.signs 32 40 0x63b943b964b795b6b375617597b4b184b084b0727632b571b49096402130321063b964b764858675b265b184b0845273217376b2b072607276b1b571705150314031b49096402130321043b964b752b6648573858675b3756175b265b184b084b2735273217376b2b072607276b19671b57153717051503140318621b49091402130321043b964b77385b3756175b265 box27688_3_gram29_run128_eq (run_from_eq row27688Orientation.signs 32 8 0x63b943b964b795b6b375617597b4b184b084b0727632b571b49096402130321063b964b764858675b265b184b0845273217376b2b072607276b1b571705150314031b49096402130321043b964b752b6 box27688_3_gram29_run160_eq (box27688_3_gram29_run192_eq))))))

private def box27688_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram29_run192 0 0 3 7 (35529779366474) false).map Grid.toRows)
private def box27688_3_gram29_left : Option (Grid 12) := box27688_3_gram29_leftRows.map Grid.ofRows
private theorem box27688_3_gram29_left_eq : splitChild? row27688Orientation.signs box27688_3_gram29_run192 0 0 3 7 (35529779366474) false = box27688_3_gram29_left := by decide +kernel

private def box27688_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_3_gram29_run192 0 0 3 7 (35529779366474) true).map Grid.toRows)
private def box27688_3_gram29_right : Option (Grid 12) := box27688_3_gram29_rightRows.map Grid.ofRows
private theorem box27688_3_gram29_right_eq : splitChild? row27688Orientation.signs box27688_3_gram29_run192 0 0 3 7 (35529779366474) true = box27688_3_gram29_right := by decide +kernel

private def box27688_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram29_left.bind (run row27688Orientation.signs 9 0x90b660b4b064967363726072763276b17031))).map Grid.toRows)
private def box27688_3_gram30_run0 : Option (Grid 12) := box27688_3_gram30_run0Rows.map Grid.ofRows
private theorem box27688_3_gram30_run0_eq : (box27688_3_gram29_left.bind (run row27688Orientation.signs 9 0x90b660b4b064967363726072763276b17031)) = box27688_3_gram30_run0 := by decide +kernel

private theorem box27688_3_gram30_run : box27688_3_gram29_left.bind (run row27688Orientation.signs 9 0x90b660b4b064967363726072763276b17031) = box27688_3_gram30_run0 :=
  box27688_3_gram30_run0_eq

def box27688_3_gram30 : Tree 12 := .close 9 0x90b660b4b064967363726072763276b17031
private theorem box27688_3_gram30_checked : box27688_3_gram30.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box27688_3_gram30_run (by decide +kernel)

private def box27688_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram29_right.bind (run row27688Orientation.signs 18 0x90b660b4b084b064649396739753645363726072763276b170314031b490964063103210))).map Grid.toRows)
private def box27688_3_gram31_run0 : Option (Grid 12) := box27688_3_gram31_run0Rows.map Grid.ofRows
private theorem box27688_3_gram31_run0_eq : (box27688_3_gram29_right.bind (run row27688Orientation.signs 18 0x90b660b4b084b064649396739753645363726072763276b170314031b490964063103210)) = box27688_3_gram31_run0 := by decide +kernel

private theorem box27688_3_gram31_run : box27688_3_gram29_right.bind (run row27688Orientation.signs 18 0x90b660b4b084b064649396739753645363726072763276b170314031b490964063103210) = box27688_3_gram31_run0 :=
  box27688_3_gram31_run0_eq

def box27688_3_gram31 : Tree 12 := .close 18 0x90b660b4b084b064649396739753645363726072763276b170314031b490964063103210
private theorem box27688_3_gram31_checked : box27688_3_gram31.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box27688_3_gram31_run (by decide +kernel)

def box27688_3_gram29 : Tree 12 := .split 200 0x63b943b964b795b6b375617597b4b184b084b0727632b571b49096402130321063b964b764858675b265b184b0845273217376b2b072607276b1b571705150314031b49096402130321043b964b752b6648573858675b3756175b265b184b084b2735273217376b2b072607276b19671b57153717051503140318621b49091402130321043b964b77385b3756175b265b184b084527391732173825376b2b07253714371705150314031b4902130321043b97385b375b26597b4b08452732173b0725371437170515031b49021303210b265b0845273217391438672b07261524031b4902130321043b97385b375b265b08452732173b072537143718271705150314031b49082702130321043b97385b375b265b08452732173b072537143717051803150314031b4902130321043b97385b375b26552732173b073b0725471537143717051503140313270213043b973857185b375b265b083508352735481b87185715371437170515031327052b673857185b3754375b1758175857153717051b5a7738571857581857154717541 3 7 (35529779366474) box27688_3_gram30 box27688_3_gram31
private theorem box27688_3_gram29_checked : box27688_3_gram29.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box27688_3_gram29_run box27688_3_gram29_left_eq box27688_3_gram29_right_eq box27688_3_gram30_checked box27688_3_gram31_checked

def box27688_3_gram13 : Tree 12 := .split 0 0x0 1 7 (-63937605559043) box27688_3_gram14 box27688_3_gram29
private theorem box27688_3_gram13_checked : box27688_3_gram13.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box27688_3_gram13_run box27688_3_gram13_left_eq box27688_3_gram13_right_eq box27688_3_gram14_checked box27688_3_gram29_checked

private def box27688_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_3_gram12_right.bind (run row27688Orientation.signs 10 0x731071a881a7a18771a5a1757154705475837083))).map Grid.toRows)
private def box27688_3_gram32_run0 : Option (Grid 12) := box27688_3_gram32_run0Rows.map Grid.ofRows
private theorem box27688_3_gram32_run0_eq : (box27688_3_gram12_right.bind (run row27688Orientation.signs 10 0x731071a881a7a18771a5a1757154705475837083)) = box27688_3_gram32_run0 := by decide +kernel

private theorem box27688_3_gram32_run : box27688_3_gram12_right.bind (run row27688Orientation.signs 10 0x731071a881a7a18771a5a1757154705475837083) = box27688_3_gram32_run0 :=
  box27688_3_gram32_run0_eq

def box27688_3_gram32 : Tree 12 := .close 10 0x731071a881a7a18771a5a1757154705475837083
private theorem box27688_3_gram32_checked : box27688_3_gram32.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box27688_3_gram32_run (by decide +kernel)

def box27688_3_gram12 : Tree 12 := .split 2 0xa1877541 3 7 (95205771870564) box27688_3_gram13 box27688_3_gram32
private theorem box27688_3_gram12_checked : box27688_3_gram12.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27688_3_gram12_run box27688_3_gram12_left_eq box27688_3_gram12_right_eq box27688_3_gram13_checked box27688_3_gram32_checked

def box27688_3_gram0 : Tree 12 := .split 10 0x8051508376b2805173a8b276438597b450845481 1 7 (-111046945961444) box27688_3_gram1 box27688_3_gram12
private theorem box27688_3_gram0_checked : box27688_3_gram0.checkToFrom row27688Orientation.signs (fun _ => false) box27688_3_start = true :=
  Tree.checkToFrom_split_eq box27688_3_gram0_run box27688_3_gram0_left_eq box27688_3_gram0_right_eq box27688_3_gram1_checked box27688_3_gram12_checked

def box27688_3 : CoherenceTree 12 := .box box27688_3_gram0

theorem box27688_3_checked : box27688_3.withAngles row27688Pattern row27688Orientation.signs row27688Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27688Pattern) (s := row27688Orientation.signs) (cuts := row27688Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27688_3_gram0)
    box27688_3_start_eq box27688_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
