module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30314 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30314_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30314Pattern row30314Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box30314_8_start : Option (Grid 12) := box30314_8_startRows.map Grid.ofRows
private theorem box30314_8_start_eq : (some (angleStart row30314Pattern row30314Cuts (206743370393976, 207112806300908))) = box30314_8_start := by decide +kernel

private theorem box30314_8_gram0_run : box30314_8_start.bind (run row30314Orientation.signs 0 0x0) = box30314_8_start :=
  run_from_zero row30314Orientation.signs 0 box30314_8_start

private def box30314_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_8_start 0 0 8 9 (113305408813951) false).map Grid.toRows)
private def box30314_8_gram0_left : Option (Grid 12) := box30314_8_gram0_leftRows.map Grid.ofRows
private theorem box30314_8_gram0_left_eq : splitChild? row30314Orientation.signs box30314_8_start 0 0 8 9 (113305408813951) false = box30314_8_gram0_left := by decide +kernel

private def box30314_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_8_start 0 0 8 9 (113305408813951) true).map Grid.toRows)
private def box30314_8_gram0_right : Option (Grid 12) := box30314_8_gram0_rightRows.map Grid.ofRows
private theorem box30314_8_gram0_right_eq : splitChild? row30314Orientation.signs box30314_8_start 0 0 8 9 (113305408813951) true = box30314_8_gram0_right := by decide +kernel

private def box30314_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_8_gram0_left.bind (run row30314Orientation.signs 1 0xb498))).map Grid.toRows)
private def box30314_8_gram1_run0 : Option (Grid 12) := box30314_8_gram1_run0Rows.map Grid.ofRows
private theorem box30314_8_gram1_run0_eq : (box30314_8_gram0_left.bind (run row30314Orientation.signs 1 0xb498)) = box30314_8_gram1_run0 := by decide +kernel

private theorem box30314_8_gram1_run : box30314_8_gram0_left.bind (run row30314Orientation.signs 1 0xb498) = box30314_8_gram1_run0 :=
  box30314_8_gram1_run0_eq

private def box30314_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_8_gram1_run0 0 0 9 10 (115467011413866) false).map Grid.toRows)
private def box30314_8_gram1_left : Option (Grid 12) := box30314_8_gram1_leftRows.map Grid.ofRows
private theorem box30314_8_gram1_left_eq : splitChild? row30314Orientation.signs box30314_8_gram1_run0 0 0 9 10 (115467011413866) false = box30314_8_gram1_left := by decide +kernel

private def box30314_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_8_gram1_run0 0 0 9 10 (115467011413866) true).map Grid.toRows)
private def box30314_8_gram1_right : Option (Grid 12) := box30314_8_gram1_rightRows.map Grid.ofRows
private theorem box30314_8_gram1_right_eq : splitChild? row30314Orientation.signs box30314_8_gram1_run0 0 0 9 10 (115467011413866) true = box30314_8_gram1_right := by decide +kernel

private def box30314_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_8_gram1_left.bind (run row30314Orientation.signs 3 0x75a991a5a295))).map Grid.toRows)
private def box30314_8_gram2_run0 : Option (Grid 12) := box30314_8_gram2_run0Rows.map Grid.ofRows
private theorem box30314_8_gram2_run0_eq : (box30314_8_gram1_left.bind (run row30314Orientation.signs 3 0x75a991a5a295)) = box30314_8_gram2_run0 := by decide +kernel

private theorem box30314_8_gram2_run : box30314_8_gram1_left.bind (run row30314Orientation.signs 3 0x75a991a5a295) = box30314_8_gram2_run0 :=
  box30314_8_gram2_run0_eq

private def box30314_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_8_gram2_run0 0 0 8 9 (67768221606021) false).map Grid.toRows)
private def box30314_8_gram2_left : Option (Grid 12) := box30314_8_gram2_leftRows.map Grid.ofRows
private theorem box30314_8_gram2_left_eq : splitChild? row30314Orientation.signs box30314_8_gram2_run0 0 0 8 9 (67768221606021) false = box30314_8_gram2_left := by decide +kernel

private def box30314_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_8_gram2_run0 0 0 8 9 (67768221606021) true).map Grid.toRows)
private def box30314_8_gram2_right : Option (Grid 12) := box30314_8_gram2_rightRows.map Grid.ofRows
private theorem box30314_8_gram2_right_eq : splitChild? row30314Orientation.signs box30314_8_gram2_run0 0 0 8 9 (67768221606021) true = box30314_8_gram2_right := by decide +kernel

private def box30314_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_8_gram2_left.bind (run row30314Orientation.signs 7 0xb49898b4b49898b4b49898b4b498))).map Grid.toRows)
private def box30314_8_gram3_run0 : Option (Grid 12) := box30314_8_gram3_run0Rows.map Grid.ofRows
private theorem box30314_8_gram3_run0_eq : (box30314_8_gram2_left.bind (run row30314Orientation.signs 7 0xb49898b4b49898b4b49898b4b498)) = box30314_8_gram3_run0 := by decide +kernel

private theorem box30314_8_gram3_run : box30314_8_gram2_left.bind (run row30314Orientation.signs 7 0xb49898b4b49898b4b49898b4b498) = box30314_8_gram3_run0 :=
  box30314_8_gram3_run0_eq

def box30314_8_gram3 : Tree 12 := .close 7 0xb49898b4b49898b4b49898b4b498
private theorem box30314_8_gram3_checked : box30314_8_gram3.checkToFrom row30314Orientation.signs (fun _ => false) box30314_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box30314_8_gram3_run (by decide +kernel)

private def box30314_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_8_gram2_right.bind (run row30314Orientation.signs 4 0x64b886a982958194))).map Grid.toRows)
private def box30314_8_gram4_run0 : Option (Grid 12) := box30314_8_gram4_run0Rows.map Grid.ofRows
private theorem box30314_8_gram4_run0_eq : (box30314_8_gram2_right.bind (run row30314Orientation.signs 4 0x64b886a982958194)) = box30314_8_gram4_run0 := by decide +kernel

private theorem box30314_8_gram4_run : box30314_8_gram2_right.bind (run row30314Orientation.signs 4 0x64b886a982958194) = box30314_8_gram4_run0 :=
  box30314_8_gram4_run0_eq

private def box30314_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_8_gram4_run0 0 0 9 10 (71010625505894) false).map Grid.toRows)
private def box30314_8_gram4_left : Option (Grid 12) := box30314_8_gram4_leftRows.map Grid.ofRows
private theorem box30314_8_gram4_left_eq : splitChild? row30314Orientation.signs box30314_8_gram4_run0 0 0 9 10 (71010625505894) false = box30314_8_gram4_left := by decide +kernel

private def box30314_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_8_gram4_run0 0 0 9 10 (71010625505894) true).map Grid.toRows)
private def box30314_8_gram4_right : Option (Grid 12) := box30314_8_gram4_rightRows.map Grid.ofRows
private theorem box30314_8_gram4_right_eq : splitChild? row30314Orientation.signs box30314_8_gram4_run0 0 0 9 10 (71010625505894) true = box30314_8_gram4_right := by decide +kernel

private def box30314_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_8_gram4_left.bind (run row30314Orientation.signs 29 0x8176719581a461a481946174867264726172615287a18791a49182917291427164a972a971a921a982b6b2a672a591a571a5a295a195719591a4))).map Grid.toRows)
private def box30314_8_gram5_run0 : Option (Grid 12) := box30314_8_gram5_run0Rows.map Grid.ofRows
private theorem box30314_8_gram5_run0_eq : (box30314_8_gram4_left.bind (run row30314Orientation.signs 29 0x8176719581a461a481946174867264726172615287a18791a49182917291427164a972a971a921a982b6b2a672a591a571a5a295a195719591a4)) = box30314_8_gram5_run0 := by decide +kernel

private theorem box30314_8_gram5_run : box30314_8_gram4_left.bind (run row30314Orientation.signs 29 0x8176719581a461a481946174867264726172615287a18791a49182917291427164a972a971a921a982b6b2a672a591a571a5a295a195719591a4) = box30314_8_gram5_run0 :=
  box30314_8_gram5_run0_eq

def box30314_8_gram5 : Tree 12 := .close 29 0x8176719581a461a481946174867264726172615287a18791a49182917291427164a972a971a921a982b6b2a672a591a571a5a295a195719591a4
private theorem box30314_8_gram5_checked : box30314_8_gram5.checkToFrom row30314Orientation.signs (fun _ => false) box30314_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box30314_8_gram5_run (by decide +kernel)

private def box30314_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_8_gram4_right.bind (run row30314Orientation.signs 6 0x42b9b29664b882a686a964a9))).map Grid.toRows)
private def box30314_8_gram6_run0 : Option (Grid 12) := box30314_8_gram6_run0Rows.map Grid.ofRows
private theorem box30314_8_gram6_run0_eq : (box30314_8_gram4_right.bind (run row30314Orientation.signs 6 0x42b9b29664b882a686a964a9)) = box30314_8_gram6_run0 := by decide +kernel

private theorem box30314_8_gram6_run : box30314_8_gram4_right.bind (run row30314Orientation.signs 6 0x42b9b29664b882a686a964a9) = box30314_8_gram6_run0 :=
  box30314_8_gram6_run0_eq

private def box30314_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_8_gram6_run0 0 0 8 9 (90536815209986) false).map Grid.toRows)
private def box30314_8_gram6_left : Option (Grid 12) := box30314_8_gram6_leftRows.map Grid.ofRows
private theorem box30314_8_gram6_left_eq : splitChild? row30314Orientation.signs box30314_8_gram6_run0 0 0 8 9 (90536815209986) false = box30314_8_gram6_left := by decide +kernel

private def box30314_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_8_gram6_run0 0 0 8 9 (90536815209986) true).map Grid.toRows)
private def box30314_8_gram6_right : Option (Grid 12) := box30314_8_gram6_rightRows.map Grid.ofRows
private theorem box30314_8_gram6_right_eq : splitChild? row30314Orientation.signs box30314_8_gram6_run0 0 0 8 9 (90536815209986) true = box30314_8_gram6_right := by decide +kernel

private def box30314_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_8_gram6_left.bind (run row30314Orientation.signs 2 0x54b8b498))).map Grid.toRows)
private def box30314_8_gram7_run0 : Option (Grid 12) := box30314_8_gram7_run0Rows.map Grid.ofRows
private theorem box30314_8_gram7_run0_eq : (box30314_8_gram6_left.bind (run row30314Orientation.signs 2 0x54b8b498)) = box30314_8_gram7_run0 := by decide +kernel

private theorem box30314_8_gram7_run : box30314_8_gram6_left.bind (run row30314Orientation.signs 2 0x54b8b498) = box30314_8_gram7_run0 :=
  box30314_8_gram7_run0_eq

private def box30314_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_8_gram7_run0 0 0 9 10 (93238818459880) false).map Grid.toRows)
private def box30314_8_gram7_left : Option (Grid 12) := box30314_8_gram7_leftRows.map Grid.ofRows
private theorem box30314_8_gram7_left_eq : splitChild? row30314Orientation.signs box30314_8_gram7_run0 0 0 9 10 (93238818459880) false = box30314_8_gram7_left := by decide +kernel

private def box30314_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_8_gram7_run0 0 0 9 10 (93238818459880) true).map Grid.toRows)
private def box30314_8_gram7_right : Option (Grid 12) := box30314_8_gram7_rightRows.map Grid.ofRows
private theorem box30314_8_gram7_right_eq : splitChild? row30314Orientation.signs box30314_8_gram7_run0 0 0 9 10 (93238818459880) true = box30314_8_gram7_right := by decide +kernel

private def box30314_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_8_gram7_left.bind (run row30314Orientation.signs 14 0x982181a9219882b6b29482948194425154a9219842a691a5a29591a4))).map Grid.toRows)
private def box30314_8_gram8_run0 : Option (Grid 12) := box30314_8_gram8_run0Rows.map Grid.ofRows
private theorem box30314_8_gram8_run0_eq : (box30314_8_gram7_left.bind (run row30314Orientation.signs 14 0x982181a9219882b6b29482948194425154a9219842a691a5a29591a4)) = box30314_8_gram8_run0 := by decide +kernel

private theorem box30314_8_gram8_run : box30314_8_gram7_left.bind (run row30314Orientation.signs 14 0x982181a9219882b6b29482948194425154a9219842a691a5a29591a4) = box30314_8_gram8_run0 :=
  box30314_8_gram8_run0_eq

def box30314_8_gram8 : Tree 12 := .close 14 0x982181a9219882b6b29482948194425154a9219842a691a5a29591a4
private theorem box30314_8_gram8_checked : box30314_8_gram8.checkToFrom row30314Orientation.signs (fun _ => false) box30314_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box30314_8_gram8_run (by decide +kernel)

private def box30314_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_8_gram7_right.bind (run row30314Orientation.signs 24 0x815281424251429882b62185b2948294425182b642a6b29696a4b2942194425164b85498219882a642a686a964a954a9))).map Grid.toRows)
private def box30314_8_gram9_run0 : Option (Grid 12) := box30314_8_gram9_run0Rows.map Grid.ofRows
private theorem box30314_8_gram9_run0_eq : (box30314_8_gram7_right.bind (run row30314Orientation.signs 24 0x815281424251429882b62185b2948294425182b642a6b29696a4b2942194425164b85498219882a642a686a964a954a9)) = box30314_8_gram9_run0 := by decide +kernel

private theorem box30314_8_gram9_run : box30314_8_gram7_right.bind (run row30314Orientation.signs 24 0x815281424251429882b62185b2948294425182b642a6b29696a4b2942194425164b85498219882a642a686a964a954a9) = box30314_8_gram9_run0 :=
  box30314_8_gram9_run0_eq

def box30314_8_gram9 : Tree 12 := .close 24 0x815281424251429882b62185b2948294425182b642a6b29696a4b2942194425164b85498219882a642a686a964a954a9
private theorem box30314_8_gram9_checked : box30314_8_gram9.checkToFrom row30314Orientation.signs (fun _ => false) box30314_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box30314_8_gram9_run (by decide +kernel)

def box30314_8_gram7 : Tree 12 := .split 2 0x54b8b498 9 10 (93238818459880) box30314_8_gram8 box30314_8_gram9
private theorem box30314_8_gram7_checked : box30314_8_gram7.checkToFrom row30314Orientation.signs (fun _ => false) box30314_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box30314_8_gram7_run box30314_8_gram7_left_eq box30314_8_gram7_right_eq box30314_8_gram8_checked box30314_8_gram9_checked

private def box30314_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_8_gram6_right.bind (run row30314Orientation.signs 32 0xb3213120321031a8219882b6b185b294b19491848152825142513120321082b6b2962185b29421944251219882a642a696a48294425142b986a964b854b831a8b498a398219882958194))).map Grid.toRows)
private def box30314_8_gram10_run0 : Option (Grid 12) := box30314_8_gram10_run0Rows.map Grid.ofRows
private theorem box30314_8_gram10_run0_eq : (box30314_8_gram6_right.bind (run row30314Orientation.signs 32 0xb3213120321031a8219882b6b185b294b19491848152825142513120321082b6b2962185b29421944251219882a642a696a48294425142b986a964b854b831a8b498a398219882958194)) = box30314_8_gram10_run0 := by decide +kernel

private def box30314_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_8_gram10_run0.bind (run row30314Orientation.signs 5 0xb3213120321031a82198))).map Grid.toRows)
private def box30314_8_gram10_run32 : Option (Grid 12) := box30314_8_gram10_run32Rows.map Grid.ofRows
private theorem box30314_8_gram10_run32_eq : (box30314_8_gram10_run0.bind (run row30314Orientation.signs 5 0xb3213120321031a82198)) = box30314_8_gram10_run32 := by decide +kernel

private theorem box30314_8_gram10_run : box30314_8_gram6_right.bind (run row30314Orientation.signs 37 0xb3213120321031a8219882b6b185b294b19491848152825142513120321082b6b2962185b29421944251219882a642a696a48294425142b986a964b854b831a8b498a398219882958194) = box30314_8_gram10_run32 :=
  run_from_eq row30314Orientation.signs 32 5 0xb3213120321031a8219882b6b185b294b19491848152825142513120321082b6b2962185b29421944251219882a642a696a48294425142b986a964b854b831a8b498a398219882958194 box30314_8_gram10_run0_eq (box30314_8_gram10_run32_eq)

def box30314_8_gram10 : Tree 12 := .close 37 0xb3213120321031a8219882b6b185b294b19491848152825142513120321082b6b2962185b29421944251219882a642a696a48294425142b986a964b854b831a8b498a398219882958194
private theorem box30314_8_gram10_checked : box30314_8_gram10.checkToFrom row30314Orientation.signs (fun _ => false) box30314_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box30314_8_gram10_run (by decide +kernel)

def box30314_8_gram6 : Tree 12 := .split 6 0x42b9b29664b882a686a964a9 8 9 (90536815209986) box30314_8_gram7 box30314_8_gram10
private theorem box30314_8_gram6_checked : box30314_8_gram6.checkToFrom row30314Orientation.signs (fun _ => false) box30314_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box30314_8_gram6_run box30314_8_gram6_left_eq box30314_8_gram6_right_eq box30314_8_gram7_checked box30314_8_gram10_checked

def box30314_8_gram4 : Tree 12 := .split 4 0x64b886a982958194 9 10 (71010625505894) box30314_8_gram5 box30314_8_gram6
private theorem box30314_8_gram4_checked : box30314_8_gram4.checkToFrom row30314Orientation.signs (fun _ => false) box30314_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box30314_8_gram4_run box30314_8_gram4_left_eq box30314_8_gram4_right_eq box30314_8_gram5_checked box30314_8_gram6_checked

def box30314_8_gram2 : Tree 12 := .split 3 0x75a991a5a295 8 9 (67768221606021) box30314_8_gram3 box30314_8_gram4
private theorem box30314_8_gram2_checked : box30314_8_gram2.checkToFrom row30314Orientation.signs (fun _ => false) box30314_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box30314_8_gram2_run box30314_8_gram2_left_eq box30314_8_gram2_right_eq box30314_8_gram3_checked box30314_8_gram4_checked

private def box30314_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_8_gram1_right.bind (run row30314Orientation.signs 12 0x82a642a6b296a29696a4a96442b964b886a964a9a39791a4))).map Grid.toRows)
private def box30314_8_gram11_run0 : Option (Grid 12) := box30314_8_gram11_run0Rows.map Grid.ofRows
private theorem box30314_8_gram11_run0_eq : (box30314_8_gram1_right.bind (run row30314Orientation.signs 12 0x82a642a6b296a29696a4a96442b964b886a964a9a39791a4)) = box30314_8_gram11_run0 := by decide +kernel

private theorem box30314_8_gram11_run : box30314_8_gram1_right.bind (run row30314Orientation.signs 12 0x82a642a6b296a29696a4a96442b964b886a964a9a39791a4) = box30314_8_gram11_run0 :=
  box30314_8_gram11_run0_eq

private def box30314_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_8_gram11_run0 0 0 8 9 (67768221606021) false).map Grid.toRows)
private def box30314_8_gram11_left : Option (Grid 12) := box30314_8_gram11_leftRows.map Grid.ofRows
private theorem box30314_8_gram11_left_eq : splitChild? row30314Orientation.signs box30314_8_gram11_run0 0 0 8 9 (67768221606021) false = box30314_8_gram11_left := by decide +kernel

private def box30314_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_8_gram11_run0 0 0 8 9 (67768221606021) true).map Grid.toRows)
private def box30314_8_gram11_right : Option (Grid 12) := box30314_8_gram11_rightRows.map Grid.ofRows
private theorem box30314_8_gram11_right_eq : splitChild? row30314Orientation.signs box30314_8_gram11_run0 0 0 8 9 (67768221606021) true = box30314_8_gram11_right := by decide +kernel

private def box30314_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_8_gram11_left.bind (run row30314Orientation.signs 20 0x3210329893a721944251213031ba21baba985498a398329893a78296829598b4b19454b8b498a398))).map Grid.toRows)
private def box30314_8_gram12_run0 : Option (Grid 12) := box30314_8_gram12_run0Rows.map Grid.ofRows
private theorem box30314_8_gram12_run0_eq : (box30314_8_gram11_left.bind (run row30314Orientation.signs 20 0x3210329893a721944251213031ba21baba985498a398329893a78296829598b4b19454b8b498a398)) = box30314_8_gram12_run0 := by decide +kernel

private theorem box30314_8_gram12_run : box30314_8_gram11_left.bind (run row30314Orientation.signs 20 0x3210329893a721944251213031ba21baba985498a398329893a78296829598b4b19454b8b498a398) = box30314_8_gram12_run0 :=
  box30314_8_gram12_run0_eq

def box30314_8_gram12 : Tree 12 := .close 20 0x3210329893a721944251213031ba21baba985498a398329893a78296829598b4b19454b8b498a398
private theorem box30314_8_gram12_checked : box30314_8_gram12.checkToFrom row30314Orientation.signs (fun _ => false) box30314_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box30314_8_gram12_run (by decide +kernel)

private def box30314_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_8_gram11_right.bind (run row30314Orientation.signs 22 0x923121303120329696a421944251321031ba64b863a8219893a782a68296b1a4b19486a954b8ba98a3988194))).map Grid.toRows)
private def box30314_8_gram13_run0 : Option (Grid 12) := box30314_8_gram13_run0Rows.map Grid.ofRows
private theorem box30314_8_gram13_run0_eq : (box30314_8_gram11_right.bind (run row30314Orientation.signs 22 0x923121303120329696a421944251321031ba64b863a8219893a782a68296b1a4b19486a954b8ba98a3988194)) = box30314_8_gram13_run0 := by decide +kernel

private theorem box30314_8_gram13_run : box30314_8_gram11_right.bind (run row30314Orientation.signs 22 0x923121303120329696a421944251321031ba64b863a8219893a782a68296b1a4b19486a954b8ba98a3988194) = box30314_8_gram13_run0 :=
  box30314_8_gram13_run0_eq

def box30314_8_gram13 : Tree 12 := .close 22 0x923121303120329696a421944251321031ba64b863a8219893a782a68296b1a4b19486a954b8ba98a3988194
private theorem box30314_8_gram13_checked : box30314_8_gram13.checkToFrom row30314Orientation.signs (fun _ => false) box30314_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box30314_8_gram13_run (by decide +kernel)

def box30314_8_gram11 : Tree 12 := .split 12 0x82a642a6b296a29696a4a96442b964b886a964a9a39791a4 8 9 (67768221606021) box30314_8_gram12 box30314_8_gram13
private theorem box30314_8_gram11_checked : box30314_8_gram11.checkToFrom row30314Orientation.signs (fun _ => false) box30314_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box30314_8_gram11_run box30314_8_gram11_left_eq box30314_8_gram11_right_eq box30314_8_gram12_checked box30314_8_gram13_checked

def box30314_8_gram1 : Tree 12 := .split 1 0xb498 9 10 (115467011413866) box30314_8_gram2 box30314_8_gram11
private theorem box30314_8_gram1_checked : box30314_8_gram1.checkToFrom row30314Orientation.signs (fun _ => false) box30314_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box30314_8_gram1_run box30314_8_gram1_left_eq box30314_8_gram1_right_eq box30314_8_gram2_checked box30314_8_gram11_checked

private def box30314_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_8_gram0_right.bind (run row30314Orientation.signs 16 0x31a8a39871a48194985353a772a57195938586a97598a398a2958295a9859185))).map Grid.toRows)
private def box30314_8_gram14_run0 : Option (Grid 12) := box30314_8_gram14_run0Rows.map Grid.ofRows
private theorem box30314_8_gram14_run0_eq : (box30314_8_gram0_right.bind (run row30314Orientation.signs 16 0x31a8a39871a48194985353a772a57195938586a97598a398a2958295a9859185)) = box30314_8_gram14_run0 := by decide +kernel

private theorem box30314_8_gram14_run : box30314_8_gram0_right.bind (run row30314Orientation.signs 16 0x31a8a39871a48194985353a772a57195938586a97598a398a2958295a9859185) = box30314_8_gram14_run0 :=
  box30314_8_gram14_run0_eq

private def box30314_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_8_gram14_run0 0 0 9 10 (80868635169084) false).map Grid.toRows)
private def box30314_8_gram14_left : Option (Grid 12) := box30314_8_gram14_leftRows.map Grid.ofRows
private theorem box30314_8_gram14_left_eq : splitChild? row30314Orientation.signs box30314_8_gram14_run0 0 0 9 10 (80868635169084) false = box30314_8_gram14_left := by decide +kernel

private def box30314_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_8_gram14_run0 0 0 9 10 (80868635169084) true).map Grid.toRows)
private def box30314_8_gram14_right : Option (Grid 12) := box30314_8_gram14_rightRows.map Grid.ofRows
private theorem box30314_8_gram14_right_eq : splitChild? row30314Orientation.signs box30314_8_gram14_run0 0 0 9 10 (80868635169084) true = box30314_8_gram14_right := by decide +kernel

private def box30314_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_8_gram14_left.bind (run row30314Orientation.signs 30 0x21b8b298b19882b6b2a6b285b185b19481949184ba93938286728152983287a1a291a38182513120321072a971a921a982a691a5a295a195719591a4))).map Grid.toRows)
private def box30314_8_gram15_run0 : Option (Grid 12) := box30314_8_gram15_run0Rows.map Grid.ofRows
private theorem box30314_8_gram15_run0_eq : (box30314_8_gram14_left.bind (run row30314Orientation.signs 30 0x21b8b298b19882b6b2a6b285b185b19481949184ba93938286728152983287a1a291a38182513120321072a971a921a982a691a5a295a195719591a4)) = box30314_8_gram15_run0 := by decide +kernel

private theorem box30314_8_gram15_run : box30314_8_gram14_left.bind (run row30314Orientation.signs 30 0x21b8b298b19882b6b2a6b285b185b19481949184ba93938286728152983287a1a291a38182513120321072a971a921a982a691a5a295a195719591a4) = box30314_8_gram15_run0 :=
  box30314_8_gram15_run0_eq

def box30314_8_gram15 : Tree 12 := .close 30 0x21b8b298b19882b6b2a6b285b185b19481949184ba93938286728152983287a1a291a38182513120321072a971a921a982a691a5a295a195719591a4
private theorem box30314_8_gram15_checked : box30314_8_gram15.checkToFrom row30314Orientation.signs (fun _ => false) box30314_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box30314_8_gram15_run (by decide +kernel)

private def box30314_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_8_gram14_right.bind (run row30314Orientation.signs 25 0x82518231213031203210218782967296329696b37263321063a893a7218782a67296728587a3829386a996a8a39893a798a4))).map Grid.toRows)
private def box30314_8_gram16_run0 : Option (Grid 12) := box30314_8_gram16_run0Rows.map Grid.ofRows
private theorem box30314_8_gram16_run0_eq : (box30314_8_gram14_right.bind (run row30314Orientation.signs 25 0x82518231213031203210218782967296329696b37263321063a893a7218782a67296728587a3829386a996a8a39893a798a4)) = box30314_8_gram16_run0 := by decide +kernel

private theorem box30314_8_gram16_run : box30314_8_gram14_right.bind (run row30314Orientation.signs 25 0x82518231213031203210218782967296329696b37263321063a893a7218782a67296728587a3829386a996a8a39893a798a4) = box30314_8_gram16_run0 :=
  box30314_8_gram16_run0_eq

def box30314_8_gram16 : Tree 12 := .close 25 0x82518231213031203210218782967296329696b37263321063a893a7218782a67296728587a3829386a996a8a39893a798a4
private theorem box30314_8_gram16_checked : box30314_8_gram16.checkToFrom row30314Orientation.signs (fun _ => false) box30314_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box30314_8_gram16_run (by decide +kernel)

def box30314_8_gram14 : Tree 12 := .split 16 0x31a8a39871a48194985353a772a57195938586a97598a398a2958295a9859185 9 10 (80868635169084) box30314_8_gram15 box30314_8_gram16
private theorem box30314_8_gram14_checked : box30314_8_gram14.checkToFrom row30314Orientation.signs (fun _ => false) box30314_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30314_8_gram14_run box30314_8_gram14_left_eq box30314_8_gram14_right_eq box30314_8_gram15_checked box30314_8_gram16_checked

def box30314_8_gram0 : Tree 12 := .split 0 0x0 8 9 (113305408813951) box30314_8_gram1 box30314_8_gram14
private theorem box30314_8_gram0_checked : box30314_8_gram0.checkToFrom row30314Orientation.signs (fun _ => false) box30314_8_start = true :=
  Tree.checkToFrom_split_eq box30314_8_gram0_run box30314_8_gram0_left_eq box30314_8_gram0_right_eq box30314_8_gram1_checked box30314_8_gram14_checked

def box30314_8 : CoherenceTree 12 := .box box30314_8_gram0

theorem box30314_8_checked : box30314_8.withAngles row30314Pattern row30314Orientation.signs row30314Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30314Pattern) (s := row30314Orientation.signs) (cuts := row30314Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box30314_8_gram0)
    box30314_8_start_eq box30314_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
