module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30314 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30314_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30314Pattern row30314Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box30314_11_start : Option (Grid 12) := box30314_11_startRows.map Grid.ofRows
private theorem box30314_11_start_eq : (some (angleStart row30314Pattern row30314Cuts (207851678114774, 208221114021707))) = box30314_11_start := by decide +kernel

private def box30314_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_11_start.bind (run row30314Orientation.signs 1 0x6592))).map Grid.toRows)
private def box30314_11_gram0_run0 : Option (Grid 12) := box30314_11_gram0_run0Rows.map Grid.ofRows
private theorem box30314_11_gram0_run0_eq : (box30314_11_start.bind (run row30314Orientation.signs 1 0x6592)) = box30314_11_gram0_run0 := by decide +kernel

private theorem box30314_11_gram0_run : box30314_11_start.bind (run row30314Orientation.signs 1 0x6592) = box30314_11_gram0_run0 :=
  box30314_11_gram0_run0_eq

private def box30314_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_11_gram0_run0 0 0 8 9 (113624103092562) false).map Grid.toRows)
private def box30314_11_gram0_left : Option (Grid 12) := box30314_11_gram0_leftRows.map Grid.ofRows
private theorem box30314_11_gram0_left_eq : splitChild? row30314Orientation.signs box30314_11_gram0_run0 0 0 8 9 (113624103092562) false = box30314_11_gram0_left := by decide +kernel

private def box30314_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_11_gram0_run0 0 0 8 9 (113624103092562) true).map Grid.toRows)
private def box30314_11_gram0_right : Option (Grid 12) := box30314_11_gram0_rightRows.map Grid.ofRows
private theorem box30314_11_gram0_right_eq : splitChild? row30314Orientation.signs box30314_11_gram0_run0 0 0 8 9 (113624103092562) true = box30314_11_gram0_right := by decide +kernel

private def box30314_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_11_gram0_left.bind (run row30314Orientation.signs 1 0xb498))).map Grid.toRows)
private def box30314_11_gram1_run0 : Option (Grid 12) := box30314_11_gram1_run0Rows.map Grid.ofRows
private theorem box30314_11_gram1_run0_eq : (box30314_11_gram0_left.bind (run row30314Orientation.signs 1 0xb498)) = box30314_11_gram1_run0 := by decide +kernel

private theorem box30314_11_gram1_run : box30314_11_gram0_left.bind (run row30314Orientation.signs 1 0xb498) = box30314_11_gram1_run0 :=
  box30314_11_gram1_run0_eq

private def box30314_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_11_gram1_run0 0 0 9 10 (115688162351394) false).map Grid.toRows)
private def box30314_11_gram1_left : Option (Grid 12) := box30314_11_gram1_leftRows.map Grid.ofRows
private theorem box30314_11_gram1_left_eq : splitChild? row30314Orientation.signs box30314_11_gram1_run0 0 0 9 10 (115688162351394) false = box30314_11_gram1_left := by decide +kernel

private def box30314_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_11_gram1_run0 0 0 9 10 (115688162351394) true).map Grid.toRows)
private def box30314_11_gram1_right : Option (Grid 12) := box30314_11_gram1_rightRows.map Grid.ofRows
private theorem box30314_11_gram1_right_eq : splitChild? row30314Orientation.signs box30314_11_gram1_run0 0 0 9 10 (115688162351394) true = box30314_11_gram1_right := by decide +kernel

private def box30314_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_11_gram1_left.bind (run row30314Orientation.signs 2 0x91a5a295))).map Grid.toRows)
private def box30314_11_gram2_run0 : Option (Grid 12) := box30314_11_gram2_run0Rows.map Grid.ofRows
private theorem box30314_11_gram2_run0_eq : (box30314_11_gram1_left.bind (run row30314Orientation.signs 2 0x91a5a295)) = box30314_11_gram2_run0 := by decide +kernel

private theorem box30314_11_gram2_run : box30314_11_gram1_left.bind (run row30314Orientation.signs 2 0x91a5a295) = box30314_11_gram2_run0 :=
  box30314_11_gram2_run0_eq

private def box30314_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_11_gram2_run0 0 0 8 9 (69560036748830) false).map Grid.toRows)
private def box30314_11_gram2_left : Option (Grid 12) := box30314_11_gram2_leftRows.map Grid.ofRows
private theorem box30314_11_gram2_left_eq : splitChild? row30314Orientation.signs box30314_11_gram2_run0 0 0 8 9 (69560036748830) false = box30314_11_gram2_left := by decide +kernel

private def box30314_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_11_gram2_run0 0 0 8 9 (69560036748830) true).map Grid.toRows)
private def box30314_11_gram2_right : Option (Grid 12) := box30314_11_gram2_rightRows.map Grid.ofRows
private theorem box30314_11_gram2_right_eq : splitChild? row30314Orientation.signs box30314_11_gram2_run0 0 0 8 9 (69560036748830) true = box30314_11_gram2_right := by decide +kernel

private def box30314_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_11_gram2_left.bind (run row30314Orientation.signs 4 0xb984b49898b4b498))).map Grid.toRows)
private def box30314_11_gram3_run0 : Option (Grid 12) := box30314_11_gram3_run0Rows.map Grid.ofRows
private theorem box30314_11_gram3_run0_eq : (box30314_11_gram2_left.bind (run row30314Orientation.signs 4 0xb984b49898b4b498)) = box30314_11_gram3_run0 := by decide +kernel

private theorem box30314_11_gram3_run : box30314_11_gram2_left.bind (run row30314Orientation.signs 4 0xb984b49898b4b498) = box30314_11_gram3_run0 :=
  box30314_11_gram3_run0_eq

def box30314_11_gram3 : Tree 12 := .close 4 0xb984b49898b4b498
private theorem box30314_11_gram3_checked : box30314_11_gram3.checkToFrom row30314Orientation.signs (fun _ => false) box30314_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box30314_11_gram3_run (by decide +kernel)

private def box30314_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_11_gram2_right.bind (run row30314Orientation.signs 1 0x8194))).map Grid.toRows)
private def box30314_11_gram4_run0 : Option (Grid 12) := box30314_11_gram4_run0Rows.map Grid.ofRows
private theorem box30314_11_gram4_run0_eq : (box30314_11_gram2_right.bind (run row30314Orientation.signs 1 0x8194)) = box30314_11_gram4_run0 := by decide +kernel

private theorem box30314_11_gram4_run : box30314_11_gram2_right.bind (run row30314Orientation.signs 1 0x8194) = box30314_11_gram4_run0 :=
  box30314_11_gram4_run0_eq

private def box30314_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_11_gram4_run0 0 0 9 10 (72656125637078) false).map Grid.toRows)
private def box30314_11_gram4_left : Option (Grid 12) := box30314_11_gram4_leftRows.map Grid.ofRows
private theorem box30314_11_gram4_left_eq : splitChild? row30314Orientation.signs box30314_11_gram4_run0 0 0 9 10 (72656125637078) false = box30314_11_gram4_left := by decide +kernel

private def box30314_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_11_gram4_run0 0 0 9 10 (72656125637078) true).map Grid.toRows)
private def box30314_11_gram4_right : Option (Grid 12) := box30314_11_gram4_rightRows.map Grid.ofRows
private theorem box30314_11_gram4_right_eq : splitChild? row30314Orientation.signs box30314_11_gram4_run0 0 0 9 10 (72656125637078) true = box30314_11_gram4_right := by decide +kernel

private def box30314_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_11_gram4_left.bind (run row30314Orientation.signs 8 0x91a8a195a975819475a981a991a591a4))).map Grid.toRows)
private def box30314_11_gram5_run0 : Option (Grid 12) := box30314_11_gram5_run0Rows.map Grid.ofRows
private theorem box30314_11_gram5_run0_eq : (box30314_11_gram4_left.bind (run row30314Orientation.signs 8 0x91a8a195a975819475a981a991a591a4)) = box30314_11_gram5_run0 := by decide +kernel

private theorem box30314_11_gram5_run : box30314_11_gram4_left.bind (run row30314Orientation.signs 8 0x91a8a195a975819475a981a991a591a4) = box30314_11_gram5_run0 :=
  box30314_11_gram5_run0_eq

def box30314_11_gram5 : Tree 12 := .close 8 0x91a8a195a975819475a981a991a591a4
private theorem box30314_11_gram5_checked : box30314_11_gram5.checkToFrom row30314Orientation.signs (fun _ => false) box30314_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box30314_11_gram5_run (by decide +kernel)

private def box30314_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_11_gram4_right.bind (run row30314Orientation.signs 5 0x42b9b29664b886a964a9))).map Grid.toRows)
private def box30314_11_gram6_run0 : Option (Grid 12) := box30314_11_gram6_run0Rows.map Grid.ofRows
private theorem box30314_11_gram6_run0_eq : (box30314_11_gram4_right.bind (run row30314Orientation.signs 5 0x42b9b29664b886a964a9)) = box30314_11_gram6_run0 := by decide +kernel

private theorem box30314_11_gram6_run : box30314_11_gram4_right.bind (run row30314Orientation.signs 5 0x42b9b29664b886a964a9) = box30314_11_gram6_run0 :=
  box30314_11_gram6_run0_eq

private def box30314_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_11_gram6_run0 0 0 8 9 (91592069920696) false).map Grid.toRows)
private def box30314_11_gram6_left : Option (Grid 12) := box30314_11_gram6_leftRows.map Grid.ofRows
private theorem box30314_11_gram6_left_eq : splitChild? row30314Orientation.signs box30314_11_gram6_run0 0 0 8 9 (91592069920696) false = box30314_11_gram6_left := by decide +kernel

private def box30314_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_11_gram6_run0 0 0 8 9 (91592069920696) true).map Grid.toRows)
private def box30314_11_gram6_right : Option (Grid 12) := box30314_11_gram6_rightRows.map Grid.ofRows
private theorem box30314_11_gram6_right_eq : splitChild? row30314Orientation.signs box30314_11_gram6_run0 0 0 8 9 (91592069920696) true = box30314_11_gram6_right := by decide +kernel

private def box30314_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_11_gram6_left.bind (run row30314Orientation.signs 3 0x54b8b4985398))).map Grid.toRows)
private def box30314_11_gram7_run0 : Option (Grid 12) := box30314_11_gram7_run0Rows.map Grid.ofRows
private theorem box30314_11_gram7_run0_eq : (box30314_11_gram6_left.bind (run row30314Orientation.signs 3 0x54b8b4985398)) = box30314_11_gram7_run0 := by decide +kernel

private theorem box30314_11_gram7_run : box30314_11_gram6_left.bind (run row30314Orientation.signs 3 0x54b8b4985398) = box30314_11_gram7_run0 :=
  box30314_11_gram7_run0_eq

private def box30314_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_11_gram7_run0 0 0 9 10 (94172143994236) false).map Grid.toRows)
private def box30314_11_gram7_left : Option (Grid 12) := box30314_11_gram7_leftRows.map Grid.ofRows
private theorem box30314_11_gram7_left_eq : splitChild? row30314Orientation.signs box30314_11_gram7_run0 0 0 9 10 (94172143994236) false = box30314_11_gram7_left := by decide +kernel

private def box30314_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_11_gram7_run0 0 0 9 10 (94172143994236) true).map Grid.toRows)
private def box30314_11_gram7_right : Option (Grid 12) := box30314_11_gram7_rightRows.map Grid.ofRows
private theorem box30314_11_gram7_right_eq : splitChild? row30314Orientation.signs box30314_11_gram7_run0 0 0 9 10 (94172143994236) true = box30314_11_gram7_right := by decide +kernel

private def box30314_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_11_gram7_left.bind (run row30314Orientation.signs 19 0x982181a9219882b6b29696a491a4b29482948194425154a921a9a49882a642a691a5a29591a4))).map Grid.toRows)
private def box30314_11_gram8_run0 : Option (Grid 12) := box30314_11_gram8_run0Rows.map Grid.ofRows
private theorem box30314_11_gram8_run0_eq : (box30314_11_gram7_left.bind (run row30314Orientation.signs 19 0x982181a9219882b6b29696a491a4b29482948194425154a921a9a49882a642a691a5a29591a4)) = box30314_11_gram8_run0 := by decide +kernel

private theorem box30314_11_gram8_run : box30314_11_gram7_left.bind (run row30314Orientation.signs 19 0x982181a9219882b6b29696a491a4b29482948194425154a921a9a49882a642a691a5a29591a4) = box30314_11_gram8_run0 :=
  box30314_11_gram8_run0_eq

def box30314_11_gram8 : Tree 12 := .close 19 0x982181a9219882b6b29696a491a4b29482948194425154a921a9a49882a642a691a5a29591a4
private theorem box30314_11_gram8_checked : box30314_11_gram8.checkToFrom row30314Orientation.signs (fun _ => false) box30314_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box30314_11_gram8_run (by decide +kernel)

private def box30314_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_11_gram7_right.bind (run row30314Orientation.signs 32 0x31b6b194916463b2918264726372815261526532b23131203210219882b67285b294b1949184318465b37263639253828152b1324251312032104298219882b63195b2948294b1949184815242513120321082b6b294829421944251439842a6b29696a42194425143b964b863a8219893a753a782a642a672a587a986a975a964a954a9a398))).map Grid.toRows)
private def box30314_11_gram9_run0 : Option (Grid 12) := box30314_11_gram9_run0Rows.map Grid.ofRows
private theorem box30314_11_gram9_run0_eq : (box30314_11_gram7_right.bind (run row30314Orientation.signs 32 0x31b6b194916463b2918264726372815261526532b23131203210219882b67285b294b1949184318465b37263639253828152b1324251312032104298219882b63195b2948294b1949184815242513120321082b6b294829421944251439842a6b29696a42194425143b964b863a8219893a753a782a642a672a587a986a975a964a954a9a398)) = box30314_11_gram9_run0 := by decide +kernel

private def box30314_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_11_gram9_run0.bind (run row30314Orientation.signs 32 0x31b6b194916463b2918264726372815261526532b23131203210219882b67285b294b1949184318465b37263639253828152b1324251312032104298219882b63195b2948294))).map Grid.toRows)
private def box30314_11_gram9_run32 : Option (Grid 12) := box30314_11_gram9_run32Rows.map Grid.ofRows
private theorem box30314_11_gram9_run32_eq : (box30314_11_gram9_run0.bind (run row30314Orientation.signs 32 0x31b6b194916463b2918264726372815261526532b23131203210219882b67285b294b1949184318465b37263639253828152b1324251312032104298219882b63195b2948294)) = box30314_11_gram9_run32 := by decide +kernel

private def box30314_11_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_11_gram9_run32.bind (run row30314Orientation.signs 3 0x31b6b1949164))).map Grid.toRows)
private def box30314_11_gram9_run64 : Option (Grid 12) := box30314_11_gram9_run64Rows.map Grid.ofRows
private theorem box30314_11_gram9_run64_eq : (box30314_11_gram9_run32.bind (run row30314Orientation.signs 3 0x31b6b1949164)) = box30314_11_gram9_run64 := by decide +kernel

private theorem box30314_11_gram9_run : box30314_11_gram7_right.bind (run row30314Orientation.signs 67 0x31b6b194916463b2918264726372815261526532b23131203210219882b67285b294b1949184318465b37263639253828152b1324251312032104298219882b63195b2948294b1949184815242513120321082b6b294829421944251439842a6b29696a42194425143b964b863a8219893a753a782a642a672a587a986a975a964a954a9a398) = box30314_11_gram9_run64 :=
  run_from_eq row30314Orientation.signs 32 35 0x31b6b194916463b2918264726372815261526532b23131203210219882b67285b294b1949184318465b37263639253828152b1324251312032104298219882b63195b2948294b1949184815242513120321082b6b294829421944251439842a6b29696a42194425143b964b863a8219893a753a782a642a672a587a986a975a964a954a9a398 box30314_11_gram9_run0_eq (run_from_eq row30314Orientation.signs 32 3 0x31b6b194916463b2918264726372815261526532b23131203210219882b67285b294b1949184318465b37263639253828152b1324251312032104298219882b63195b2948294 box30314_11_gram9_run32_eq (box30314_11_gram9_run64_eq))

def box30314_11_gram9 : Tree 12 := .close 67 0x31b6b194916463b2918264726372815261526532b23131203210219882b67285b294b1949184318465b37263639253828152b1324251312032104298219882b63195b2948294b1949184815242513120321082b6b294829421944251439842a6b29696a42194425143b964b863a8219893a753a782a642a672a587a986a975a964a954a9a398
private theorem box30314_11_gram9_checked : box30314_11_gram9.checkToFrom row30314Orientation.signs (fun _ => false) box30314_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box30314_11_gram9_run (by decide +kernel)

def box30314_11_gram7 : Tree 12 := .split 3 0x54b8b4985398 9 10 (94172143994236) box30314_11_gram8 box30314_11_gram9
private theorem box30314_11_gram7_checked : box30314_11_gram7.checkToFrom row30314Orientation.signs (fun _ => false) box30314_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box30314_11_gram7_run box30314_11_gram7_left_eq box30314_11_gram7_right_eq box30314_11_gram8_checked box30314_11_gram9_checked

private def box30314_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_11_gram6_right.bind (run row30314Orientation.signs 32 0x3120321031a82185819491849182815282513120321082b6b29481528251425121852194425142a6b29682942194425196b864b8219882a642a642b986a964b854b8b498a39882958194))).map Grid.toRows)
private def box30314_11_gram10_run0 : Option (Grid 12) := box30314_11_gram10_run0Rows.map Grid.ofRows
private theorem box30314_11_gram10_run0_eq : (box30314_11_gram6_right.bind (run row30314Orientation.signs 32 0x3120321031a82185819491849182815282513120321082b6b29481528251425121852194425142a6b29682942194425196b864b8219882a642a642b986a964b854b8b498a39882958194)) = box30314_11_gram10_run0 := by decide +kernel

private def box30314_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_11_gram10_run0.bind (run row30314Orientation.signs 5 0x3120321031a821858194))).map Grid.toRows)
private def box30314_11_gram10_run32 : Option (Grid 12) := box30314_11_gram10_run32Rows.map Grid.ofRows
private theorem box30314_11_gram10_run32_eq : (box30314_11_gram10_run0.bind (run row30314Orientation.signs 5 0x3120321031a821858194)) = box30314_11_gram10_run32 := by decide +kernel

private theorem box30314_11_gram10_run : box30314_11_gram6_right.bind (run row30314Orientation.signs 37 0x3120321031a82185819491849182815282513120321082b6b29481528251425121852194425142a6b29682942194425196b864b8219882a642a642b986a964b854b8b498a39882958194) = box30314_11_gram10_run32 :=
  run_from_eq row30314Orientation.signs 32 5 0x3120321031a82185819491849182815282513120321082b6b29481528251425121852194425142a6b29682942194425196b864b8219882a642a642b986a964b854b8b498a39882958194 box30314_11_gram10_run0_eq (box30314_11_gram10_run32_eq)

def box30314_11_gram10 : Tree 12 := .close 37 0x3120321031a82185819491849182815282513120321082b6b29481528251425121852194425142a6b29682942194425196b864b8219882a642a642b986a964b854b8b498a39882958194
private theorem box30314_11_gram10_checked : box30314_11_gram10.checkToFrom row30314Orientation.signs (fun _ => false) box30314_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box30314_11_gram10_run (by decide +kernel)

def box30314_11_gram6 : Tree 12 := .split 5 0x42b9b29664b886a964a9 8 9 (91592069920696) box30314_11_gram7 box30314_11_gram10
private theorem box30314_11_gram6_checked : box30314_11_gram6.checkToFrom row30314Orientation.signs (fun _ => false) box30314_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box30314_11_gram6_run box30314_11_gram6_left_eq box30314_11_gram6_right_eq box30314_11_gram7_checked box30314_11_gram10_checked

def box30314_11_gram4 : Tree 12 := .split 1 0x8194 9 10 (72656125637078) box30314_11_gram5 box30314_11_gram6
private theorem box30314_11_gram4_checked : box30314_11_gram4.checkToFrom row30314Orientation.signs (fun _ => false) box30314_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box30314_11_gram4_run box30314_11_gram4_left_eq box30314_11_gram4_right_eq box30314_11_gram5_checked box30314_11_gram6_checked

def box30314_11_gram2 : Tree 12 := .split 2 0x91a5a295 8 9 (69560036748830) box30314_11_gram3 box30314_11_gram4
private theorem box30314_11_gram2_checked : box30314_11_gram2.checkToFrom row30314Orientation.signs (fun _ => false) box30314_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box30314_11_gram2_run box30314_11_gram2_left_eq box30314_11_gram2_right_eq box30314_11_gram3_checked box30314_11_gram4_checked

private def box30314_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_11_gram1_right.bind (run row30314Orientation.signs 13 0x42a6a29696a442b964b882a6a296b19486a964a996a7a39791a4))).map Grid.toRows)
private def box30314_11_gram11_run0 : Option (Grid 12) := box30314_11_gram11_run0Rows.map Grid.ofRows
private theorem box30314_11_gram11_run0_eq : (box30314_11_gram1_right.bind (run row30314Orientation.signs 13 0x42a6a29696a442b964b882a6a296b19486a964a996a7a39791a4)) = box30314_11_gram11_run0 := by decide +kernel

private theorem box30314_11_gram11_run : box30314_11_gram1_right.bind (run row30314Orientation.signs 13 0x42a6a29696a442b964b882a6a296b19486a964a996a7a39791a4) = box30314_11_gram11_run0 :=
  box30314_11_gram11_run0_eq

private def box30314_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_11_gram11_run0 0 0 8 9 (69560036748830) false).map Grid.toRows)
private def box30314_11_gram11_left : Option (Grid 12) := box30314_11_gram11_leftRows.map Grid.ofRows
private theorem box30314_11_gram11_left_eq : splitChild? row30314Orientation.signs box30314_11_gram11_run0 0 0 8 9 (69560036748830) false = box30314_11_gram11_left := by decide +kernel

private def box30314_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_11_gram11_run0 0 0 8 9 (69560036748830) true).map Grid.toRows)
private def box30314_11_gram11_right : Option (Grid 12) := box30314_11_gram11_rightRows.map Grid.ofRows
private theorem box30314_11_gram11_right_eq : splitChild? row30314Orientation.signs box30314_11_gram11_run0 0 0 8 9 (69560036748830) true = box30314_11_gram11_right := by decide +kernel

private def box30314_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_11_gram11_left.bind (run row30314Orientation.signs 4 0xb984b49898b4b498))).map Grid.toRows)
private def box30314_11_gram12_run0 : Option (Grid 12) := box30314_11_gram12_run0Rows.map Grid.ofRows
private theorem box30314_11_gram12_run0_eq : (box30314_11_gram11_left.bind (run row30314Orientation.signs 4 0xb984b49898b4b498)) = box30314_11_gram12_run0 := by decide +kernel

private theorem box30314_11_gram12_run : box30314_11_gram11_left.bind (run row30314Orientation.signs 4 0xb984b49898b4b498) = box30314_11_gram12_run0 :=
  box30314_11_gram12_run0_eq

def box30314_11_gram12 : Tree 12 := .close 4 0xb984b49898b4b498
private theorem box30314_11_gram12_checked : box30314_11_gram12.checkToFrom row30314Orientation.signs (fun _ => false) box30314_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box30314_11_gram12_run (by decide +kernel)

private def box30314_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_11_gram11_right.bind (run row30314Orientation.signs 30 0x432121303120321031ba42a621a64396329696a4b1a46194615265b864b863a893a7ba862194a964425186a954b8ba98b498a3982198829682958194))).map Grid.toRows)
private def box30314_11_gram13_run0 : Option (Grid 12) := box30314_11_gram13_run0Rows.map Grid.ofRows
private theorem box30314_11_gram13_run0_eq : (box30314_11_gram11_right.bind (run row30314Orientation.signs 30 0x432121303120321031ba42a621a64396329696a4b1a46194615265b864b863a893a7ba862194a964425186a954b8ba98b498a3982198829682958194)) = box30314_11_gram13_run0 := by decide +kernel

private theorem box30314_11_gram13_run : box30314_11_gram11_right.bind (run row30314Orientation.signs 30 0x432121303120321031ba42a621a64396329696a4b1a46194615265b864b863a893a7ba862194a964425186a954b8ba98b498a3982198829682958194) = box30314_11_gram13_run0 :=
  box30314_11_gram13_run0_eq

def box30314_11_gram13 : Tree 12 := .close 30 0x432121303120321031ba42a621a64396329696a4b1a46194615265b864b863a893a7ba862194a964425186a954b8ba98b498a3982198829682958194
private theorem box30314_11_gram13_checked : box30314_11_gram13.checkToFrom row30314Orientation.signs (fun _ => false) box30314_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box30314_11_gram13_run (by decide +kernel)

def box30314_11_gram11 : Tree 12 := .split 13 0x42a6a29696a442b964b882a6a296b19486a964a996a7a39791a4 8 9 (69560036748830) box30314_11_gram12 box30314_11_gram13
private theorem box30314_11_gram11_checked : box30314_11_gram11.checkToFrom row30314Orientation.signs (fun _ => false) box30314_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box30314_11_gram11_run box30314_11_gram11_left_eq box30314_11_gram11_right_eq box30314_11_gram12_checked box30314_11_gram13_checked

def box30314_11_gram1 : Tree 12 := .split 1 0xb498 9 10 (115688162351394) box30314_11_gram2 box30314_11_gram11
private theorem box30314_11_gram1_checked : box30314_11_gram1.checkToFrom row30314Orientation.signs (fun _ => false) box30314_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box30314_11_gram1_run box30314_11_gram1_left_eq box30314_11_gram1_right_eq box30314_11_gram2_checked box30314_11_gram11_checked

private def box30314_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_11_gram0_right.bind (run row30314Orientation.signs 15 0x829331a893858194985353a772a5719586a97598a39853988295a9859185))).map Grid.toRows)
private def box30314_11_gram14_run0 : Option (Grid 12) := box30314_11_gram14_run0Rows.map Grid.ofRows
private theorem box30314_11_gram14_run0_eq : (box30314_11_gram0_right.bind (run row30314Orientation.signs 15 0x829331a893858194985353a772a5719586a97598a39853988295a9859185)) = box30314_11_gram14_run0 := by decide +kernel

private theorem box30314_11_gram14_run : box30314_11_gram0_right.bind (run row30314Orientation.signs 15 0x829331a893858194985353a772a5719586a97598a39853988295a9859185) = box30314_11_gram14_run0 :=
  box30314_11_gram14_run0_eq

private def box30314_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_11_gram14_run0 0 0 9 10 (81716241305131) false).map Grid.toRows)
private def box30314_11_gram14_left : Option (Grid 12) := box30314_11_gram14_leftRows.map Grid.ofRows
private theorem box30314_11_gram14_left_eq : splitChild? row30314Orientation.signs box30314_11_gram14_run0 0 0 9 10 (81716241305131) false = box30314_11_gram14_left := by decide +kernel

private def box30314_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_11_gram14_run0 0 0 9 10 (81716241305131) true).map Grid.toRows)
private def box30314_11_gram14_right : Option (Grid 12) := box30314_11_gram14_rightRows.map Grid.ofRows
private theorem box30314_11_gram14_right_eq : splitChild? row30314Orientation.signs box30314_11_gram14_run0 0 0 9 10 (81716241305131) true = box30314_11_gram14_right := by decide +kernel

private def box30314_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_11_gram14_left.bind (run row30314Orientation.signs 7 0x91848152825121a991a5a19591a4))).map Grid.toRows)
private def box30314_11_gram15_run0 : Option (Grid 12) := box30314_11_gram15_run0Rows.map Grid.ofRows
private theorem box30314_11_gram15_run0_eq : (box30314_11_gram14_left.bind (run row30314Orientation.signs 7 0x91848152825121a991a5a19591a4)) = box30314_11_gram15_run0 := by decide +kernel

private theorem box30314_11_gram15_run : box30314_11_gram14_left.bind (run row30314Orientation.signs 7 0x91848152825121a991a5a19591a4) = box30314_11_gram15_run0 :=
  box30314_11_gram15_run0_eq

def box30314_11_gram15 : Tree 12 := .close 7 0x91848152825121a991a5a19591a4
private theorem box30314_11_gram15_checked : box30314_11_gram15.checkToFrom row30314Orientation.signs (fun _ => false) box30314_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box30314_11_gram15_run (by decide +kernel)

private def box30314_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_11_gram14_right.bind (run row30314Orientation.signs 27 0x856265328251321063a853a76587218782a67296a295319572857185718496b387a375a38293a98386a963a996a863a8a39893a7a395))).map Grid.toRows)
private def box30314_11_gram16_run0 : Option (Grid 12) := box30314_11_gram16_run0Rows.map Grid.ofRows
private theorem box30314_11_gram16_run0_eq : (box30314_11_gram14_right.bind (run row30314Orientation.signs 27 0x856265328251321063a853a76587218782a67296a295319572857185718496b387a375a38293a98386a963a996a863a8a39893a7a395)) = box30314_11_gram16_run0 := by decide +kernel

private theorem box30314_11_gram16_run : box30314_11_gram14_right.bind (run row30314Orientation.signs 27 0x856265328251321063a853a76587218782a67296a295319572857185718496b387a375a38293a98386a963a996a863a8a39893a7a395) = box30314_11_gram16_run0 :=
  box30314_11_gram16_run0_eq

def box30314_11_gram16 : Tree 12 := .close 27 0x856265328251321063a853a76587218782a67296a295319572857185718496b387a375a38293a98386a963a996a863a8a39893a7a395
private theorem box30314_11_gram16_checked : box30314_11_gram16.checkToFrom row30314Orientation.signs (fun _ => false) box30314_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box30314_11_gram16_run (by decide +kernel)

def box30314_11_gram14 : Tree 12 := .split 15 0x829331a893858194985353a772a5719586a97598a39853988295a9859185 9 10 (81716241305131) box30314_11_gram15 box30314_11_gram16
private theorem box30314_11_gram14_checked : box30314_11_gram14.checkToFrom row30314Orientation.signs (fun _ => false) box30314_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box30314_11_gram14_run box30314_11_gram14_left_eq box30314_11_gram14_right_eq box30314_11_gram15_checked box30314_11_gram16_checked

def box30314_11_gram0 : Tree 12 := .split 1 0x6592 8 9 (113624103092562) box30314_11_gram1 box30314_11_gram14
private theorem box30314_11_gram0_checked : box30314_11_gram0.checkToFrom row30314Orientation.signs (fun _ => false) box30314_11_start = true :=
  Tree.checkToFrom_split_eq box30314_11_gram0_run box30314_11_gram0_left_eq box30314_11_gram0_right_eq box30314_11_gram1_checked box30314_11_gram14_checked

def box30314_11 : CoherenceTree 12 := .box box30314_11_gram0

theorem box30314_11_checked : box30314_11.withAngles row30314Pattern row30314Orientation.signs row30314Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30314Pattern) (s := row30314Orientation.signs) (cuts := row30314Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30314_11_gram0)
    box30314_11_start_eq box30314_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
