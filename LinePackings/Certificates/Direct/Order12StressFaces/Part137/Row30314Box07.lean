module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30314 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30314_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30314Pattern row30314Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box30314_7_start : Option (Grid 12) := box30314_7_startRows.map Grid.ofRows
private theorem box30314_7_start_eq : (some (angleStart row30314Pattern row30314Cuts (206373934487043, 206743370393976))) = box30314_7_start := by decide +kernel

private theorem box30314_7_gram0_run : box30314_7_start.bind (run row30314Orientation.signs 0 0x0) = box30314_7_start :=
  run_from_zero row30314Orientation.signs 0 box30314_7_start

private def box30314_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_7_start 0 0 8 9 (113188284582429) false).map Grid.toRows)
private def box30314_7_gram0_left : Option (Grid 12) := box30314_7_gram0_leftRows.map Grid.ofRows
private theorem box30314_7_gram0_left_eq : splitChild? row30314Orientation.signs box30314_7_start 0 0 8 9 (113188284582429) false = box30314_7_gram0_left := by decide +kernel

private def box30314_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_7_start 0 0 8 9 (113188284582429) true).map Grid.toRows)
private def box30314_7_gram0_right : Option (Grid 12) := box30314_7_gram0_rightRows.map Grid.ofRows
private theorem box30314_7_gram0_right_eq : splitChild? row30314Orientation.signs box30314_7_start 0 0 8 9 (113188284582429) true = box30314_7_gram0_right := by decide +kernel

private def box30314_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_7_gram0_left.bind (run row30314Orientation.signs 1 0xb498))).map Grid.toRows)
private def box30314_7_gram1_run0 : Option (Grid 12) := box30314_7_gram1_run0Rows.map Grid.ofRows
private theorem box30314_7_gram1_run0_eq : (box30314_7_gram0_left.bind (run row30314Orientation.signs 1 0xb498)) = box30314_7_gram1_run0 := by decide +kernel

private theorem box30314_7_gram1_run : box30314_7_gram0_left.bind (run row30314Orientation.signs 1 0xb498) = box30314_7_gram1_run0 :=
  box30314_7_gram1_run0_eq

private def box30314_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_7_gram1_run0 0 0 9 10 (115383091528045) false).map Grid.toRows)
private def box30314_7_gram1_left : Option (Grid 12) := box30314_7_gram1_leftRows.map Grid.ofRows
private theorem box30314_7_gram1_left_eq : splitChild? row30314Orientation.signs box30314_7_gram1_run0 0 0 9 10 (115383091528045) false = box30314_7_gram1_left := by decide +kernel

private def box30314_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_7_gram1_run0 0 0 9 10 (115383091528045) true).map Grid.toRows)
private def box30314_7_gram1_right : Option (Grid 12) := box30314_7_gram1_rightRows.map Grid.ofRows
private theorem box30314_7_gram1_right_eq : splitChild? row30314Orientation.signs box30314_7_gram1_run0 0 0 9 10 (115383091528045) true = box30314_7_gram1_right := by decide +kernel

private def box30314_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_7_gram1_left.bind (run row30314Orientation.signs 2 0x91a5a295))).map Grid.toRows)
private def box30314_7_gram2_run0 : Option (Grid 12) := box30314_7_gram2_run0Rows.map Grid.ofRows
private theorem box30314_7_gram2_run0_eq : (box30314_7_gram1_left.bind (run row30314Orientation.signs 2 0x91a5a295)) = box30314_7_gram2_run0 := by decide +kernel

private theorem box30314_7_gram2_run : box30314_7_gram1_left.bind (run row30314Orientation.signs 2 0x91a5a295) = box30314_7_gram2_run0 :=
  box30314_7_gram2_run0_eq

private def box30314_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_7_gram2_run0 0 0 8 9 (67167443027604) false).map Grid.toRows)
private def box30314_7_gram2_left : Option (Grid 12) := box30314_7_gram2_leftRows.map Grid.ofRows
private theorem box30314_7_gram2_left_eq : splitChild? row30314Orientation.signs box30314_7_gram2_run0 0 0 8 9 (67167443027604) false = box30314_7_gram2_left := by decide +kernel

private def box30314_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_7_gram2_run0 0 0 8 9 (67167443027604) true).map Grid.toRows)
private def box30314_7_gram2_right : Option (Grid 12) := box30314_7_gram2_rightRows.map Grid.ofRows
private theorem box30314_7_gram2_right_eq : splitChild? row30314Orientation.signs box30314_7_gram2_run0 0 0 8 9 (67167443027604) true = box30314_7_gram2_right := by decide +kernel

private def box30314_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_7_gram2_left.bind (run row30314Orientation.signs 11 0xb49898b4b49898b4b49898b4b49898b4b49898b4b498))).map Grid.toRows)
private def box30314_7_gram3_run0 : Option (Grid 12) := box30314_7_gram3_run0Rows.map Grid.ofRows
private theorem box30314_7_gram3_run0_eq : (box30314_7_gram2_left.bind (run row30314Orientation.signs 11 0xb49898b4b49898b4b49898b4b49898b4b49898b4b498)) = box30314_7_gram3_run0 := by decide +kernel

private theorem box30314_7_gram3_run : box30314_7_gram2_left.bind (run row30314Orientation.signs 11 0xb49898b4b49898b4b49898b4b49898b4b49898b4b498) = box30314_7_gram3_run0 :=
  box30314_7_gram3_run0_eq

def box30314_7_gram3 : Tree 12 := .close 11 0xb49898b4b49898b4b49898b4b49898b4b49898b4b498
private theorem box30314_7_gram3_checked : box30314_7_gram3.checkToFrom row30314Orientation.signs (fun _ => false) box30314_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box30314_7_gram3_run (by decide +kernel)

private def box30314_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_7_gram2_right.bind (run row30314Orientation.signs 2 0x82958194))).map Grid.toRows)
private def box30314_7_gram4_run0 : Option (Grid 12) := box30314_7_gram4_run0Rows.map Grid.ofRows
private theorem box30314_7_gram4_run0_eq : (box30314_7_gram2_right.bind (run row30314Orientation.signs 2 0x82958194)) = box30314_7_gram4_run0 := by decide +kernel

private theorem box30314_7_gram4_run : box30314_7_gram2_right.bind (run row30314Orientation.signs 2 0x82958194) = box30314_7_gram4_run0 :=
  box30314_7_gram4_run0_eq

private def box30314_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_7_gram4_run0 0 0 9 10 (70459653446028) false).map Grid.toRows)
private def box30314_7_gram4_left : Option (Grid 12) := box30314_7_gram4_leftRows.map Grid.ofRows
private theorem box30314_7_gram4_left_eq : splitChild? row30314Orientation.signs box30314_7_gram4_run0 0 0 9 10 (70459653446028) false = box30314_7_gram4_left := by decide +kernel

private def box30314_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_7_gram4_run0 0 0 9 10 (70459653446028) true).map Grid.toRows)
private def box30314_7_gram4_right : Option (Grid 12) := box30314_7_gram4_rightRows.map Grid.ofRows
private theorem box30314_7_gram4_right_eq : splitChild? row30314Orientation.signs box30314_7_gram4_run0 0 0 9 10 (70459653446028) true = box30314_7_gram4_right := by decide +kernel

private def box30314_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_7_gram4_left.bind (run row30314Orientation.signs 7 0x81a48194a49181a991a5a19591a4))).map Grid.toRows)
private def box30314_7_gram5_run0 : Option (Grid 12) := box30314_7_gram5_run0Rows.map Grid.ofRows
private theorem box30314_7_gram5_run0_eq : (box30314_7_gram4_left.bind (run row30314Orientation.signs 7 0x81a48194a49181a991a5a19591a4)) = box30314_7_gram5_run0 := by decide +kernel

private theorem box30314_7_gram5_run : box30314_7_gram4_left.bind (run row30314Orientation.signs 7 0x81a48194a49181a991a5a19591a4) = box30314_7_gram5_run0 :=
  box30314_7_gram5_run0_eq

def box30314_7_gram5 : Tree 12 := .close 7 0x81a48194a49181a991a5a19591a4
private theorem box30314_7_gram5_checked : box30314_7_gram5.checkToFrom row30314Orientation.signs (fun _ => false) box30314_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box30314_7_gram5_run (by decide +kernel)

private def box30314_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_7_gram4_right.bind (run row30314Orientation.signs 6 0x42b9b29696b864b886a964a9))).map Grid.toRows)
private def box30314_7_gram6_run0 : Option (Grid 12) := box30314_7_gram6_run0Rows.map Grid.ofRows
private theorem box30314_7_gram6_run0_eq : (box30314_7_gram4_right.bind (run row30314Orientation.signs 6 0x42b9b29696b864b886a964a9)) = box30314_7_gram6_run0 := by decide +kernel

private theorem box30314_7_gram6_run : box30314_7_gram4_right.bind (run row30314Orientation.signs 6 0x42b9b29696b864b886a964a9) = box30314_7_gram6_run0 :=
  box30314_7_gram6_run0_eq

private def box30314_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_7_gram6_run0 0 0 8 9 (90177863805016) false).map Grid.toRows)
private def box30314_7_gram6_left : Option (Grid 12) := box30314_7_gram6_leftRows.map Grid.ofRows
private theorem box30314_7_gram6_left_eq : splitChild? row30314Orientation.signs box30314_7_gram6_run0 0 0 8 9 (90177863805016) false = box30314_7_gram6_left := by decide +kernel

private def box30314_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_7_gram6_run0 0 0 8 9 (90177863805016) true).map Grid.toRows)
private def box30314_7_gram6_right : Option (Grid 12) := box30314_7_gram6_rightRows.map Grid.ofRows
private theorem box30314_7_gram6_right_eq : splitChild? row30314Orientation.signs box30314_7_gram6_run0 0 0 8 9 (90177863805016) true = box30314_7_gram6_right := by decide +kernel

private def box30314_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_7_gram6_left.bind (run row30314Orientation.signs 3 0x54b8b498a398))).map Grid.toRows)
private def box30314_7_gram7_run0 : Option (Grid 12) := box30314_7_gram7_run0Rows.map Grid.ofRows
private theorem box30314_7_gram7_run0_eq : (box30314_7_gram6_left.bind (run row30314Orientation.signs 3 0x54b8b498a398)) = box30314_7_gram7_run0 := by decide +kernel

private theorem box30314_7_gram7_run : box30314_7_gram6_left.bind (run row30314Orientation.signs 3 0x54b8b498a398) = box30314_7_gram7_run0 :=
  box30314_7_gram7_run0_eq

private def box30314_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_7_gram7_run0 0 0 9 10 (92921372487036) false).map Grid.toRows)
private def box30314_7_gram7_left : Option (Grid 12) := box30314_7_gram7_leftRows.map Grid.ofRows
private theorem box30314_7_gram7_left_eq : splitChild? row30314Orientation.signs box30314_7_gram7_run0 0 0 9 10 (92921372487036) false = box30314_7_gram7_left := by decide +kernel

private def box30314_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_7_gram7_run0 0 0 9 10 (92921372487036) true).map Grid.toRows)
private def box30314_7_gram7_right : Option (Grid 12) := box30314_7_gram7_rightRows.map Grid.ofRows
private theorem box30314_7_gram7_right_eq : splitChild? row30314Orientation.signs box30314_7_gram7_run0 0 0 9 10 (92921372487036) true = box30314_7_gram7_right := by decide +kernel

private def box30314_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_7_gram7_left.bind (run row30314Orientation.signs 28 0xb3213120321031a8219831a782b6b2a67195ba94b294a2948294b194819442513120321075a954a981a921a9a49842a691a5a295a19591a4))).map Grid.toRows)
private def box30314_7_gram8_run0 : Option (Grid 12) := box30314_7_gram8_run0Rows.map Grid.ofRows
private theorem box30314_7_gram8_run0_eq : (box30314_7_gram7_left.bind (run row30314Orientation.signs 28 0xb3213120321031a8219831a782b6b2a67195ba94b294a2948294b194819442513120321075a954a981a921a9a49842a691a5a295a19591a4)) = box30314_7_gram8_run0 := by decide +kernel

private theorem box30314_7_gram8_run : box30314_7_gram7_left.bind (run row30314Orientation.signs 28 0xb3213120321031a8219831a782b6b2a67195ba94b294a2948294b194819442513120321075a954a981a921a9a49842a691a5a295a19591a4) = box30314_7_gram8_run0 :=
  box30314_7_gram8_run0_eq

def box30314_7_gram8 : Tree 12 := .close 28 0xb3213120321031a8219831a782b6b2a67195ba94b294a2948294b194819442513120321075a954a981a921a9a49842a691a5a295a19591a4
private theorem box30314_7_gram8_checked : box30314_7_gram8.checkToFrom row30314Orientation.signs (fun _ => false) box30314_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box30314_7_gram8_run (by decide +kernel)

private def box30314_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_7_gram7_right.bind (run row30314Orientation.signs 20 0x82b68294b2844251429882b6b29696a4b2948294219442515498219882a642a686a964a954a991a4))).map Grid.toRows)
private def box30314_7_gram9_run0 : Option (Grid 12) := box30314_7_gram9_run0Rows.map Grid.ofRows
private theorem box30314_7_gram9_run0_eq : (box30314_7_gram7_right.bind (run row30314Orientation.signs 20 0x82b68294b2844251429882b6b29696a4b2948294219442515498219882a642a686a964a954a991a4)) = box30314_7_gram9_run0 := by decide +kernel

private theorem box30314_7_gram9_run : box30314_7_gram7_right.bind (run row30314Orientation.signs 20 0x82b68294b2844251429882b6b29696a4b2948294219442515498219882a642a686a964a954a991a4) = box30314_7_gram9_run0 :=
  box30314_7_gram9_run0_eq

def box30314_7_gram9 : Tree 12 := .close 20 0x82b68294b2844251429882b6b29696a4b2948294219442515498219882a642a686a964a954a991a4
private theorem box30314_7_gram9_checked : box30314_7_gram9.checkToFrom row30314Orientation.signs (fun _ => false) box30314_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box30314_7_gram9_run (by decide +kernel)

def box30314_7_gram7 : Tree 12 := .split 3 0x54b8b498a398 9 10 (92921372487036) box30314_7_gram8 box30314_7_gram9
private theorem box30314_7_gram7_checked : box30314_7_gram7.checkToFrom row30314Orientation.signs (fun _ => false) box30314_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box30314_7_gram7_run box30314_7_gram7_left_eq box30314_7_gram7_right_eq box30314_7_gram8_checked box30314_7_gram9_checked

private def box30314_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_7_gram6_right.bind (run row30314Orientation.signs 22 0x918491828152825182b6b2962185b29482942194425196b8219882a642a642b986a964b854b8b49882958194))).map Grid.toRows)
private def box30314_7_gram10_run0 : Option (Grid 12) := box30314_7_gram10_run0Rows.map Grid.ofRows
private theorem box30314_7_gram10_run0_eq : (box30314_7_gram6_right.bind (run row30314Orientation.signs 22 0x918491828152825182b6b2962185b29482942194425196b8219882a642a642b986a964b854b8b49882958194)) = box30314_7_gram10_run0 := by decide +kernel

private theorem box30314_7_gram10_run : box30314_7_gram6_right.bind (run row30314Orientation.signs 22 0x918491828152825182b6b2962185b29482942194425196b8219882a642a642b986a964b854b8b49882958194) = box30314_7_gram10_run0 :=
  box30314_7_gram10_run0_eq

def box30314_7_gram10 : Tree 12 := .close 22 0x918491828152825182b6b2962185b29482942194425196b8219882a642a642b986a964b854b8b49882958194
private theorem box30314_7_gram10_checked : box30314_7_gram10.checkToFrom row30314Orientation.signs (fun _ => false) box30314_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box30314_7_gram10_run (by decide +kernel)

def box30314_7_gram6 : Tree 12 := .split 6 0x42b9b29696b864b886a964a9 8 9 (90177863805016) box30314_7_gram7 box30314_7_gram10
private theorem box30314_7_gram6_checked : box30314_7_gram6.checkToFrom row30314Orientation.signs (fun _ => false) box30314_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box30314_7_gram6_run box30314_7_gram6_left_eq box30314_7_gram6_right_eq box30314_7_gram7_checked box30314_7_gram10_checked

def box30314_7_gram4 : Tree 12 := .split 2 0x82958194 9 10 (70459653446028) box30314_7_gram5 box30314_7_gram6
private theorem box30314_7_gram4_checked : box30314_7_gram4.checkToFrom row30314Orientation.signs (fun _ => false) box30314_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box30314_7_gram4_run box30314_7_gram4_left_eq box30314_7_gram4_right_eq box30314_7_gram5_checked box30314_7_gram6_checked

def box30314_7_gram2 : Tree 12 := .split 2 0x91a5a295 8 9 (67167443027604) box30314_7_gram3 box30314_7_gram4
private theorem box30314_7_gram2_checked : box30314_7_gram2.checkToFrom row30314Orientation.signs (fun _ => false) box30314_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box30314_7_gram2_run box30314_7_gram2_left_eq box30314_7_gram2_right_eq box30314_7_gram3_checked box30314_7_gram4_checked

private def box30314_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_7_gram1_right.bind (run row30314Orientation.signs 12 0x82a642a6b296a29696a4a96442b964b886a964a9a39791a4))).map Grid.toRows)
private def box30314_7_gram11_run0 : Option (Grid 12) := box30314_7_gram11_run0Rows.map Grid.ofRows
private theorem box30314_7_gram11_run0_eq : (box30314_7_gram1_right.bind (run row30314Orientation.signs 12 0x82a642a6b296a29696a4a96442b964b886a964a9a39791a4)) = box30314_7_gram11_run0 := by decide +kernel

private theorem box30314_7_gram11_run : box30314_7_gram1_right.bind (run row30314Orientation.signs 12 0x82a642a6b296a29696a4a96442b964b886a964a9a39791a4) = box30314_7_gram11_run0 :=
  box30314_7_gram11_run0_eq

private def box30314_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_7_gram11_run0 0 0 8 9 (67167443027604) false).map Grid.toRows)
private def box30314_7_gram11_left : Option (Grid 12) := box30314_7_gram11_leftRows.map Grid.ofRows
private theorem box30314_7_gram11_left_eq : splitChild? row30314Orientation.signs box30314_7_gram11_run0 0 0 8 9 (67167443027604) false = box30314_7_gram11_left := by decide +kernel

private def box30314_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_7_gram11_run0 0 0 8 9 (67167443027604) true).map Grid.toRows)
private def box30314_7_gram11_right : Option (Grid 12) := box30314_7_gram11_rightRows.map Grid.ofRows
private theorem box30314_7_gram11_right_eq : splitChild? row30314Orientation.signs box30314_7_gram11_run0 0 0 8 9 (67167443027604) true = box30314_7_gram11_right := by decide +kernel

private def box30314_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_7_gram11_left.bind (run row30314Orientation.signs 20 0x3210329893a721944251213031ba21baba985498a398329893a78296829598b4b19454b8b498a398))).map Grid.toRows)
private def box30314_7_gram12_run0 : Option (Grid 12) := box30314_7_gram12_run0Rows.map Grid.ofRows
private theorem box30314_7_gram12_run0_eq : (box30314_7_gram11_left.bind (run row30314Orientation.signs 20 0x3210329893a721944251213031ba21baba985498a398329893a78296829598b4b19454b8b498a398)) = box30314_7_gram12_run0 := by decide +kernel

private theorem box30314_7_gram12_run : box30314_7_gram11_left.bind (run row30314Orientation.signs 20 0x3210329893a721944251213031ba21baba985498a398329893a78296829598b4b19454b8b498a398) = box30314_7_gram12_run0 :=
  box30314_7_gram12_run0_eq

def box30314_7_gram12 : Tree 12 := .close 20 0x3210329893a721944251213031ba21baba985498a398329893a78296829598b4b19454b8b498a398
private theorem box30314_7_gram12_checked : box30314_7_gram12.checkToFrom row30314Orientation.signs (fun _ => false) box30314_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box30314_7_gram12_run (by decide +kernel)

private def box30314_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_7_gram11_right.bind (run row30314Orientation.signs 24 0x93212130312032103296219496b363924251321031ba63a8219893a782a68296b1a4b19486a954b8ba98b498a3988194))).map Grid.toRows)
private def box30314_7_gram13_run0 : Option (Grid 12) := box30314_7_gram13_run0Rows.map Grid.ofRows
private theorem box30314_7_gram13_run0_eq : (box30314_7_gram11_right.bind (run row30314Orientation.signs 24 0x93212130312032103296219496b363924251321031ba63a8219893a782a68296b1a4b19486a954b8ba98b498a3988194)) = box30314_7_gram13_run0 := by decide +kernel

private theorem box30314_7_gram13_run : box30314_7_gram11_right.bind (run row30314Orientation.signs 24 0x93212130312032103296219496b363924251321031ba63a8219893a782a68296b1a4b19486a954b8ba98b498a3988194) = box30314_7_gram13_run0 :=
  box30314_7_gram13_run0_eq

def box30314_7_gram13 : Tree 12 := .close 24 0x93212130312032103296219496b363924251321031ba63a8219893a782a68296b1a4b19486a954b8ba98b498a3988194
private theorem box30314_7_gram13_checked : box30314_7_gram13.checkToFrom row30314Orientation.signs (fun _ => false) box30314_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box30314_7_gram13_run (by decide +kernel)

def box30314_7_gram11 : Tree 12 := .split 12 0x82a642a6b296a29696a4a96442b964b886a964a9a39791a4 8 9 (67167443027604) box30314_7_gram12 box30314_7_gram13
private theorem box30314_7_gram11_checked : box30314_7_gram11.checkToFrom row30314Orientation.signs (fun _ => false) box30314_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box30314_7_gram11_run box30314_7_gram11_left_eq box30314_7_gram11_right_eq box30314_7_gram12_checked box30314_7_gram13_checked

def box30314_7_gram1 : Tree 12 := .split 1 0xb498 9 10 (115383091528045) box30314_7_gram2 box30314_7_gram11
private theorem box30314_7_gram1_checked : box30314_7_gram1.checkToFrom row30314Orientation.signs (fun _ => false) box30314_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30314_7_gram1_run box30314_7_gram1_left_eq box30314_7_gram1_right_eq box30314_7_gram2_checked box30314_7_gram11_checked

private def box30314_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_7_gram0_right.bind (run row30314Orientation.signs 14 0x31a8a39871a48194985353a7719586a97598a39853988295a9859185))).map Grid.toRows)
private def box30314_7_gram14_run0 : Option (Grid 12) := box30314_7_gram14_run0Rows.map Grid.ofRows
private theorem box30314_7_gram14_run0_eq : (box30314_7_gram0_right.bind (run row30314Orientation.signs 14 0x31a8a39871a48194985353a7719586a97598a39853988295a9859185)) = box30314_7_gram14_run0 := by decide +kernel

private theorem box30314_7_gram14_run : box30314_7_gram0_right.bind (run row30314Orientation.signs 14 0x31a8a39871a48194985353a7719586a97598a39853988295a9859185) = box30314_7_gram14_run0 :=
  box30314_7_gram14_run0_eq

private def box30314_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_7_gram14_run0 0 0 9 10 (80582887397727) false).map Grid.toRows)
private def box30314_7_gram14_left : Option (Grid 12) := box30314_7_gram14_leftRows.map Grid.ofRows
private theorem box30314_7_gram14_left_eq : splitChild? row30314Orientation.signs box30314_7_gram14_run0 0 0 9 10 (80582887397727) false = box30314_7_gram14_left := by decide +kernel

private def box30314_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_7_gram14_run0 0 0 9 10 (80582887397727) true).map Grid.toRows)
private def box30314_7_gram14_right : Option (Grid 12) := box30314_7_gram14_rightRows.map Grid.ofRows
private theorem box30314_7_gram14_right_eq : splitChild? row30314Orientation.signs box30314_7_gram14_run0 0 0 9 10 (80582887397727) true = box30314_7_gram14_right := by decide +kernel

private def box30314_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_7_gram14_left.bind (run row30314Orientation.signs 21 0x82b6b2a6b285ba939382867287a1a381a25182513120321071a921a982a672a591a5a295a195719591a4))).map Grid.toRows)
private def box30314_7_gram15_run0 : Option (Grid 12) := box30314_7_gram15_run0Rows.map Grid.ofRows
private theorem box30314_7_gram15_run0_eq : (box30314_7_gram14_left.bind (run row30314Orientation.signs 21 0x82b6b2a6b285ba939382867287a1a381a25182513120321071a921a982a672a591a5a295a195719591a4)) = box30314_7_gram15_run0 := by decide +kernel

private theorem box30314_7_gram15_run : box30314_7_gram14_left.bind (run row30314Orientation.signs 21 0x82b6b2a6b285ba939382867287a1a381a25182513120321071a921a982a672a591a5a295a195719591a4) = box30314_7_gram15_run0 :=
  box30314_7_gram15_run0_eq

def box30314_7_gram15 : Tree 12 := .close 21 0x82b6b2a6b285ba939382867287a1a381a25182513120321071a921a982a672a591a5a295a195719591a4
private theorem box30314_7_gram15_checked : box30314_7_gram15.checkToFrom row30314Orientation.signs (fun _ => false) box30314_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box30314_7_gram15_run (by decide +kernel)

private def box30314_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_7_gram14_right.bind (run row30314Orientation.signs 18 0x82518231213031203210218782967296329696b363a893a782a6a29587a386a9a39898a4))).map Grid.toRows)
private def box30314_7_gram16_run0 : Option (Grid 12) := box30314_7_gram16_run0Rows.map Grid.ofRows
private theorem box30314_7_gram16_run0_eq : (box30314_7_gram14_right.bind (run row30314Orientation.signs 18 0x82518231213031203210218782967296329696b363a893a782a6a29587a386a9a39898a4)) = box30314_7_gram16_run0 := by decide +kernel

private theorem box30314_7_gram16_run : box30314_7_gram14_right.bind (run row30314Orientation.signs 18 0x82518231213031203210218782967296329696b363a893a782a6a29587a386a9a39898a4) = box30314_7_gram16_run0 :=
  box30314_7_gram16_run0_eq

def box30314_7_gram16 : Tree 12 := .close 18 0x82518231213031203210218782967296329696b363a893a782a6a29587a386a9a39898a4
private theorem box30314_7_gram16_checked : box30314_7_gram16.checkToFrom row30314Orientation.signs (fun _ => false) box30314_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box30314_7_gram16_run (by decide +kernel)

def box30314_7_gram14 : Tree 12 := .split 14 0x31a8a39871a48194985353a7719586a97598a39853988295a9859185 9 10 (80582887397727) box30314_7_gram15 box30314_7_gram16
private theorem box30314_7_gram14_checked : box30314_7_gram14.checkToFrom row30314Orientation.signs (fun _ => false) box30314_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30314_7_gram14_run box30314_7_gram14_left_eq box30314_7_gram14_right_eq box30314_7_gram15_checked box30314_7_gram16_checked

def box30314_7_gram0 : Tree 12 := .split 0 0x0 8 9 (113188284582429) box30314_7_gram1 box30314_7_gram14
private theorem box30314_7_gram0_checked : box30314_7_gram0.checkToFrom row30314Orientation.signs (fun _ => false) box30314_7_start = true :=
  Tree.checkToFrom_split_eq box30314_7_gram0_run box30314_7_gram0_left_eq box30314_7_gram0_right_eq box30314_7_gram1_checked box30314_7_gram14_checked

def box30314_7 : CoherenceTree 12 := .box box30314_7_gram0

theorem box30314_7_checked : box30314_7.withAngles row30314Pattern row30314Orientation.signs row30314Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30314Pattern) (s := row30314Orientation.signs) (cuts := row30314Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box30314_7_gram0)
    box30314_7_start_eq box30314_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
