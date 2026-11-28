module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10458 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10458_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10458Pattern row10458Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box10458_7_start : Option (Grid 12) := box10458_7_startRows.map Grid.ofRows
private theorem box10458_7_start_eq : (some (angleStart row10458Pattern row10458Cuts (207112806300908, 207482242207841))) = box10458_7_start := by decide +kernel

private def box10458_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_7_start.bind (run row10458Orientation.signs 8 0x4271213086bab4a84297429692763270))).map Grid.toRows)
private def box10458_7_gram0_run0 : Option (Grid 12) := box10458_7_gram0_run0Rows.map Grid.ofRows
private theorem box10458_7_gram0_run0_eq : (box10458_7_start.bind (run row10458Orientation.signs 8 0x4271213086bab4a84297429692763270)) = box10458_7_gram0_run0 := by decide +kernel

private theorem box10458_7_gram0_run : box10458_7_start.bind (run row10458Orientation.signs 8 0x4271213086bab4a84297429692763270) = box10458_7_gram0_run0 :=
  box10458_7_gram0_run0_eq

private def box10458_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_7_gram0_run0 0 0 3 9 (-121260085306657) false).map Grid.toRows)
private def box10458_7_gram0_left : Option (Grid 12) := box10458_7_gram0_leftRows.map Grid.ofRows
private theorem box10458_7_gram0_left_eq : splitChild? row10458Orientation.signs box10458_7_gram0_run0 0 0 3 9 (-121260085306657) false = box10458_7_gram0_left := by decide +kernel

private def box10458_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_7_gram0_run0 0 0 3 9 (-121260085306657) true).map Grid.toRows)
private def box10458_7_gram0_right : Option (Grid 12) := box10458_7_gram0_rightRows.map Grid.ofRows
private theorem box10458_7_gram0_right_eq : splitChild? row10458Orientation.signs box10458_7_gram0_run0 0 0 3 9 (-121260085306657) true = box10458_7_gram0_right := by decide +kernel

private def box10458_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_7_gram0_left.bind (run row10458Orientation.signs 4 0x4380403190834391))).map Grid.toRows)
private def box10458_7_gram1_run0 : Option (Grid 12) := box10458_7_gram1_run0Rows.map Grid.ofRows
private theorem box10458_7_gram1_run0_eq : (box10458_7_gram0_left.bind (run row10458Orientation.signs 4 0x4380403190834391)) = box10458_7_gram1_run0 := by decide +kernel

private theorem box10458_7_gram1_run : box10458_7_gram0_left.bind (run row10458Orientation.signs 4 0x4380403190834391) = box10458_7_gram1_run0 :=
  box10458_7_gram1_run0_eq

private def box10458_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_7_gram1_run0 0 0 3 9 (-164371163757249) false).map Grid.toRows)
private def box10458_7_gram1_left : Option (Grid 12) := box10458_7_gram1_leftRows.map Grid.ofRows
private theorem box10458_7_gram1_left_eq : splitChild? row10458Orientation.signs box10458_7_gram1_run0 0 0 3 9 (-164371163757249) false = box10458_7_gram1_left := by decide +kernel

private def box10458_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_7_gram1_run0 0 0 3 9 (-164371163757249) true).map Grid.toRows)
private def box10458_7_gram1_right : Option (Grid 12) := box10458_7_gram1_rightRows.map Grid.ofRows
private theorem box10458_7_gram1_right_eq : splitChild? row10458Orientation.signs box10458_7_gram1_run0 0 0 3 9 (-164371163757249) true = box10458_7_gram1_right := by decide +kernel

private def box10458_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_7_gram1_left.bind (run row10458Orientation.signs 1 0x9043))).map Grid.toRows)
private def box10458_7_gram2_run0 : Option (Grid 12) := box10458_7_gram2_run0Rows.map Grid.ofRows
private theorem box10458_7_gram2_run0_eq : (box10458_7_gram1_left.bind (run row10458Orientation.signs 1 0x9043)) = box10458_7_gram2_run0 := by decide +kernel

private theorem box10458_7_gram2_run : box10458_7_gram1_left.bind (run row10458Orientation.signs 1 0x9043) = box10458_7_gram2_run0 :=
  box10458_7_gram2_run0_eq

def box10458_7_gram2 : Tree 12 := .close 1 0x9043
private theorem box10458_7_gram2_checked : box10458_7_gram2.checkToFrom row10458Orientation.signs (fun _ => false) box10458_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box10458_7_gram2_run (by decide +kernel)

private def box10458_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_7_gram1_right.bind (run row10458Orientation.signs 1 0x7093))).map Grid.toRows)
private def box10458_7_gram3_run0 : Option (Grid 12) := box10458_7_gram3_run0Rows.map Grid.ofRows
private theorem box10458_7_gram3_run0_eq : (box10458_7_gram1_right.bind (run row10458Orientation.signs 1 0x7093)) = box10458_7_gram3_run0 := by decide +kernel

private theorem box10458_7_gram3_run : box10458_7_gram1_right.bind (run row10458Orientation.signs 1 0x7093) = box10458_7_gram3_run0 :=
  box10458_7_gram3_run0_eq

private def box10458_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_7_gram3_run0 0 0 3 4 (86943777517825) false).map Grid.toRows)
private def box10458_7_gram3_left : Option (Grid 12) := box10458_7_gram3_leftRows.map Grid.ofRows
private theorem box10458_7_gram3_left_eq : splitChild? row10458Orientation.signs box10458_7_gram3_run0 0 0 3 4 (86943777517825) false = box10458_7_gram3_left := by decide +kernel

private def box10458_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_7_gram3_run0 0 0 3 4 (86943777517825) true).map Grid.toRows)
private def box10458_7_gram3_right : Option (Grid 12) := box10458_7_gram3_rightRows.map Grid.ofRows
private theorem box10458_7_gram3_right_eq : splitChild? row10458Orientation.signs box10458_7_gram3_run0 0 0 3 4 (86943777517825) true = box10458_7_gram3_right := by decide +kernel

private def box10458_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_7_gram3_left.bind (run row10458Orientation.signs 32 0xa19882b6a094b254b4a3718398734270874087a9b3a8a398a39770438291a741a041823140314380a1989873814380438241403143804270217087404083804370434031))).map Grid.toRows)
private def box10458_7_gram4_run0 : Option (Grid 12) := box10458_7_gram4_run0Rows.map Grid.ofRows
private theorem box10458_7_gram4_run0_eq : (box10458_7_gram3_left.bind (run row10458Orientation.signs 32 0xa19882b6a094b254b4a3718398734270874087a9b3a8a398a39770438291a741a041823140314380a1989873814380438241403143804270217087404083804370434031)) = box10458_7_gram4_run0 := by decide +kernel

private def box10458_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_7_gram4_run0.bind (run row10458Orientation.signs 2 0xa19882b6))).map Grid.toRows)
private def box10458_7_gram4_run32 : Option (Grid 12) := box10458_7_gram4_run32Rows.map Grid.ofRows
private theorem box10458_7_gram4_run32_eq : (box10458_7_gram4_run0.bind (run row10458Orientation.signs 2 0xa19882b6)) = box10458_7_gram4_run32 := by decide +kernel

private theorem box10458_7_gram4_run : box10458_7_gram3_left.bind (run row10458Orientation.signs 34 0xa19882b6a094b254b4a3718398734270874087a9b3a8a398a39770438291a741a041823140314380a1989873814380438241403143804270217087404083804370434031) = box10458_7_gram4_run32 :=
  run_from_eq row10458Orientation.signs 32 2 0xa19882b6a094b254b4a3718398734270874087a9b3a8a398a39770438291a741a041823140314380a1989873814380438241403143804270217087404083804370434031 box10458_7_gram4_run0_eq (box10458_7_gram4_run32_eq)

private def box10458_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_7_gram4_run32 0 0 3 9 (-142815624531953) false).map Grid.toRows)
private def box10458_7_gram4_left : Option (Grid 12) := box10458_7_gram4_leftRows.map Grid.ofRows
private theorem box10458_7_gram4_left_eq : splitChild? row10458Orientation.signs box10458_7_gram4_run32 0 0 3 9 (-142815624531953) false = box10458_7_gram4_left := by decide +kernel

private def box10458_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_7_gram4_run32 0 0 3 9 (-142815624531953) true).map Grid.toRows)
private def box10458_7_gram4_right : Option (Grid 12) := box10458_7_gram4_rightRows.map Grid.ofRows
private theorem box10458_7_gram4_right_eq : splitChild? row10458Orientation.signs box10458_7_gram4_run32 0 0 3 9 (-142815624531953) true = box10458_7_gram4_right := by decide +kernel

private def box10458_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_7_gram4_left.bind (run row10458Orientation.signs 32 0xb0a5b084a084507454a350a24031a8b0a2b0b4a054a0b2a0ba804380a840a340a240a0b8b0a8a043b0625062b2918031427021709130b9a860a8b198a098a39753979286a09470949574b9a38193b18390839873a74190318270))).map Grid.toRows)
private def box10458_7_gram5_run0 : Option (Grid 12) := box10458_7_gram5_run0Rows.map Grid.ofRows
private theorem box10458_7_gram5_run0_eq : (box10458_7_gram4_left.bind (run row10458Orientation.signs 32 0xb0a5b084a084507454a350a24031a8b0a2b0b4a054a0b2a0ba804380a840a340a240a0b8b0a8a043b0625062b2918031427021709130b9a860a8b198a098a39753979286a09470949574b9a38193b18390839873a74190318270)) = box10458_7_gram5_run0 := by decide +kernel

private def box10458_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_7_gram5_run0.bind (run row10458Orientation.signs 13 0xb0a5b084a084507454a350a24031a8b0a2b0b4a054a0b2a0ba80))).map Grid.toRows)
private def box10458_7_gram5_run32 : Option (Grid 12) := box10458_7_gram5_run32Rows.map Grid.ofRows
private theorem box10458_7_gram5_run32_eq : (box10458_7_gram5_run0.bind (run row10458Orientation.signs 13 0xb0a5b084a084507454a350a24031a8b0a2b0b4a054a0b2a0ba80)) = box10458_7_gram5_run32 := by decide +kernel

private theorem box10458_7_gram5_run : box10458_7_gram4_left.bind (run row10458Orientation.signs 45 0xb0a5b084a084507454a350a24031a8b0a2b0b4a054a0b2a0ba804380a840a340a240a0b8b0a8a043b0625062b2918031427021709130b9a860a8b198a098a39753979286a09470949574b9a38193b18390839873a74190318270) = box10458_7_gram5_run32 :=
  run_from_eq row10458Orientation.signs 32 13 0xb0a5b084a084507454a350a24031a8b0a2b0b4a054a0b2a0ba804380a840a340a240a0b8b0a8a043b0625062b2918031427021709130b9a860a8b198a098a39753979286a09470949574b9a38193b18390839873a74190318270 box10458_7_gram5_run0_eq (box10458_7_gram5_run32_eq)

def box10458_7_gram5 : Tree 12 := .close 45 0xb0a5b084a084507454a350a24031a8b0a2b0b4a054a0b2a0ba804380a840a340a240a0b8b0a8a043b0625062b2918031427021709130b9a860a8b198a098a39753979286a09470949574b9a38193b18390839873a74190318270
private theorem box10458_7_gram5_checked : box10458_7_gram5.checkToFrom row10458Orientation.signs (fun _ => false) box10458_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box10458_7_gram5_run (by decide +kernel)

private def box10458_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_7_gram4_right.bind (run row10458Orientation.signs 32 0xb3a4b384b480b4a8b0a8b062b291a8b0ba809286b9a3b062b291ba8086bab3a8b0a8b1989286b9a3a8b0ba8082b6b062b291b0a860a8b1989286b9a3a043b3a8a39782b6b291a7412170b1989286b184b084b9a3b4a3a1837183b083b3a8a398a098a397879398739073a741))).map Grid.toRows)
private def box10458_7_gram6_run0 : Option (Grid 12) := box10458_7_gram6_run0Rows.map Grid.ofRows
private theorem box10458_7_gram6_run0_eq : (box10458_7_gram4_right.bind (run row10458Orientation.signs 32 0xb3a4b384b480b4a8b0a8b062b291a8b0ba809286b9a3b062b291ba8086bab3a8b0a8b1989286b9a3a8b0ba8082b6b062b291b0a860a8b1989286b9a3a043b3a8a39782b6b291a7412170b1989286b184b084b9a3b4a3a1837183b083b3a8a398a098a397879398739073a741)) = box10458_7_gram6_run0 := by decide +kernel

private def box10458_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_7_gram6_run0.bind (run row10458Orientation.signs 22 0xb3a4b384b480b4a8b0a8b062b291a8b0ba809286b9a3b062b291ba8086bab3a8b0a8b1989286b9a3a8b0ba80))).map Grid.toRows)
private def box10458_7_gram6_run32 : Option (Grid 12) := box10458_7_gram6_run32Rows.map Grid.ofRows
private theorem box10458_7_gram6_run32_eq : (box10458_7_gram6_run0.bind (run row10458Orientation.signs 22 0xb3a4b384b480b4a8b0a8b062b291a8b0ba809286b9a3b062b291ba8086bab3a8b0a8b1989286b9a3a8b0ba80)) = box10458_7_gram6_run32 := by decide +kernel

private theorem box10458_7_gram6_run : box10458_7_gram4_right.bind (run row10458Orientation.signs 54 0xb3a4b384b480b4a8b0a8b062b291a8b0ba809286b9a3b062b291ba8086bab3a8b0a8b1989286b9a3a8b0ba8082b6b062b291b0a860a8b1989286b9a3a043b3a8a39782b6b291a7412170b1989286b184b084b9a3b4a3a1837183b083b3a8a398a098a397879398739073a741) = box10458_7_gram6_run32 :=
  run_from_eq row10458Orientation.signs 32 22 0xb3a4b384b480b4a8b0a8b062b291a8b0ba809286b9a3b062b291ba8086bab3a8b0a8b1989286b9a3a8b0ba8082b6b062b291b0a860a8b1989286b9a3a043b3a8a39782b6b291a7412170b1989286b184b084b9a3b4a3a1837183b083b3a8a398a098a397879398739073a741 box10458_7_gram6_run0_eq (box10458_7_gram6_run32_eq)

def box10458_7_gram6 : Tree 12 := .close 54 0xb3a4b384b480b4a8b0a8b062b291a8b0ba809286b9a3b062b291ba8086bab3a8b0a8b1989286b9a3a8b0ba8082b6b062b291b0a860a8b1989286b9a3a043b3a8a39782b6b291a7412170b1989286b184b084b9a3b4a3a1837183b083b3a8a398a098a397879398739073a741
private theorem box10458_7_gram6_checked : box10458_7_gram6.checkToFrom row10458Orientation.signs (fun _ => false) box10458_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box10458_7_gram6_run (by decide +kernel)

def box10458_7_gram4 : Tree 12 := .split 34 0xa19882b6a094b254b4a3718398734270874087a9b3a8a398a39770438291a741a041823140314380a1989873814380438241403143804270217087404083804370434031 3 9 (-142815624531953) box10458_7_gram5 box10458_7_gram6
private theorem box10458_7_gram4_checked : box10458_7_gram4.checkToFrom row10458Orientation.signs (fun _ => false) box10458_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box10458_7_gram4_run box10458_7_gram4_left_eq box10458_7_gram4_right_eq box10458_7_gram5_checked box10458_7_gram6_checked

private def box10458_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_7_gram3_right.bind (run row10458Orientation.signs 1 0x9043))).map Grid.toRows)
private def box10458_7_gram7_run0 : Option (Grid 12) := box10458_7_gram7_run0Rows.map Grid.ofRows
private theorem box10458_7_gram7_run0_eq : (box10458_7_gram3_right.bind (run row10458Orientation.signs 1 0x9043)) = box10458_7_gram7_run0 := by decide +kernel

private theorem box10458_7_gram7_run : box10458_7_gram3_right.bind (run row10458Orientation.signs 1 0x9043) = box10458_7_gram7_run0 :=
  box10458_7_gram7_run0_eq

def box10458_7_gram7 : Tree 12 := .close 1 0x9043
private theorem box10458_7_gram7_checked : box10458_7_gram7.checkToFrom row10458Orientation.signs (fun _ => false) box10458_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box10458_7_gram7_run (by decide +kernel)

def box10458_7_gram3 : Tree 12 := .split 1 0x7093 3 4 (86943777517825) box10458_7_gram4 box10458_7_gram7
private theorem box10458_7_gram3_checked : box10458_7_gram3.checkToFrom row10458Orientation.signs (fun _ => false) box10458_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box10458_7_gram3_run box10458_7_gram3_left_eq box10458_7_gram3_right_eq box10458_7_gram4_checked box10458_7_gram7_checked

def box10458_7_gram1 : Tree 12 := .split 4 0x4380403190834391 3 9 (-164371163757249) box10458_7_gram2 box10458_7_gram3
private theorem box10458_7_gram1_checked : box10458_7_gram1.checkToFrom row10458Orientation.signs (fun _ => false) box10458_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box10458_7_gram1_run box10458_7_gram1_left_eq box10458_7_gram1_right_eq box10458_7_gram2_checked box10458_7_gram3_checked

private def box10458_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_7_gram0_right.bind (run row10458Orientation.signs 14 0x40314380431040314380431040314380431040314380431040314380))).map Grid.toRows)
private def box10458_7_gram8_run0 : Option (Grid 12) := box10458_7_gram8_run0Rows.map Grid.ofRows
private theorem box10458_7_gram8_run0_eq : (box10458_7_gram0_right.bind (run row10458Orientation.signs 14 0x40314380431040314380431040314380431040314380431040314380)) = box10458_7_gram8_run0 := by decide +kernel

private theorem box10458_7_gram8_run : box10458_7_gram0_right.bind (run row10458Orientation.signs 14 0x40314380431040314380431040314380431040314380431040314380) = box10458_7_gram8_run0 :=
  box10458_7_gram8_run0_eq

private def box10458_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_7_gram8_run0 0 0 3 4 (95465932855418) false).map Grid.toRows)
private def box10458_7_gram8_left : Option (Grid 12) := box10458_7_gram8_leftRows.map Grid.ofRows
private theorem box10458_7_gram8_left_eq : splitChild? row10458Orientation.signs box10458_7_gram8_run0 0 0 3 4 (95465932855418) false = box10458_7_gram8_left := by decide +kernel

private def box10458_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_7_gram8_run0 0 0 3 4 (95465932855418) true).map Grid.toRows)
private def box10458_7_gram8_right : Option (Grid 12) := box10458_7_gram8_rightRows.map Grid.ofRows
private theorem box10458_7_gram8_right_eq : splitChild? row10458Orientation.signs box10458_7_gram8_run0 0 0 3 4 (95465932855418) true = box10458_7_gram8_right := by decide +kernel

private def box10458_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_7_gram8_left.bind (run row10458Orientation.signs 10 0x9071327087407043824190414031438081434031))).map Grid.toRows)
private def box10458_7_gram9_run0 : Option (Grid 12) := box10458_7_gram9_run0Rows.map Grid.ofRows
private theorem box10458_7_gram9_run0_eq : (box10458_7_gram8_left.bind (run row10458Orientation.signs 10 0x9071327087407043824190414031438081434031)) = box10458_7_gram9_run0 := by decide +kernel

private theorem box10458_7_gram9_run : box10458_7_gram8_left.bind (run row10458Orientation.signs 10 0x9071327087407043824190414031438081434031) = box10458_7_gram9_run0 :=
  box10458_7_gram9_run0_eq

private def box10458_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_7_gram9_run0 0 0 3 9 (-78149006856065) false).map Grid.toRows)
private def box10458_7_gram9_left : Option (Grid 12) := box10458_7_gram9_leftRows.map Grid.ofRows
private theorem box10458_7_gram9_left_eq : splitChild? row10458Orientation.signs box10458_7_gram9_run0 0 0 3 9 (-78149006856065) false = box10458_7_gram9_left := by decide +kernel

private def box10458_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_7_gram9_run0 0 0 3 9 (-78149006856065) true).map Grid.toRows)
private def box10458_7_gram9_right : Option (Grid 12) := box10458_7_gram9_rightRows.map Grid.ofRows
private theorem box10458_7_gram9_right_eq : splitChild? row10458Orientation.signs box10458_7_gram9_run0 0 0 3 9 (-78149006856065) true = box10458_7_gram9_right := by decide +kernel

private def box10458_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_7_gram9_left.bind (run row10458Orientation.signs 1 0x6397))).map Grid.toRows)
private def box10458_7_gram10_run0 : Option (Grid 12) := box10458_7_gram10_run0Rows.map Grid.ofRows
private theorem box10458_7_gram10_run0_eq : (box10458_7_gram9_left.bind (run row10458Orientation.signs 1 0x6397)) = box10458_7_gram10_run0 := by decide +kernel

private theorem box10458_7_gram10_run : box10458_7_gram9_left.bind (run row10458Orientation.signs 1 0x6397) = box10458_7_gram10_run0 :=
  box10458_7_gram10_run0_eq

private def box10458_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_7_gram10_run0 0 0 3 4 (72164010372273) false).map Grid.toRows)
private def box10458_7_gram10_left : Option (Grid 12) := box10458_7_gram10_leftRows.map Grid.ofRows
private theorem box10458_7_gram10_left_eq : splitChild? row10458Orientation.signs box10458_7_gram10_run0 0 0 3 4 (72164010372273) false = box10458_7_gram10_left := by decide +kernel

private def box10458_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_7_gram10_run0 0 0 3 4 (72164010372273) true).map Grid.toRows)
private def box10458_7_gram10_right : Option (Grid 12) := box10458_7_gram10_rightRows.map Grid.ofRows
private theorem box10458_7_gram10_right_eq : splitChild? row10458Orientation.signs box10458_7_gram10_run0 0 0 3 4 (72164010372273) true = box10458_7_gram10_right := by decide +kernel

private def box10458_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_7_gram10_left.bind (run row10458Orientation.signs 25 0x8210219882969286927180312170984082b6b254718387438143904182314380427021703240983040839073814380437043))).map Grid.toRows)
private def box10458_7_gram11_run0 : Option (Grid 12) := box10458_7_gram11_run0Rows.map Grid.ofRows
private theorem box10458_7_gram11_run0_eq : (box10458_7_gram10_left.bind (run row10458Orientation.signs 25 0x8210219882969286927180312170984082b6b254718387438143904182314380427021703240983040839073814380437043)) = box10458_7_gram11_run0 := by decide +kernel

private theorem box10458_7_gram11_run : box10458_7_gram10_left.bind (run row10458Orientation.signs 25 0x8210219882969286927180312170984082b6b254718387438143904182314380427021703240983040839073814380437043) = box10458_7_gram11_run0 :=
  box10458_7_gram11_run0_eq

def box10458_7_gram11 : Tree 12 := .close 25 0x8210219882969286927180312170984082b6b254718387438143904182314380427021703240983040839073814380437043
private theorem box10458_7_gram11_checked : box10458_7_gram11.checkToFrom row10458Orientation.signs (fun _ => false) box10458_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box10458_7_gram11_run (by decide +kernel)

private def box10458_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_7_gram10_right.bind (run row10458Orientation.signs 16 0x8231a7403240a042a3418241a04142702170a198718398739073874370434031))).map Grid.toRows)
private def box10458_7_gram12_run0 : Option (Grid 12) := box10458_7_gram12_run0Rows.map Grid.ofRows
private theorem box10458_7_gram12_run0_eq : (box10458_7_gram10_right.bind (run row10458Orientation.signs 16 0x8231a7403240a042a3418241a04142702170a198718398739073874370434031)) = box10458_7_gram12_run0 := by decide +kernel

private theorem box10458_7_gram12_run : box10458_7_gram10_right.bind (run row10458Orientation.signs 16 0x8231a7403240a042a3418241a04142702170a198718398739073874370434031) = box10458_7_gram12_run0 :=
  box10458_7_gram12_run0_eq

private def box10458_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_7_gram12_run0 0 0 3 9 (-99704546081361) false).map Grid.toRows)
private def box10458_7_gram12_left : Option (Grid 12) := box10458_7_gram12_leftRows.map Grid.ofRows
private theorem box10458_7_gram12_left_eq : splitChild? row10458Orientation.signs box10458_7_gram12_run0 0 0 3 9 (-99704546081361) false = box10458_7_gram12_left := by decide +kernel

private def box10458_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_7_gram12_run0 0 0 3 9 (-99704546081361) true).map Grid.toRows)
private def box10458_7_gram12_right : Option (Grid 12) := box10458_7_gram12_rightRows.map Grid.ofRows
private theorem box10458_7_gram12_right_eq : splitChild? row10458Orientation.signs box10458_7_gram12_run0 0 0 3 9 (-99704546081361) true = box10458_7_gram12_right := by decide +kernel

private def box10458_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_7_gram12_left.bind (run row10458Orientation.signs 32 0xb2a33240a2944296928682b6b2a38291324042969286a341b3a860a8a39782b6b084b4a3b2a3a183b083a741a341b3a8a098a397a197a29471838291a741a041a198a094879398739031))).map Grid.toRows)
private def box10458_7_gram13_run0 : Option (Grid 12) := box10458_7_gram13_run0Rows.map Grid.ofRows
private theorem box10458_7_gram13_run0_eq : (box10458_7_gram12_left.bind (run row10458Orientation.signs 32 0xb2a33240a2944296928682b6b2a38291324042969286a341b3a860a8a39782b6b084b4a3b2a3a183b083a741a341b3a8a098a397a197a29471838291a741a041a198a094879398739031)) = box10458_7_gram13_run0 := by decide +kernel

private def box10458_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_7_gram13_run0.bind (run row10458Orientation.signs 5 0xb2a33240a29442969286))).map Grid.toRows)
private def box10458_7_gram13_run32 : Option (Grid 12) := box10458_7_gram13_run32Rows.map Grid.ofRows
private theorem box10458_7_gram13_run32_eq : (box10458_7_gram13_run0.bind (run row10458Orientation.signs 5 0xb2a33240a29442969286)) = box10458_7_gram13_run32 := by decide +kernel

private theorem box10458_7_gram13_run : box10458_7_gram12_left.bind (run row10458Orientation.signs 37 0xb2a33240a2944296928682b6b2a38291324042969286a341b3a860a8a39782b6b084b4a3b2a3a183b083a741a341b3a8a098a397a197a29471838291a741a041a198a094879398739031) = box10458_7_gram13_run32 :=
  run_from_eq row10458Orientation.signs 32 5 0xb2a33240a2944296928682b6b2a38291324042969286a341b3a860a8a39782b6b084b4a3b2a3a183b083a741a341b3a8a098a397a197a29471838291a741a041a198a094879398739031 box10458_7_gram13_run0_eq (box10458_7_gram13_run32_eq)

private def box10458_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_7_gram13_run32 0 0 3 4 (83814971613845) false).map Grid.toRows)
private def box10458_7_gram13_left : Option (Grid 12) := box10458_7_gram13_leftRows.map Grid.ofRows
private theorem box10458_7_gram13_left_eq : splitChild? row10458Orientation.signs box10458_7_gram13_run32 0 0 3 4 (83814971613845) false = box10458_7_gram13_left := by decide +kernel

private def box10458_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_7_gram13_run32 0 0 3 4 (83814971613845) true).map Grid.toRows)
private def box10458_7_gram13_right : Option (Grid 12) := box10458_7_gram13_rightRows.map Grid.ofRows
private theorem box10458_7_gram13_right_eq : splitChild? row10458Orientation.signs box10458_7_gram13_run32 0 0 3 4 (83814971613845) true = box10458_7_gram13_right := by decide +kernel

private def box10458_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_7_gram13_left.bind (run row10458Orientation.signs 25 0xb480b420b4a8b0a842969286b2a3a2439271a8b0ba804270217032406420b0a8718398738743a04380437043b062a3414031))).map Grid.toRows)
private def box10458_7_gram14_run0 : Option (Grid 12) := box10458_7_gram14_run0Rows.map Grid.ofRows
private theorem box10458_7_gram14_run0_eq : (box10458_7_gram13_left.bind (run row10458Orientation.signs 25 0xb480b420b4a8b0a842969286b2a3a2439271a8b0ba804270217032406420b0a8718398738743a04380437043b062a3414031)) = box10458_7_gram14_run0 := by decide +kernel

private theorem box10458_7_gram14_run : box10458_7_gram13_left.bind (run row10458Orientation.signs 25 0xb480b420b4a8b0a842969286b2a3a2439271a8b0ba804270217032406420b0a8718398738743a04380437043b062a3414031) = box10458_7_gram14_run0 :=
  box10458_7_gram14_run0_eq

def box10458_7_gram14 : Tree 12 := .close 25 0xb480b420b4a8b0a842969286b2a3a2439271a8b0ba804270217032406420b0a8718398738743a04380437043b062a3414031
private theorem box10458_7_gram14_checked : box10458_7_gram14.checkToFrom row10458Orientation.signs (fun _ => false) box10458_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box10458_7_gram14_run (by decide +kernel)

private def box10458_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_7_gram13_right.bind (run row10458Orientation.signs 15 0xa042a2b042b0b4a0b2a0ba80b480a240a0b8b0a8a0438043b062a3414031))).map Grid.toRows)
private def box10458_7_gram15_run0 : Option (Grid 12) := box10458_7_gram15_run0Rows.map Grid.ofRows
private theorem box10458_7_gram15_run0_eq : (box10458_7_gram13_right.bind (run row10458Orientation.signs 15 0xa042a2b042b0b4a0b2a0ba80b480a240a0b8b0a8a0438043b062a3414031)) = box10458_7_gram15_run0 := by decide +kernel

private theorem box10458_7_gram15_run : box10458_7_gram13_right.bind (run row10458Orientation.signs 15 0xa042a2b042b0b4a0b2a0ba80b480a240a0b8b0a8a0438043b062a3414031) = box10458_7_gram15_run0 :=
  box10458_7_gram15_run0_eq

def box10458_7_gram15 : Tree 12 := .close 15 0xa042a2b042b0b4a0b2a0ba80b480a240a0b8b0a8a0438043b062a3414031
private theorem box10458_7_gram15_checked : box10458_7_gram15.checkToFrom row10458Orientation.signs (fun _ => false) box10458_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box10458_7_gram15_run (by decide +kernel)

def box10458_7_gram13 : Tree 12 := .split 37 0xb2a33240a2944296928682b6b2a38291324042969286a341b3a860a8a39782b6b084b4a3b2a3a183b083a741a341b3a8a098a397a197a29471838291a741a041a198a094879398739031 3 4 (83814971613845) box10458_7_gram14 box10458_7_gram15
private theorem box10458_7_gram13_checked : box10458_7_gram13.checkToFrom row10458Orientation.signs (fun _ => false) box10458_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box10458_7_gram13_run box10458_7_gram13_left_eq box10458_7_gram13_right_eq box10458_7_gram14_checked box10458_7_gram15_checked

private def box10458_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_7_gram12_right.bind (run row10458Orientation.signs 17 0x312021988296329682739263869063903290923063a860a8a3979873907390439031))).map Grid.toRows)
private def box10458_7_gram16_run0 : Option (Grid 12) := box10458_7_gram16_run0Rows.map Grid.ofRows
private theorem box10458_7_gram16_run0_eq : (box10458_7_gram12_right.bind (run row10458Orientation.signs 17 0x312021988296329682739263869063903290923063a860a8a3979873907390439031)) = box10458_7_gram16_run0 := by decide +kernel

private theorem box10458_7_gram16_run : box10458_7_gram12_right.bind (run row10458Orientation.signs 17 0x312021988296329682739263869063903290923063a860a8a3979873907390439031) = box10458_7_gram16_run0 :=
  box10458_7_gram16_run0_eq

def box10458_7_gram16 : Tree 12 := .close 17 0x312021988296329682739263869063903290923063a860a8a3979873907390439031
private theorem box10458_7_gram16_checked : box10458_7_gram16.checkToFrom row10458Orientation.signs (fun _ => false) box10458_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box10458_7_gram16_run (by decide +kernel)

def box10458_7_gram12 : Tree 12 := .split 16 0x8231a7403240a042a3418241a04142702170a198718398739073874370434031 3 9 (-99704546081361) box10458_7_gram13 box10458_7_gram16
private theorem box10458_7_gram12_checked : box10458_7_gram12.checkToFrom row10458Orientation.signs (fun _ => false) box10458_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box10458_7_gram12_run box10458_7_gram12_left_eq box10458_7_gram12_right_eq box10458_7_gram13_checked box10458_7_gram16_checked

def box10458_7_gram10 : Tree 12 := .split 1 0x6397 3 4 (72164010372273) box10458_7_gram11 box10458_7_gram12
private theorem box10458_7_gram10_checked : box10458_7_gram10.checkToFrom row10458Orientation.signs (fun _ => false) box10458_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box10458_7_gram10_run box10458_7_gram10_left_eq box10458_7_gram10_right_eq box10458_7_gram11_checked box10458_7_gram12_checked

private def box10458_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_7_gram9_right.bind (run row10458Orientation.signs 3 0x931090739031))).map Grid.toRows)
private def box10458_7_gram17_run0 : Option (Grid 12) := box10458_7_gram17_run0Rows.map Grid.ofRows
private theorem box10458_7_gram17_run0_eq : (box10458_7_gram9_right.bind (run row10458Orientation.signs 3 0x931090739031)) = box10458_7_gram17_run0 := by decide +kernel

private theorem box10458_7_gram17_run : box10458_7_gram9_right.bind (run row10458Orientation.signs 3 0x931090739031) = box10458_7_gram17_run0 :=
  box10458_7_gram17_run0_eq

def box10458_7_gram17 : Tree 12 := .close 3 0x931090739031
private theorem box10458_7_gram17_checked : box10458_7_gram17.checkToFrom row10458Orientation.signs (fun _ => false) box10458_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box10458_7_gram17_run (by decide +kernel)

def box10458_7_gram9 : Tree 12 := .split 10 0x9071327087407043824190414031438081434031 3 9 (-78149006856065) box10458_7_gram10 box10458_7_gram17
private theorem box10458_7_gram9_checked : box10458_7_gram9.checkToFrom row10458Orientation.signs (fun _ => false) box10458_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box10458_7_gram9_run box10458_7_gram9_left_eq box10458_7_gram9_right_eq box10458_7_gram10_checked box10458_7_gram17_checked

private def box10458_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_7_gram8_right.bind (run row10458Orientation.signs 32 0xb084b452b0525042b432543232414231428082402130b3a882964296b2a3a243804398719271a34142314031a840324021306420431086bab3a8a1974296927691a4718387438143a0438043769292718271a341a04142314031a840324021306420431074a9a197b0a64296718387438143a043804392714271a741a341a0414031324021306420431060a8a1977183827387438143a0434271a741a3414031324021304310a19898747183874381438043423140313270874043107043a0414031431040314310))).map Grid.toRows)
private def box10458_7_gram18_run0 : Option (Grid 12) := box10458_7_gram18_run0Rows.map Grid.ofRows
private theorem box10458_7_gram18_run0_eq : (box10458_7_gram8_right.bind (run row10458Orientation.signs 32 0xb084b452b0525042b432543232414231428082402130b3a882964296b2a3a243804398719271a34142314031a840324021306420431086bab3a8a1974296927691a4718387438143a0438043769292718271a341a04142314031a840324021306420431074a9a197b0a64296718387438143a043804392714271a741a341a0414031324021306420431060a8a1977183827387438143a0434271a741a3414031324021304310a19898747183874381438043423140313270874043107043a0414031431040314310)) = box10458_7_gram18_run0 := by decide +kernel

private def box10458_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_7_gram18_run0.bind (run row10458Orientation.signs 32 0xb084b452b0525042b432543232414231428082402130b3a882964296b2a3a243804398719271a34142314031a840324021306420431086bab3a8a1974296927691a4718387438143a0438043769292718271a341a04142314031a840324021306420431074a9a197b0a64296718387438143a043804392714271a741a341a0414031324021306420))).map Grid.toRows)
private def box10458_7_gram18_run32 : Option (Grid 12) := box10458_7_gram18_run32Rows.map Grid.ofRows
private theorem box10458_7_gram18_run32_eq : (box10458_7_gram18_run0.bind (run row10458Orientation.signs 32 0xb084b452b0525042b432543232414231428082402130b3a882964296b2a3a243804398719271a34142314031a840324021306420431086bab3a8a1974296927691a4718387438143a0438043769292718271a341a04142314031a840324021306420431074a9a197b0a64296718387438143a043804392714271a741a341a0414031324021306420)) = box10458_7_gram18_run32 := by decide +kernel

private def box10458_7_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_7_gram18_run32.bind (run row10458Orientation.signs 32 0xb084b452b0525042b432543232414231428082402130b3a882964296b2a3a243804398719271a34142314031a840324021306420431086bab3a8a1974296927691a4718387438143))).map Grid.toRows)
private def box10458_7_gram18_run64 : Option (Grid 12) := box10458_7_gram18_run64Rows.map Grid.ofRows
private theorem box10458_7_gram18_run64_eq : (box10458_7_gram18_run32.bind (run row10458Orientation.signs 32 0xb084b452b0525042b432543232414231428082402130b3a882964296b2a3a243804398719271a34142314031a840324021306420431086bab3a8a1974296927691a4718387438143)) = box10458_7_gram18_run64 := by decide +kernel

private def box10458_7_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_7_gram18_run64.bind (run row10458Orientation.signs 4 0xb084b452b0525042))).map Grid.toRows)
private def box10458_7_gram18_run96 : Option (Grid 12) := box10458_7_gram18_run96Rows.map Grid.ofRows
private theorem box10458_7_gram18_run96_eq : (box10458_7_gram18_run64.bind (run row10458Orientation.signs 4 0xb084b452b0525042)) = box10458_7_gram18_run96 := by decide +kernel

private theorem box10458_7_gram18_run : box10458_7_gram8_right.bind (run row10458Orientation.signs 100 0xb084b452b0525042b432543232414231428082402130b3a882964296b2a3a243804398719271a34142314031a840324021306420431086bab3a8a1974296927691a4718387438143a0438043769292718271a341a04142314031a840324021306420431074a9a197b0a64296718387438143a043804392714271a741a341a0414031324021306420431060a8a1977183827387438143a0434271a741a3414031324021304310a19898747183874381438043423140313270874043107043a0414031431040314310) = box10458_7_gram18_run96 :=
  run_from_eq row10458Orientation.signs 32 68 0xb084b452b0525042b432543232414231428082402130b3a882964296b2a3a243804398719271a34142314031a840324021306420431086bab3a8a1974296927691a4718387438143a0438043769292718271a341a04142314031a840324021306420431074a9a197b0a64296718387438143a043804392714271a741a341a0414031324021306420431060a8a1977183827387438143a0434271a741a3414031324021304310a19898747183874381438043423140313270874043107043a0414031431040314310 box10458_7_gram18_run0_eq (run_from_eq row10458Orientation.signs 32 36 0xb084b452b0525042b432543232414231428082402130b3a882964296b2a3a243804398719271a34142314031a840324021306420431086bab3a8a1974296927691a4718387438143a0438043769292718271a341a04142314031a840324021306420431074a9a197b0a64296718387438143a043804392714271a741a341a0414031324021306420 box10458_7_gram18_run32_eq (run_from_eq row10458Orientation.signs 32 4 0xb084b452b0525042b432543232414231428082402130b3a882964296b2a3a243804398719271a34142314031a840324021306420431086bab3a8a1974296927691a4718387438143 box10458_7_gram18_run64_eq (box10458_7_gram18_run96_eq)))

def box10458_7_gram18 : Tree 12 := .close 100 0xb084b452b0525042b432543232414231428082402130b3a882964296b2a3a243804398719271a34142314031a840324021306420431086bab3a8a1974296927691a4718387438143a0438043769292718271a341a04142314031a840324021306420431074a9a197b0a64296718387438143a043804392714271a741a341a0414031324021306420431060a8a1977183827387438143a0434271a741a3414031324021304310a19898747183874381438043423140313270874043107043a0414031431040314310
private theorem box10458_7_gram18_checked : box10458_7_gram18.checkToFrom row10458Orientation.signs (fun _ => false) box10458_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box10458_7_gram18_run (by decide +kernel)

def box10458_7_gram8 : Tree 12 := .split 14 0x40314380431040314380431040314380431040314380431040314380 3 4 (95465932855418) box10458_7_gram9 box10458_7_gram18
private theorem box10458_7_gram8_checked : box10458_7_gram8.checkToFrom row10458Orientation.signs (fun _ => false) box10458_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box10458_7_gram8_run box10458_7_gram8_left_eq box10458_7_gram8_right_eq box10458_7_gram9_checked box10458_7_gram18_checked

def box10458_7_gram0 : Tree 12 := .split 8 0x4271213086bab4a84297429692763270 3 9 (-121260085306657) box10458_7_gram1 box10458_7_gram8
private theorem box10458_7_gram0_checked : box10458_7_gram0.checkToFrom row10458Orientation.signs (fun _ => false) box10458_7_start = true :=
  Tree.checkToFrom_split_eq box10458_7_gram0_run box10458_7_gram0_left_eq box10458_7_gram0_right_eq box10458_7_gram1_checked box10458_7_gram8_checked

def box10458_7 : CoherenceTree 12 := .box box10458_7_gram0

theorem box10458_7_checked : box10458_7.withAngles row10458Pattern row10458Orientation.signs row10458Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10458Pattern) (s := row10458Orientation.signs) (cuts := row10458Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box10458_7_gram0)
    box10458_7_start_eq box10458_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
