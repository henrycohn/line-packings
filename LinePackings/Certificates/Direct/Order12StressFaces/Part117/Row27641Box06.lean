module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27641 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27641_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27641Pattern row27641Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27641_6_start : Option (Grid 12) := box27641_6_startRows.map Grid.ofRows
private theorem box27641_6_start_eq : (some (angleStart row27641Pattern row27641Cuts (206004498580110, 206373934487043))) = box27641_6_start := by decide +kernel

private def box27641_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_start.bind (run row27641Orientation.signs 2 0x91848531))).map Grid.toRows)
private def box27641_6_gram0_run0 : Option (Grid 12) := box27641_6_gram0_run0Rows.map Grid.ofRows
private theorem box27641_6_gram0_run0_eq : (box27641_6_start.bind (run row27641Orientation.signs 2 0x91848531)) = box27641_6_gram0_run0 := by decide +kernel

private theorem box27641_6_gram0_run : box27641_6_start.bind (run row27641Orientation.signs 2 0x91848531) = box27641_6_gram0_run0 :=
  box27641_6_gram0_run0_eq

private def box27641_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram0_run0 0 0 5 9 (-103908538273798) false).map Grid.toRows)
private def box27641_6_gram0_left : Option (Grid 12) := box27641_6_gram0_leftRows.map Grid.ofRows
private theorem box27641_6_gram0_left_eq : splitChild? row27641Orientation.signs box27641_6_gram0_run0 0 0 5 9 (-103908538273798) false = box27641_6_gram0_left := by decide +kernel

private def box27641_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram0_run0 0 0 5 9 (-103908538273798) true).map Grid.toRows)
private def box27641_6_gram0_right : Option (Grid 12) := box27641_6_gram0_rightRows.map Grid.ofRows
private theorem box27641_6_gram0_right_eq : splitChild? row27641Orientation.signs box27641_6_gram0_run0 0 0 5 9 (-103908538273798) true = box27641_6_gram0_right := by decide +kernel

private def box27641_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram0_left.bind (run row27641Orientation.signs 17 0x7398a89771a5a19595ba97a8a897ba53a051a34175a9a9b5ba95a3954395a1959153))).map Grid.toRows)
private def box27641_6_gram1_run0 : Option (Grid 12) := box27641_6_gram1_run0Rows.map Grid.ofRows
private theorem box27641_6_gram1_run0_eq : (box27641_6_gram0_left.bind (run row27641Orientation.signs 17 0x7398a89771a5a19595ba97a8a897ba53a051a34175a9a9b5ba95a3954395a1959153)) = box27641_6_gram1_run0 := by decide +kernel

private theorem box27641_6_gram1_run : box27641_6_gram0_left.bind (run row27641Orientation.signs 17 0x7398a89771a5a19595ba97a8a897ba53a051a34175a9a9b5ba95a3954395a1959153) = box27641_6_gram1_run0 :=
  box27641_6_gram1_run0_eq

private def box27641_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram1_run0 0 0 1 9 (97016891075447) false).map Grid.toRows)
private def box27641_6_gram1_left : Option (Grid 12) := box27641_6_gram1_leftRows.map Grid.ofRows
private theorem box27641_6_gram1_left_eq : splitChild? row27641Orientation.signs box27641_6_gram1_run0 0 0 1 9 (97016891075447) false = box27641_6_gram1_left := by decide +kernel

private def box27641_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram1_run0 0 0 1 9 (97016891075447) true).map Grid.toRows)
private def box27641_6_gram1_right : Option (Grid 12) := box27641_6_gram1_rightRows.map Grid.ofRows
private theorem box27641_6_gram1_right_eq : splitChild? row27641Orientation.signs box27641_6_gram1_run0 0 0 1 9 (97016891075447) true = box27641_6_gram1_right := by decide +kernel

private def box27641_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram1_left.bind (run row27641Orientation.signs 9 0x86b9b8a997a87398a89797a8a84181939641))).map Grid.toRows)
private def box27641_6_gram2_run0 : Option (Grid 12) := box27641_6_gram2_run0Rows.map Grid.ofRows
private theorem box27641_6_gram2_run0_eq : (box27641_6_gram1_left.bind (run row27641Orientation.signs 9 0x86b9b8a997a87398a89797a8a84181939641)) = box27641_6_gram2_run0 := by decide +kernel

private theorem box27641_6_gram2_run : box27641_6_gram1_left.bind (run row27641Orientation.signs 9 0x86b9b8a997a87398a89797a8a84181939641) = box27641_6_gram2_run0 :=
  box27641_6_gram2_run0_eq

private def box27641_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram2_run0 0 0 1 9 (73415679885159) false).map Grid.toRows)
private def box27641_6_gram2_left : Option (Grid 12) := box27641_6_gram2_leftRows.map Grid.ofRows
private theorem box27641_6_gram2_left_eq : splitChild? row27641Orientation.signs box27641_6_gram2_run0 0 0 1 9 (73415679885159) false = box27641_6_gram2_left := by decide +kernel

private def box27641_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram2_run0 0 0 1 9 (73415679885159) true).map Grid.toRows)
private def box27641_6_gram2_right : Option (Grid 12) := box27641_6_gram2_rightRows.map Grid.ofRows
private theorem box27641_6_gram2_right_eq : splitChild? row27641Orientation.signs box27641_6_gram2_run0 0 0 1 9 (73415679885159) true = box27641_6_gram2_right := by decide +kernel

private def box27641_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram2_left.bind (run row27641Orientation.signs 16 0x7062768186417190612071a970a9a19481946094849386914391a09140919641))).map Grid.toRows)
private def box27641_6_gram3_run0 : Option (Grid 12) := box27641_6_gram3_run0Rows.map Grid.ofRows
private theorem box27641_6_gram3_run0_eq : (box27641_6_gram2_left.bind (run row27641Orientation.signs 16 0x7062768186417190612071a970a9a19481946094849386914391a09140919641)) = box27641_6_gram3_run0 := by decide +kernel

private theorem box27641_6_gram3_run : box27641_6_gram2_left.bind (run row27641Orientation.signs 16 0x7062768186417190612071a970a9a19481946094849386914391a09140919641) = box27641_6_gram3_run0 :=
  box27641_6_gram3_run0_eq

def box27641_6_gram3 : Tree 12 := .close 16 0x7062768186417190612071a970a9a19481946094849386914391a09140919641
private theorem box27641_6_gram3_checked : box27641_6_gram3.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27641_6_gram3_run (by decide +kernel)

private def box27641_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram2_right.bind (run row27641Orientation.signs 18 0x70627681864171a970a997a8a89760947193718386918491a091a841a195819396419031))).map Grid.toRows)
private def box27641_6_gram4_run0 : Option (Grid 12) := box27641_6_gram4_run0Rows.map Grid.ofRows
private theorem box27641_6_gram4_run0_eq : (box27641_6_gram2_right.bind (run row27641Orientation.signs 18 0x70627681864171a970a997a8a89760947193718386918491a091a841a195819396419031)) = box27641_6_gram4_run0 := by decide +kernel

private theorem box27641_6_gram4_run : box27641_6_gram2_right.bind (run row27641Orientation.signs 18 0x70627681864171a970a997a8a89760947193718386918491a091a841a195819396419031) = box27641_6_gram4_run0 :=
  box27641_6_gram4_run0_eq

def box27641_6_gram4 : Tree 12 := .close 18 0x70627681864171a970a997a8a89760947193718386918491a091a841a195819396419031
private theorem box27641_6_gram4_checked : box27641_6_gram4.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box27641_6_gram4_run (by decide +kernel)

def box27641_6_gram2 : Tree 12 := .split 9 0x86b9b8a997a87398a89797a8a84181939641 1 9 (73415679885159) box27641_6_gram3 box27641_6_gram4
private theorem box27641_6_gram2_checked : box27641_6_gram2.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27641_6_gram2_run box27641_6_gram2_left_eq box27641_6_gram2_right_eq box27641_6_gram3_checked box27641_6_gram4_checked

private def box27641_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram1_right.bind (run row27641Orientation.signs 32 0x706276818641612086b9b8a970a997a871a8a897a987609481937193ba53a051a841a3419031403171a997a8a398a98791a54395965495a3819354a143915091a841a34191a5a19581934391))).map Grid.toRows)
private def box27641_6_gram5_run0 : Option (Grid 12) := box27641_6_gram5_run0Rows.map Grid.ofRows
private theorem box27641_6_gram5_run0_eq : (box27641_6_gram1_right.bind (run row27641Orientation.signs 32 0x706276818641612086b9b8a970a997a871a8a897a987609481937193ba53a051a841a3419031403171a997a8a398a98791a54395965495a3819354a143915091a841a34191a5a19581934391)) = box27641_6_gram5_run0 := by decide +kernel

private def box27641_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram5_run0.bind (run row27641Orientation.signs 6 0x706276818641612086b9b8a9))).map Grid.toRows)
private def box27641_6_gram5_run32 : Option (Grid 12) := box27641_6_gram5_run32Rows.map Grid.ofRows
private theorem box27641_6_gram5_run32_eq : (box27641_6_gram5_run0.bind (run row27641Orientation.signs 6 0x706276818641612086b9b8a9)) = box27641_6_gram5_run32 := by decide +kernel

private theorem box27641_6_gram5_run : box27641_6_gram1_right.bind (run row27641Orientation.signs 38 0x706276818641612086b9b8a970a997a871a8a897a987609481937193ba53a051a841a3419031403171a997a8a398a98791a54395965495a3819354a143915091a841a34191a5a19581934391) = box27641_6_gram5_run32 :=
  run_from_eq row27641Orientation.signs 32 6 0x706276818641612086b9b8a970a997a871a8a897a987609481937193ba53a051a841a3419031403171a997a8a398a98791a54395965495a3819354a143915091a841a34191a5a19581934391 box27641_6_gram5_run0_eq (box27641_6_gram5_run32_eq)

def box27641_6_gram5 : Tree 12 := .close 38 0x706276818641612086b9b8a970a997a871a8a897a987609481937193ba53a051a841a3419031403171a997a8a398a98791a54395965495a3819354a143915091a841a34191a5a19581934391
private theorem box27641_6_gram5_checked : box27641_6_gram5.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box27641_6_gram5_run (by decide +kernel)

def box27641_6_gram1 : Tree 12 := .split 17 0x7398a89771a5a19595ba97a8a897ba53a051a34175a9a9b5ba95a3954395a1959153 1 9 (97016891075447) box27641_6_gram2 box27641_6_gram5
private theorem box27641_6_gram1_checked : box27641_6_gram1.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27641_6_gram1_run box27641_6_gram1_left_eq box27641_6_gram1_right_eq box27641_6_gram2_checked box27641_6_gram5_checked

private theorem box27641_6_gram6_run : box27641_6_gram0_right.bind (run row27641Orientation.signs 0 0x0) = box27641_6_gram0_right :=
  run_from_zero row27641Orientation.signs 0 box27641_6_gram0_right

private def box27641_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram0_right 0 0 1 9 (128094201590957) false).map Grid.toRows)
private def box27641_6_gram6_left : Option (Grid 12) := box27641_6_gram6_leftRows.map Grid.ofRows
private theorem box27641_6_gram6_left_eq : splitChild? row27641Orientation.signs box27641_6_gram0_right 0 0 1 9 (128094201590957) false = box27641_6_gram6_left := by decide +kernel

private def box27641_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram0_right 0 0 1 9 (128094201590957) true).map Grid.toRows)
private def box27641_6_gram6_right : Option (Grid 12) := box27641_6_gram6_rightRows.map Grid.ofRows
private theorem box27641_6_gram6_right_eq : splitChild? row27641Orientation.signs box27641_6_gram0_right 0 0 1 9 (128094201590957) true = box27641_6_gram6_right := by decide +kernel

private def box27641_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram6_left.bind (run row27641Orientation.signs 1 0xa194))).map Grid.toRows)
private def box27641_6_gram7_run0 : Option (Grid 12) := box27641_6_gram7_run0Rows.map Grid.ofRows
private theorem box27641_6_gram7_run0_eq : (box27641_6_gram6_left.bind (run row27641Orientation.signs 1 0xa194)) = box27641_6_gram7_run0 := by decide +kernel

private theorem box27641_6_gram7_run : box27641_6_gram6_left.bind (run row27641Orientation.signs 1 0xa194) = box27641_6_gram7_run0 :=
  box27641_6_gram7_run0_eq

private def box27641_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram7_run0 0 0 5 9 (-61986323179888) false).map Grid.toRows)
private def box27641_6_gram7_left : Option (Grid 12) := box27641_6_gram7_leftRows.map Grid.ofRows
private theorem box27641_6_gram7_left_eq : splitChild? row27641Orientation.signs box27641_6_gram7_run0 0 0 5 9 (-61986323179888) false = box27641_6_gram7_left := by decide +kernel

private def box27641_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram7_run0 0 0 5 9 (-61986323179888) true).map Grid.toRows)
private def box27641_6_gram7_right : Option (Grid 12) := box27641_6_gram7_rightRows.map Grid.ofRows
private theorem box27641_6_gram7_right_eq : splitChild? row27641Orientation.signs box27641_6_gram7_run0 0 0 5 9 (-61986323179888) true = box27641_6_gram7_right := by decide +kernel

private theorem box27641_6_gram8_run : box27641_6_gram7_left.bind (run row27641Orientation.signs 0 0x0) = box27641_6_gram7_left :=
  run_from_zero row27641Orientation.signs 0 box27641_6_gram7_left

private def box27641_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram7_left 0 0 1 9 (88954335142914) false).map Grid.toRows)
private def box27641_6_gram8_left : Option (Grid 12) := box27641_6_gram8_leftRows.map Grid.ofRows
private theorem box27641_6_gram8_left_eq : splitChild? row27641Orientation.signs box27641_6_gram7_left 0 0 1 9 (88954335142914) false = box27641_6_gram8_left := by decide +kernel

private def box27641_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram7_left 0 0 1 9 (88954335142914) true).map Grid.toRows)
private def box27641_6_gram8_right : Option (Grid 12) := box27641_6_gram8_rightRows.map Grid.ofRows
private theorem box27641_6_gram8_right_eq : splitChild? row27641Orientation.signs box27641_6_gram7_left 0 0 1 9 (88954335142914) true = box27641_6_gram8_right := by decide +kernel

private def box27641_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram8_left.bind (run row27641Orientation.signs 13 0x718397a87398a89786b9b8a997a88091a051a8419641a1948193))).map Grid.toRows)
private def box27641_6_gram9_run0 : Option (Grid 12) := box27641_6_gram9_run0Rows.map Grid.ofRows
private theorem box27641_6_gram9_run0_eq : (box27641_6_gram8_left.bind (run row27641Orientation.signs 13 0x718397a87398a89786b9b8a997a88091a051a8419641a1948193)) = box27641_6_gram9_run0 := by decide +kernel

private theorem box27641_6_gram9_run : box27641_6_gram8_left.bind (run row27641Orientation.signs 13 0x718397a87398a89786b9b8a997a88091a051a8419641a1948193) = box27641_6_gram9_run0 :=
  box27641_6_gram9_run0_eq

private def box27641_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram9_run0 0 0 5 9 (-82947430726843) false).map Grid.toRows)
private def box27641_6_gram9_left : Option (Grid 12) := box27641_6_gram9_leftRows.map Grid.ofRows
private theorem box27641_6_gram9_left_eq : splitChild? row27641Orientation.signs box27641_6_gram9_run0 0 0 5 9 (-82947430726843) false = box27641_6_gram9_left := by decide +kernel

private def box27641_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram9_run0 0 0 5 9 (-82947430726843) true).map Grid.toRows)
private def box27641_6_gram9_right : Option (Grid 12) := box27641_6_gram9_rightRows.map Grid.ofRows
private theorem box27641_6_gram9_right_eq : splitChild? row27641Orientation.signs box27641_6_gram9_run0 0 0 5 9 (-82947430726843) true = box27641_6_gram9_right := by decide +kernel

private def box27641_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram9_left.bind (run row27641Orientation.signs 1 0x75a9))).map Grid.toRows)
private def box27641_6_gram10_run0 : Option (Grid 12) := box27641_6_gram10_run0Rows.map Grid.ofRows
private theorem box27641_6_gram10_run0_eq : (box27641_6_gram9_left.bind (run row27641Orientation.signs 1 0x75a9)) = box27641_6_gram10_run0 := by decide +kernel

private theorem box27641_6_gram10_run : box27641_6_gram9_left.bind (run row27641Orientation.signs 1 0x75a9) = box27641_6_gram10_run0 :=
  box27641_6_gram10_run0_eq

private def box27641_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram10_run0 0 0 1 9 (69891095525592) false).map Grid.toRows)
private def box27641_6_gram10_left : Option (Grid 12) := box27641_6_gram10_leftRows.map Grid.ofRows
private theorem box27641_6_gram10_left_eq : splitChild? row27641Orientation.signs box27641_6_gram10_run0 0 0 1 9 (69891095525592) false = box27641_6_gram10_left := by decide +kernel

private def box27641_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram10_run0 0 0 1 9 (69891095525592) true).map Grid.toRows)
private def box27641_6_gram10_right : Option (Grid 12) := box27641_6_gram10_rightRows.map Grid.ofRows
private theorem box27641_6_gram10_right_eq : splitChild? row27641Orientation.signs box27641_6_gram10_run0 0 0 1 9 (69891095525592) true = box27641_6_gram10_right := by decide +kernel

private def box27641_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram10_left.bind (run row27641Orientation.signs 22 0xa087a0957095706250917681a8418641612071a5a19560949184849381938093914386914391a09196419041))).map Grid.toRows)
private def box27641_6_gram11_run0 : Option (Grid 12) := box27641_6_gram11_run0Rows.map Grid.ofRows
private theorem box27641_6_gram11_run0_eq : (box27641_6_gram10_left.bind (run row27641Orientation.signs 22 0xa087a0957095706250917681a8418641612071a5a19560949184849381938093914386914391a09196419041)) = box27641_6_gram11_run0 := by decide +kernel

private theorem box27641_6_gram11_run : box27641_6_gram10_left.bind (run row27641Orientation.signs 22 0xa087a0957095706250917681a8418641612071a5a19560949184849381938093914386914391a09196419041) = box27641_6_gram11_run0 :=
  box27641_6_gram11_run0_eq

def box27641_6_gram11 : Tree 12 := .close 22 0xa087a0957095706250917681a8418641612071a5a19560949184849381938093914386914391a09196419041
private theorem box27641_6_gram11_checked : box27641_6_gram11.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box27641_6_gram11_run (by decide +kernel)

private def box27641_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram10_right.bind (run row27641Orientation.signs 31 0xa0877062768186416120a89771a56094718375987398869196418541612097a860949654549154908491a09180915091a841503140318193539143919031))).map Grid.toRows)
private def box27641_6_gram12_run0 : Option (Grid 12) := box27641_6_gram12_run0Rows.map Grid.ofRows
private theorem box27641_6_gram12_run0_eq : (box27641_6_gram10_right.bind (run row27641Orientation.signs 31 0xa0877062768186416120a89771a56094718375987398869196418541612097a860949654549154908491a09180915091a841503140318193539143919031)) = box27641_6_gram12_run0 := by decide +kernel

private theorem box27641_6_gram12_run : box27641_6_gram10_right.bind (run row27641Orientation.signs 31 0xa0877062768186416120a89771a56094718375987398869196418541612097a860949654549154908491a09180915091a841503140318193539143919031) = box27641_6_gram12_run0 :=
  box27641_6_gram12_run0_eq

def box27641_6_gram12 : Tree 12 := .close 31 0xa0877062768186416120a89771a56094718375987398869196418541612097a860949654549154908491a09180915091a841503140318193539143919031
private theorem box27641_6_gram12_checked : box27641_6_gram12.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box27641_6_gram12_run (by decide +kernel)

def box27641_6_gram10 : Tree 12 := .split 1 0x75a9 1 9 (69891095525592) box27641_6_gram11 box27641_6_gram12
private theorem box27641_6_gram10_checked : box27641_6_gram10.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box27641_6_gram10_run box27641_6_gram10_left_eq box27641_6_gram10_right_eq box27641_6_gram11_checked box27641_6_gram12_checked

private def box27641_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram9_right.bind (run row27641Orientation.signs 31 0xa08770957062a0919781768175a971a971a5a19561a4a1946094a964869150919781a651964175a950a997a871a561a4a691a091a84175a97598a1958593))).map Grid.toRows)
private def box27641_6_gram13_run0 : Option (Grid 12) := box27641_6_gram13_run0Rows.map Grid.ofRows
private theorem box27641_6_gram13_run0_eq : (box27641_6_gram9_right.bind (run row27641Orientation.signs 31 0xa08770957062a0919781768175a971a971a5a19561a4a1946094a964869150919781a651964175a950a997a871a561a4a691a091a84175a97598a1958593)) = box27641_6_gram13_run0 := by decide +kernel

private theorem box27641_6_gram13_run : box27641_6_gram9_right.bind (run row27641Orientation.signs 31 0xa08770957062a0919781768175a971a971a5a19561a4a1946094a964869150919781a651964175a950a997a871a561a4a691a091a84175a97598a1958593) = box27641_6_gram13_run0 :=
  box27641_6_gram13_run0_eq

def box27641_6_gram13 : Tree 12 := .close 31 0xa08770957062a0919781768175a971a971a5a19561a4a1946094a964869150919781a651964175a950a997a871a561a4a691a091a84175a97598a1958593
private theorem box27641_6_gram13_checked : box27641_6_gram13.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box27641_6_gram13_run (by decide +kernel)

def box27641_6_gram9 : Tree 12 := .split 13 0x718397a87398a89786b9b8a997a88091a051a8419641a1948193 5 9 (-82947430726843) box27641_6_gram10 box27641_6_gram13
private theorem box27641_6_gram9_checked : box27641_6_gram9.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box27641_6_gram9_run box27641_6_gram9_left_eq box27641_6_gram9_right_eq box27641_6_gram10_checked box27641_6_gram13_checked

private def box27641_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram8_right.bind (run row27641Orientation.signs 6 0x71837398a89797a8a0518193))).map Grid.toRows)
private def box27641_6_gram14_run0 : Option (Grid 12) := box27641_6_gram14_run0Rows.map Grid.ofRows
private theorem box27641_6_gram14_run0_eq : (box27641_6_gram8_right.bind (run row27641Orientation.signs 6 0x71837398a89797a8a0518193)) = box27641_6_gram14_run0 := by decide +kernel

private theorem box27641_6_gram14_run : box27641_6_gram8_right.bind (run row27641Orientation.signs 6 0x71837398a89797a8a0518193) = box27641_6_gram14_run0 :=
  box27641_6_gram14_run0_eq

private def box27641_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram14_run0 0 0 5 9 (-82947430726843) false).map Grid.toRows)
private def box27641_6_gram14_left : Option (Grid 12) := box27641_6_gram14_leftRows.map Grid.ofRows
private theorem box27641_6_gram14_left_eq : splitChild? row27641Orientation.signs box27641_6_gram14_run0 0 0 5 9 (-82947430726843) false = box27641_6_gram14_left := by decide +kernel

private def box27641_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram14_run0 0 0 5 9 (-82947430726843) true).map Grid.toRows)
private def box27641_6_gram14_right : Option (Grid 12) := box27641_6_gram14_rightRows.map Grid.ofRows
private theorem box27641_6_gram14_right_eq : splitChild? row27641Orientation.signs box27641_6_gram14_run0 0 0 5 9 (-82947430726843) true = box27641_6_gram14_right := by decide +kernel

private def box27641_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram14_left.bind (run row27641Orientation.signs 9 0x7398a897b7a997a871a5a84175a9ba95a195))).map Grid.toRows)
private def box27641_6_gram15_run0 : Option (Grid 12) := box27641_6_gram15_run0Rows.map Grid.ofRows
private theorem box27641_6_gram15_run0_eq : (box27641_6_gram14_left.bind (run row27641Orientation.signs 9 0x7398a897b7a997a871a5a84175a9ba95a195)) = box27641_6_gram15_run0 := by decide +kernel

private theorem box27641_6_gram15_run : box27641_6_gram14_left.bind (run row27641Orientation.signs 9 0x7398a897b7a997a871a5a84175a9ba95a195) = box27641_6_gram15_run0 :=
  box27641_6_gram15_run0_eq

private def box27641_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram15_run0 0 0 1 9 (108524268366935) false).map Grid.toRows)
private def box27641_6_gram15_left : Option (Grid 12) := box27641_6_gram15_leftRows.map Grid.ofRows
private theorem box27641_6_gram15_left_eq : splitChild? row27641Orientation.signs box27641_6_gram15_run0 0 0 1 9 (108524268366935) false = box27641_6_gram15_left := by decide +kernel

private def box27641_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram15_run0 0 0 1 9 (108524268366935) true).map Grid.toRows)
private def box27641_6_gram15_right : Option (Grid 12) := box27641_6_gram15_rightRows.map Grid.ofRows
private theorem box27641_6_gram15_right_eq : splitChild? row27641Orientation.signs box27641_6_gram15_run0 0 0 1 9 (108524268366935) true = box27641_6_gram15_right := by decide +kernel

private def box27641_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram15_left.bind (run row27641Orientation.signs 32 0x70627691978171a970a9a08771937062769197817190a94070a97398a0877193706297817621719070a97398a0877193706297817621739871a5719375a970a997a87398a897a987a84197a8a987609484918091a841403181934391a09196419031))).map Grid.toRows)
private def box27641_6_gram16_run0 : Option (Grid 12) := box27641_6_gram16_run0Rows.map Grid.ofRows
private theorem box27641_6_gram16_run0_eq : (box27641_6_gram15_left.bind (run row27641Orientation.signs 32 0x70627691978171a970a9a08771937062769197817190a94070a97398a0877193706297817621719070a97398a0877193706297817621739871a5719375a970a997a87398a897a987a84197a8a987609484918091a841403181934391a09196419031)) = box27641_6_gram16_run0 := by decide +kernel

private def box27641_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram16_run0.bind (run row27641Orientation.signs 17 0x70627691978171a970a9a08771937062769197817190a94070a97398a08771937062))).map Grid.toRows)
private def box27641_6_gram16_run32 : Option (Grid 12) := box27641_6_gram16_run32Rows.map Grid.ofRows
private theorem box27641_6_gram16_run32_eq : (box27641_6_gram16_run0.bind (run row27641Orientation.signs 17 0x70627691978171a970a9a08771937062769197817190a94070a97398a08771937062)) = box27641_6_gram16_run32 := by decide +kernel

private theorem box27641_6_gram16_run : box27641_6_gram15_left.bind (run row27641Orientation.signs 49 0x70627691978171a970a9a08771937062769197817190a94070a97398a0877193706297817621719070a97398a0877193706297817621739871a5719375a970a997a87398a897a987a84197a8a987609484918091a841403181934391a09196419031) = box27641_6_gram16_run32 :=
  run_from_eq row27641Orientation.signs 32 17 0x70627691978171a970a9a08771937062769197817190a94070a97398a0877193706297817621719070a97398a0877193706297817621739871a5719375a970a997a87398a897a987a84197a8a987609484918091a841403181934391a09196419031 box27641_6_gram16_run0_eq (box27641_6_gram16_run32_eq)

def box27641_6_gram16 : Tree 12 := .close 49 0x70627691978171a970a9a08771937062769197817190a94070a97398a0877193706297817621719070a97398a0877193706297817621739871a5719375a970a997a87398a897a987a84197a8a987609484918091a841403181934391a09196419031
private theorem box27641_6_gram16_checked : box27641_6_gram16.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box27641_6_gram16_run (by decide +kernel)

private def box27641_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram15_right.bind (run row27641Orientation.signs 13 0xa398a897a9879781a841a34171bab195a1848493819371934391))).map Grid.toRows)
private def box27641_6_gram17_run0 : Option (Grid 12) := box27641_6_gram17_run0Rows.map Grid.ofRows
private theorem box27641_6_gram17_run0_eq : (box27641_6_gram15_right.bind (run row27641Orientation.signs 13 0xa398a897a9879781a841a34171bab195a1848493819371934391)) = box27641_6_gram17_run0 := by decide +kernel

private theorem box27641_6_gram17_run : box27641_6_gram15_right.bind (run row27641Orientation.signs 13 0xa398a897a9879781a841a34171bab195a1848493819371934391) = box27641_6_gram17_run0 :=
  box27641_6_gram17_run0_eq

def box27641_6_gram17 : Tree 12 := .close 13 0xa398a897a9879781a841a34171bab195a1848493819371934391
private theorem box27641_6_gram17_checked : box27641_6_gram17.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box27641_6_gram17_run (by decide +kernel)

def box27641_6_gram15 : Tree 12 := .split 9 0x7398a897b7a997a871a5a84175a9ba95a195 1 9 (108524268366935) box27641_6_gram16 box27641_6_gram17
private theorem box27641_6_gram15_checked : box27641_6_gram15.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box27641_6_gram15_run box27641_6_gram15_left_eq box27641_6_gram15_right_eq box27641_6_gram16_checked box27641_6_gram17_checked

private def box27641_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram14_right.bind (run row27641Orientation.signs 32 0x75a971a97398a897a18771939781a841a18771a5719375a973989781a841a897a18771a573957193978175a9739871a57193978175a9739871a57193978175a9739871a57193978175a9739871939781739871a57193718375a997a87398a89797a8a8417598a1958593))).map Grid.toRows)
private def box27641_6_gram18_run0 : Option (Grid 12) := box27641_6_gram18_run0Rows.map Grid.ofRows
private theorem box27641_6_gram18_run0_eq : (box27641_6_gram14_right.bind (run row27641Orientation.signs 32 0x75a971a97398a897a18771939781a841a18771a5719375a973989781a841a897a18771a573957193978175a9739871a57193978175a9739871a57193978175a9739871a57193978175a9739871939781739871a57193718375a997a87398a89797a8a8417598a1958593)) = box27641_6_gram18_run0 := by decide +kernel

private def box27641_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram18_run0.bind (run row27641Orientation.signs 21 0x75a971a97398a897a18771939781a841a18771a5719375a973989781a841a897a18771a5739571939781))).map Grid.toRows)
private def box27641_6_gram18_run32 : Option (Grid 12) := box27641_6_gram18_run32Rows.map Grid.ofRows
private theorem box27641_6_gram18_run32_eq : (box27641_6_gram18_run0.bind (run row27641Orientation.signs 21 0x75a971a97398a897a18771939781a841a18771a5719375a973989781a841a897a18771a5739571939781)) = box27641_6_gram18_run32 := by decide +kernel

private theorem box27641_6_gram18_run : box27641_6_gram14_right.bind (run row27641Orientation.signs 53 0x75a971a97398a897a18771939781a841a18771a5719375a973989781a841a897a18771a573957193978175a9739871a57193978175a9739871a57193978175a9739871a57193978175a9739871939781739871a57193718375a997a87398a89797a8a8417598a1958593) = box27641_6_gram18_run32 :=
  run_from_eq row27641Orientation.signs 32 21 0x75a971a97398a897a18771939781a841a18771a5719375a973989781a841a897a18771a573957193978175a9739871a57193978175a9739871a57193978175a9739871a57193978175a9739871939781739871a57193718375a997a87398a89797a8a8417598a1958593 box27641_6_gram18_run0_eq (box27641_6_gram18_run32_eq)

private def box27641_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram18_run32 0 0 1 9 (108524268366935) false).map Grid.toRows)
private def box27641_6_gram18_left : Option (Grid 12) := box27641_6_gram18_leftRows.map Grid.ofRows
private theorem box27641_6_gram18_left_eq : splitChild? row27641Orientation.signs box27641_6_gram18_run32 0 0 1 9 (108524268366935) false = box27641_6_gram18_left := by decide +kernel

private def box27641_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram18_run32 0 0 1 9 (108524268366935) true).map Grid.toRows)
private def box27641_6_gram18_right : Option (Grid 12) := box27641_6_gram18_rightRows.map Grid.ofRows
private theorem box27641_6_gram18_right_eq : splitChild? row27641Orientation.signs box27641_6_gram18_run32 0 0 1 9 (108524268366935) true = box27641_6_gram18_right := by decide +kernel

private def box27641_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram18_left.bind (run row27641Orientation.signs 15 0xa950a94050a9a087a095709570627691a091809160915091978196419031))).map Grid.toRows)
private def box27641_6_gram19_run0 : Option (Grid 12) := box27641_6_gram19_run0Rows.map Grid.ofRows
private theorem box27641_6_gram19_run0_eq : (box27641_6_gram18_left.bind (run row27641Orientation.signs 15 0xa950a94050a9a087a095709570627691a091809160915091978196419031)) = box27641_6_gram19_run0 := by decide +kernel

private theorem box27641_6_gram19_run : box27641_6_gram18_left.bind (run row27641Orientation.signs 15 0xa950a94050a9a087a095709570627691a091809160915091978196419031) = box27641_6_gram19_run0 :=
  box27641_6_gram19_run0_eq

def box27641_6_gram19 : Tree 12 := .close 15 0xa950a94050a9a087a095709570627691a091809160915091978196419031
private theorem box27641_6_gram19_checked : box27641_6_gram19.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box27641_6_gram19_run (by decide +kernel)

private def box27641_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram18_right.bind (run row27641Orientation.signs 15 0xa97397a17391a9819781a941a34171a8a897a18484938193719343919781))).map Grid.toRows)
private def box27641_6_gram20_run0 : Option (Grid 12) := box27641_6_gram20_run0Rows.map Grid.ofRows
private theorem box27641_6_gram20_run0_eq : (box27641_6_gram18_right.bind (run row27641Orientation.signs 15 0xa97397a17391a9819781a941a34171a8a897a18484938193719343919781)) = box27641_6_gram20_run0 := by decide +kernel

private theorem box27641_6_gram20_run : box27641_6_gram18_right.bind (run row27641Orientation.signs 15 0xa97397a17391a9819781a941a34171a8a897a18484938193719343919781) = box27641_6_gram20_run0 :=
  box27641_6_gram20_run0_eq

def box27641_6_gram20 : Tree 12 := .close 15 0xa97397a17391a9819781a941a34171a8a897a18484938193719343919781
private theorem box27641_6_gram20_checked : box27641_6_gram20.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box27641_6_gram20_run (by decide +kernel)

def box27641_6_gram18 : Tree 12 := .split 53 0x75a971a97398a897a18771939781a841a18771a5719375a973989781a841a897a18771a573957193978175a9739871a57193978175a9739871a57193978175a9739871a57193978175a9739871939781739871a57193718375a997a87398a89797a8a8417598a1958593 1 9 (108524268366935) box27641_6_gram19 box27641_6_gram20
private theorem box27641_6_gram18_checked : box27641_6_gram18.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box27641_6_gram18_run box27641_6_gram18_left_eq box27641_6_gram18_right_eq box27641_6_gram19_checked box27641_6_gram20_checked

def box27641_6_gram14 : Tree 12 := .split 6 0x71837398a89797a8a0518193 5 9 (-82947430726843) box27641_6_gram15 box27641_6_gram18
private theorem box27641_6_gram14_checked : box27641_6_gram14.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box27641_6_gram14_run box27641_6_gram14_left_eq box27641_6_gram14_right_eq box27641_6_gram15_checked box27641_6_gram18_checked

def box27641_6_gram8 : Tree 12 := .split 0 0x0 1 9 (88954335142914) box27641_6_gram9 box27641_6_gram14
private theorem box27641_6_gram8_checked : box27641_6_gram8.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box27641_6_gram8_run box27641_6_gram8_left_eq box27641_6_gram8_right_eq box27641_6_gram9_checked box27641_6_gram14_checked

private def box27641_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram7_right.bind (run row27641Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27641_6_gram21_run0 : Option (Grid 12) := box27641_6_gram21_run0Rows.map Grid.ofRows
private theorem box27641_6_gram21_run0_eq : (box27641_6_gram7_right.bind (run row27641Orientation.signs 1 0x8593)) = box27641_6_gram21_run0 := by decide +kernel

private theorem box27641_6_gram21_run : box27641_6_gram7_right.bind (run row27641Orientation.signs 1 0x8593) = box27641_6_gram21_run0 :=
  box27641_6_gram21_run0_eq

private def box27641_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram21_run0 0 0 1 9 (88954335142914) false).map Grid.toRows)
private def box27641_6_gram21_left : Option (Grid 12) := box27641_6_gram21_leftRows.map Grid.ofRows
private theorem box27641_6_gram21_left_eq : splitChild? row27641Orientation.signs box27641_6_gram21_run0 0 0 1 9 (88954335142914) false = box27641_6_gram21_left := by decide +kernel

private def box27641_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram21_run0 0 0 1 9 (88954335142914) true).map Grid.toRows)
private def box27641_6_gram21_right : Option (Grid 12) := box27641_6_gram21_rightRows.map Grid.ofRows
private theorem box27641_6_gram21_right_eq : splitChild? row27641Orientation.signs box27641_6_gram21_run0 0 0 1 9 (88954335142914) true = box27641_6_gram21_right := by decide +kernel

private def box27641_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram21_left.bind (run row27641Orientation.signs 8 0xa194a96496a1a691a651a19565919641))).map Grid.toRows)
private def box27641_6_gram22_run0 : Option (Grid 12) := box27641_6_gram22_run0Rows.map Grid.ofRows
private theorem box27641_6_gram22_run0_eq : (box27641_6_gram21_left.bind (run row27641Orientation.signs 8 0xa194a96496a1a691a651a19565919641)) = box27641_6_gram22_run0 := by decide +kernel

private theorem box27641_6_gram22_run : box27641_6_gram21_left.bind (run row27641Orientation.signs 8 0xa194a96496a1a691a651a19565919641) = box27641_6_gram22_run0 :=
  box27641_6_gram22_run0_eq

def box27641_6_gram22 : Tree 12 := .close 8 0xa194a96496a1a691a651a19565919641
private theorem box27641_6_gram22_checked : box27641_6_gram22.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box27641_6_gram22_run (by decide +kernel)

private def box27641_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram21_right.bind (run row27641Orientation.signs 12 0x718373987598a89775a997a8a89797a8a841a34181934391))).map Grid.toRows)
private def box27641_6_gram23_run0 : Option (Grid 12) := box27641_6_gram23_run0Rows.map Grid.ofRows
private theorem box27641_6_gram23_run0_eq : (box27641_6_gram21_right.bind (run row27641Orientation.signs 12 0x718373987598a89775a997a8a89797a8a841a34181934391)) = box27641_6_gram23_run0 := by decide +kernel

private theorem box27641_6_gram23_run : box27641_6_gram21_right.bind (run row27641Orientation.signs 12 0x718373987598a89775a997a8a89797a8a841a34181934391) = box27641_6_gram23_run0 :=
  box27641_6_gram23_run0_eq

private def box27641_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram23_run0 0 0 5 9 (-41025215632933) false).map Grid.toRows)
private def box27641_6_gram23_left : Option (Grid 12) := box27641_6_gram23_leftRows.map Grid.ofRows
private theorem box27641_6_gram23_left_eq : splitChild? row27641Orientation.signs box27641_6_gram23_run0 0 0 5 9 (-41025215632933) false = box27641_6_gram23_left := by decide +kernel

private def box27641_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram23_run0 0 0 5 9 (-41025215632933) true).map Grid.toRows)
private def box27641_6_gram23_right : Option (Grid 12) := box27641_6_gram23_rightRows.map Grid.ofRows
private theorem box27641_6_gram23_right_eq : splitChild? row27641Orientation.signs box27641_6_gram23_run0 0 0 5 9 (-41025215632933) true = box27641_6_gram23_right := by decide +kernel

private def box27641_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram23_left.bind (run row27641Orientation.signs 31 0x81a7a897a18771a57193a84175a97398a18771a571939781a84175a9a18771a571937183978175a9739871a57395978175a997a871a5a8417598a1958593))).map Grid.toRows)
private def box27641_6_gram24_run0 : Option (Grid 12) := box27641_6_gram24_run0Rows.map Grid.ofRows
private theorem box27641_6_gram24_run0_eq : (box27641_6_gram23_left.bind (run row27641Orientation.signs 31 0x81a7a897a18771a57193a84175a97398a18771a571939781a84175a9a18771a571937183978175a9739871a57395978175a997a871a5a8417598a1958593)) = box27641_6_gram24_run0 := by decide +kernel

private theorem box27641_6_gram24_run : box27641_6_gram23_left.bind (run row27641Orientation.signs 31 0x81a7a897a18771a57193a84175a97398a18771a571939781a84175a9a18771a571937183978175a9739871a57395978175a997a871a5a8417598a1958593) = box27641_6_gram24_run0 :=
  box27641_6_gram24_run0_eq

def box27641_6_gram24 : Tree 12 := .close 31 0x81a7a897a18771a57193a84175a97398a18771a571939781a84175a9a18771a571937183978175a9739871a57395978175a997a871a5a8417598a1958593
private theorem box27641_6_gram24_checked : box27641_6_gram24.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box27641_6_gram24_run (by decide +kernel)

private def box27641_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram23_right.bind (run row27641Orientation.signs 16 0x938797a573a5a395759397815341549053b975a9a38797a571a57395a1955091))).map Grid.toRows)
private def box27641_6_gram25_run0 : Option (Grid 12) := box27641_6_gram25_run0Rows.map Grid.ofRows
private theorem box27641_6_gram25_run0_eq : (box27641_6_gram23_right.bind (run row27641Orientation.signs 16 0x938797a573a5a395759397815341549053b975a9a38797a571a57395a1955091)) = box27641_6_gram25_run0 := by decide +kernel

private theorem box27641_6_gram25_run : box27641_6_gram23_right.bind (run row27641Orientation.signs 16 0x938797a573a5a395759397815341549053b975a9a38797a571a57395a1955091) = box27641_6_gram25_run0 :=
  box27641_6_gram25_run0_eq

def box27641_6_gram25 : Tree 12 := .close 16 0x938797a573a5a395759397815341549053b975a9a38797a571a57395a1955091
private theorem box27641_6_gram25_checked : box27641_6_gram25.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box27641_6_gram25_run (by decide +kernel)

def box27641_6_gram23 : Tree 12 := .split 12 0x718373987598a89775a997a8a89797a8a841a34181934391 5 9 (-41025215632933) box27641_6_gram24 box27641_6_gram25
private theorem box27641_6_gram23_checked : box27641_6_gram23.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box27641_6_gram23_run box27641_6_gram23_left_eq box27641_6_gram23_right_eq box27641_6_gram24_checked box27641_6_gram25_checked

def box27641_6_gram21 : Tree 12 := .split 1 0x8593 1 9 (88954335142914) box27641_6_gram22 box27641_6_gram23
private theorem box27641_6_gram21_checked : box27641_6_gram21.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box27641_6_gram21_run box27641_6_gram21_left_eq box27641_6_gram21_right_eq box27641_6_gram22_checked box27641_6_gram23_checked

def box27641_6_gram7 : Tree 12 := .split 1 0xa194 5 9 (-61986323179888) box27641_6_gram8 box27641_6_gram21
private theorem box27641_6_gram7_checked : box27641_6_gram7.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box27641_6_gram7_run box27641_6_gram7_left_eq box27641_6_gram7_right_eq box27641_6_gram8_checked box27641_6_gram21_checked

private def box27641_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram6_right.bind (run row27641Orientation.signs 5 0x216060212160609496b1))).map Grid.toRows)
private def box27641_6_gram26_run0 : Option (Grid 12) := box27641_6_gram26_run0Rows.map Grid.ofRows
private theorem box27641_6_gram26_run0_eq : (box27641_6_gram6_right.bind (run row27641Orientation.signs 5 0x216060212160609496b1)) = box27641_6_gram26_run0 := by decide +kernel

private theorem box27641_6_gram26_run : box27641_6_gram6_right.bind (run row27641Orientation.signs 5 0x216060212160609496b1) = box27641_6_gram26_run0 :=
  box27641_6_gram26_run0_eq

private def box27641_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram26_run0 0 0 5 9 (-61986323179888) false).map Grid.toRows)
private def box27641_6_gram26_left : Option (Grid 12) := box27641_6_gram26_leftRows.map Grid.ofRows
private theorem box27641_6_gram26_left_eq : splitChild? row27641Orientation.signs box27641_6_gram26_run0 0 0 5 9 (-61986323179888) false = box27641_6_gram26_left := by decide +kernel

private def box27641_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram26_run0 0 0 5 9 (-61986323179888) true).map Grid.toRows)
private def box27641_6_gram26_right : Option (Grid 12) := box27641_6_gram26_rightRows.map Grid.ofRows
private theorem box27641_6_gram26_right_eq : splitChild? row27641Orientation.signs box27641_6_gram26_run0 0 0 5 9 (-61986323179888) true = box27641_6_gram26_right := by decide +kernel

private def box27641_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram26_left.bind (run row27641Orientation.signs 5 0xa89797a8a897a841a195))).map Grid.toRows)
private def box27641_6_gram27_run0 : Option (Grid 12) := box27641_6_gram27_run0Rows.map Grid.ofRows
private theorem box27641_6_gram27_run0_eq : (box27641_6_gram26_left.bind (run row27641Orientation.signs 5 0xa89797a8a897a841a195)) = box27641_6_gram27_run0 := by decide +kernel

private theorem box27641_6_gram27_run : box27641_6_gram26_left.bind (run row27641Orientation.signs 5 0xa89797a8a897a841a195) = box27641_6_gram27_run0 :=
  box27641_6_gram27_run0_eq

private def box27641_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram27_run0 0 0 1 9 (153546636182261) false).map Grid.toRows)
private def box27641_6_gram27_left : Option (Grid 12) := box27641_6_gram27_leftRows.map Grid.ofRows
private theorem box27641_6_gram27_left_eq : splitChild? row27641Orientation.signs box27641_6_gram27_run0 0 0 1 9 (153546636182261) false = box27641_6_gram27_left := by decide +kernel

private def box27641_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram27_run0 0 0 1 9 (153546636182261) true).map Grid.toRows)
private def box27641_6_gram27_right : Option (Grid 12) := box27641_6_gram27_rightRows.map Grid.ofRows
private theorem box27641_6_gram27_right_eq : splitChild? row27641Orientation.signs box27641_6_gram27_run0 0 0 1 9 (153546636182261) true = box27641_6_gram27_right := by decide +kernel

private def box27641_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram27_left.bind (run row27641Orientation.signs 15 0x93a8a398a897a987a841a34197a8a987a18484934381a841849381934391))).map Grid.toRows)
private def box27641_6_gram28_run0 : Option (Grid 12) := box27641_6_gram28_run0Rows.map Grid.ofRows
private theorem box27641_6_gram28_run0_eq : (box27641_6_gram27_left.bind (run row27641Orientation.signs 15 0x93a8a398a897a987a841a34197a8a987a18484934381a841849381934391)) = box27641_6_gram28_run0 := by decide +kernel

private theorem box27641_6_gram28_run : box27641_6_gram27_left.bind (run row27641Orientation.signs 15 0x93a8a398a897a987a841a34197a8a987a18484934381a841849381934391) = box27641_6_gram28_run0 :=
  box27641_6_gram28_run0_eq

def box27641_6_gram28 : Tree 12 := .close 15 0x93a8a398a897a987a841a34197a8a987a18484934381a841849381934391
private theorem box27641_6_gram28_checked : box27641_6_gram28.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box27641_6_gram28_run (by decide +kernel)

private def box27641_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram27_right.bind (run row27641Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27641_6_gram29_run0 : Option (Grid 12) := box27641_6_gram29_run0Rows.map Grid.ofRows
private theorem box27641_6_gram29_run0_eq : (box27641_6_gram27_right.bind (run row27641Orientation.signs 1 0x9051)) = box27641_6_gram29_run0 := by decide +kernel

private theorem box27641_6_gram29_run : box27641_6_gram27_right.bind (run row27641Orientation.signs 1 0x9051) = box27641_6_gram29_run0 :=
  box27641_6_gram29_run0_eq

def box27641_6_gram29 : Tree 12 := .close 1 0x9051
private theorem box27641_6_gram29_checked : box27641_6_gram29.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box27641_6_gram29_run (by decide +kernel)

def box27641_6_gram27 : Tree 12 := .split 5 0xa89797a8a897a841a195 1 9 (153546636182261) box27641_6_gram28 box27641_6_gram29
private theorem box27641_6_gram27_checked : box27641_6_gram27.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram26_left = true :=
  Tree.checkToFrom_split_eq box27641_6_gram27_run box27641_6_gram27_left_eq box27641_6_gram27_right_eq box27641_6_gram28_checked box27641_6_gram29_checked

private def box27641_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram26_right.bind (run row27641Orientation.signs 5 0x739897a8a19585933210))).map Grid.toRows)
private def box27641_6_gram30_run0 : Option (Grid 12) := box27641_6_gram30_run0Rows.map Grid.ofRows
private theorem box27641_6_gram30_run0_eq : (box27641_6_gram26_right.bind (run row27641Orientation.signs 5 0x739897a8a19585933210)) = box27641_6_gram30_run0 := by decide +kernel

private theorem box27641_6_gram30_run : box27641_6_gram26_right.bind (run row27641Orientation.signs 5 0x739897a8a19585933210) = box27641_6_gram30_run0 :=
  box27641_6_gram30_run0_eq

private def box27641_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram30_run0 0 0 1 9 (167234068039000) false).map Grid.toRows)
private def box27641_6_gram30_left : Option (Grid 12) := box27641_6_gram30_leftRows.map Grid.ofRows
private theorem box27641_6_gram30_left_eq : splitChild? row27641Orientation.signs box27641_6_gram30_run0 0 0 1 9 (167234068039000) false = box27641_6_gram30_left := by decide +kernel

private def box27641_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram30_run0 0 0 1 9 (167234068039000) true).map Grid.toRows)
private def box27641_6_gram30_right : Option (Grid 12) := box27641_6_gram30_rightRows.map Grid.ofRows
private theorem box27641_6_gram30_right_eq : splitChild? row27641Orientation.signs box27641_6_gram30_run0 0 0 1 9 (167234068039000) true = box27641_6_gram30_right := by decide +kernel

private def box27641_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram30_left.bind (run row27641Orientation.signs 14 0x7598a3987398a89797a8a89775a997a8a8977183a841a34181934391))).map Grid.toRows)
private def box27641_6_gram31_run0 : Option (Grid 12) := box27641_6_gram31_run0Rows.map Grid.ofRows
private theorem box27641_6_gram31_run0_eq : (box27641_6_gram30_left.bind (run row27641Orientation.signs 14 0x7598a3987398a89797a8a89775a997a8a8977183a841a34181934391)) = box27641_6_gram31_run0 := by decide +kernel

private theorem box27641_6_gram31_run : box27641_6_gram30_left.bind (run row27641Orientation.signs 14 0x7598a3987398a89797a8a89775a997a8a8977183a841a34181934391) = box27641_6_gram31_run0 :=
  box27641_6_gram31_run0_eq

private def box27641_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram31_run0 0 0 5 9 (-41025215632933) false).map Grid.toRows)
private def box27641_6_gram31_left : Option (Grid 12) := box27641_6_gram31_leftRows.map Grid.ofRows
private theorem box27641_6_gram31_left_eq : splitChild? row27641Orientation.signs box27641_6_gram31_run0 0 0 5 9 (-41025215632933) false = box27641_6_gram31_left := by decide +kernel

private def box27641_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_6_gram31_run0 0 0 5 9 (-41025215632933) true).map Grid.toRows)
private def box27641_6_gram31_right : Option (Grid 12) := box27641_6_gram31_rightRows.map Grid.ofRows
private theorem box27641_6_gram31_right_eq : splitChild? row27641Orientation.signs box27641_6_gram31_run0 0 0 5 9 (-41025215632933) true = box27641_6_gram31_right := by decide +kernel

private def box27641_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram31_left.bind (run row27641Orientation.signs 19 0x71a575a3759371937398a3877395975375a973989781a84171a571937598a3957395a1958593))).map Grid.toRows)
private def box27641_6_gram32_run0 : Option (Grid 12) := box27641_6_gram32_run0Rows.map Grid.ofRows
private theorem box27641_6_gram32_run0_eq : (box27641_6_gram31_left.bind (run row27641Orientation.signs 19 0x71a575a3759371937398a3877395975375a973989781a84171a571937598a3957395a1958593)) = box27641_6_gram32_run0 := by decide +kernel

private theorem box27641_6_gram32_run : box27641_6_gram31_left.bind (run row27641Orientation.signs 19 0x71a575a3759371937398a3877395975375a973989781a84171a571937598a3957395a1958593) = box27641_6_gram32_run0 :=
  box27641_6_gram32_run0_eq

def box27641_6_gram32 : Tree 12 := .close 19 0x71a575a3759371937398a3877395975375a973989781a84171a571937598a3957395a1958593
private theorem box27641_6_gram32_checked : box27641_6_gram32.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box27641_6_gram32_run (by decide +kernel)

private def box27641_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram31_right.bind (run row27641Orientation.signs 14 0xa79575a37593978353b975a997a87398a897a38797a573a5a3957395))).map Grid.toRows)
private def box27641_6_gram33_run0 : Option (Grid 12) := box27641_6_gram33_run0Rows.map Grid.ofRows
private theorem box27641_6_gram33_run0_eq : (box27641_6_gram31_right.bind (run row27641Orientation.signs 14 0xa79575a37593978353b975a997a87398a897a38797a573a5a3957395)) = box27641_6_gram33_run0 := by decide +kernel

private theorem box27641_6_gram33_run : box27641_6_gram31_right.bind (run row27641Orientation.signs 14 0xa79575a37593978353b975a997a87398a897a38797a573a5a3957395) = box27641_6_gram33_run0 :=
  box27641_6_gram33_run0_eq

def box27641_6_gram33 : Tree 12 := .close 14 0xa79575a37593978353b975a997a87398a897a38797a573a5a3957395
private theorem box27641_6_gram33_checked : box27641_6_gram33.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box27641_6_gram33_run (by decide +kernel)

def box27641_6_gram31 : Tree 12 := .split 14 0x7598a3987398a89797a8a89775a997a8a8977183a841a34181934391 5 9 (-41025215632933) box27641_6_gram32 box27641_6_gram33
private theorem box27641_6_gram31_checked : box27641_6_gram31.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box27641_6_gram31_run box27641_6_gram31_left_eq box27641_6_gram31_right_eq box27641_6_gram32_checked box27641_6_gram33_checked

private def box27641_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_6_gram30_right.bind (run row27641Orientation.signs 29 0xb0626081b06186216021823021306120b210321086b9609432b1b8914081b261b0318031849021808230b19381938093804396b14391b0919031))).map Grid.toRows)
private def box27641_6_gram34_run0 : Option (Grid 12) := box27641_6_gram34_run0Rows.map Grid.ofRows
private theorem box27641_6_gram34_run0_eq : (box27641_6_gram30_right.bind (run row27641Orientation.signs 29 0xb0626081b06186216021823021306120b210321086b9609432b1b8914081b261b0318031849021808230b19381938093804396b14391b0919031)) = box27641_6_gram34_run0 := by decide +kernel

private theorem box27641_6_gram34_run : box27641_6_gram30_right.bind (run row27641Orientation.signs 29 0xb0626081b06186216021823021306120b210321086b9609432b1b8914081b261b0318031849021808230b19381938093804396b14391b0919031) = box27641_6_gram34_run0 :=
  box27641_6_gram34_run0_eq

def box27641_6_gram34 : Tree 12 := .close 29 0xb0626081b06186216021823021306120b210321086b9609432b1b8914081b261b0318031849021808230b19381938093804396b14391b0919031
private theorem box27641_6_gram34_checked : box27641_6_gram34.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box27641_6_gram34_run (by decide +kernel)

def box27641_6_gram30 : Tree 12 := .split 5 0x739897a8a19585933210 1 9 (167234068039000) box27641_6_gram31 box27641_6_gram34
private theorem box27641_6_gram30_checked : box27641_6_gram30.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram26_right = true :=
  Tree.checkToFrom_split_eq box27641_6_gram30_run box27641_6_gram30_left_eq box27641_6_gram30_right_eq box27641_6_gram31_checked box27641_6_gram34_checked

def box27641_6_gram26 : Tree 12 := .split 5 0x216060212160609496b1 5 9 (-61986323179888) box27641_6_gram27 box27641_6_gram30
private theorem box27641_6_gram26_checked : box27641_6_gram26.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box27641_6_gram26_run box27641_6_gram26_left_eq box27641_6_gram26_right_eq box27641_6_gram27_checked box27641_6_gram30_checked

def box27641_6_gram6 : Tree 12 := .split 0 0x0 1 9 (128094201590957) box27641_6_gram7 box27641_6_gram26
private theorem box27641_6_gram6_checked : box27641_6_gram6.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27641_6_gram6_run box27641_6_gram6_left_eq box27641_6_gram6_right_eq box27641_6_gram7_checked box27641_6_gram26_checked

def box27641_6_gram0 : Tree 12 := .split 2 0x91848531 5 9 (-103908538273798) box27641_6_gram1 box27641_6_gram6
private theorem box27641_6_gram0_checked : box27641_6_gram0.checkToFrom row27641Orientation.signs (fun _ => false) box27641_6_start = true :=
  Tree.checkToFrom_split_eq box27641_6_gram0_run box27641_6_gram0_left_eq box27641_6_gram0_right_eq box27641_6_gram1_checked box27641_6_gram6_checked

def box27641_6 : CoherenceTree 12 := .box box27641_6_gram0

theorem box27641_6_checked : box27641_6.withAngles row27641Pattern row27641Orientation.signs row27641Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27641Pattern) (s := row27641Orientation.signs) (cuts := row27641Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27641_6_gram0)
    box27641_6_start_eq box27641_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
