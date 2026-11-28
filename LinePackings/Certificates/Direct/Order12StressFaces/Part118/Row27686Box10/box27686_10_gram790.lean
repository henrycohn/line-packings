module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram778_right.bind (run row27686Orientation.signs 8 0x403192304371954143a7a4715471a371))).map Grid.toRows)
private def box27686_10_gram790_run0 : Option (Grid 12) := box27686_10_gram790_run0Rows.map Grid.ofRows
private theorem box27686_10_gram790_run0_eq : (box27686_10_gram778_right.bind (run row27686Orientation.signs 8 0x403192304371954143a7a4715471a371)) = box27686_10_gram790_run0 := by decide +kernel

private theorem box27686_10_gram790_run : box27686_10_gram778_right.bind (run row27686Orientation.signs 8 0x403192304371954143a7a4715471a371) = box27686_10_gram790_run0 :=
  box27686_10_gram790_run0_eq

private def box27686_10_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram790_run0 0 0 1 10 (135756195730783) false).map Grid.toRows)
private def box27686_10_gram790_left : Option (Grid 12) := box27686_10_gram790_leftRows.map Grid.ofRows
private theorem box27686_10_gram790_left_eq : splitChild? row27686Orientation.signs box27686_10_gram790_run0 0 0 1 10 (135756195730783) false = box27686_10_gram790_left := by decide +kernel

private def box27686_10_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram790_run0 0 0 1 10 (135756195730783) true).map Grid.toRows)
private def box27686_10_gram790_right : Option (Grid 12) := box27686_10_gram790_rightRows.map Grid.ofRows
private theorem box27686_10_gram790_right_eq : splitChild? row27686Orientation.signs box27686_10_gram790_run0 0 0 1 10 (135756195730783) true = box27686_10_gram790_right := by decide +kernel

private def box27686_10_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram790_left.bind (run row27686Orientation.signs 4 0xa051504154a1a471))).map Grid.toRows)
private def box27686_10_gram791_run0 : Option (Grid 12) := box27686_10_gram791_run0Rows.map Grid.ofRows
private theorem box27686_10_gram791_run0_eq : (box27686_10_gram790_left.bind (run row27686Orientation.signs 4 0xa051504154a1a471)) = box27686_10_gram791_run0 := by decide +kernel

private theorem box27686_10_gram791_run : box27686_10_gram790_left.bind (run row27686Orientation.signs 4 0xa051504154a1a471) = box27686_10_gram791_run0 :=
  box27686_10_gram791_run0_eq

private def box27686_10_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram791_run0 0 0 3 7 (49537980528146) false).map Grid.toRows)
private def box27686_10_gram791_left : Option (Grid 12) := box27686_10_gram791_leftRows.map Grid.ofRows
private theorem box27686_10_gram791_left_eq : splitChild? row27686Orientation.signs box27686_10_gram791_run0 0 0 3 7 (49537980528146) false = box27686_10_gram791_left := by decide +kernel

private def box27686_10_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram791_run0 0 0 3 7 (49537980528146) true).map Grid.toRows)
private def box27686_10_gram791_right : Option (Grid 12) := box27686_10_gram791_rightRows.map Grid.ofRows
private theorem box27686_10_gram791_right_eq : splitChild? row27686Orientation.signs box27686_10_gram791_run0 0 0 3 7 (49537980528146) true = box27686_10_gram791_right := by decide +kernel

private def box27686_10_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram791_left.bind (run row27686Orientation.signs 3 0x9140a3414371))).map Grid.toRows)
private def box27686_10_gram792_run0 : Option (Grid 12) := box27686_10_gram792_run0Rows.map Grid.ofRows
private theorem box27686_10_gram792_run0_eq : (box27686_10_gram791_left.bind (run row27686Orientation.signs 3 0x9140a3414371)) = box27686_10_gram792_run0 := by decide +kernel

private theorem box27686_10_gram792_run : box27686_10_gram791_left.bind (run row27686Orientation.signs 3 0x9140a3414371) = box27686_10_gram792_run0 :=
  box27686_10_gram792_run0_eq

private def box27686_10_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram792_run0 0 0 1 7 (-77369874984236) false).map Grid.toRows)
private def box27686_10_gram792_left : Option (Grid 12) := box27686_10_gram792_leftRows.map Grid.ofRows
private theorem box27686_10_gram792_left_eq : splitChild? row27686Orientation.signs box27686_10_gram792_run0 0 0 1 7 (-77369874984236) false = box27686_10_gram792_left := by decide +kernel

private def box27686_10_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram792_run0 0 0 1 7 (-77369874984236) true).map Grid.toRows)
private def box27686_10_gram792_right : Option (Grid 12) := box27686_10_gram792_rightRows.map Grid.ofRows
private theorem box27686_10_gram792_right_eq : splitChild? row27686Orientation.signs box27686_10_gram792_run0 0 0 1 7 (-77369874984236) true = box27686_10_gram792_right := by decide +kernel

private def box27686_10_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram792_left.bind (run row27686Orientation.signs 24 0x93a8a39898a3a341a490a940a0848493a9839873a073807380919871a3414031974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_10_gram793_run0 : Option (Grid 12) := box27686_10_gram793_run0Rows.map Grid.ofRows
private theorem box27686_10_gram793_run0_eq : (box27686_10_gram792_left.bind (run row27686Orientation.signs 24 0x93a8a39898a3a341a490a940a0848493a9839873a073807380919871a3414031974087a39143a471a371437197417031)) = box27686_10_gram793_run0 := by decide +kernel

private theorem box27686_10_gram793_run : box27686_10_gram792_left.bind (run row27686Orientation.signs 24 0x93a8a39898a3a341a490a940a0848493a9839873a073807380919871a3414031974087a39143a471a371437197417031) = box27686_10_gram793_run0 :=
  box27686_10_gram793_run0_eq

def box27686_10_gram793 : Tree 12 := .close 24 0x93a8a39898a3a341a490a940a0848493a9839873a073807380919871a3414031974087a39143a471a371437197417031
private theorem box27686_10_gram793_checked : box27686_10_gram793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram792_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram793_run (by decide +kernel)

private def box27686_10_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram792_right.bind (run row27686Orientation.signs 32 0xb273b763b7537653b7925372b562b3526352b532753263b8b39852b6b265b2a392a39783b573ba81b781a9409840b398b19884a7b79487a18091a481903192a0984084a79174b193978381738073637287a187419031b39891748193978387a198a3849381939873987184718741a94097409140843087a38493a983a2735273a073807398715371a34197314031327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_10_gram794_run0 : Option (Grid 12) := box27686_10_gram794_run0Rows.map Grid.ofRows
private theorem box27686_10_gram794_run0_eq : (box27686_10_gram792_right.bind (run row27686Orientation.signs 32 0xb273b763b7537653b7925372b562b3526352b532753263b8b39852b6b265b2a392a39783b573ba81b781a9409840b398b19884a7b79487a18091a481903192a0984084a79174b193978381738073637287a187419031b39891748193978387a198a3849381939873987184718741a94097409140843087a38493a983a2735273a073807398715371a34197314031327087a3914375a1a471a37143717031)) = box27686_10_gram794_run0 := by decide +kernel

private def box27686_10_gram794_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram794_run0.bind (run row27686Orientation.signs 32 0xb273b763b7537653b7925372b562b3526352b532753263b8b39852b6b265b2a392a39783b573ba81b781a9409840b398b19884a7b79487a18091a481903192a0984084a79174b193978381738073637287a187419031b398917481939783))).map Grid.toRows)
private def box27686_10_gram794_run32 : Option (Grid 12) := box27686_10_gram794_run32Rows.map Grid.ofRows
private theorem box27686_10_gram794_run32_eq : (box27686_10_gram794_run0.bind (run row27686Orientation.signs 32 0xb273b763b7537653b7925372b562b3526352b532753263b8b39852b6b265b2a392a39783b573ba81b781a9409840b398b19884a7b79487a18091a481903192a0984084a79174b193978381738073637287a187419031b398917481939783)) = box27686_10_gram794_run32 := by decide +kernel

private def box27686_10_gram794_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram794_run32.bind (run row27686Orientation.signs 15 0xb273b763b7537653b7925372b562b3526352b532753263b8b39852b6b265))).map Grid.toRows)
private def box27686_10_gram794_run64 : Option (Grid 12) := box27686_10_gram794_run64Rows.map Grid.ofRows
private theorem box27686_10_gram794_run64_eq : (box27686_10_gram794_run32.bind (run row27686Orientation.signs 15 0xb273b763b7537653b7925372b562b3526352b532753263b8b39852b6b265)) = box27686_10_gram794_run64 := by decide +kernel

private theorem box27686_10_gram794_run : box27686_10_gram792_right.bind (run row27686Orientation.signs 79 0xb273b763b7537653b7925372b562b3526352b532753263b8b39852b6b265b2a392a39783b573ba81b781a9409840b398b19884a7b79487a18091a481903192a0984084a79174b193978381738073637287a187419031b39891748193978387a198a3849381939873987184718741a94097409140843087a38493a983a2735273a073807398715371a34197314031327087a3914375a1a471a37143717031) = box27686_10_gram794_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0xb273b763b7537653b7925372b562b3526352b532753263b8b39852b6b265b2a392a39783b573ba81b781a9409840b398b19884a7b79487a18091a481903192a0984084a79174b193978381738073637287a187419031b39891748193978387a198a3849381939873987184718741a94097409140843087a38493a983a2735273a073807398715371a34197314031327087a3914375a1a471a37143717031 box27686_10_gram794_run0_eq (run_from_eq row27686Orientation.signs 32 15 0xb273b763b7537653b7925372b562b3526352b532753263b8b39852b6b265b2a392a39783b573ba81b781a9409840b398b19884a7b79487a18091a481903192a0984084a79174b193978381738073637287a187419031b398917481939783 box27686_10_gram794_run32_eq (box27686_10_gram794_run64_eq))

def box27686_10_gram794 : Tree 12 := .close 79 0xb273b763b7537653b7925372b562b3526352b532753263b8b39852b6b265b2a392a39783b573ba81b781a9409840b398b19884a7b79487a18091a481903192a0984084a79174b193978381738073637287a187419031b39891748193978387a198a3849381939873987184718741a94097409140843087a38493a983a2735273a073807398715371a34197314031327087a3914375a1a471a37143717031
private theorem box27686_10_gram794_checked : box27686_10_gram794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram792_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram794_run (by decide +kernel)

def box27686_10_gram792 : Tree 12 := .split 3 0x9140a3414371 1 7 (-77369874984236) box27686_10_gram793 box27686_10_gram794
private theorem box27686_10_gram792_checked : box27686_10_gram792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram791_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram792_run box27686_10_gram792_left_eq box27686_10_gram792_right_eq box27686_10_gram793_checked box27686_10_gram794_checked

private def box27686_10_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram791_right.bind (run row27686Orientation.signs 3 0x403191434371))).map Grid.toRows)
private def box27686_10_gram795_run0 : Option (Grid 12) := box27686_10_gram795_run0Rows.map Grid.ofRows
private theorem box27686_10_gram795_run0_eq : (box27686_10_gram791_right.bind (run row27686Orientation.signs 3 0x403191434371)) = box27686_10_gram795_run0 := by decide +kernel

private theorem box27686_10_gram795_run : box27686_10_gram791_right.bind (run row27686Orientation.signs 3 0x403191434371) = box27686_10_gram795_run0 :=
  box27686_10_gram795_run0_eq

private def box27686_10_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram795_run0 0 0 1 7 (-77369874984236) false).map Grid.toRows)
private def box27686_10_gram795_left : Option (Grid 12) := box27686_10_gram795_leftRows.map Grid.ofRows
private theorem box27686_10_gram795_left_eq : splitChild? row27686Orientation.signs box27686_10_gram795_run0 0 0 1 7 (-77369874984236) false = box27686_10_gram795_left := by decide +kernel

private def box27686_10_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram795_run0 0 0 1 7 (-77369874984236) true).map Grid.toRows)
private def box27686_10_gram795_right : Option (Grid 12) := box27686_10_gram795_rightRows.map Grid.ofRows
private theorem box27686_10_gram795_right_eq : splitChild? row27686Orientation.signs box27686_10_gram795_run0 0 0 1 7 (-77369874984236) true = box27686_10_gram795_right := by decide +kernel

private def box27686_10_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram795_left.bind (run row27686Orientation.signs 32 0x41a884a781a787a4a17487a38793819384a091a0a490a9409840974090a4a0848493a983807398718471a341403184a0974084a787a380a3a0739143a471a371437197317031))).map Grid.toRows)
private def box27686_10_gram796_run0 : Option (Grid 12) := box27686_10_gram796_run0Rows.map Grid.ofRows
private theorem box27686_10_gram796_run0_eq : (box27686_10_gram795_left.bind (run row27686Orientation.signs 32 0x41a884a781a787a4a17487a38793819384a091a0a490a9409840974090a4a0848493a983807398718471a341403184a0974084a787a380a3a0739143a471a371437197317031)) = box27686_10_gram796_run0 := by decide +kernel

private def box27686_10_gram796_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram796_run0.bind (run row27686Orientation.signs 3 0x41a884a781a7))).map Grid.toRows)
private def box27686_10_gram796_run32 : Option (Grid 12) := box27686_10_gram796_run32Rows.map Grid.ofRows
private theorem box27686_10_gram796_run32_eq : (box27686_10_gram796_run0.bind (run row27686Orientation.signs 3 0x41a884a781a7)) = box27686_10_gram796_run32 := by decide +kernel

private theorem box27686_10_gram796_run : box27686_10_gram795_left.bind (run row27686Orientation.signs 35 0x41a884a781a787a4a17487a38793819384a091a0a490a9409840974090a4a0848493a983807398718471a341403184a0974084a787a380a3a0739143a471a371437197317031) = box27686_10_gram796_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x41a884a781a787a4a17487a38793819384a091a0a490a9409840974090a4a0848493a983807398718471a341403184a0974084a787a380a3a0739143a471a371437197317031 box27686_10_gram796_run0_eq (box27686_10_gram796_run32_eq)

def box27686_10_gram796 : Tree 12 := .close 35 0x41a884a781a787a4a17487a38793819384a091a0a490a9409840974090a4a0848493a983807398718471a341403184a0974084a787a380a3a0739143a471a371437197317031
private theorem box27686_10_gram796_checked : box27686_10_gram796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram795_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram796_run (by decide +kernel)

private def box27686_10_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram795_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b7818741b398b198b793b19381939840b39884a7b18491749783807387a1a48184718741849381939873984097409140843087a3849380739871a3414031327087a3914375a1a471a371437197317031))).map Grid.toRows)
private def box27686_10_gram797_run0 : Option (Grid 12) := box27686_10_gram797_run0Rows.map Grid.ofRows
private theorem box27686_10_gram797_run0_eq : (box27686_10_gram795_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b7818741b398b198b793b19381939840b39884a7b18491749783807387a1a48184718741849381939873984097409140843087a3849380739871a3414031327087a3914375a1a471a371437197317031)) = box27686_10_gram797_run0 := by decide +kernel

private def box27686_10_gram797_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram797_run0.bind (run row27686Orientation.signs 12 0x52b6b573b2735273b7818741b398b198b793b19381939840))).map Grid.toRows)
private def box27686_10_gram797_run32 : Option (Grid 12) := box27686_10_gram797_run32Rows.map Grid.ofRows
private theorem box27686_10_gram797_run32_eq : (box27686_10_gram797_run0.bind (run row27686Orientation.signs 12 0x52b6b573b2735273b7818741b398b198b793b19381939840)) = box27686_10_gram797_run32 := by decide +kernel

private theorem box27686_10_gram797_run : box27686_10_gram795_right.bind (run row27686Orientation.signs 44 0x52b6b573b2735273b7818741b398b198b793b19381939840b39884a7b18491749783807387a1a48184718741849381939873984097409140843087a3849380739871a3414031327087a3914375a1a471a371437197317031) = box27686_10_gram797_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x52b6b573b2735273b7818741b398b198b793b19381939840b39884a7b18491749783807387a1a48184718741849381939873984097409140843087a3849380739871a3414031327087a3914375a1a471a371437197317031 box27686_10_gram797_run0_eq (box27686_10_gram797_run32_eq)

def box27686_10_gram797 : Tree 12 := .close 44 0x52b6b573b2735273b7818741b398b198b793b19381939840b39884a7b18491749783807387a1a48184718741849381939873984097409140843087a3849380739871a3414031327087a3914375a1a471a371437197317031
private theorem box27686_10_gram797_checked : box27686_10_gram797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram795_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram797_run (by decide +kernel)

def box27686_10_gram795 : Tree 12 := .split 3 0x403191434371 1 7 (-77369874984236) box27686_10_gram796 box27686_10_gram797
private theorem box27686_10_gram795_checked : box27686_10_gram795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram791_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram795_run box27686_10_gram795_left_eq box27686_10_gram795_right_eq box27686_10_gram796_checked box27686_10_gram797_checked

def box27686_10_gram791 : Tree 12 := .split 4 0xa051504154a1a471 3 7 (49537980528146) box27686_10_gram792 box27686_10_gram795
private theorem box27686_10_gram791_checked : box27686_10_gram791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram790_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram791_run box27686_10_gram791_left_eq box27686_10_gram791_right_eq box27686_10_gram792_checked box27686_10_gram795_checked

private theorem box27686_10_gram798_run : box27686_10_gram790_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram790_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram790_right

private def box27686_10_gram798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram790_right 0 0 3 7 (49537980528146) false).map Grid.toRows)
private def box27686_10_gram798_left : Option (Grid 12) := box27686_10_gram798_leftRows.map Grid.ofRows
private theorem box27686_10_gram798_left_eq : splitChild? row27686Orientation.signs box27686_10_gram790_right 0 0 3 7 (49537980528146) false = box27686_10_gram798_left := by decide +kernel

private def box27686_10_gram798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram790_right 0 0 3 7 (49537980528146) true).map Grid.toRows)
private def box27686_10_gram798_right : Option (Grid 12) := box27686_10_gram798_rightRows.map Grid.ofRows
private theorem box27686_10_gram798_right_eq : splitChild? row27686Orientation.signs box27686_10_gram790_right 0 0 3 7 (49537980528146) true = box27686_10_gram798_right := by decide +kernel

private theorem box27686_10_gram799_run : box27686_10_gram798_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram798_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram798_left

private def box27686_10_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram798_left 0 0 1 7 (-77369874984236) false).map Grid.toRows)
private def box27686_10_gram799_left : Option (Grid 12) := box27686_10_gram799_leftRows.map Grid.ofRows
private theorem box27686_10_gram799_left_eq : splitChild? row27686Orientation.signs box27686_10_gram798_left 0 0 1 7 (-77369874984236) false = box27686_10_gram799_left := by decide +kernel

private def box27686_10_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram798_left 0 0 1 7 (-77369874984236) true).map Grid.toRows)
private def box27686_10_gram799_right : Option (Grid 12) := box27686_10_gram799_rightRows.map Grid.ofRows
private theorem box27686_10_gram799_right_eq : splitChild? row27686Orientation.signs box27686_10_gram798_left 0 0 1 7 (-77369874984236) true = box27686_10_gram799_right := by decide +kernel

private def box27686_10_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram799_left.bind (run row27686Orientation.signs 18 0xa940984084a787a384932173a0738073a3414031327087a3507375a1a471a37143717031))).map Grid.toRows)
private def box27686_10_gram800_run0 : Option (Grid 12) := box27686_10_gram800_run0Rows.map Grid.ofRows
private theorem box27686_10_gram800_run0_eq : (box27686_10_gram799_left.bind (run row27686Orientation.signs 18 0xa940984084a787a384932173a0738073a3414031327087a3507375a1a471a37143717031)) = box27686_10_gram800_run0 := by decide +kernel

private theorem box27686_10_gram800_run : box27686_10_gram799_left.bind (run row27686Orientation.signs 18 0xa940984084a787a384932173a0738073a3414031327087a3507375a1a471a37143717031) = box27686_10_gram800_run0 :=
  box27686_10_gram800_run0_eq

private def box27686_10_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram800_run0 0 0 1 10 (147433459880093) false).map Grid.toRows)
private def box27686_10_gram800_left : Option (Grid 12) := box27686_10_gram800_leftRows.map Grid.ofRows
private theorem box27686_10_gram800_left_eq : splitChild? row27686Orientation.signs box27686_10_gram800_run0 0 0 1 10 (147433459880093) false = box27686_10_gram800_left := by decide +kernel

private def box27686_10_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram800_run0 0 0 1 10 (147433459880093) true).map Grid.toRows)
private def box27686_10_gram800_right : Option (Grid 12) := box27686_10_gram800_rightRows.map Grid.ofRows
private theorem box27686_10_gram800_right_eq : splitChild? row27686Orientation.signs box27686_10_gram800_run0 0 0 1 10 (147433459880093) true = box27686_10_gram800_right := by decide +kernel

private def box27686_10_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram800_left.bind (run row27686Orientation.signs 17 0x93a898a3a9839873a341a9409840974084a797a387a390a3a983a073a471a371a051))).map Grid.toRows)
private def box27686_10_gram801_run0 : Option (Grid 12) := box27686_10_gram801_run0Rows.map Grid.ofRows
private theorem box27686_10_gram801_run0_eq : (box27686_10_gram800_left.bind (run row27686Orientation.signs 17 0x93a898a3a9839873a341a9409840974084a797a387a390a3a983a073a471a371a051)) = box27686_10_gram801_run0 := by decide +kernel

private theorem box27686_10_gram801_run : box27686_10_gram800_left.bind (run row27686Orientation.signs 17 0x93a898a3a9839873a341a9409840974084a797a387a390a3a983a073a471a371a051) = box27686_10_gram801_run0 :=
  box27686_10_gram801_run0_eq

def box27686_10_gram801 : Tree 12 := .close 17 0x93a898a3a9839873a341a9409840974084a797a387a390a3a983a073a471a371a051
private theorem box27686_10_gram801_checked : box27686_10_gram801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram800_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram801_run (by decide +kernel)

private def box27686_10_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram800_right.bind (run row27686Orientation.signs 32 0x95b6b596b58696a595a3a983b573b792a3829562967185718261a6518741a6218621762132a0a94086b9b39884a782a796a561a5b79487938493819398739573827352739143769296729571a6219740914061a597a387a392a390a3a983a2732173769296725371a3414031a62192a032a0a9409840974084a743a761a5a67597a387a392a390a380a3a983a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_10_gram802_run0 : Option (Grid 12) := box27686_10_gram802_run0Rows.map Grid.ofRows
private theorem box27686_10_gram802_run0_eq : (box27686_10_gram800_right.bind (run row27686Orientation.signs 32 0x95b6b596b58696a595a3a983b573b792a3829562967185718261a6518741a6218621762132a0a94086b9b39884a782a796a561a5b79487938493819398739573827352739143769296729571a6219740914061a597a387a392a390a3a983a2732173769296725371a3414031a62192a032a0a9409840974084a743a761a5a67597a387a392a390a380a3a983a273a07375a1a471a051a341)) = box27686_10_gram802_run0 := by decide +kernel

private def box27686_10_gram802_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram802_run0.bind (run row27686Orientation.signs 32 0x95b6b596b58696a595a3a983b573b792a3829562967185718261a6518741a6218621762132a0a94086b9b39884a782a796a561a5b79487938493819398739573827352739143769296729571a6219740914061a597a387a3))).map Grid.toRows)
private def box27686_10_gram802_run32 : Option (Grid 12) := box27686_10_gram802_run32Rows.map Grid.ofRows
private theorem box27686_10_gram802_run32_eq : (box27686_10_gram802_run0.bind (run row27686Orientation.signs 32 0x95b6b596b58696a595a3a983b573b792a3829562967185718261a6518741a6218621762132a0a94086b9b39884a782a796a561a5b79487938493819398739573827352739143769296729571a6219740914061a597a387a3)) = box27686_10_gram802_run32 := by decide +kernel

private def box27686_10_gram802_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram802_run32.bind (run row27686Orientation.signs 12 0x95b6b596b58696a595a3a983b573b792a382956296718571))).map Grid.toRows)
private def box27686_10_gram802_run64 : Option (Grid 12) := box27686_10_gram802_run64Rows.map Grid.ofRows
private theorem box27686_10_gram802_run64_eq : (box27686_10_gram802_run32.bind (run row27686Orientation.signs 12 0x95b6b596b58696a595a3a983b573b792a382956296718571)) = box27686_10_gram802_run64 := by decide +kernel

private theorem box27686_10_gram802_run : box27686_10_gram800_right.bind (run row27686Orientation.signs 76 0x95b6b596b58696a595a3a983b573b792a3829562967185718261a6518741a6218621762132a0a94086b9b39884a782a796a561a5b79487938493819398739573827352739143769296729571a6219740914061a597a387a392a390a3a983a2732173769296725371a3414031a62192a032a0a9409840974084a743a761a5a67597a387a392a390a380a3a983a273a07375a1a471a051a341) = box27686_10_gram802_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x95b6b596b58696a595a3a983b573b792a3829562967185718261a6518741a6218621762132a0a94086b9b39884a782a796a561a5b79487938493819398739573827352739143769296729571a6219740914061a597a387a392a390a3a983a2732173769296725371a3414031a62192a032a0a9409840974084a743a761a5a67597a387a392a390a380a3a983a273a07375a1a471a051a341 box27686_10_gram802_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x95b6b596b58696a595a3a983b573b792a3829562967185718261a6518741a6218621762132a0a94086b9b39884a782a796a561a5b79487938493819398739573827352739143769296729571a6219740914061a597a387a3 box27686_10_gram802_run32_eq (box27686_10_gram802_run64_eq))

def box27686_10_gram802 : Tree 12 := .close 76 0x95b6b596b58696a595a3a983b573b792a3829562967185718261a6518741a6218621762132a0a94086b9b39884a782a796a561a5b79487938493819398739573827352739143769296729571a6219740914061a597a387a392a390a3a983a2732173769296725371a3414031a62192a032a0a9409840974084a743a761a5a67597a387a392a390a380a3a983a273a07375a1a471a051a341
private theorem box27686_10_gram802_checked : box27686_10_gram802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram800_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram802_run (by decide +kernel)

def box27686_10_gram800 : Tree 12 := .split 18 0xa940984084a787a384932173a0738073a3414031327087a3507375a1a471a37143717031 1 10 (147433459880093) box27686_10_gram801 box27686_10_gram802
private theorem box27686_10_gram800_checked : box27686_10_gram800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram799_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram800_run box27686_10_gram800_left_eq box27686_10_gram800_right_eq box27686_10_gram801_checked box27686_10_gram802_checked

private def box27686_10_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram799_right.bind (run row27686Orientation.signs 15 0x635297315273217363725371403132709143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_10_gram803_run0 : Option (Grid 12) := box27686_10_gram803_run0Rows.map Grid.ofRows
private theorem box27686_10_gram803_run0_eq : (box27686_10_gram799_right.bind (run row27686Orientation.signs 15 0x635297315273217363725371403132709143a07275a1a471a37143717031)) = box27686_10_gram803_run0 := by decide +kernel

private theorem box27686_10_gram803_run : box27686_10_gram799_right.bind (run row27686Orientation.signs 15 0x635297315273217363725371403132709143a07275a1a471a37143717031) = box27686_10_gram803_run0 :=
  box27686_10_gram803_run0_eq

private def box27686_10_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram803_run0 0 0 1 10 (147433459880093) false).map Grid.toRows)
private def box27686_10_gram803_left : Option (Grid 12) := box27686_10_gram803_leftRows.map Grid.ofRows
private theorem box27686_10_gram803_left_eq : splitChild? row27686Orientation.signs box27686_10_gram803_run0 0 0 1 10 (147433459880093) false = box27686_10_gram803_left := by decide +kernel

private def box27686_10_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram803_run0 0 0 1 10 (147433459880093) true).map Grid.toRows)
private def box27686_10_gram803_right : Option (Grid 12) := box27686_10_gram803_rightRows.map Grid.ofRows
private theorem box27686_10_gram803_right_eq : splitChild? row27686Orientation.signs box27686_10_gram803_run0 0 0 1 10 (147433459880093) true = box27686_10_gram803_right := by decide +kernel

private def box27686_10_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram803_left.bind (run row27686Orientation.signs 32 0x862186b996b898b696a561a5967195718261a6218621a94098409740914061a582a390a384938193a9839873a2738273807376a28471a341a621a94098409740914084a761a5a67587a380a3a273a073a65375a182a1a471a371a341))).map Grid.toRows)
private def box27686_10_gram804_run0 : Option (Grid 12) := box27686_10_gram804_run0Rows.map Grid.ofRows
private theorem box27686_10_gram804_run0_eq : (box27686_10_gram803_left.bind (run row27686Orientation.signs 32 0x862186b996b898b696a561a5967195718261a6218621a94098409740914061a582a390a384938193a9839873a2738273807376a28471a341a621a94098409740914084a761a5a67587a380a3a273a073a65375a182a1a471a371a341)) = box27686_10_gram804_run0 := by decide +kernel

private def box27686_10_gram804_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram804_run0.bind (run row27686Orientation.signs 14 0x862186b996b898b696a561a5967195718261a6218621a94098409740))).map Grid.toRows)
private def box27686_10_gram804_run32 : Option (Grid 12) := box27686_10_gram804_run32Rows.map Grid.ofRows
private theorem box27686_10_gram804_run32_eq : (box27686_10_gram804_run0.bind (run row27686Orientation.signs 14 0x862186b996b898b696a561a5967195718261a6218621a94098409740)) = box27686_10_gram804_run32 := by decide +kernel

private theorem box27686_10_gram804_run : box27686_10_gram803_left.bind (run row27686Orientation.signs 46 0x862186b996b898b696a561a5967195718261a6218621a94098409740914061a582a390a384938193a9839873a2738273807376a28471a341a621a94098409740914084a761a5a67587a380a3a273a073a65375a182a1a471a371a341) = box27686_10_gram804_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x862186b996b898b696a561a5967195718261a6218621a94098409740914061a582a390a384938193a9839873a2738273807376a28471a341a621a94098409740914084a761a5a67587a380a3a273a073a65375a182a1a471a371a341 box27686_10_gram804_run0_eq (box27686_10_gram804_run32_eq)

def box27686_10_gram804 : Tree 12 := .close 46 0x862186b996b898b696a561a5967195718261a6218621a94098409740914061a582a390a384938193a9839873a2738273807376a28471a341a621a94098409740914084a761a5a67587a380a3a273a073a65375a182a1a471a371a341
private theorem box27686_10_gram804_checked : box27686_10_gram804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram803_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram804_run (by decide +kernel)

private def box27686_10_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram803_right.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621914086b996a561a52173914382a19671957197314031a62132a0a94098409740914043a761a587a390a38493a27382732173a0738073914376a28471a3414031a62132a0a940984084a743a761a5a67587a3a2738073a65387a175a1a471a341a041))).map Grid.toRows)
private def box27686_10_gram805_run0 : Option (Grid 12) := box27686_10_gram805_run0Rows.map Grid.ofRows
private theorem box27686_10_gram805_run0_eq : (box27686_10_gram803_right.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621914086b996a561a52173914382a19671957197314031a62132a0a94098409740914043a761a587a390a38493a27382732173a0738073914376a28471a3414031a62132a0a940984084a743a761a5a67587a3a2738073a65387a175a1a471a341a041)) = box27686_10_gram805_run0 := by decide +kernel

private def box27686_10_gram805_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram805_run0.bind (run row27686Orientation.signs 23 0x96b898b69873967186217621914086b996a561a52173914382a19671957197314031a62132a0a940984097409140))).map Grid.toRows)
private def box27686_10_gram805_run32 : Option (Grid 12) := box27686_10_gram805_run32Rows.map Grid.ofRows
private theorem box27686_10_gram805_run32_eq : (box27686_10_gram805_run0.bind (run row27686Orientation.signs 23 0x96b898b69873967186217621914086b996a561a52173914382a19671957197314031a62132a0a940984097409140)) = box27686_10_gram805_run32 := by decide +kernel

private theorem box27686_10_gram805_run : box27686_10_gram803_right.bind (run row27686Orientation.signs 55 0x96b898b69873967186217621914086b996a561a52173914382a19671957197314031a62132a0a94098409740914043a761a587a390a38493a27382732173a0738073914376a28471a3414031a62132a0a940984084a743a761a5a67587a3a2738073a65387a175a1a471a341a041) = box27686_10_gram805_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x96b898b69873967186217621914086b996a561a52173914382a19671957197314031a62132a0a94098409740914043a761a587a390a38493a27382732173a0738073914376a28471a3414031a62132a0a940984084a743a761a5a67587a3a2738073a65387a175a1a471a341a041 box27686_10_gram805_run0_eq (box27686_10_gram805_run32_eq)

def box27686_10_gram805 : Tree 12 := .close 55 0x96b898b69873967186217621914086b996a561a52173914382a19671957197314031a62132a0a94098409740914043a761a587a390a38493a27382732173a0738073914376a28471a3414031a62132a0a940984084a743a761a5a67587a3a2738073a65387a175a1a471a341a041
private theorem box27686_10_gram805_checked : box27686_10_gram805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram803_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram805_run (by decide +kernel)

def box27686_10_gram803 : Tree 12 := .split 15 0x635297315273217363725371403132709143a07275a1a471a37143717031 1 10 (147433459880093) box27686_10_gram804 box27686_10_gram805
private theorem box27686_10_gram803_checked : box27686_10_gram803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram799_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram803_run box27686_10_gram803_left_eq box27686_10_gram803_right_eq box27686_10_gram804_checked box27686_10_gram805_checked

def box27686_10_gram799 : Tree 12 := .split 0 0x0 1 7 (-77369874984236) box27686_10_gram800 box27686_10_gram803
private theorem box27686_10_gram799_checked : box27686_10_gram799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram798_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram799_run box27686_10_gram799_left_eq box27686_10_gram799_right_eq box27686_10_gram800_checked box27686_10_gram803_checked

private theorem box27686_10_gram806_run : box27686_10_gram798_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram798_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram798_right

private def box27686_10_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram798_right 0 0 1 7 (-77369874984236) false).map Grid.toRows)
private def box27686_10_gram806_left : Option (Grid 12) := box27686_10_gram806_leftRows.map Grid.ofRows
private theorem box27686_10_gram806_left_eq : splitChild? row27686Orientation.signs box27686_10_gram798_right 0 0 1 7 (-77369874984236) false = box27686_10_gram806_left := by decide +kernel

private def box27686_10_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram798_right 0 0 1 7 (-77369874984236) true).map Grid.toRows)
private def box27686_10_gram806_right : Option (Grid 12) := box27686_10_gram806_rightRows.map Grid.ofRows
private theorem box27686_10_gram806_right_eq : splitChild? row27686Orientation.signs box27686_10_gram798_right 0 0 1 7 (-77369874984236) true = box27686_10_gram806_right := by decide +kernel

private def box27686_10_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram806_left.bind (run row27686Orientation.signs 12 0x637276536372537140313270507375a1a471437197317031))).map Grid.toRows)
private def box27686_10_gram807_run0 : Option (Grid 12) := box27686_10_gram807_run0Rows.map Grid.ofRows
private theorem box27686_10_gram807_run0_eq : (box27686_10_gram806_left.bind (run row27686Orientation.signs 12 0x637276536372537140313270507375a1a471437197317031)) = box27686_10_gram807_run0 := by decide +kernel

private theorem box27686_10_gram807_run : box27686_10_gram806_left.bind (run row27686Orientation.signs 12 0x637276536372537140313270507375a1a471437197317031) = box27686_10_gram807_run0 :=
  box27686_10_gram807_run0_eq

private def box27686_10_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram807_run0 0 0 1 10 (147433459880093) false).map Grid.toRows)
private def box27686_10_gram807_left : Option (Grid 12) := box27686_10_gram807_leftRows.map Grid.ofRows
private theorem box27686_10_gram807_left_eq : splitChild? row27686Orientation.signs box27686_10_gram807_run0 0 0 1 10 (147433459880093) false = box27686_10_gram807_left := by decide +kernel

private def box27686_10_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram807_run0 0 0 1 10 (147433459880093) true).map Grid.toRows)
private def box27686_10_gram807_right : Option (Grid 12) := box27686_10_gram807_rightRows.map Grid.ofRows
private theorem box27686_10_gram807_right_eq : splitChild? row27686Orientation.signs box27686_10_gram807_run0 0 0 1 10 (147433459880093) true = box27686_10_gram807_right := by decide +kernel

private def box27686_10_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram807_left.bind (run row27686Orientation.signs 15 0x93a898a3a9839873a341a9409840974084a787a380a3a073a471a051a341))).map Grid.toRows)
private def box27686_10_gram808_run0 : Option (Grid 12) := box27686_10_gram808_run0Rows.map Grid.ofRows
private theorem box27686_10_gram808_run0_eq : (box27686_10_gram807_left.bind (run row27686Orientation.signs 15 0x93a898a3a9839873a341a9409840974084a787a380a3a073a471a051a341)) = box27686_10_gram808_run0 := by decide +kernel

private theorem box27686_10_gram808_run : box27686_10_gram807_left.bind (run row27686Orientation.signs 15 0x93a898a3a9839873a341a9409840974084a787a380a3a073a471a051a341) = box27686_10_gram808_run0 :=
  box27686_10_gram808_run0_eq

def box27686_10_gram808 : Tree 12 := .close 15 0x93a898a3a9839873a341a9409840974084a787a380a3a073a471a051a341
private theorem box27686_10_gram808_checked : box27686_10_gram808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram807_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram808_run (by decide +kernel)

private def box27686_10_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram807_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a595a3987363529571a621862132a0a9409740914082a761a587a390a387938193a9839873a273827352732173a653914363525371a341403132a0a94098409740914084a743a787a380a3a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_10_gram809_run0 : Option (Grid 12) := box27686_10_gram809_run0Rows.map Grid.ofRows
private theorem box27686_10_gram809_run0_eq : (box27686_10_gram807_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a595a3987363529571a621862132a0a9409740914082a761a587a390a387938193a9839873a273827352732173a653914363525371a341403132a0a94098409740914084a743a787a380a3a2735273a07375a1a471a051a341)) = box27686_10_gram809_run0 := by decide +kernel

private def box27686_10_gram809_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram809_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b696a595a3987363529571a621862132a0a9409740914082a761a5))).map Grid.toRows)
private def box27686_10_gram809_run32 : Option (Grid 12) := box27686_10_gram809_run32Rows.map Grid.ofRows
private theorem box27686_10_gram809_run32_eq : (box27686_10_gram809_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b696a595a3987363529571a621862132a0a9409740914082a761a5)) = box27686_10_gram809_run32 := by decide +kernel

private theorem box27686_10_gram809_run : box27686_10_gram807_right.bind (run row27686Orientation.signs 49 0x63b996b8b39898b696a595a3987363529571a621862132a0a9409740914082a761a587a390a387938193a9839873a273827352732173a653914363525371a341403132a0a94098409740914084a743a787a380a3a2735273a07375a1a471a051a341) = box27686_10_gram809_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x63b996b8b39898b696a595a3987363529571a621862132a0a9409740914082a761a587a390a387938193a9839873a273827352732173a653914363525371a341403132a0a94098409740914084a743a787a380a3a2735273a07375a1a471a051a341 box27686_10_gram809_run0_eq (box27686_10_gram809_run32_eq)

def box27686_10_gram809 : Tree 12 := .close 49 0x63b996b8b39898b696a595a3987363529571a621862132a0a9409740914082a761a587a390a387938193a9839873a273827352732173a653914363525371a341403132a0a94098409740914084a743a787a380a3a2735273a07375a1a471a051a341
private theorem box27686_10_gram809_checked : box27686_10_gram809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram807_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram809_run (by decide +kernel)

def box27686_10_gram807 : Tree 12 := .split 12 0x637276536372537140313270507375a1a471437197317031 1 10 (147433459880093) box27686_10_gram808 box27686_10_gram809
private theorem box27686_10_gram807_checked : box27686_10_gram807.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram806_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram807_run box27686_10_gram807_left_eq box27686_10_gram807_right_eq box27686_10_gram808_checked box27686_10_gram809_checked

private def box27686_10_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram806_right.bind (run row27686Orientation.signs 13 0x97412173a07363725371a34132705073914375a1a47143717031))).map Grid.toRows)
private def box27686_10_gram810_run0 : Option (Grid 12) := box27686_10_gram810_run0Rows.map Grid.ofRows
private theorem box27686_10_gram810_run0_eq : (box27686_10_gram806_right.bind (run row27686Orientation.signs 13 0x97412173a07363725371a34132705073914375a1a47143717031)) = box27686_10_gram810_run0 := by decide +kernel

private theorem box27686_10_gram810_run : box27686_10_gram806_right.bind (run row27686Orientation.signs 13 0x97412173a07363725371a34132705073914375a1a47143717031) = box27686_10_gram810_run0 :=
  box27686_10_gram810_run0_eq

private def box27686_10_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram810_run0 0 0 1 10 (147433459880093) false).map Grid.toRows)
private def box27686_10_gram810_left : Option (Grid 12) := box27686_10_gram810_leftRows.map Grid.ofRows
private theorem box27686_10_gram810_left_eq : splitChild? row27686Orientation.signs box27686_10_gram810_run0 0 0 1 10 (147433459880093) false = box27686_10_gram810_left := by decide +kernel

private def box27686_10_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram810_run0 0 0 1 10 (147433459880093) true).map Grid.toRows)
private def box27686_10_gram810_right : Option (Grid 12) := box27686_10_gram810_rightRows.map Grid.ofRows
private theorem box27686_10_gram810_right_eq : splitChild? row27686Orientation.signs box27686_10_gram810_run0 0 0 1 10 (147433459880093) true = box27686_10_gram810_right := by decide +kernel

private def box27686_10_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram810_left.bind (run row27686Orientation.signs 32 0x98b698a3967186217621a940984061a590a384938193a9839783987382738073769296728471a051a34150314031a621a94098409740914043a761a597a387a392a3a983a6537653635284715371a341403192a0a940984084a743a787a380a3a273527375a1a471a051a341))).map Grid.toRows)
private def box27686_10_gram811_run0 : Option (Grid 12) := box27686_10_gram811_run0Rows.map Grid.ofRows
private theorem box27686_10_gram811_run0_eq : (box27686_10_gram810_left.bind (run row27686Orientation.signs 32 0x98b698a3967186217621a940984061a590a384938193a9839783987382738073769296728471a051a34150314031a621a94098409740914043a761a597a387a392a3a983a6537653635284715371a341403192a0a940984084a743a787a380a3a273527375a1a471a051a341)) = box27686_10_gram811_run0 := by decide +kernel

private def box27686_10_gram811_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram811_run0.bind (run row27686Orientation.signs 22 0x98b698a3967186217621a940984061a590a384938193a9839783987382738073769296728471a051a3415031))).map Grid.toRows)
private def box27686_10_gram811_run32 : Option (Grid 12) := box27686_10_gram811_run32Rows.map Grid.ofRows
private theorem box27686_10_gram811_run32_eq : (box27686_10_gram811_run0.bind (run row27686Orientation.signs 22 0x98b698a3967186217621a940984061a590a384938193a9839783987382738073769296728471a051a3415031)) = box27686_10_gram811_run32 := by decide +kernel

private theorem box27686_10_gram811_run : box27686_10_gram810_left.bind (run row27686Orientation.signs 54 0x98b698a3967186217621a940984061a590a384938193a9839783987382738073769296728471a051a34150314031a621a94098409740914043a761a597a387a392a3a983a6537653635284715371a341403192a0a940984084a743a787a380a3a273527375a1a471a051a341) = box27686_10_gram811_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x98b698a3967186217621a940984061a590a384938193a9839783987382738073769296728471a051a34150314031a621a94098409740914043a761a597a387a392a3a983a6537653635284715371a341403192a0a940984084a743a787a380a3a273527375a1a471a051a341 box27686_10_gram811_run0_eq (box27686_10_gram811_run32_eq)

def box27686_10_gram811 : Tree 12 := .close 54 0x98b698a3967186217621a940984061a590a384938193a9839783987382738073769296728471a051a34150314031a621a94098409740914043a761a597a387a392a3a983a6537653635284715371a341403192a0a940984084a743a787a380a3a273527375a1a471a051a341
private theorem box27686_10_gram811_checked : box27686_10_gram811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram810_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram811_run (by decide +kernel)

private def box27686_10_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram810_right.bind (run row27686Orientation.signs 32 0x96b898b6987396719741862176219740914021a761a587a382a381939873a273827321739143904376a2a3414031a62132a098409740914084a743a721a761a587a380a38493a2732173a073a653904363525371a341403132a0984084a743a7a67587a3a273527375a1a471a051a341))).map Grid.toRows)
private def box27686_10_gram812_run0 : Option (Grid 12) := box27686_10_gram812_run0Rows.map Grid.ofRows
private theorem box27686_10_gram812_run0_eq : (box27686_10_gram810_right.bind (run row27686Orientation.signs 32 0x96b898b6987396719741862176219740914021a761a587a382a381939873a273827321739143904376a2a3414031a62132a098409740914084a743a721a761a587a380a38493a2732173a073a653904363525371a341403132a0984084a743a7a67587a3a273527375a1a471a051a341)) = box27686_10_gram812_run0 := by decide +kernel

private def box27686_10_gram812_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram812_run0.bind (run row27686Orientation.signs 24 0x96b898b6987396719741862176219740914021a761a587a382a381939873a273827321739143904376a2a3414031a621))).map Grid.toRows)
private def box27686_10_gram812_run32 : Option (Grid 12) := box27686_10_gram812_run32Rows.map Grid.ofRows
private theorem box27686_10_gram812_run32_eq : (box27686_10_gram812_run0.bind (run row27686Orientation.signs 24 0x96b898b6987396719741862176219740914021a761a587a382a381939873a273827321739143904376a2a3414031a621)) = box27686_10_gram812_run32 := by decide +kernel

private theorem box27686_10_gram812_run : box27686_10_gram810_right.bind (run row27686Orientation.signs 56 0x96b898b6987396719741862176219740914021a761a587a382a381939873a273827321739143904376a2a3414031a62132a098409740914084a743a721a761a587a380a38493a2732173a073a653904363525371a341403132a0984084a743a7a67587a3a273527375a1a471a051a341) = box27686_10_gram812_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x96b898b6987396719741862176219740914021a761a587a382a381939873a273827321739143904376a2a3414031a62132a098409740914084a743a721a761a587a380a38493a2732173a073a653904363525371a341403132a0984084a743a7a67587a3a273527375a1a471a051a341 box27686_10_gram812_run0_eq (box27686_10_gram812_run32_eq)

def box27686_10_gram812 : Tree 12 := .close 56 0x96b898b6987396719741862176219740914021a761a587a382a381939873a273827321739143904376a2a3414031a62132a098409740914084a743a721a761a587a380a38493a2732173a073a653904363525371a341403132a0984084a743a7a67587a3a273527375a1a471a051a341
private theorem box27686_10_gram812_checked : box27686_10_gram812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram810_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram812_run (by decide +kernel)

def box27686_10_gram810 : Tree 12 := .split 13 0x97412173a07363725371a34132705073914375a1a47143717031 1 10 (147433459880093) box27686_10_gram811 box27686_10_gram812
private theorem box27686_10_gram810_checked : box27686_10_gram810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram806_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram810_run box27686_10_gram810_left_eq box27686_10_gram810_right_eq box27686_10_gram811_checked box27686_10_gram812_checked

def box27686_10_gram806 : Tree 12 := .split 0 0x0 1 7 (-77369874984236) box27686_10_gram807 box27686_10_gram810
private theorem box27686_10_gram806_checked : box27686_10_gram806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram798_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram806_run box27686_10_gram806_left_eq box27686_10_gram806_right_eq box27686_10_gram807_checked box27686_10_gram810_checked

def box27686_10_gram798 : Tree 12 := .split 0 0x0 3 7 (49537980528146) box27686_10_gram799 box27686_10_gram806
private theorem box27686_10_gram798_checked : box27686_10_gram798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram790_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram798_run box27686_10_gram798_left_eq box27686_10_gram798_right_eq box27686_10_gram799_checked box27686_10_gram806_checked

def box27686_10_gram790 : Tree 12 := .split 8 0x403192304371954143a7a4715471a371 1 10 (135756195730783) box27686_10_gram791 box27686_10_gram798
theorem box27686_10_gram790_checked : box27686_10_gram790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram778_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram790_run box27686_10_gram790_left_eq box27686_10_gram790_right_eq box27686_10_gram791_checked box27686_10_gram798_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
