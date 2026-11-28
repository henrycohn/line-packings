module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box07.Bounds

/-! # Gram checks for row 27654 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27654_7_gram21_run : box27654_7_gram1_right.bind (run row27654Orientation.signs 0 0x0) = box27654_7_gram1_right :=
  run_from_zero row27654Orientation.signs 0 box27654_7_gram1_right

private def box27654_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram1_right 0 0 0 7 (70118228610379) false).map Grid.toRows)
private def box27654_7_gram21_left : Option (Grid 12) := box27654_7_gram21_leftRows.map Grid.ofRows
private theorem box27654_7_gram21_left_eq : splitChild? row27654Orientation.signs box27654_7_gram1_right 0 0 0 7 (70118228610379) false = box27654_7_gram21_left := by decide +kernel

private def box27654_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram1_right 0 0 0 7 (70118228610379) true).map Grid.toRows)
private def box27654_7_gram21_right : Option (Grid 12) := box27654_7_gram21_rightRows.map Grid.ofRows
private theorem box27654_7_gram21_right_eq : splitChild? row27654Orientation.signs box27654_7_gram1_right 0 0 0 7 (70118228610379) true = box27654_7_gram21_right := by decide +kernel

private def box27654_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram21_left.bind (run row27654Orientation.signs 17 0xb084b082b0724081807184908470817087208710b287807287908490987097408720))).map Grid.toRows)
private def box27654_7_gram22_run0 : Option (Grid 12) := box27654_7_gram22_run0Rows.map Grid.ofRows
private theorem box27654_7_gram22_run0_eq : (box27654_7_gram21_left.bind (run row27654Orientation.signs 17 0xb084b082b0724081807184908470817087208710b287807287908490987097408720)) = box27654_7_gram22_run0 := by decide +kernel

private theorem box27654_7_gram22_run : box27654_7_gram21_left.bind (run row27654Orientation.signs 17 0xb084b082b0724081807184908470817087208710b287807287908490987097408720) = box27654_7_gram22_run0 :=
  box27654_7_gram22_run0_eq

def box27654_7_gram22 : Tree 12 := .close 17 0xb084b082b0724081807184908470817087208710b287807287908490987097408720
private theorem box27654_7_gram22_checked : box27654_7_gram22.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box27654_7_gram22_run (by decide +kernel)

private theorem box27654_7_gram23_run : box27654_7_gram21_right.bind (run row27654Orientation.signs 0 0x0) = box27654_7_gram21_right :=
  run_from_zero row27654Orientation.signs 0 box27654_7_gram21_right

private def box27654_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram21_right 0 0 1 7 (-60549685251280) false).map Grid.toRows)
private def box27654_7_gram23_left : Option (Grid 12) := box27654_7_gram23_leftRows.map Grid.ofRows
private theorem box27654_7_gram23_left_eq : splitChild? row27654Orientation.signs box27654_7_gram21_right 0 0 1 7 (-60549685251280) false = box27654_7_gram23_left := by decide +kernel

private def box27654_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram21_right 0 0 1 7 (-60549685251280) true).map Grid.toRows)
private def box27654_7_gram23_right : Option (Grid 12) := box27654_7_gram23_rightRows.map Grid.ofRows
private theorem box27654_7_gram23_right_eq : splitChild? row27654Orientation.signs box27654_7_gram21_right 0 0 1 7 (-60549685251280) true = box27654_7_gram23_right := by decide +kernel

private theorem box27654_7_gram24_run : box27654_7_gram23_left.bind (run row27654Orientation.signs 0 0x0) = box27654_7_gram23_left :=
  run_from_zero row27654Orientation.signs 0 box27654_7_gram23_left

private def box27654_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram23_left 0 0 0 7 (92636851790662) false).map Grid.toRows)
private def box27654_7_gram24_left : Option (Grid 12) := box27654_7_gram24_leftRows.map Grid.ofRows
private theorem box27654_7_gram24_left_eq : splitChild? row27654Orientation.signs box27654_7_gram23_left 0 0 0 7 (92636851790662) false = box27654_7_gram24_left := by decide +kernel

private def box27654_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram23_left 0 0 0 7 (92636851790662) true).map Grid.toRows)
private def box27654_7_gram24_right : Option (Grid 12) := box27654_7_gram24_rightRows.map Grid.ofRows
private theorem box27654_7_gram24_right_eq : splitChild? row27654Orientation.signs box27654_7_gram23_left 0 0 0 7 (92636851790662) true = box27654_7_gram24_right := by decide +kernel

private def box27654_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram24_left.bind (run row27654Orientation.signs 1 0x8072))).map Grid.toRows)
private def box27654_7_gram25_run0 : Option (Grid 12) := box27654_7_gram25_run0Rows.map Grid.ofRows
private theorem box27654_7_gram25_run0_eq : (box27654_7_gram24_left.bind (run row27654Orientation.signs 1 0x8072)) = box27654_7_gram25_run0 := by decide +kernel

private theorem box27654_7_gram25_run : box27654_7_gram24_left.bind (run row27654Orientation.signs 1 0x8072) = box27654_7_gram25_run0 :=
  box27654_7_gram25_run0_eq

private def box27654_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram25_run0 0 0 1 7 (-80251227140530) false).map Grid.toRows)
private def box27654_7_gram25_left : Option (Grid 12) := box27654_7_gram25_leftRows.map Grid.ofRows
private theorem box27654_7_gram25_left_eq : splitChild? row27654Orientation.signs box27654_7_gram25_run0 0 0 1 7 (-80251227140530) false = box27654_7_gram25_left := by decide +kernel

private def box27654_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram25_run0 0 0 1 7 (-80251227140530) true).map Grid.toRows)
private def box27654_7_gram25_right : Option (Grid 12) := box27654_7_gram25_rightRows.map Grid.ofRows
private theorem box27654_7_gram25_right_eq : splitChild? row27654Orientation.signs box27654_7_gram25_run0 0 0 1 7 (-80251227140530) true = box27654_7_gram25_right := by decide +kernel

private def box27654_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram25_left.bind (run row27654Orientation.signs 30 0xb5767382879098708720b6a9807287909870b9408720b0728072879098708720b2878072879098708720b97480728790974097419140b07484714071))).map Grid.toRows)
private def box27654_7_gram26_run0 : Option (Grid 12) := box27654_7_gram26_run0Rows.map Grid.ofRows
private theorem box27654_7_gram26_run0_eq : (box27654_7_gram25_left.bind (run row27654Orientation.signs 30 0xb5767382879098708720b6a9807287909870b9408720b0728072879098708720b2878072879098708720b97480728790974097419140b07484714071)) = box27654_7_gram26_run0 := by decide +kernel

private theorem box27654_7_gram26_run : box27654_7_gram25_left.bind (run row27654Orientation.signs 30 0xb5767382879098708720b6a9807287909870b9408720b0728072879098708720b2878072879098708720b97480728790974097419140b07484714071) = box27654_7_gram26_run0 :=
  box27654_7_gram26_run0_eq

private def box27654_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram26_run0 0 0 0 7 (81377540200520) false).map Grid.toRows)
private def box27654_7_gram26_left : Option (Grid 12) := box27654_7_gram26_leftRows.map Grid.ofRows
private theorem box27654_7_gram26_left_eq : splitChild? row27654Orientation.signs box27654_7_gram26_run0 0 0 0 7 (81377540200520) false = box27654_7_gram26_left := by decide +kernel

private def box27654_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram26_run0 0 0 0 7 (81377540200520) true).map Grid.toRows)
private def box27654_7_gram26_right : Option (Grid 12) := box27654_7_gram26_rightRows.map Grid.ofRows
private theorem box27654_7_gram26_right_eq : splitChild? row27654Orientation.signs box27654_7_gram26_run0 0 0 0 7 (81377540200520) true = box27654_7_gram26_right := by decide +kernel

private def box27654_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram26_left.bind (run row27654Orientation.signs 9 0x80b7b084b074807340718490987087207310))).map Grid.toRows)
private def box27654_7_gram27_run0 : Option (Grid 12) := box27654_7_gram27_run0Rows.map Grid.ofRows
private theorem box27654_7_gram27_run0_eq : (box27654_7_gram26_left.bind (run row27654Orientation.signs 9 0x80b7b084b074807340718490987087207310)) = box27654_7_gram27_run0 := by decide +kernel

private theorem box27654_7_gram27_run : box27654_7_gram26_left.bind (run row27654Orientation.signs 9 0x80b7b084b074807340718490987087207310) = box27654_7_gram27_run0 :=
  box27654_7_gram27_run0_eq

def box27654_7_gram27 : Tree 12 := .close 9 0x80b7b084b074807340718490987087207310
private theorem box27654_7_gram27_checked : box27654_7_gram27.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box27654_7_gram27_run (by decide +kernel)

private def box27654_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram26_right.bind (run row27654Orientation.signs 19 0x80b7b0848073b072b281872184909870b1702170974021308720b17580724071879032707310))).map Grid.toRows)
private def box27654_7_gram28_run0 : Option (Grid 12) := box27654_7_gram28_run0Rows.map Grid.ofRows
private theorem box27654_7_gram28_run0_eq : (box27654_7_gram26_right.bind (run row27654Orientation.signs 19 0x80b7b0848073b072b281872184909870b1702170974021308720b17580724071879032707310)) = box27654_7_gram28_run0 := by decide +kernel

private theorem box27654_7_gram28_run : box27654_7_gram26_right.bind (run row27654Orientation.signs 19 0x80b7b0848073b072b281872184909870b1702170974021308720b17580724071879032707310) = box27654_7_gram28_run0 :=
  box27654_7_gram28_run0_eq

def box27654_7_gram28 : Tree 12 := .close 19 0x80b7b0848073b072b281872184909870b1702170974021308720b17580724071879032707310
private theorem box27654_7_gram28_checked : box27654_7_gram28.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box27654_7_gram28_run (by decide +kernel)

def box27654_7_gram26 : Tree 12 := .split 30 0xb5767382879098708720b6a9807287909870b9408720b0728072879098708720b2878072879098708720b97480728790974097419140b07484714071 0 7 (81377540200520) box27654_7_gram27 box27654_7_gram28
private theorem box27654_7_gram26_checked : box27654_7_gram26.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram25_left = true :=
  Tree.checkToFrom_split_eq box27654_7_gram26_run box27654_7_gram26_left_eq box27654_7_gram26_right_eq box27654_7_gram27_checked box27654_7_gram28_checked

private def box27654_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram25_right.bind (run row27654Orientation.signs 21 0xb0844081807184b084909870847081708720b073807197409730872087107310b0747382807240718710))).map Grid.toRows)
private def box27654_7_gram29_run0 : Option (Grid 12) := box27654_7_gram29_run0Rows.map Grid.ofRows
private theorem box27654_7_gram29_run0_eq : (box27654_7_gram25_right.bind (run row27654Orientation.signs 21 0xb0844081807184b084909870847081708720b073807197409730872087107310b0747382807240718710)) = box27654_7_gram29_run0 := by decide +kernel

private theorem box27654_7_gram29_run : box27654_7_gram25_right.bind (run row27654Orientation.signs 21 0xb0844081807184b084909870847081708720b073807197409730872087107310b0747382807240718710) = box27654_7_gram29_run0 :=
  box27654_7_gram29_run0_eq

def box27654_7_gram29 : Tree 12 := .close 21 0xb0844081807184b084909870847081708720b073807197409730872087107310b0747382807240718710
private theorem box27654_7_gram29_checked : box27654_7_gram29.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box27654_7_gram29_run (by decide +kernel)

def box27654_7_gram25 : Tree 12 := .split 1 0x8072 1 7 (-80251227140530) box27654_7_gram26 box27654_7_gram29
private theorem box27654_7_gram25_checked : box27654_7_gram25.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box27654_7_gram25_run box27654_7_gram25_left_eq box27654_7_gram25_right_eq box27654_7_gram26_checked box27654_7_gram29_checked

private theorem box27654_7_gram30_run : box27654_7_gram24_right.bind (run row27654Orientation.signs 0 0x0) = box27654_7_gram24_right :=
  run_from_zero row27654Orientation.signs 0 box27654_7_gram24_right

private def box27654_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram24_right 0 0 1 7 (-80251227140530) false).map Grid.toRows)
private def box27654_7_gram30_left : Option (Grid 12) := box27654_7_gram30_leftRows.map Grid.ofRows
private theorem box27654_7_gram30_left_eq : splitChild? row27654Orientation.signs box27654_7_gram24_right 0 0 1 7 (-80251227140530) false = box27654_7_gram30_left := by decide +kernel

private def box27654_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram24_right 0 0 1 7 (-80251227140530) true).map Grid.toRows)
private def box27654_7_gram30_right : Option (Grid 12) := box27654_7_gram30_rightRows.map Grid.ofRows
private theorem box27654_7_gram30_right_eq : splitChild? row27654Orientation.signs box27654_7_gram24_right 0 0 1 7 (-80251227140530) true = box27654_7_gram30_right := by decide +kernel

private theorem box27654_7_gram31_run : box27654_7_gram30_left.bind (run row27654Orientation.signs 0 0x0) = box27654_7_gram30_left :=
  run_from_zero row27654Orientation.signs 0 box27654_7_gram30_left

private def box27654_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram30_left 0 0 0 7 (103896163380803) false).map Grid.toRows)
private def box27654_7_gram31_left : Option (Grid 12) := box27654_7_gram31_leftRows.map Grid.ofRows
private theorem box27654_7_gram31_left_eq : splitChild? row27654Orientation.signs box27654_7_gram30_left 0 0 0 7 (103896163380803) false = box27654_7_gram31_left := by decide +kernel

private def box27654_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram30_left 0 0 0 7 (103896163380803) true).map Grid.toRows)
private def box27654_7_gram31_right : Option (Grid 12) := box27654_7_gram31_rightRows.map Grid.ofRows
private theorem box27654_7_gram31_right_eq : splitChild? row27654Orientation.signs box27654_7_gram30_left 0 0 0 7 (103896163380803) true = box27654_7_gram31_right := by decide +kernel

private def box27654_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram31_left.bind (run row27654Orientation.signs 2 0x42b7b287))).map Grid.toRows)
private def box27654_7_gram32_run0 : Option (Grid 12) := box27654_7_gram32_run0Rows.map Grid.ofRows
private theorem box27654_7_gram32_run0_eq : (box27654_7_gram31_left.bind (run row27654Orientation.signs 2 0x42b7b287)) = box27654_7_gram32_run0 := by decide +kernel

private theorem box27654_7_gram32_run : box27654_7_gram31_left.bind (run row27654Orientation.signs 2 0x42b7b287) = box27654_7_gram32_run0 :=
  box27654_7_gram32_run0_eq

private def box27654_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram32_run0 0 0 1 7 (-90101998085155) false).map Grid.toRows)
private def box27654_7_gram32_left : Option (Grid 12) := box27654_7_gram32_leftRows.map Grid.ofRows
private theorem box27654_7_gram32_left_eq : splitChild? row27654Orientation.signs box27654_7_gram32_run0 0 0 1 7 (-90101998085155) false = box27654_7_gram32_left := by decide +kernel

private def box27654_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram32_run0 0 0 1 7 (-90101998085155) true).map Grid.toRows)
private def box27654_7_gram32_right : Option (Grid 12) := box27654_7_gram32_rightRows.map Grid.ofRows
private theorem box27654_7_gram32_right_eq : splitChild? row27654Orientation.signs box27654_7_gram32_run0 0 0 1 7 (-90101998085155) true = box27654_7_gram32_right := by decide +kernel

private def box27654_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram32_left.bind (run row27654Orientation.signs 9 0xb175b540b072a45173414350954054715071))).map Grid.toRows)
private def box27654_7_gram33_run0 : Option (Grid 12) := box27654_7_gram33_run0Rows.map Grid.ofRows
private theorem box27654_7_gram33_run0_eq : (box27654_7_gram32_left.bind (run row27654Orientation.signs 9 0xb175b540b072a45173414350954054715071)) = box27654_7_gram33_run0 := by decide +kernel

private theorem box27654_7_gram33_run : box27654_7_gram32_left.bind (run row27654Orientation.signs 9 0xb175b540b072a45173414350954054715071) = box27654_7_gram33_run0 :=
  box27654_7_gram33_run0_eq

private def box27654_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram33_run0 0 0 0 7 (98266507585732) false).map Grid.toRows)
private def box27654_7_gram33_left : Option (Grid 12) := box27654_7_gram33_leftRows.map Grid.ofRows
private theorem box27654_7_gram33_left_eq : splitChild? row27654Orientation.signs box27654_7_gram33_run0 0 0 0 7 (98266507585732) false = box27654_7_gram33_left := by decide +kernel

private def box27654_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram33_run0 0 0 0 7 (98266507585732) true).map Grid.toRows)
private def box27654_7_gram33_right : Option (Grid 12) := box27654_7_gram33_rightRows.map Grid.ofRows
private theorem box27654_7_gram33_right_eq : splitChild? row27654Orientation.signs box27654_7_gram33_run0 0 0 0 7 (98266507585732) true = box27654_7_gram33_right := by decide +kernel

private def box27654_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram33_left.bind (run row27654Orientation.signs 23 0xa084a054a490a45050a9a097a0b4b084849380739852853284324371b07140718721927032702170974097307310))).map Grid.toRows)
private def box27654_7_gram34_run0 : Option (Grid 12) := box27654_7_gram34_run0Rows.map Grid.ofRows
private theorem box27654_7_gram34_run0_eq : (box27654_7_gram33_left.bind (run row27654Orientation.signs 23 0xa084a054a490a45050a9a097a0b4b084849380739852853284324371b07140718721927032702170974097307310)) = box27654_7_gram34_run0 := by decide +kernel

private theorem box27654_7_gram34_run : box27654_7_gram33_left.bind (run row27654Orientation.signs 23 0xa084a054a490a45050a9a097a0b4b084849380739852853284324371b07140718721927032702170974097307310) = box27654_7_gram34_run0 :=
  box27654_7_gram34_run0_eq

def box27654_7_gram34 : Tree 12 := .close 23 0xa084a054a490a45050a9a097a0b4b084849380739852853284324371b07140718721927032702170974097307310
private theorem box27654_7_gram34_checked : box27654_7_gram34.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram33_left = true :=
  Tree.checkToFrom_close_eq box27654_7_gram34_run (by decide +kernel)

private def box27654_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram33_right.bind (run row27654Orientation.signs 17 0x92709540a097b175b9749053b352327097409753734153414350b5409540b0715071))).map Grid.toRows)
private def box27654_7_gram35_run0 : Option (Grid 12) := box27654_7_gram35_run0Rows.map Grid.ofRows
private theorem box27654_7_gram35_run0_eq : (box27654_7_gram33_right.bind (run row27654Orientation.signs 17 0x92709540a097b175b9749053b352327097409753734153414350b5409540b0715071)) = box27654_7_gram35_run0 := by decide +kernel

private theorem box27654_7_gram35_run : box27654_7_gram33_right.bind (run row27654Orientation.signs 17 0x92709540a097b175b9749053b352327097409753734153414350b5409540b0715071) = box27654_7_gram35_run0 :=
  box27654_7_gram35_run0_eq

private def box27654_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram35_run0 0 0 1 7 (-95027383557468) false).map Grid.toRows)
private def box27654_7_gram35_left : Option (Grid 12) := box27654_7_gram35_leftRows.map Grid.ofRows
private theorem box27654_7_gram35_left_eq : splitChild? row27654Orientation.signs box27654_7_gram35_run0 0 0 1 7 (-95027383557468) false = box27654_7_gram35_left := by decide +kernel

private def box27654_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram35_run0 0 0 1 7 (-95027383557468) true).map Grid.toRows)
private def box27654_7_gram35_right : Option (Grid 12) := box27654_7_gram35_rightRows.map Grid.ofRows
private theorem box27654_7_gram35_right_eq : splitChild? row27654Orientation.signs box27654_7_gram35_run0 0 0 1 7 (-95027383557468) true = box27654_7_gram35_right := by decide +kernel

private def box27654_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram35_left.bind (run row27654Orientation.signs 32 0x80b4b0a4a094b08484938073905387b1b071a45153415041403198b0b170a170b9409540b0a9a095b175b98390539852b352b53285328432b28154714371b0715071734187213270b17021707310))).map Grid.toRows)
private def box27654_7_gram36_run0 : Option (Grid 12) := box27654_7_gram36_run0Rows.map Grid.ofRows
private theorem box27654_7_gram36_run0_eq : (box27654_7_gram35_left.bind (run row27654Orientation.signs 32 0x80b4b0a4a094b08484938073905387b1b071a45153415041403198b0b170a170b9409540b0a9a095b175b98390539852b352b53285328432b28154714371b0715071734187213270b17021707310)) = box27654_7_gram36_run0 := by decide +kernel

private def box27654_7_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram36_run0.bind (run row27654Orientation.signs 7 0x80b4b0a4a094b084849380739053))).map Grid.toRows)
private def box27654_7_gram36_run32 : Option (Grid 12) := box27654_7_gram36_run32Rows.map Grid.ofRows
private theorem box27654_7_gram36_run32_eq : (box27654_7_gram36_run0.bind (run row27654Orientation.signs 7 0x80b4b0a4a094b084849380739053)) = box27654_7_gram36_run32 := by decide +kernel

private theorem box27654_7_gram36_run : box27654_7_gram35_left.bind (run row27654Orientation.signs 39 0x80b4b0a4a094b08484938073905387b1b071a45153415041403198b0b170a170b9409540b0a9a095b175b98390539852b352b53285328432b28154714371b0715071734187213270b17021707310) = box27654_7_gram36_run32 :=
  run_from_eq row27654Orientation.signs 32 7 0x80b4b0a4a094b08484938073905387b1b071a45153415041403198b0b170a170b9409540b0a9a095b175b98390539852b352b53285328432b28154714371b0715071734187213270b17021707310 box27654_7_gram36_run0_eq (box27654_7_gram36_run32_eq)

def box27654_7_gram36 : Tree 12 := .close 39 0x80b4b0a4a094b08484938073905387b1b071a45153415041403198b0b170a170b9409540b0a9a095b175b98390539852b352b53285328432b28154714371b0715071734187213270b17021707310
private theorem box27654_7_gram36_checked : box27654_7_gram36.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram35_left = true :=
  Tree.checkToFrom_close_eq box27654_7_gram36_run (by decide +kernel)

private def box27654_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram35_right.bind (run row27654Orientation.signs 14 0xa095a0b4b08450748493807398528732853243715071407132707310))).map Grid.toRows)
private def box27654_7_gram37_run0 : Option (Grid 12) := box27654_7_gram37_run0Rows.map Grid.ofRows
private theorem box27654_7_gram37_run0_eq : (box27654_7_gram35_right.bind (run row27654Orientation.signs 14 0xa095a0b4b08450748493807398528732853243715071407132707310)) = box27654_7_gram37_run0 := by decide +kernel

private theorem box27654_7_gram37_run : box27654_7_gram35_right.bind (run row27654Orientation.signs 14 0xa095a0b4b08450748493807398528732853243715071407132707310) = box27654_7_gram37_run0 :=
  box27654_7_gram37_run0_eq

def box27654_7_gram37 : Tree 12 := .close 14 0xa095a0b4b08450748493807398528732853243715071407132707310
private theorem box27654_7_gram37_checked : box27654_7_gram37.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram35_right = true :=
  Tree.checkToFrom_close_eq box27654_7_gram37_run (by decide +kernel)

def box27654_7_gram35 : Tree 12 := .split 17 0x92709540a097b175b9749053b352327097409753734153414350b5409540b0715071 1 7 (-95027383557468) box27654_7_gram36 box27654_7_gram37
private theorem box27654_7_gram35_checked : box27654_7_gram35.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram33_right = true :=
  Tree.checkToFrom_split_eq box27654_7_gram35_run box27654_7_gram35_left_eq box27654_7_gram35_right_eq box27654_7_gram36_checked box27654_7_gram37_checked

def box27654_7_gram33 : Tree 12 := .split 9 0xb175b540b072a45173414350954054715071 0 7 (98266507585732) box27654_7_gram34 box27654_7_gram35
private theorem box27654_7_gram33_checked : box27654_7_gram33.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram32_left = true :=
  Tree.checkToFrom_split_eq box27654_7_gram33_run box27654_7_gram33_left_eq box27654_7_gram33_right_eq box27654_7_gram34_checked box27654_7_gram35_checked

private def box27654_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram32_right.bind (run row27654Orientation.signs 27 0xb0a4b08484938073843298714371a45187213270a1507310a0952174a0525071734142704350974095404310b0745074547150714071))).map Grid.toRows)
private def box27654_7_gram38_run0 : Option (Grid 12) := box27654_7_gram38_run0Rows.map Grid.ofRows
private theorem box27654_7_gram38_run0_eq : (box27654_7_gram32_right.bind (run row27654Orientation.signs 27 0xb0a4b08484938073843298714371a45187213270a1507310a0952174a0525071734142704350974095404310b0745074547150714071)) = box27654_7_gram38_run0 := by decide +kernel

private theorem box27654_7_gram38_run : box27654_7_gram32_right.bind (run row27654Orientation.signs 27 0xb0a4b08484938073843298714371a45187213270a1507310a0952174a0525071734142704350974095404310b0745074547150714071) = box27654_7_gram38_run0 :=
  box27654_7_gram38_run0_eq

def box27654_7_gram38 : Tree 12 := .close 27 0xb0a4b08484938073843298714371a45187213270a1507310a0952174a0525071734142704350974095404310b0745074547150714071
private theorem box27654_7_gram38_checked : box27654_7_gram38.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box27654_7_gram38_run (by decide +kernel)

def box27654_7_gram32 : Tree 12 := .split 2 0x42b7b287 1 7 (-90101998085155) box27654_7_gram33 box27654_7_gram38
private theorem box27654_7_gram32_checked : box27654_7_gram32.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram31_left = true :=
  Tree.checkToFrom_split_eq box27654_7_gram32_run box27654_7_gram32_left_eq box27654_7_gram32_right_eq box27654_7_gram33_checked box27654_7_gram38_checked

private theorem box27654_7_gram39_run : box27654_7_gram31_right.bind (run row27654Orientation.signs 0 0x0) = box27654_7_gram31_right :=
  run_from_zero row27654Orientation.signs 0 box27654_7_gram31_right

private def box27654_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram31_right 0 0 1 7 (-90101998085155) false).map Grid.toRows)
private def box27654_7_gram39_left : Option (Grid 12) := box27654_7_gram39_leftRows.map Grid.ofRows
private theorem box27654_7_gram39_left_eq : splitChild? row27654Orientation.signs box27654_7_gram31_right 0 0 1 7 (-90101998085155) false = box27654_7_gram39_left := by decide +kernel

private def box27654_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram31_right 0 0 1 7 (-90101998085155) true).map Grid.toRows)
private def box27654_7_gram39_right : Option (Grid 12) := box27654_7_gram39_rightRows.map Grid.ofRows
private theorem box27654_7_gram39_right_eq : splitChild? row27654Orientation.signs box27654_7_gram31_right 0 0 1 7 (-90101998085155) true = box27654_7_gram39_right := by decide +kernel

private def box27654_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram39_left.bind (run row27654Orientation.signs 21 0xa052a295b1759053b5323270954097539253905373415341327043509540b28754715071872121707310))).map Grid.toRows)
private def box27654_7_gram40_run0 : Option (Grid 12) := box27654_7_gram40_run0Rows.map Grid.ofRows
private theorem box27654_7_gram40_run0_eq : (box27654_7_gram39_left.bind (run row27654Orientation.signs 21 0xa052a295b1759053b5323270954097539253905373415341327043509540b28754715071872121707310)) = box27654_7_gram40_run0 := by decide +kernel

private theorem box27654_7_gram40_run : box27654_7_gram39_left.bind (run row27654Orientation.signs 21 0xa052a295b1759053b5323270954097539253905373415341327043509540b28754715071872121707310) = box27654_7_gram40_run0 :=
  box27654_7_gram40_run0_eq

private def box27654_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram40_run0 0 0 0 7 (109525819175874) false).map Grid.toRows)
private def box27654_7_gram40_left : Option (Grid 12) := box27654_7_gram40_leftRows.map Grid.ofRows
private theorem box27654_7_gram40_left_eq : splitChild? row27654Orientation.signs box27654_7_gram40_run0 0 0 0 7 (109525819175874) false = box27654_7_gram40_left := by decide +kernel

private def box27654_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram40_run0 0 0 0 7 (109525819175874) true).map Grid.toRows)
private def box27654_7_gram40_right : Option (Grid 12) := box27654_7_gram40_rightRows.map Grid.ofRows
private theorem box27654_7_gram40_right_eq : splitChild? row27654Orientation.signs box27654_7_gram40_run0 0 0 0 7 (109525819175874) true = box27654_7_gram40_right := by decide +kernel

private def box27654_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram40_left.bind (run row27654Orientation.signs 30 0xb094b983b382b352b590b270b940b0a9a095b9839852b352b281b07185baa097b287b175b9749253a8b2b532b281872192703270b170217097407310))).map Grid.toRows)
private def box27654_7_gram41_run0 : Option (Grid 12) := box27654_7_gram41_run0Rows.map Grid.ofRows
private theorem box27654_7_gram41_run0_eq : (box27654_7_gram40_left.bind (run row27654Orientation.signs 30 0xb094b983b382b352b590b270b940b0a9a095b9839852b352b281b07185baa097b287b175b9749253a8b2b532b281872192703270b170217097407310)) = box27654_7_gram41_run0 := by decide +kernel

private theorem box27654_7_gram41_run : box27654_7_gram40_left.bind (run row27654Orientation.signs 30 0xb094b983b382b352b590b270b940b0a9a095b9839852b352b281b07185baa097b287b175b9749253a8b2b532b281872192703270b170217097407310) = box27654_7_gram41_run0 :=
  box27654_7_gram41_run0_eq

def box27654_7_gram41 : Tree 12 := .close 30 0xb094b983b382b352b590b270b940b0a9a095b9839852b352b281b07185baa097b287b175b9749253a8b2b532b281872192703270b170217097407310
private theorem box27654_7_gram41_checked : box27654_7_gram41.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram40_left = true :=
  Tree.checkToFrom_close_eq box27654_7_gram41_run (by decide +kernel)

private def box27654_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram40_right.bind (run row27654Orientation.signs 16 0x10baa095b0848493905398528532843280324371b07150714231927032707310))).map Grid.toRows)
private def box27654_7_gram42_run0 : Option (Grid 12) := box27654_7_gram42_run0Rows.map Grid.ofRows
private theorem box27654_7_gram42_run0_eq : (box27654_7_gram40_right.bind (run row27654Orientation.signs 16 0x10baa095b0848493905398528532843280324371b07150714231927032707310)) = box27654_7_gram42_run0 := by decide +kernel

private theorem box27654_7_gram42_run : box27654_7_gram40_right.bind (run row27654Orientation.signs 16 0x10baa095b0848493905398528532843280324371b07150714231927032707310) = box27654_7_gram42_run0 :=
  box27654_7_gram42_run0_eq

def box27654_7_gram42 : Tree 12 := .close 16 0x10baa095b0848493905398528532843280324371b07150714231927032707310
private theorem box27654_7_gram42_checked : box27654_7_gram42.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram40_right = true :=
  Tree.checkToFrom_close_eq box27654_7_gram42_run (by decide +kernel)

def box27654_7_gram40 : Tree 12 := .split 21 0xa052a295b1759053b5323270954097539253905373415341327043509540b28754715071872121707310 0 7 (109525819175874) box27654_7_gram41 box27654_7_gram42
private theorem box27654_7_gram40_checked : box27654_7_gram40.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram39_left = true :=
  Tree.checkToFrom_split_eq box27654_7_gram40_run box27654_7_gram40_left_eq box27654_7_gram40_right_eq box27654_7_gram41_checked box27654_7_gram42_checked

private def box27654_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram39_right.bind (run row27654Orientation.signs 6 0x734143509540b17454715071))).map Grid.toRows)
private def box27654_7_gram43_run0 : Option (Grid 12) := box27654_7_gram43_run0Rows.map Grid.ofRows
private theorem box27654_7_gram43_run0_eq : (box27654_7_gram39_right.bind (run row27654Orientation.signs 6 0x734143509540b17454715071)) = box27654_7_gram43_run0 := by decide +kernel

private theorem box27654_7_gram43_run : box27654_7_gram39_right.bind (run row27654Orientation.signs 6 0x734143509540b17454715071) = box27654_7_gram43_run0 :=
  box27654_7_gram43_run0_eq

private def box27654_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram43_run0 0 0 0 7 (109525819175874) false).map Grid.toRows)
private def box27654_7_gram43_left : Option (Grid 12) := box27654_7_gram43_leftRows.map Grid.ofRows
private theorem box27654_7_gram43_left_eq : splitChild? row27654Orientation.signs box27654_7_gram43_run0 0 0 0 7 (109525819175874) false = box27654_7_gram43_left := by decide +kernel

private def box27654_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram43_run0 0 0 0 7 (109525819175874) true).map Grid.toRows)
private def box27654_7_gram43_right : Option (Grid 12) := box27654_7_gram43_rightRows.map Grid.ofRows
private theorem box27654_7_gram43_right_eq : splitChild? row27654Orientation.signs box27654_7_gram43_run0 0 0 0 7 (109525819175874) true = box27654_7_gram43_right := by decide +kernel

private def box27654_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram43_left.bind (run row27654Orientation.signs 1 0xb072))).map Grid.toRows)
private def box27654_7_gram44_run0 : Option (Grid 12) := box27654_7_gram44_run0Rows.map Grid.ofRows
private theorem box27654_7_gram44_run0_eq : (box27654_7_gram43_left.bind (run row27654Orientation.signs 1 0xb072)) = box27654_7_gram44_run0 := by decide +kernel

private theorem box27654_7_gram44_run : box27654_7_gram43_left.bind (run row27654Orientation.signs 1 0xb072) = box27654_7_gram44_run0 :=
  box27654_7_gram44_run0_eq

private def box27654_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram44_run0 0 0 1 7 (-85176612612843) false).map Grid.toRows)
private def box27654_7_gram44_left : Option (Grid 12) := box27654_7_gram44_leftRows.map Grid.ofRows
private theorem box27654_7_gram44_left_eq : splitChild? row27654Orientation.signs box27654_7_gram44_run0 0 0 1 7 (-85176612612843) false = box27654_7_gram44_left := by decide +kernel

private def box27654_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram44_run0 0 0 1 7 (-85176612612843) true).map Grid.toRows)
private def box27654_7_gram44_right : Option (Grid 12) := box27654_7_gram44_rightRows.map Grid.ofRows
private theorem box27654_7_gram44_right_eq : splitChild? row27654Orientation.signs box27654_7_gram44_run0 0 0 1 7 (-85176612612843) true = box27654_7_gram44_right := by decide +kernel

private def box27654_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram44_left.bind (run row27654Orientation.signs 30 0xa095a0b4b0848493a052805285328432987143715071a451734153414270327097409140431042b7b28750745471b071407197417341872121707310))).map Grid.toRows)
private def box27654_7_gram45_run0 : Option (Grid 12) := box27654_7_gram45_run0Rows.map Grid.ofRows
private theorem box27654_7_gram45_run0_eq : (box27654_7_gram44_left.bind (run row27654Orientation.signs 30 0xa095a0b4b0848493a052805285328432987143715071a451734153414270327097409140431042b7b28750745471b071407197417341872121707310)) = box27654_7_gram45_run0 := by decide +kernel

private theorem box27654_7_gram45_run : box27654_7_gram44_left.bind (run row27654Orientation.signs 30 0xa095a0b4b0848493a052805285328432987143715071a451734153414270327097409140431042b7b28750745471b071407197417341872121707310) = box27654_7_gram45_run0 :=
  box27654_7_gram45_run0_eq

def box27654_7_gram45 : Tree 12 := .close 30 0xa095a0b4b0848493a052805285328432987143715071a451734153414270327097409140431042b7b28750745471b071407197417341872121707310
private theorem box27654_7_gram45_checked : box27654_7_gram45.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram44_left = true :=
  Tree.checkToFrom_close_eq box27654_7_gram45_run (by decide +kernel)

private def box27654_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram44_right.bind (run row27654Orientation.signs 16 0x80b4b0748493b073807398528732853243714071b37092703270974097307310))).map Grid.toRows)
private def box27654_7_gram46_run0 : Option (Grid 12) := box27654_7_gram46_run0Rows.map Grid.ofRows
private theorem box27654_7_gram46_run0_eq : (box27654_7_gram44_right.bind (run row27654Orientation.signs 16 0x80b4b0748493b073807398528732853243714071b37092703270974097307310)) = box27654_7_gram46_run0 := by decide +kernel

private theorem box27654_7_gram46_run : box27654_7_gram44_right.bind (run row27654Orientation.signs 16 0x80b4b0748493b073807398528732853243714071b37092703270974097307310) = box27654_7_gram46_run0 :=
  box27654_7_gram46_run0_eq

def box27654_7_gram46 : Tree 12 := .close 16 0x80b4b0748493b073807398528732853243714071b37092703270974097307310
private theorem box27654_7_gram46_checked : box27654_7_gram46.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram44_right = true :=
  Tree.checkToFrom_close_eq box27654_7_gram46_run (by decide +kernel)

def box27654_7_gram44 : Tree 12 := .split 1 0xb072 1 7 (-85176612612843) box27654_7_gram45 box27654_7_gram46
private theorem box27654_7_gram44_checked : box27654_7_gram44.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram43_left = true :=
  Tree.checkToFrom_split_eq box27654_7_gram44_run box27654_7_gram44_left_eq box27654_7_gram44_right_eq box27654_7_gram45_checked box27654_7_gram46_checked

private def box27654_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram43_right.bind (run row27654Orientation.signs 15 0xb352a052a295954092539053534143509540b28750718721327021707310))).map Grid.toRows)
private def box27654_7_gram47_run0 : Option (Grid 12) := box27654_7_gram47_run0Rows.map Grid.ofRows
private theorem box27654_7_gram47_run0_eq : (box27654_7_gram43_right.bind (run row27654Orientation.signs 15 0xb352a052a295954092539053534143509540b28750718721327021707310)) = box27654_7_gram47_run0 := by decide +kernel

private theorem box27654_7_gram47_run : box27654_7_gram43_right.bind (run row27654Orientation.signs 15 0xb352a052a295954092539053534143509540b28750718721327021707310) = box27654_7_gram47_run0 :=
  box27654_7_gram47_run0_eq

private def box27654_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram47_run0 0 0 1 7 (-85176612612843) false).map Grid.toRows)
private def box27654_7_gram47_left : Option (Grid 12) := box27654_7_gram47_leftRows.map Grid.ofRows
private theorem box27654_7_gram47_left_eq : splitChild? row27654Orientation.signs box27654_7_gram47_run0 0 0 1 7 (-85176612612843) false = box27654_7_gram47_left := by decide +kernel

private def box27654_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram47_run0 0 0 1 7 (-85176612612843) true).map Grid.toRows)
private def box27654_7_gram47_right : Option (Grid 12) := box27654_7_gram47_rightRows.map Grid.ofRows
private theorem box27654_7_gram47_right_eq : splitChild? row27654Orientation.signs box27654_7_gram47_run0 0 0 1 7 (-85176612612843) true = box27654_7_gram47_right := by decide +kernel

private def box27654_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram47_left.bind (run row27654Orientation.signs 32 0x985385b282b1b281b571b541854198b084b021b0b270b170b940b930b0a9a095b175b98390539852b352b532853284328032b281b071534132709540b287b1759053b352b532547143715071734187213270b17021707310))).map Grid.toRows)
private def box27654_7_gram48_run0 : Option (Grid 12) := box27654_7_gram48_run0Rows.map Grid.ofRows
private theorem box27654_7_gram48_run0_eq : (box27654_7_gram47_left.bind (run row27654Orientation.signs 32 0x985385b282b1b281b571b541854198b084b021b0b270b170b940b930b0a9a095b175b98390539852b352b532853284328032b281b071534132709540b287b1759053b352b532547143715071734187213270b17021707310)) = box27654_7_gram48_run0 := by decide +kernel

private def box27654_7_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram48_run0.bind (run row27654Orientation.signs 12 0x985385b282b1b281b571b541854198b084b021b0b270b170))).map Grid.toRows)
private def box27654_7_gram48_run32 : Option (Grid 12) := box27654_7_gram48_run32Rows.map Grid.ofRows
private theorem box27654_7_gram48_run32_eq : (box27654_7_gram48_run0.bind (run row27654Orientation.signs 12 0x985385b282b1b281b571b541854198b084b021b0b270b170)) = box27654_7_gram48_run32 := by decide +kernel

private theorem box27654_7_gram48_run : box27654_7_gram47_left.bind (run row27654Orientation.signs 44 0x985385b282b1b281b571b541854198b084b021b0b270b170b940b930b0a9a095b175b98390539852b352b532853284328032b281b071534132709540b287b1759053b352b532547143715071734187213270b17021707310) = box27654_7_gram48_run32 :=
  run_from_eq row27654Orientation.signs 32 12 0x985385b282b1b281b571b541854198b084b021b0b270b170b940b930b0a9a095b175b98390539852b352b532853284328032b281b071534132709540b287b1759053b352b532547143715071734187213270b17021707310 box27654_7_gram48_run0_eq (box27654_7_gram48_run32_eq)

def box27654_7_gram48 : Tree 12 := .close 44 0x985385b282b1b281b571b541854198b084b021b0b270b170b940b930b0a9a095b175b98390539852b352b532853284328032b281b071534132709540b287b1759053b352b532547143715071734187213270b17021707310
private theorem box27654_7_gram48_checked : box27654_7_gram48.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram47_left = true :=
  Tree.checkToFrom_close_eq box27654_7_gram48_run (by decide +kernel)

private def box27654_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram47_right.bind (run row27654Orientation.signs 32 0xb097b9a597a5a7b4b0a4b094b983b9539753b3829852b352b571a751a451a490b270b170a150b5409540b0a9a495a095b983925390539852b3528532b071534132709540b1749053547150717341))).map Grid.toRows)
private def box27654_7_gram49_run0 : Option (Grid 12) := box27654_7_gram49_run0Rows.map Grid.ofRows
private theorem box27654_7_gram49_run0_eq : (box27654_7_gram47_right.bind (run row27654Orientation.signs 32 0xb097b9a597a5a7b4b0a4b094b983b9539753b3829852b352b571a751a451a490b270b170a150b5409540b0a9a495a095b983925390539852b3528532b071534132709540b1749053547150717341)) = box27654_7_gram49_run0 := by decide +kernel

private def box27654_7_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram49_run0.bind (run row27654Orientation.signs 7 0xb097b9a597a5a7b4b0a4b094b983))).map Grid.toRows)
private def box27654_7_gram49_run32 : Option (Grid 12) := box27654_7_gram49_run32Rows.map Grid.ofRows
private theorem box27654_7_gram49_run32_eq : (box27654_7_gram49_run0.bind (run row27654Orientation.signs 7 0xb097b9a597a5a7b4b0a4b094b983)) = box27654_7_gram49_run32 := by decide +kernel

private theorem box27654_7_gram49_run : box27654_7_gram47_right.bind (run row27654Orientation.signs 39 0xb097b9a597a5a7b4b0a4b094b983b9539753b3829852b352b571a751a451a490b270b170a150b5409540b0a9a495a095b983925390539852b3528532b071534132709540b1749053547150717341) = box27654_7_gram49_run32 :=
  run_from_eq row27654Orientation.signs 32 7 0xb097b9a597a5a7b4b0a4b094b983b9539753b3829852b352b571a751a451a490b270b170a150b5409540b0a9a495a095b983925390539852b3528532b071534132709540b1749053547150717341 box27654_7_gram49_run0_eq (box27654_7_gram49_run32_eq)

def box27654_7_gram49 : Tree 12 := .close 39 0xb097b9a597a5a7b4b0a4b094b983b9539753b3829852b352b571a751a451a490b270b170a150b5409540b0a9a495a095b983925390539852b3528532b071534132709540b1749053547150717341
private theorem box27654_7_gram49_checked : box27654_7_gram49.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box27654_7_gram49_run (by decide +kernel)

def box27654_7_gram47 : Tree 12 := .split 15 0xb352a052a295954092539053534143509540b28750718721327021707310 1 7 (-85176612612843) box27654_7_gram48 box27654_7_gram49
private theorem box27654_7_gram47_checked : box27654_7_gram47.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram43_right = true :=
  Tree.checkToFrom_split_eq box27654_7_gram47_run box27654_7_gram47_left_eq box27654_7_gram47_right_eq box27654_7_gram48_checked box27654_7_gram49_checked

def box27654_7_gram43 : Tree 12 := .split 6 0x734143509540b17454715071 0 7 (109525819175874) box27654_7_gram44 box27654_7_gram47
private theorem box27654_7_gram43_checked : box27654_7_gram43.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram39_right = true :=
  Tree.checkToFrom_split_eq box27654_7_gram43_run box27654_7_gram43_left_eq box27654_7_gram43_right_eq box27654_7_gram44_checked box27654_7_gram47_checked

def box27654_7_gram39 : Tree 12 := .split 0 0x0 1 7 (-90101998085155) box27654_7_gram40 box27654_7_gram43
private theorem box27654_7_gram39_checked : box27654_7_gram39.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram31_right = true :=
  Tree.checkToFrom_split_eq box27654_7_gram39_run box27654_7_gram39_left_eq box27654_7_gram39_right_eq box27654_7_gram40_checked box27654_7_gram43_checked

def box27654_7_gram31 : Tree 12 := .split 0 0x0 0 7 (103896163380803) box27654_7_gram32 box27654_7_gram39
private theorem box27654_7_gram31_checked : box27654_7_gram31.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram30_left = true :=
  Tree.checkToFrom_split_eq box27654_7_gram31_run box27654_7_gram31_left_eq box27654_7_gram31_right_eq box27654_7_gram32_checked box27654_7_gram39_checked

private def box27654_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram30_right.bind (run row27654Orientation.signs 2 0xb1747351))).map Grid.toRows)
private def box27654_7_gram50_run0 : Option (Grid 12) := box27654_7_gram50_run0Rows.map Grid.ofRows
private theorem box27654_7_gram50_run0_eq : (box27654_7_gram30_right.bind (run row27654Orientation.signs 2 0xb1747351)) = box27654_7_gram50_run0 := by decide +kernel

private theorem box27654_7_gram50_run : box27654_7_gram30_right.bind (run row27654Orientation.signs 2 0xb1747351) = box27654_7_gram50_run0 :=
  box27654_7_gram50_run0_eq

private def box27654_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram50_run0 0 0 0 7 (103896163380803) false).map Grid.toRows)
private def box27654_7_gram50_left : Option (Grid 12) := box27654_7_gram50_leftRows.map Grid.ofRows
private theorem box27654_7_gram50_left_eq : splitChild? row27654Orientation.signs box27654_7_gram50_run0 0 0 0 7 (103896163380803) false = box27654_7_gram50_left := by decide +kernel

private def box27654_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram50_run0 0 0 0 7 (103896163380803) true).map Grid.toRows)
private def box27654_7_gram50_right : Option (Grid 12) := box27654_7_gram50_rightRows.map Grid.ofRows
private theorem box27654_7_gram50_right_eq : splitChild? row27654Orientation.signs box27654_7_gram50_run0 0 0 0 7 (103896163380803) true = box27654_7_gram50_right := by decide +kernel

private def box27654_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram50_left.bind (run row27654Orientation.signs 19 0xb097b094b983b0739870b370b94097408720b974b074b0738073407197409730873087207310))).map Grid.toRows)
private def box27654_7_gram51_run0 : Option (Grid 12) := box27654_7_gram51_run0Rows.map Grid.ofRows
private theorem box27654_7_gram51_run0_eq : (box27654_7_gram50_left.bind (run row27654Orientation.signs 19 0xb097b094b983b0739870b370b94097408720b974b074b0738073407197409730873087207310)) = box27654_7_gram51_run0 := by decide +kernel

private theorem box27654_7_gram51_run : box27654_7_gram50_left.bind (run row27654Orientation.signs 19 0xb097b094b983b0739870b370b94097408720b974b074b0738073407197409730873087207310) = box27654_7_gram51_run0 :=
  box27654_7_gram51_run0_eq

def box27654_7_gram51 : Tree 12 := .close 19 0xb097b094b983b0739870b370b94097408720b974b074b0738073407197409730873087207310
private theorem box27654_7_gram51_checked : box27654_7_gram51.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram50_left = true :=
  Tree.checkToFrom_close_eq box27654_7_gram51_run (by decide +kernel)

private theorem box27654_7_gram52_run : box27654_7_gram50_right.bind (run row27654Orientation.signs 0 0x0) = box27654_7_gram50_right :=
  run_from_zero row27654Orientation.signs 0 box27654_7_gram50_right

private def box27654_7_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram50_right 0 0 1 7 (-70400456195905) false).map Grid.toRows)
private def box27654_7_gram52_left : Option (Grid 12) := box27654_7_gram52_leftRows.map Grid.ofRows
private theorem box27654_7_gram52_left_eq : splitChild? row27654Orientation.signs box27654_7_gram50_right 0 0 1 7 (-70400456195905) false = box27654_7_gram52_left := by decide +kernel

private def box27654_7_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram50_right 0 0 1 7 (-70400456195905) true).map Grid.toRows)
private def box27654_7_gram52_right : Option (Grid 12) := box27654_7_gram52_rightRows.map Grid.ofRows
private theorem box27654_7_gram52_right_eq : splitChild? row27654Orientation.signs box27654_7_gram50_right 0 0 1 7 (-70400456195905) true = box27654_7_gram52_right := by decide +kernel

private def box27654_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram52_left.bind (run row27654Orientation.signs 2 0x54715071))).map Grid.toRows)
private def box27654_7_gram53_run0 : Option (Grid 12) := box27654_7_gram53_run0Rows.map Grid.ofRows
private theorem box27654_7_gram53_run0_eq : (box27654_7_gram52_left.bind (run row27654Orientation.signs 2 0x54715071)) = box27654_7_gram53_run0 := by decide +kernel

private theorem box27654_7_gram53_run : box27654_7_gram52_left.bind (run row27654Orientation.signs 2 0x54715071) = box27654_7_gram53_run0 :=
  box27654_7_gram53_run0_eq

private def box27654_7_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram53_run0 0 0 0 7 (109525819175874) false).map Grid.toRows)
private def box27654_7_gram53_left : Option (Grid 12) := box27654_7_gram53_leftRows.map Grid.ofRows
private theorem box27654_7_gram53_left_eq : splitChild? row27654Orientation.signs box27654_7_gram53_run0 0 0 0 7 (109525819175874) false = box27654_7_gram53_left := by decide +kernel

private def box27654_7_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram53_run0 0 0 0 7 (109525819175874) true).map Grid.toRows)
private def box27654_7_gram53_right : Option (Grid 12) := box27654_7_gram53_rightRows.map Grid.ofRows
private theorem box27654_7_gram53_right_eq : splitChild? row27654Orientation.signs box27654_7_gram53_run0 0 0 0 7 (109525819175874) true = box27654_7_gram53_right := by decide +kernel

private def box27654_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram53_left.bind (run row27654Orientation.signs 26 0xb983b372b281987187213270b1702170b9407310b0a5a095b9742174a05250717341427097409540431042b7b287b07450744071))).map Grid.toRows)
private def box27654_7_gram54_run0 : Option (Grid 12) := box27654_7_gram54_run0Rows.map Grid.ofRows
private theorem box27654_7_gram54_run0_eq : (box27654_7_gram53_left.bind (run row27654Orientation.signs 26 0xb983b372b281987187213270b1702170b9407310b0a5a095b9742174a05250717341427097409540431042b7b287b07450744071)) = box27654_7_gram54_run0 := by decide +kernel

private theorem box27654_7_gram54_run : box27654_7_gram53_left.bind (run row27654Orientation.signs 26 0xb983b372b281987187213270b1702170b9407310b0a5a095b9742174a05250717341427097409540431042b7b287b07450744071) = box27654_7_gram54_run0 :=
  box27654_7_gram54_run0_eq

def box27654_7_gram54 : Tree 12 := .close 26 0xb983b372b281987187213270b1702170b9407310b0a5a095b9742174a05250717341427097409540431042b7b287b07450744071
private theorem box27654_7_gram54_checked : box27654_7_gram54.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram53_left = true :=
  Tree.checkToFrom_close_eq box27654_7_gram54_run (by decide +kernel)

private def box27654_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram53_right.bind (run row27654Orientation.signs 2 0x43505071))).map Grid.toRows)
private def box27654_7_gram55_run0 : Option (Grid 12) := box27654_7_gram55_run0Rows.map Grid.ofRows
private theorem box27654_7_gram55_run0_eq : (box27654_7_gram53_right.bind (run row27654Orientation.signs 2 0x43505071)) = box27654_7_gram55_run0 := by decide +kernel

private theorem box27654_7_gram55_run : box27654_7_gram53_right.bind (run row27654Orientation.signs 2 0x43505071) = box27654_7_gram55_run0 :=
  box27654_7_gram55_run0_eq

private def box27654_7_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram55_run0 0 0 1 7 (-75325841668218) false).map Grid.toRows)
private def box27654_7_gram55_left : Option (Grid 12) := box27654_7_gram55_leftRows.map Grid.ofRows
private theorem box27654_7_gram55_left_eq : splitChild? row27654Orientation.signs box27654_7_gram55_run0 0 0 1 7 (-75325841668218) false = box27654_7_gram55_left := by decide +kernel

private def box27654_7_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram55_run0 0 0 1 7 (-75325841668218) true).map Grid.toRows)
private def box27654_7_gram55_right : Option (Grid 12) := box27654_7_gram55_rightRows.map Grid.ofRows
private theorem box27654_7_gram55_right_eq : splitChild? row27654Orientation.signs box27654_7_gram55_run0 0 0 1 7 (-75325841668218) true = box27654_7_gram55_right := by decide +kernel

private def box27654_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram55_left.bind (run row27654Orientation.signs 25 0xa095a0b4b08484939053a0528432987142703270435042509740954091404310b07450745471507140719741734187212170))).map Grid.toRows)
private def box27654_7_gram56_run0 : Option (Grid 12) := box27654_7_gram56_run0Rows.map Grid.ofRows
private theorem box27654_7_gram56_run0_eq : (box27654_7_gram55_left.bind (run row27654Orientation.signs 25 0xa095a0b4b08484939053a0528432987142703270435042509740954091404310b07450745471507140719741734187212170)) = box27654_7_gram56_run0 := by decide +kernel

private theorem box27654_7_gram56_run : box27654_7_gram55_left.bind (run row27654Orientation.signs 25 0xa095a0b4b08484939053a0528432987142703270435042509740954091404310b07450745471507140719741734187212170) = box27654_7_gram56_run0 :=
  box27654_7_gram56_run0_eq

def box27654_7_gram56 : Tree 12 := .close 25 0xa095a0b4b08484939053a0528432987142703270435042509740954091404310b07450745471507140719741734187212170
private theorem box27654_7_gram56_checked : box27654_7_gram56.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram55_left = true :=
  Tree.checkToFrom_close_eq box27654_7_gram56_run (by decide +kernel)

private def box27654_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram55_right.bind (run row27654Orientation.signs 23 0xb0848493b0739852853284328032b370437092704270327043504250974095407310b07450745471507140717341))).map Grid.toRows)
private def box27654_7_gram57_run0 : Option (Grid 12) := box27654_7_gram57_run0Rows.map Grid.ofRows
private theorem box27654_7_gram57_run0_eq : (box27654_7_gram55_right.bind (run row27654Orientation.signs 23 0xb0848493b0739852853284328032b370437092704270327043504250974095407310b07450745471507140717341)) = box27654_7_gram57_run0 := by decide +kernel

private theorem box27654_7_gram57_run : box27654_7_gram55_right.bind (run row27654Orientation.signs 23 0xb0848493b0739852853284328032b370437092704270327043504250974095407310b07450745471507140717341) = box27654_7_gram57_run0 :=
  box27654_7_gram57_run0_eq

def box27654_7_gram57 : Tree 12 := .close 23 0xb0848493b0739852853284328032b370437092704270327043504250974095407310b07450745471507140717341
private theorem box27654_7_gram57_checked : box27654_7_gram57.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram55_right = true :=
  Tree.checkToFrom_close_eq box27654_7_gram57_run (by decide +kernel)

def box27654_7_gram55 : Tree 12 := .split 2 0x43505071 1 7 (-75325841668218) box27654_7_gram56 box27654_7_gram57
private theorem box27654_7_gram55_checked : box27654_7_gram55.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram53_right = true :=
  Tree.checkToFrom_split_eq box27654_7_gram55_run box27654_7_gram55_left_eq box27654_7_gram55_right_eq box27654_7_gram56_checked box27654_7_gram57_checked

def box27654_7_gram53 : Tree 12 := .split 2 0x54715071 0 7 (109525819175874) box27654_7_gram54 box27654_7_gram55
private theorem box27654_7_gram53_checked : box27654_7_gram53.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram52_left = true :=
  Tree.checkToFrom_split_eq box27654_7_gram53_run box27654_7_gram53_left_eq box27654_7_gram53_right_eq box27654_7_gram54_checked box27654_7_gram55_checked

private def box27654_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram52_right.bind (run row27654Orientation.signs 20 0x80b48493b07380739871437187219170217043502150974097307310b07450745471507140717351))).map Grid.toRows)
private def box27654_7_gram58_run0 : Option (Grid 12) := box27654_7_gram58_run0Rows.map Grid.ofRows
private theorem box27654_7_gram58_run0_eq : (box27654_7_gram52_right.bind (run row27654Orientation.signs 20 0x80b48493b07380739871437187219170217043502150974097307310b07450745471507140717351)) = box27654_7_gram58_run0 := by decide +kernel

private theorem box27654_7_gram58_run : box27654_7_gram52_right.bind (run row27654Orientation.signs 20 0x80b48493b07380739871437187219170217043502150974097307310b07450745471507140717351) = box27654_7_gram58_run0 :=
  box27654_7_gram58_run0_eq

def box27654_7_gram58 : Tree 12 := .close 20 0x80b48493b07380739871437187219170217043502150974097307310b07450745471507140717351
private theorem box27654_7_gram58_checked : box27654_7_gram58.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram52_right = true :=
  Tree.checkToFrom_close_eq box27654_7_gram58_run (by decide +kernel)

def box27654_7_gram52 : Tree 12 := .split 0 0x0 1 7 (-70400456195905) box27654_7_gram53 box27654_7_gram58
private theorem box27654_7_gram52_checked : box27654_7_gram52.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram50_right = true :=
  Tree.checkToFrom_split_eq box27654_7_gram52_run box27654_7_gram52_left_eq box27654_7_gram52_right_eq box27654_7_gram53_checked box27654_7_gram58_checked

def box27654_7_gram50 : Tree 12 := .split 2 0xb1747351 0 7 (103896163380803) box27654_7_gram51 box27654_7_gram52
private theorem box27654_7_gram50_checked : box27654_7_gram50.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram30_right = true :=
  Tree.checkToFrom_split_eq box27654_7_gram50_run box27654_7_gram50_left_eq box27654_7_gram50_right_eq box27654_7_gram51_checked box27654_7_gram52_checked

def box27654_7_gram30 : Tree 12 := .split 0 0x0 1 7 (-80251227140530) box27654_7_gram31 box27654_7_gram50
private theorem box27654_7_gram30_checked : box27654_7_gram30.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box27654_7_gram30_run box27654_7_gram30_left_eq box27654_7_gram30_right_eq box27654_7_gram31_checked box27654_7_gram50_checked

def box27654_7_gram24 : Tree 12 := .split 0 0x0 0 7 (92636851790662) box27654_7_gram25 box27654_7_gram30
private theorem box27654_7_gram24_checked : box27654_7_gram24.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box27654_7_gram24_run box27654_7_gram24_left_eq box27654_7_gram24_right_eq box27654_7_gram25_checked box27654_7_gram30_checked

private def box27654_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram23_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_7_gram59_run0 : Option (Grid 12) := box27654_7_gram59_run0Rows.map Grid.ofRows
private theorem box27654_7_gram59_run0_eq : (box27654_7_gram23_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_7_gram59_run0 := by decide +kernel

private theorem box27654_7_gram59_run : box27654_7_gram23_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_7_gram59_run0 :=
  box27654_7_gram59_run0_eq

def box27654_7_gram59 : Tree 12 := .close 1 0x5471
private theorem box27654_7_gram59_checked : box27654_7_gram59.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box27654_7_gram59_run (by decide +kernel)

def box27654_7_gram23 : Tree 12 := .split 0 0x0 1 7 (-60549685251280) box27654_7_gram24 box27654_7_gram59
private theorem box27654_7_gram23_checked : box27654_7_gram23.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box27654_7_gram23_run box27654_7_gram23_left_eq box27654_7_gram23_right_eq box27654_7_gram24_checked box27654_7_gram59_checked

def box27654_7_gram21 : Tree 12 := .split 0 0x0 0 7 (70118228610379) box27654_7_gram22 box27654_7_gram23
theorem box27654_7_gram21_checked : box27654_7_gram21.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27654_7_gram21_run box27654_7_gram21_left_eq box27654_7_gram21_right_eq box27654_7_gram22_checked box27654_7_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
