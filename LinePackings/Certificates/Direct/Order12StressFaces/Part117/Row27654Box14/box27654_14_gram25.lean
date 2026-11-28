module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box14.Bounds

/-! # Gram checks for row 27654 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27654_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram24_left.bind (run row27654Orientation.signs 5 0x42b7b287918080728720))).map Grid.toRows)
private def box27654_14_gram25_run0 : Option (Grid 12) := box27654_14_gram25_run0Rows.map Grid.ofRows
private theorem box27654_14_gram25_run0_eq : (box27654_14_gram24_left.bind (run row27654Orientation.signs 5 0x42b7b287918080728720)) = box27654_14_gram25_run0 := by decide +kernel

private theorem box27654_14_gram25_run : box27654_14_gram24_left.bind (run row27654Orientation.signs 5 0x42b7b287918080728720) = box27654_14_gram25_run0 :=
  box27654_14_gram25_run0_eq

private def box27654_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram25_run0 0 0 1 7 (-79522313674161) false).map Grid.toRows)
private def box27654_14_gram25_left : Option (Grid 12) := box27654_14_gram25_leftRows.map Grid.ofRows
private theorem box27654_14_gram25_left_eq : splitChild? row27654Orientation.signs box27654_14_gram25_run0 0 0 1 7 (-79522313674161) false = box27654_14_gram25_left := by decide +kernel

private def box27654_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram25_run0 0 0 1 7 (-79522313674161) true).map Grid.toRows)
private def box27654_14_gram25_right : Option (Grid 12) := box27654_14_gram25_rightRows.map Grid.ofRows
private theorem box27654_14_gram25_right_eq : splitChild? row27654Orientation.signs box27654_14_gram25_run0 0 0 1 7 (-79522313674161) true = box27654_14_gram25_right := by decide +kernel

private def box27654_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram25_left.bind (run row27654Orientation.signs 2 0x84719741))).map Grid.toRows)
private def box27654_14_gram26_run0 : Option (Grid 12) := box27654_14_gram26_run0Rows.map Grid.ofRows
private theorem box27654_14_gram26_run0_eq : (box27654_14_gram25_left.bind (run row27654Orientation.signs 2 0x84719741)) = box27654_14_gram26_run0 := by decide +kernel

private theorem box27654_14_gram26_run : box27654_14_gram25_left.bind (run row27654Orientation.signs 2 0x84719741) = box27654_14_gram26_run0 :=
  box27654_14_gram26_run0_eq

private def box27654_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram26_run0 0 0 0 7 (90491078153014) false).map Grid.toRows)
private def box27654_14_gram26_left : Option (Grid 12) := box27654_14_gram26_leftRows.map Grid.ofRows
private theorem box27654_14_gram26_left_eq : splitChild? row27654Orientation.signs box27654_14_gram26_run0 0 0 0 7 (90491078153014) false = box27654_14_gram26_left := by decide +kernel

private def box27654_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram26_run0 0 0 0 7 (90491078153014) true).map Grid.toRows)
private def box27654_14_gram26_right : Option (Grid 12) := box27654_14_gram26_rightRows.map Grid.ofRows
private theorem box27654_14_gram26_right_eq : splitChild? row27654Orientation.signs box27654_14_gram26_run0 0 0 0 7 (90491078153014) true = box27654_14_gram26_right := by decide +kernel

private def box27654_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram26_left.bind (run row27654Orientation.signs 11 0x80b7b08480728790849098709740b074807240718720))).map Grid.toRows)
private def box27654_14_gram27_run0 : Option (Grid 12) := box27654_14_gram27_run0Rows.map Grid.ofRows
private theorem box27654_14_gram27_run0_eq : (box27654_14_gram26_left.bind (run row27654Orientation.signs 11 0x80b7b08480728790849098709740b074807240718720)) = box27654_14_gram27_run0 := by decide +kernel

private theorem box27654_14_gram27_run : box27654_14_gram26_left.bind (run row27654Orientation.signs 11 0x80b7b08480728790849098709740b074807240718720) = box27654_14_gram27_run0 :=
  box27654_14_gram27_run0_eq

def box27654_14_gram27 : Tree 12 := .close 11 0x80b7b08480728790849098709740b074807240718720
private theorem box27654_14_gram27_checked : box27654_14_gram27.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box27654_14_gram27_run (by decide +kernel)

private theorem box27654_14_gram28_run : box27654_14_gram26_right.bind (run row27654Orientation.signs 0 0x0) = box27654_14_gram26_right :=
  run_from_zero row27654Orientation.signs 0 box27654_14_gram26_right

private def box27654_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram26_right 0 0 1 7 (-87979638910069) false).map Grid.toRows)
private def box27654_14_gram28_left : Option (Grid 12) := box27654_14_gram28_leftRows.map Grid.ofRows
private theorem box27654_14_gram28_left_eq : splitChild? row27654Orientation.signs box27654_14_gram26_right 0 0 1 7 (-87979638910069) false = box27654_14_gram28_left := by decide +kernel

private def box27654_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram26_right 0 0 1 7 (-87979638910069) true).map Grid.toRows)
private def box27654_14_gram28_right : Option (Grid 12) := box27654_14_gram28_rightRows.map Grid.ofRows
private theorem box27654_14_gram28_right_eq : splitChild? row27654Orientation.signs box27654_14_gram26_right 0 0 1 7 (-87979638910069) true = box27654_14_gram28_right := by decide +kernel

private def box27654_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram28_left.bind (run row27654Orientation.signs 8 0xa45173414350b2875471507187212170))).map Grid.toRows)
private def box27654_14_gram29_run0 : Option (Grid 12) := box27654_14_gram29_run0Rows.map Grid.ofRows
private theorem box27654_14_gram29_run0_eq : (box27654_14_gram28_left.bind (run row27654Orientation.signs 8 0xa45173414350b2875471507187212170)) = box27654_14_gram29_run0 := by decide +kernel

private theorem box27654_14_gram29_run : box27654_14_gram28_left.bind (run row27654Orientation.signs 8 0xa45173414350b2875471507187212170) = box27654_14_gram29_run0 :=
  box27654_14_gram29_run0_eq

private def box27654_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram29_run0 0 0 0 7 (95423452309986) false).map Grid.toRows)
private def box27654_14_gram29_left : Option (Grid 12) := box27654_14_gram29_leftRows.map Grid.ofRows
private theorem box27654_14_gram29_left_eq : splitChild? row27654Orientation.signs box27654_14_gram29_run0 0 0 0 7 (95423452309986) false = box27654_14_gram29_left := by decide +kernel

private def box27654_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram29_run0 0 0 0 7 (95423452309986) true).map Grid.toRows)
private def box27654_14_gram29_right : Option (Grid 12) := box27654_14_gram29_rightRows.map Grid.ofRows
private theorem box27654_14_gram29_right_eq : splitChild? row27654Orientation.signs box27654_14_gram29_run0 0 0 0 7 (95423452309986) true = box27654_14_gram29_right := by decide +kernel

private def box27654_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram29_left.bind (run row27654Orientation.signs 18 0x807487b0849080b780b4b08484938073b07284324371b071407198703270974097307310))).map Grid.toRows)
private def box27654_14_gram30_run0 : Option (Grid 12) := box27654_14_gram30_run0Rows.map Grid.ofRows
private theorem box27654_14_gram30_run0_eq : (box27654_14_gram29_left.bind (run row27654Orientation.signs 18 0x807487b0849080b780b4b08484938073b07284324371b071407198703270974097307310)) = box27654_14_gram30_run0 := by decide +kernel

private theorem box27654_14_gram30_run : box27654_14_gram29_left.bind (run row27654Orientation.signs 18 0x807487b0849080b780b4b08484938073b07284324371b071407198703270974097307310) = box27654_14_gram30_run0 :=
  box27654_14_gram30_run0_eq

def box27654_14_gram30 : Tree 12 := .close 18 0x807487b0849080b780b4b08484938073b07284324371b071407198703270974097307310
private theorem box27654_14_gram30_checked : box27654_14_gram30.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box27654_14_gram30_run (by decide +kernel)

private def box27654_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram29_right.bind (run row27654Orientation.signs 9 0xb175b540b07273414350954042b7b0715071))).map Grid.toRows)
private def box27654_14_gram31_run0 : Option (Grid 12) := box27654_14_gram31_run0Rows.map Grid.ofRows
private theorem box27654_14_gram31_run0_eq : (box27654_14_gram29_right.bind (run row27654Orientation.signs 9 0xb175b540b07273414350954042b7b0715071)) = box27654_14_gram31_run0 := by decide +kernel

private theorem box27654_14_gram31_run : box27654_14_gram29_right.bind (run row27654Orientation.signs 9 0xb175b540b07273414350954042b7b0715071) = box27654_14_gram31_run0 :=
  box27654_14_gram31_run0_eq

private def box27654_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram31_run0 0 0 1 7 (-92208301528023) false).map Grid.toRows)
private def box27654_14_gram31_left : Option (Grid 12) := box27654_14_gram31_leftRows.map Grid.ofRows
private theorem box27654_14_gram31_left_eq : splitChild? row27654Orientation.signs box27654_14_gram31_run0 0 0 1 7 (-92208301528023) false = box27654_14_gram31_left := by decide +kernel

private def box27654_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram31_run0 0 0 1 7 (-92208301528023) true).map Grid.toRows)
private def box27654_14_gram31_right : Option (Grid 12) := box27654_14_gram31_rightRows.map Grid.ofRows
private theorem box27654_14_gram31_right_eq : splitChild? row27654Orientation.signs box27654_14_gram31_run0 0 0 1 7 (-92208301528023) true = box27654_14_gram31_right := by decide +kernel

private def box27654_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram31_left.bind (run row27654Orientation.signs 32 0x80b4b0a4a451a4908490a15050a9a0b780b7b0a5a095b08490538072874184909840954090538471534184b08490987097409540849398528532843254714371b0715071974173418721327021707310))).map Grid.toRows)
private def box27654_14_gram32_run0 : Option (Grid 12) := box27654_14_gram32_run0Rows.map Grid.ofRows
private theorem box27654_14_gram32_run0_eq : (box27654_14_gram31_left.bind (run row27654Orientation.signs 32 0x80b4b0a4a451a4908490a15050a9a0b780b7b0a5a095b08490538072874184909840954090538471534184b08490987097409540849398528532843254714371b0715071974173418721327021707310)) = box27654_14_gram32_run0 := by decide +kernel

private def box27654_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram32_run0.bind (run row27654Orientation.signs 8 0x80b4b0a4a451a4908490a15050a9a0b7))).map Grid.toRows)
private def box27654_14_gram32_run32 : Option (Grid 12) := box27654_14_gram32_run32Rows.map Grid.ofRows
private theorem box27654_14_gram32_run32_eq : (box27654_14_gram32_run0.bind (run row27654Orientation.signs 8 0x80b4b0a4a451a4908490a15050a9a0b7)) = box27654_14_gram32_run32 := by decide +kernel

private theorem box27654_14_gram32_run : box27654_14_gram31_left.bind (run row27654Orientation.signs 40 0x80b4b0a4a451a4908490a15050a9a0b780b7b0a5a095b08490538072874184909840954090538471534184b08490987097409540849398528532843254714371b0715071974173418721327021707310) = box27654_14_gram32_run32 :=
  run_from_eq row27654Orientation.signs 32 8 0x80b4b0a4a451a4908490a15050a9a0b780b7b0a5a095b08490538072874184909840954090538471534184b08490987097409540849398528532843254714371b0715071974173418721327021707310 box27654_14_gram32_run0_eq (box27654_14_gram32_run32_eq)

def box27654_14_gram32 : Tree 12 := .close 40 0x80b4b0a4a451a4908490a15050a9a0b780b7b0a5a095b08490538072874184909840954090538471534184b08490987097409540849398528532843254714371b0715071974173418721327021707310
private theorem box27654_14_gram32_checked : box27654_14_gram32.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box27654_14_gram32_run (by decide +kernel)

private def box27654_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram31_right.bind (run row27654Orientation.signs 17 0x20a5a095a0b4b0845074849380738432547143715071407198703270974097307310))).map Grid.toRows)
private def box27654_14_gram33_run0 : Option (Grid 12) := box27654_14_gram33_run0Rows.map Grid.ofRows
private theorem box27654_14_gram33_run0_eq : (box27654_14_gram31_right.bind (run row27654Orientation.signs 17 0x20a5a095a0b4b0845074849380738432547143715071407198703270974097307310)) = box27654_14_gram33_run0 := by decide +kernel

private theorem box27654_14_gram33_run : box27654_14_gram31_right.bind (run row27654Orientation.signs 17 0x20a5a095a0b4b0845074849380738432547143715071407198703270974097307310) = box27654_14_gram33_run0 :=
  box27654_14_gram33_run0_eq

def box27654_14_gram33 : Tree 12 := .close 17 0x20a5a095a0b4b0845074849380738432547143715071407198703270974097307310
private theorem box27654_14_gram33_checked : box27654_14_gram33.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box27654_14_gram33_run (by decide +kernel)

def box27654_14_gram31 : Tree 12 := .split 9 0xb175b540b07273414350954042b7b0715071 1 7 (-92208301528023) box27654_14_gram32 box27654_14_gram33
private theorem box27654_14_gram31_checked : box27654_14_gram31.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box27654_14_gram31_run box27654_14_gram31_left_eq box27654_14_gram31_right_eq box27654_14_gram32_checked box27654_14_gram33_checked

def box27654_14_gram29 : Tree 12 := .split 8 0xa45173414350b2875471507187212170 0 7 (95423452309986) box27654_14_gram30 box27654_14_gram31
private theorem box27654_14_gram29_checked : box27654_14_gram29.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box27654_14_gram29_run box27654_14_gram29_left_eq box27654_14_gram29_right_eq box27654_14_gram30_checked box27654_14_gram31_checked

private def box27654_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram28_right.bind (run row27654Orientation.signs 21 0x80b7b0a5a095b0848072a052507184218790849098704270215097409540b07450748471547150714071))).map Grid.toRows)
private def box27654_14_gram34_run0 : Option (Grid 12) := box27654_14_gram34_run0Rows.map Grid.ofRows
private theorem box27654_14_gram34_run0_eq : (box27654_14_gram28_right.bind (run row27654Orientation.signs 21 0x80b7b0a5a095b0848072a052507184218790849098704270215097409540b07450748471547150714071)) = box27654_14_gram34_run0 := by decide +kernel

private theorem box27654_14_gram34_run : box27654_14_gram28_right.bind (run row27654Orientation.signs 21 0x80b7b0a5a095b0848072a052507184218790849098704270215097409540b07450748471547150714071) = box27654_14_gram34_run0 :=
  box27654_14_gram34_run0_eq

def box27654_14_gram34 : Tree 12 := .close 21 0x80b7b0a5a095b0848072a052507184218790849098704270215097409540b07450748471547150714071
private theorem box27654_14_gram34_checked : box27654_14_gram34.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box27654_14_gram34_run (by decide +kernel)

def box27654_14_gram28 : Tree 12 := .split 0 0x0 1 7 (-87979638910069) box27654_14_gram29 box27654_14_gram34
private theorem box27654_14_gram28_checked : box27654_14_gram28.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box27654_14_gram28_run box27654_14_gram28_left_eq box27654_14_gram28_right_eq box27654_14_gram29_checked box27654_14_gram34_checked

def box27654_14_gram26 : Tree 12 := .split 2 0x84719741 0 7 (90491078153014) box27654_14_gram27 box27654_14_gram28
private theorem box27654_14_gram26_checked : box27654_14_gram26.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box27654_14_gram26_run box27654_14_gram26_left_eq box27654_14_gram26_right_eq box27654_14_gram27_checked box27654_14_gram28_checked

private def box27654_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram25_right.bind (run row27654Orientation.signs 22 0x80b7b084847585938071849098709740954097308720731085b79574b0745074738280728471547140718710))).map Grid.toRows)
private def box27654_14_gram35_run0 : Option (Grid 12) := box27654_14_gram35_run0Rows.map Grid.ofRows
private theorem box27654_14_gram35_run0_eq : (box27654_14_gram25_right.bind (run row27654Orientation.signs 22 0x80b7b084847585938071849098709740954097308720731085b79574b0745074738280728471547140718710)) = box27654_14_gram35_run0 := by decide +kernel

private theorem box27654_14_gram35_run : box27654_14_gram25_right.bind (run row27654Orientation.signs 22 0x80b7b084847585938071849098709740954097308720731085b79574b0745074738280728471547140718710) = box27654_14_gram35_run0 :=
  box27654_14_gram35_run0_eq

def box27654_14_gram35 : Tree 12 := .close 22 0x80b7b084847585938071849098709740954097308720731085b79574b0745074738280728471547140718710
private theorem box27654_14_gram35_checked : box27654_14_gram35.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box27654_14_gram35_run (by decide +kernel)

def box27654_14_gram25 : Tree 12 := .split 5 0x42b7b287918080728720 1 7 (-79522313674161) box27654_14_gram26 box27654_14_gram35
theorem box27654_14_gram25_checked : box27654_14_gram25.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box27654_14_gram25_run box27654_14_gram25_left_eq box27654_14_gram25_right_eq box27654_14_gram26_checked box27654_14_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
