module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box15.Bounds

/-! # Gram checks for row 26376 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26376_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram22_left.bind (run row26376Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box26376_15_gram23_run0 : Option (Grid 12) := box26376_15_gram23_run0Rows.map Grid.ofRows
private theorem box26376_15_gram23_run0_eq : (box26376_15_gram22_left.bind (run row26376Orientation.signs 1 0xa3b8)) = box26376_15_gram23_run0 := by decide +kernel

private theorem box26376_15_gram23_run : box26376_15_gram22_left.bind (run row26376Orientation.signs 1 0xa3b8) = box26376_15_gram23_run0 :=
  box26376_15_gram23_run0_eq

private def box26376_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram23_run0 0 0 1 11 (112804524767059) false).map Grid.toRows)
private def box26376_15_gram23_left : Option (Grid 12) := box26376_15_gram23_leftRows.map Grid.ofRows
private theorem box26376_15_gram23_left_eq : splitChild? row26376Orientation.signs box26376_15_gram23_run0 0 0 1 11 (112804524767059) false = box26376_15_gram23_left := by decide +kernel

private def box26376_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram23_run0 0 0 1 11 (112804524767059) true).map Grid.toRows)
private def box26376_15_gram23_right : Option (Grid 12) := box26376_15_gram23_rightRows.map Grid.ofRows
private theorem box26376_15_gram23_right_eq : splitChild? row26376Orientation.signs box26376_15_gram23_run0 0 0 1 11 (112804524767059) true = box26376_15_gram23_right := by decide +kernel

private def box26376_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram23_left.bind (run row26376Orientation.signs 2 0xa395a9b1))).map Grid.toRows)
private def box26376_15_gram24_run0 : Option (Grid 12) := box26376_15_gram24_run0Rows.map Grid.ofRows
private theorem box26376_15_gram24_run0_eq : (box26376_15_gram23_left.bind (run row26376Orientation.signs 2 0xa395a9b1)) = box26376_15_gram24_run0 := by decide +kernel

private theorem box26376_15_gram24_run : box26376_15_gram23_left.bind (run row26376Orientation.signs 2 0xa395a9b1) = box26376_15_gram24_run0 :=
  box26376_15_gram24_run0_eq

private def box26376_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram24_run0 0 0 3 11 (-85753168293570) false).map Grid.toRows)
private def box26376_15_gram24_left : Option (Grid 12) := box26376_15_gram24_leftRows.map Grid.ofRows
private theorem box26376_15_gram24_left_eq : splitChild? row26376Orientation.signs box26376_15_gram24_run0 0 0 3 11 (-85753168293570) false = box26376_15_gram24_left := by decide +kernel

private def box26376_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram24_run0 0 0 3 11 (-85753168293570) true).map Grid.toRows)
private def box26376_15_gram24_right : Option (Grid 12) := box26376_15_gram24_rightRows.map Grid.ofRows
private theorem box26376_15_gram24_right_eq : splitChild? row26376Orientation.signs box26376_15_gram24_run0 0 0 3 11 (-85753168293570) true = box26376_15_gram24_right := by decide +kernel

private def box26376_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram24_left.bind (run row26376Orientation.signs 11 0xb9a3ba93ba83a3b8a395a9b3ba83ba53a395a9b3ba53))).map Grid.toRows)
private def box26376_15_gram25_run0 : Option (Grid 12) := box26376_15_gram25_run0Rows.map Grid.ofRows
private theorem box26376_15_gram25_run0_eq : (box26376_15_gram24_left.bind (run row26376Orientation.signs 11 0xb9a3ba93ba83a3b8a395a9b3ba83ba53a395a9b3ba53)) = box26376_15_gram25_run0 := by decide +kernel

private theorem box26376_15_gram25_run : box26376_15_gram24_left.bind (run row26376Orientation.signs 11 0xb9a3ba93ba83a3b8a395a9b3ba83ba53a395a9b3ba53) = box26376_15_gram25_run0 :=
  box26376_15_gram25_run0_eq

def box26376_15_gram25 : Tree 12 := .close 11 0xb9a3ba93ba83a3b8a395a9b3ba83ba53a395a9b3ba53
private theorem box26376_15_gram25_checked : box26376_15_gram25.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box26376_15_gram25_run (by decide +kernel)

private def box26376_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram24_right.bind (run row26376Orientation.signs 17 0x85baa3b891b5b9a5a9b3ba83ba53a395a9b3ba83a395a9b3ba83a395a9b3b043b431))).map Grid.toRows)
private def box26376_15_gram26_run0 : Option (Grid 12) := box26376_15_gram26_run0Rows.map Grid.ofRows
private theorem box26376_15_gram26_run0_eq : (box26376_15_gram24_right.bind (run row26376Orientation.signs 17 0x85baa3b891b5b9a5a9b3ba83ba53a395a9b3ba83a395a9b3ba83a395a9b3b043b431)) = box26376_15_gram26_run0 := by decide +kernel

private theorem box26376_15_gram26_run : box26376_15_gram24_right.bind (run row26376Orientation.signs 17 0x85baa3b891b5b9a5a9b3ba83ba53a395a9b3ba83a395a9b3ba83a395a9b3b043b431) = box26376_15_gram26_run0 :=
  box26376_15_gram26_run0_eq

private def box26376_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram26_run0 0 0 1 11 (100704258570477) false).map Grid.toRows)
private def box26376_15_gram26_left : Option (Grid 12) := box26376_15_gram26_leftRows.map Grid.ofRows
private theorem box26376_15_gram26_left_eq : splitChild? row26376Orientation.signs box26376_15_gram26_run0 0 0 1 11 (100704258570477) false = box26376_15_gram26_left := by decide +kernel

private def box26376_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram26_run0 0 0 1 11 (100704258570477) true).map Grid.toRows)
private def box26376_15_gram26_right : Option (Grid 12) := box26376_15_gram26_rightRows.map Grid.ofRows
private theorem box26376_15_gram26_right_eq : splitChild? row26376Orientation.signs box26376_15_gram26_run0 0 0 1 11 (100704258570477) true = box26376_15_gram26_right := by decide +kernel

private def box26376_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram26_left.bind (run row26376Orientation.signs 31 0x95a353b1b3a9a9b8a3b8b9a598a598b385b3b9a3ba93ba83a95385b153b1984185ba93baa3b8b3a8b9a5a9b381b3ba83ba53814398a5a39584b353b1b431))).map Grid.toRows)
private def box26376_15_gram27_run0 : Option (Grid 12) := box26376_15_gram27_run0Rows.map Grid.ofRows
private theorem box26376_15_gram27_run0_eq : (box26376_15_gram26_left.bind (run row26376Orientation.signs 31 0x95a353b1b3a9a9b8a3b8b9a598a598b385b3b9a3ba93ba83a95385b153b1984185ba93baa3b8b3a8b9a5a9b381b3ba83ba53814398a5a39584b353b1b431)) = box26376_15_gram27_run0 := by decide +kernel

private theorem box26376_15_gram27_run : box26376_15_gram26_left.bind (run row26376Orientation.signs 31 0x95a353b1b3a9a9b8a3b8b9a598a598b385b3b9a3ba93ba83a95385b153b1984185ba93baa3b8b3a8b9a5a9b381b3ba83ba53814398a5a39584b353b1b431) = box26376_15_gram27_run0 :=
  box26376_15_gram27_run0_eq

def box26376_15_gram27 : Tree 12 := .close 31 0x95a353b1b3a9a9b8a3b8b9a598a598b385b3b9a3ba93ba83a95385b153b1984185ba93baa3b8b3a8b9a5a9b381b3ba83ba53814398a5a39584b353b1b431
private theorem box26376_15_gram27_checked : box26376_15_gram27.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box26376_15_gram27_run (by decide +kernel)

private def box26376_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram26_right.bind (run row26376Orientation.signs 19 0xb9a5a9b3b9a5a9b3b9a5a9b3ba83ba53a395534154109841504198a584b354b150b1b431b031))).map Grid.toRows)
private def box26376_15_gram28_run0 : Option (Grid 12) := box26376_15_gram28_run0Rows.map Grid.ofRows
private theorem box26376_15_gram28_run0_eq : (box26376_15_gram26_right.bind (run row26376Orientation.signs 19 0xb9a5a9b3b9a5a9b3b9a5a9b3ba83ba53a395534154109841504198a584b354b150b1b431b031)) = box26376_15_gram28_run0 := by decide +kernel

private theorem box26376_15_gram28_run : box26376_15_gram26_right.bind (run row26376Orientation.signs 19 0xb9a5a9b3b9a5a9b3b9a5a9b3ba83ba53a395534154109841504198a584b354b150b1b431b031) = box26376_15_gram28_run0 :=
  box26376_15_gram28_run0_eq

private def box26376_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram28_run0 0 0 3 11 (-76440368903576) false).map Grid.toRows)
private def box26376_15_gram28_left : Option (Grid 12) := box26376_15_gram28_leftRows.map Grid.ofRows
private theorem box26376_15_gram28_left_eq : splitChild? row26376Orientation.signs box26376_15_gram28_run0 0 0 3 11 (-76440368903576) false = box26376_15_gram28_left := by decide +kernel

private def box26376_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram28_run0 0 0 3 11 (-76440368903576) true).map Grid.toRows)
private def box26376_15_gram28_right : Option (Grid 12) := box26376_15_gram28_rightRows.map Grid.ofRows
private theorem box26376_15_gram28_right_eq : splitChild? row26376Orientation.signs box26376_15_gram28_run0 0 0 3 11 (-76440368903576) true = box26376_15_gram28_right := by decide +kernel

private def box26376_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram28_left.bind (run row26376Orientation.signs 24 0xba9898a598b385b3b9a3ba93ba83a95353b15341541093ba85b9a3b8b9a5a39593b4a9b398b3ba83ba5350b1b431b031))).map Grid.toRows)
private def box26376_15_gram29_run0 : Option (Grid 12) := box26376_15_gram29_run0Rows.map Grid.ofRows
private theorem box26376_15_gram29_run0_eq : (box26376_15_gram28_left.bind (run row26376Orientation.signs 24 0xba9898a598b385b3b9a3ba93ba83a95353b15341541093ba85b9a3b8b9a5a39593b4a9b398b3ba83ba5350b1b431b031)) = box26376_15_gram29_run0 := by decide +kernel

private theorem box26376_15_gram29_run : box26376_15_gram28_left.bind (run row26376Orientation.signs 24 0xba9898a598b385b3b9a3ba93ba83a95353b15341541093ba85b9a3b8b9a5a39593b4a9b398b3ba83ba5350b1b431b031) = box26376_15_gram29_run0 :=
  box26376_15_gram29_run0_eq

def box26376_15_gram29 : Tree 12 := .close 24 0xba9898a598b385b3b9a3ba93ba83a95353b15341541093ba85b9a3b8b9a5a39593b4a9b398b3ba83ba5350b1b431b031
private theorem box26376_15_gram29_checked : box26376_15_gram29.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box26376_15_gram29_run (by decide +kernel)

private def box26376_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram28_right.bind (run row26376Orientation.signs 29 0x8094908484b3b4938093904380439041b43193ba91bab3a9a9b8a3b893b8b9a598a5a9b385b3ba83ba5385b9b9a5a39598b384b3a953905353b1))).map Grid.toRows)
private def box26376_15_gram30_run0 : Option (Grid 12) := box26376_15_gram30_run0Rows.map Grid.ofRows
private theorem box26376_15_gram30_run0_eq : (box26376_15_gram28_right.bind (run row26376Orientation.signs 29 0x8094908484b3b4938093904380439041b43193ba91bab3a9a9b8a3b893b8b9a598a5a9b385b3ba83ba5385b9b9a5a39598b384b3a953905353b1)) = box26376_15_gram30_run0 := by decide +kernel

private theorem box26376_15_gram30_run : box26376_15_gram28_right.bind (run row26376Orientation.signs 29 0x8094908484b3b4938093904380439041b43193ba91bab3a9a9b8a3b893b8b9a598a5a9b385b3ba83ba5385b9b9a5a39598b384b3a953905353b1) = box26376_15_gram30_run0 :=
  box26376_15_gram30_run0_eq

def box26376_15_gram30 : Tree 12 := .close 29 0x8094908484b3b4938093904380439041b43193ba91bab3a9a9b8a3b893b8b9a598a5a9b385b3ba83ba5385b9b9a5a39598b384b3a953905353b1
private theorem box26376_15_gram30_checked : box26376_15_gram30.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box26376_15_gram30_run (by decide +kernel)

def box26376_15_gram28 : Tree 12 := .split 19 0xb9a5a9b3b9a5a9b3b9a5a9b3ba83ba53a395534154109841504198a584b354b150b1b431b031 3 11 (-76440368903576) box26376_15_gram29 box26376_15_gram30
private theorem box26376_15_gram28_checked : box26376_15_gram28.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box26376_15_gram28_run box26376_15_gram28_left_eq box26376_15_gram28_right_eq box26376_15_gram29_checked box26376_15_gram30_checked

def box26376_15_gram26 : Tree 12 := .split 17 0x85baa3b891b5b9a5a9b3ba83ba53a395a9b3ba83a395a9b3ba83a395a9b3b043b431 1 11 (100704258570477) box26376_15_gram27 box26376_15_gram28
private theorem box26376_15_gram26_checked : box26376_15_gram26.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box26376_15_gram26_run box26376_15_gram26_left_eq box26376_15_gram26_right_eq box26376_15_gram27_checked box26376_15_gram28_checked

def box26376_15_gram24 : Tree 12 := .split 2 0xa395a9b1 3 11 (-85753168293570) box26376_15_gram25 box26376_15_gram26
private theorem box26376_15_gram24_checked : box26376_15_gram24.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box26376_15_gram24_run box26376_15_gram24_left_eq box26376_15_gram24_right_eq box26376_15_gram25_checked box26376_15_gram26_checked

private def box26376_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram23_right.bind (run row26376Orientation.signs 32 0xb3a9a3b893b4ba83ba53a3b8b3a8b9a5a395ba83ba53a9535341b4315410b3a8a395b165a9b3ba8365b150b15341b0315410a395b165a9b365b150b154615061a3b861b5b165b04365b1ba81b041b431))).map Grid.toRows)
private def box26376_15_gram31_run0 : Option (Grid 12) := box26376_15_gram31_run0Rows.map Grid.ofRows
private theorem box26376_15_gram31_run0_eq : (box26376_15_gram23_right.bind (run row26376Orientation.signs 32 0xb3a9a3b893b4ba83ba53a3b8b3a8b9a5a395ba83ba53a9535341b4315410b3a8a395b165a9b3ba8365b150b15341b0315410a395b165a9b365b150b154615061a3b861b5b165b04365b1ba81b041b431)) = box26376_15_gram31_run0 := by decide +kernel

private def box26376_15_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram31_run0.bind (run row26376Orientation.signs 8 0xb3a9a3b893b4ba83ba53a3b8b3a8b9a5))).map Grid.toRows)
private def box26376_15_gram31_run32 : Option (Grid 12) := box26376_15_gram31_run32Rows.map Grid.ofRows
private theorem box26376_15_gram31_run32_eq : (box26376_15_gram31_run0.bind (run row26376Orientation.signs 8 0xb3a9a3b893b4ba83ba53a3b8b3a8b9a5)) = box26376_15_gram31_run32 := by decide +kernel

private theorem box26376_15_gram31_run : box26376_15_gram23_right.bind (run row26376Orientation.signs 40 0xb3a9a3b893b4ba83ba53a3b8b3a8b9a5a395ba83ba53a9535341b4315410b3a8a395b165a9b3ba8365b150b15341b0315410a395b165a9b365b150b154615061a3b861b5b165b04365b1ba81b041b431) = box26376_15_gram31_run32 :=
  run_from_eq row26376Orientation.signs 32 8 0xb3a9a3b893b4ba83ba53a3b8b3a8b9a5a395ba83ba53a9535341b4315410b3a8a395b165a9b3ba8365b150b15341b0315410a395b165a9b365b150b154615061a3b861b5b165b04365b1ba81b041b431 box26376_15_gram31_run0_eq (box26376_15_gram31_run32_eq)

def box26376_15_gram31 : Tree 12 := .close 40 0xb3a9a3b893b4ba83ba53a3b8b3a8b9a5a395ba83ba53a9535341b4315410b3a8a395b165a9b3ba8365b150b15341b0315410a395b165a9b365b150b154615061a3b861b5b165b04365b1ba81b041b431
private theorem box26376_15_gram31_checked : box26376_15_gram31.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box26376_15_gram31_run (by decide +kernel)

def box26376_15_gram23 : Tree 12 := .split 1 0xa3b8 1 11 (112804524767059) box26376_15_gram24 box26376_15_gram31
theorem box26376_15_gram23_checked : box26376_15_gram23.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box26376_15_gram23_run box26376_15_gram23_left_eq box26376_15_gram23_right_eq box26376_15_gram24_checked box26376_15_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
