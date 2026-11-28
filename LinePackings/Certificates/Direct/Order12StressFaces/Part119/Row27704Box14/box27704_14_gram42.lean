module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box14.Bounds

/-! # Gram checks for row 27704 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27704_14_gram42_run : box27704_14_gram26_right.bind (run row27704Orientation.signs 0 0x0) = box27704_14_gram26_right :=
  run_from_zero row27704Orientation.signs 0 box27704_14_gram26_right

private def box27704_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram26_right 0 0 0 8 (98946982422611) false).map Grid.toRows)
private def box27704_14_gram42_left : Option (Grid 12) := box27704_14_gram42_leftRows.map Grid.ofRows
private theorem box27704_14_gram42_left_eq : splitChild? row27704Orientation.signs box27704_14_gram26_right 0 0 0 8 (98946982422611) false = box27704_14_gram42_left := by decide +kernel

private def box27704_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram26_right 0 0 0 8 (98946982422611) true).map Grid.toRows)
private def box27704_14_gram42_right : Option (Grid 12) := box27704_14_gram42_rightRows.map Grid.ofRows
private theorem box27704_14_gram42_right_eq : splitChild? row27704Orientation.signs box27704_14_gram26_right 0 0 0 8 (98946982422611) true = box27704_14_gram42_right := by decide +kernel

private def box27704_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram42_left.bind (run row27704Orientation.signs 9 0x4081849040818490b2969283908382308130))).map Grid.toRows)
private def box27704_14_gram43_run0 : Option (Grid 12) := box27704_14_gram43_run0Rows.map Grid.ofRows
private theorem box27704_14_gram43_run0_eq : (box27704_14_gram42_left.bind (run row27704Orientation.signs 9 0x4081849040818490b2969283908382308130)) = box27704_14_gram43_run0 := by decide +kernel

private theorem box27704_14_gram43_run : box27704_14_gram42_left.bind (run row27704Orientation.signs 9 0x4081849040818490b2969283908382308130) = box27704_14_gram43_run0 :=
  box27704_14_gram43_run0_eq

private def box27704_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram43_run0 0 0 2 3 (76520715428693) false).map Grid.toRows)
private def box27704_14_gram43_left : Option (Grid 12) := box27704_14_gram43_leftRows.map Grid.ofRows
private theorem box27704_14_gram43_left_eq : splitChild? row27704Orientation.signs box27704_14_gram43_run0 0 0 2 3 (76520715428693) false = box27704_14_gram43_left := by decide +kernel

private def box27704_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram43_run0 0 0 2 3 (76520715428693) true).map Grid.toRows)
private def box27704_14_gram43_right : Option (Grid 12) := box27704_14_gram43_rightRows.map Grid.ofRows
private theorem box27704_14_gram43_right_eq : splitChild? row27704Orientation.signs box27704_14_gram43_run0 0 0 2 3 (76520715428693) true = box27704_14_gram43_right := by decide +kernel

private def box27704_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram43_left.bind (run row27704Orientation.signs 7 0xa490a1b5ba81a081b132b2632130))).map Grid.toRows)
private def box27704_14_gram44_run0 : Option (Grid 12) := box27704_14_gram44_run0Rows.map Grid.ofRows
private theorem box27704_14_gram44_run0_eq : (box27704_14_gram43_left.bind (run row27704Orientation.signs 7 0xa490a1b5ba81a081b132b2632130)) = box27704_14_gram44_run0 := by decide +kernel

private theorem box27704_14_gram44_run : box27704_14_gram43_left.bind (run row27704Orientation.signs 7 0xa490a1b5ba81a081b132b2632130) = box27704_14_gram44_run0 :=
  box27704_14_gram44_run0_eq

private def box27704_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram44_run0 0 0 0 8 (87908738490621) false).map Grid.toRows)
private def box27704_14_gram44_left : Option (Grid 12) := box27704_14_gram44_leftRows.map Grid.ofRows
private theorem box27704_14_gram44_left_eq : splitChild? row27704Orientation.signs box27704_14_gram44_run0 0 0 0 8 (87908738490621) false = box27704_14_gram44_left := by decide +kernel

private def box27704_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram44_run0 0 0 0 8 (87908738490621) true).map Grid.toRows)
private def box27704_14_gram44_right : Option (Grid 12) := box27704_14_gram44_rightRows.map Grid.ofRows
private theorem box27704_14_gram44_right_eq : splitChild? row27704Orientation.signs box27704_14_gram44_run0 0 0 0 8 (87908738490621) true = box27704_14_gram44_right := by decide +kernel

private def box27704_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram44_left.bind (run row27704Orientation.signs 32 0xa084a082a472a091a28142818490a48082a742a7a1b5a274a4728742a091ba81a281428140818490a480918042a7a1b5a2749083b182a091a481a2814281a08140818490a480918082308130))).map Grid.toRows)
private def box27704_14_gram45_run0 : Option (Grid 12) := box27704_14_gram45_run0Rows.map Grid.ofRows
private theorem box27704_14_gram45_run0_eq : (box27704_14_gram44_left.bind (run row27704Orientation.signs 32 0xa084a082a472a091a28142818490a48082a742a7a1b5a274a4728742a091ba81a281428140818490a480918042a7a1b5a2749083b182a091a481a2814281a08140818490a480918082308130)) = box27704_14_gram45_run0 := by decide +kernel

private def box27704_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram45_run0.bind (run row27704Orientation.signs 6 0xa084a082a472a091a2814281))).map Grid.toRows)
private def box27704_14_gram45_run32 : Option (Grid 12) := box27704_14_gram45_run32Rows.map Grid.ofRows
private theorem box27704_14_gram45_run32_eq : (box27704_14_gram45_run0.bind (run row27704Orientation.signs 6 0xa084a082a472a091a2814281)) = box27704_14_gram45_run32 := by decide +kernel

private theorem box27704_14_gram45_run : box27704_14_gram44_left.bind (run row27704Orientation.signs 38 0xa084a082a472a091a28142818490a48082a742a7a1b5a274a4728742a091ba81a281428140818490a480918042a7a1b5a2749083b182a091a481a2814281a08140818490a480918082308130) = box27704_14_gram45_run32 :=
  run_from_eq row27704Orientation.signs 32 6 0xa084a082a472a091a28142818490a48082a742a7a1b5a274a4728742a091ba81a281428140818490a480918042a7a1b5a2749083b182a091a481a2814281a08140818490a480918082308130 box27704_14_gram45_run0_eq (box27704_14_gram45_run32_eq)

def box27704_14_gram45 : Tree 12 := .close 38 0xa084a082a472a091a28142818490a48082a742a7a1b5a274a4728742a091ba81a281428140818490a480918042a7a1b5a2749083b182a091a481a2814281a08140818490a480918082308130
private theorem box27704_14_gram45_checked : box27704_14_gram45.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box27704_14_gram45_run (by decide +kernel)

private def box27704_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram44_right.bind (run row27704Orientation.signs 19 0xa284a274a47242818490a48042a7a2749083a472a091a481a281428140818490918082308130))).map Grid.toRows)
private def box27704_14_gram46_run0 : Option (Grid 12) := box27704_14_gram46_run0Rows.map Grid.ofRows
private theorem box27704_14_gram46_run0_eq : (box27704_14_gram44_right.bind (run row27704Orientation.signs 19 0xa284a274a47242818490a48042a7a2749083a472a091a481a281428140818490918082308130)) = box27704_14_gram46_run0 := by decide +kernel

private theorem box27704_14_gram46_run : box27704_14_gram44_right.bind (run row27704Orientation.signs 19 0xa284a274a47242818490a48042a7a2749083a472a091a481a281428140818490918082308130) = box27704_14_gram46_run0 :=
  box27704_14_gram46_run0_eq

def box27704_14_gram46 : Tree 12 := .close 19 0xa284a274a47242818490a48042a7a2749083a472a091a481a281428140818490918082308130
private theorem box27704_14_gram46_checked : box27704_14_gram46.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram46_run (by decide +kernel)

def box27704_14_gram44 : Tree 12 := .split 7 0xa490a1b5ba81a081b132b2632130 0 8 (87908738490621) box27704_14_gram45 box27704_14_gram46
private theorem box27704_14_gram44_checked : box27704_14_gram44.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram43_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram44_run box27704_14_gram44_left_eq box27704_14_gram44_right_eq box27704_14_gram45_checked box27704_14_gram46_checked

private def box27704_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram43_right.bind (run row27704Orientation.signs 8 0xa1b5ba81b132b263b283928382302130))).map Grid.toRows)
private def box27704_14_gram47_run0 : Option (Grid 12) := box27704_14_gram47_run0Rows.map Grid.ofRows
private theorem box27704_14_gram47_run0_eq : (box27704_14_gram43_right.bind (run row27704Orientation.signs 8 0xa1b5ba81b132b263b283928382302130)) = box27704_14_gram47_run0 := by decide +kernel

private theorem box27704_14_gram47_run : box27704_14_gram43_right.bind (run row27704Orientation.signs 8 0xa1b5ba81b132b263b283928382302130) = box27704_14_gram47_run0 :=
  box27704_14_gram47_run0_eq

private def box27704_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram47_run0 0 0 0 8 (87908738490621) false).map Grid.toRows)
private def box27704_14_gram47_left : Option (Grid 12) := box27704_14_gram47_leftRows.map Grid.ofRows
private theorem box27704_14_gram47_left_eq : splitChild? row27704Orientation.signs box27704_14_gram47_run0 0 0 0 8 (87908738490621) false = box27704_14_gram47_left := by decide +kernel

private def box27704_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram47_run0 0 0 0 8 (87908738490621) true).map Grid.toRows)
private def box27704_14_gram47_right : Option (Grid 12) := box27704_14_gram47_rightRows.map Grid.ofRows
private theorem box27704_14_gram47_right_eq : splitChild? row27704Orientation.signs box27704_14_gram47_run0 0 0 0 8 (87908738490621) true = box27704_14_gram47_right := by decide +kernel

private def box27704_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram47_left.bind (run row27704Orientation.signs 32 0x21a5a274a2b352b3b2a3ba53a382a182a472ba32a281a490a297a097a1b5a274a082ba32a49042809740a274a382a182a082a490a274a082a490a274a08242814081a4908490a4804280a274709242814081a4908490a4809283908397424281a0814081523170218490218082308130))).map Grid.toRows)
private def box27704_14_gram48_run0 : Option (Grid 12) := box27704_14_gram48_run0Rows.map Grid.ofRows
private theorem box27704_14_gram48_run0_eq : (box27704_14_gram47_left.bind (run row27704Orientation.signs 32 0x21a5a274a2b352b3b2a3ba53a382a182a472ba32a281a490a297a097a1b5a274a082ba32a49042809740a274a382a182a082a490a274a082a490a274a08242814081a4908490a4804280a274709242814081a4908490a4809283908397424281a0814081523170218490218082308130)) = box27704_14_gram48_run0 := by decide +kernel

private def box27704_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram48_run0.bind (run row27704Orientation.signs 24 0x21a5a274a2b352b3b2a3ba53a382a182a472ba32a281a490a297a097a1b5a274a082ba32a49042809740a274a382a182))).map Grid.toRows)
private def box27704_14_gram48_run32 : Option (Grid 12) := box27704_14_gram48_run32Rows.map Grid.ofRows
private theorem box27704_14_gram48_run32_eq : (box27704_14_gram48_run0.bind (run row27704Orientation.signs 24 0x21a5a274a2b352b3b2a3ba53a382a182a472ba32a281a490a297a097a1b5a274a082ba32a49042809740a274a382a182)) = box27704_14_gram48_run32 := by decide +kernel

private theorem box27704_14_gram48_run : box27704_14_gram47_left.bind (run row27704Orientation.signs 56 0x21a5a274a2b352b3b2a3ba53a382a182a472ba32a281a490a297a097a1b5a274a082ba32a49042809740a274a382a182a082a490a274a082a490a274a08242814081a4908490a4804280a274709242814081a4908490a4809283908397424281a0814081523170218490218082308130) = box27704_14_gram48_run32 :=
  run_from_eq row27704Orientation.signs 32 24 0x21a5a274a2b352b3b2a3ba53a382a182a472ba32a281a490a297a097a1b5a274a082ba32a49042809740a274a382a182a082a490a274a082a490a274a08242814081a4908490a4804280a274709242814081a4908490a4809283908397424281a0814081523170218490218082308130 box27704_14_gram48_run0_eq (box27704_14_gram48_run32_eq)

def box27704_14_gram48 : Tree 12 := .close 56 0x21a5a274a2b352b3b2a3ba53a382a182a472ba32a281a490a297a097a1b5a274a082ba32a49042809740a274a382a182a082a490a274a082a490a274a08242814081a4908490a4804280a274709242814081a4908490a4809283908397424281a0814081523170218490218082308130
private theorem box27704_14_gram48_checked : box27704_14_gram48.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box27704_14_gram48_run (by decide +kernel)

private def box27704_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram47_right.bind (run row27704Orientation.signs 32 0x21a8a297a1b5a274ba81a490a190a097a0829740a274a490a082a27442814081a49084907092a0829740a2747092708242814081a490849091809283a083908397424281a0814081849082308130))).map Grid.toRows)
private def box27704_14_gram49_run0 : Option (Grid 12) := box27704_14_gram49_run0Rows.map Grid.ofRows
private theorem box27704_14_gram49_run0_eq : (box27704_14_gram47_right.bind (run row27704Orientation.signs 32 0x21a8a297a1b5a274ba81a490a190a097a0829740a274a490a082a27442814081a49084907092a0829740a2747092708242814081a490849091809283a083908397424281a0814081849082308130)) = box27704_14_gram49_run0 := by decide +kernel

private def box27704_14_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram49_run0.bind (run row27704Orientation.signs 7 0x21a8a297a1b5a274ba81a490a190))).map Grid.toRows)
private def box27704_14_gram49_run32 : Option (Grid 12) := box27704_14_gram49_run32Rows.map Grid.ofRows
private theorem box27704_14_gram49_run32_eq : (box27704_14_gram49_run0.bind (run row27704Orientation.signs 7 0x21a8a297a1b5a274ba81a490a190)) = box27704_14_gram49_run32 := by decide +kernel

private theorem box27704_14_gram49_run : box27704_14_gram47_right.bind (run row27704Orientation.signs 39 0x21a8a297a1b5a274ba81a490a190a097a0829740a274a490a082a27442814081a49084907092a0829740a2747092708242814081a490849091809283a083908397424281a0814081849082308130) = box27704_14_gram49_run32 :=
  run_from_eq row27704Orientation.signs 32 7 0x21a8a297a1b5a274ba81a490a190a097a0829740a274a490a082a27442814081a49084907092a0829740a2747092708242814081a490849091809283a083908397424281a0814081849082308130 box27704_14_gram49_run0_eq (box27704_14_gram49_run32_eq)

def box27704_14_gram49 : Tree 12 := .close 39 0x21a8a297a1b5a274ba81a490a190a097a0829740a274a490a082a27442814081a49084907092a0829740a2747092708242814081a490849091809283a083908397424281a0814081849082308130
private theorem box27704_14_gram49_checked : box27704_14_gram49.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram49_run (by decide +kernel)

def box27704_14_gram47 : Tree 12 := .split 8 0xa1b5ba81b132b263b283928382302130 0 8 (87908738490621) box27704_14_gram48 box27704_14_gram49
private theorem box27704_14_gram47_checked : box27704_14_gram47.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram43_right = true :=
  Tree.checkToFrom_split_eq box27704_14_gram47_run box27704_14_gram47_left_eq box27704_14_gram47_right_eq box27704_14_gram48_checked box27704_14_gram49_checked

def box27704_14_gram43 : Tree 12 := .split 9 0x4081849040818490b2969283908382308130 2 3 (76520715428693) box27704_14_gram44 box27704_14_gram47
private theorem box27704_14_gram43_checked : box27704_14_gram43.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram42_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram43_run box27704_14_gram43_left_eq box27704_14_gram43_right_eq box27704_14_gram44_checked box27704_14_gram47_checked

private def box27704_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram42_right.bind (run row27704Orientation.signs 7 0x61949180b283a083908382308130))).map Grid.toRows)
private def box27704_14_gram50_run0 : Option (Grid 12) := box27704_14_gram50_run0Rows.map Grid.ofRows
private theorem box27704_14_gram50_run0_eq : (box27704_14_gram42_right.bind (run row27704Orientation.signs 7 0x61949180b283a083908382308130)) = box27704_14_gram50_run0 := by decide +kernel

private theorem box27704_14_gram50_run : box27704_14_gram42_right.bind (run row27704Orientation.signs 7 0x61949180b283a083908382308130) = box27704_14_gram50_run0 :=
  box27704_14_gram50_run0_eq

private def box27704_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram50_run0 0 0 2 3 (76520715428693) false).map Grid.toRows)
private def box27704_14_gram50_left : Option (Grid 12) := box27704_14_gram50_leftRows.map Grid.ofRows
private theorem box27704_14_gram50_left_eq : splitChild? row27704Orientation.signs box27704_14_gram50_run0 0 0 2 3 (76520715428693) false = box27704_14_gram50_left := by decide +kernel

private def box27704_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram50_run0 0 0 2 3 (76520715428693) true).map Grid.toRows)
private def box27704_14_gram50_right : Option (Grid 12) := box27704_14_gram50_rightRows.map Grid.ofRows
private theorem box27704_14_gram50_right_eq : splitChild? row27704Orientation.signs box27704_14_gram50_run0 0 0 2 3 (76520715428693) true = box27704_14_gram50_right := by decide +kernel

private def box27704_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram50_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130))).map Grid.toRows)
private def box27704_14_gram51_run0 : Option (Grid 12) := box27704_14_gram51_run0Rows.map Grid.ofRows
private theorem box27704_14_gram51_run0_eq : (box27704_14_gram50_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130)) = box27704_14_gram51_run0 := by decide +kernel

private theorem box27704_14_gram51_run : box27704_14_gram50_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130) = box27704_14_gram51_run0 :=
  box27704_14_gram51_run0_eq

private def box27704_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram51_run0 0 0 0 8 (109985226354600) false).map Grid.toRows)
private def box27704_14_gram51_left : Option (Grid 12) := box27704_14_gram51_leftRows.map Grid.ofRows
private theorem box27704_14_gram51_left_eq : splitChild? row27704Orientation.signs box27704_14_gram51_run0 0 0 0 8 (109985226354600) false = box27704_14_gram51_left := by decide +kernel

private def box27704_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram51_run0 0 0 0 8 (109985226354600) true).map Grid.toRows)
private def box27704_14_gram51_right : Option (Grid 12) := box27704_14_gram51_rightRows.map Grid.ofRows
private theorem box27704_14_gram51_right_eq : splitChild? row27704Orientation.signs box27704_14_gram51_run0 0 0 0 8 (109985226354600) true = box27704_14_gram51_right := by decide +kernel

private def box27704_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram51_left.bind (run row27704Orientation.signs 22 0xa284a274a472a48042a7a274a472a091a481428140818490918042a79083a481a281a0814081849082308130))).map Grid.toRows)
private def box27704_14_gram52_run0 : Option (Grid 12) := box27704_14_gram52_run0Rows.map Grid.ofRows
private theorem box27704_14_gram52_run0_eq : (box27704_14_gram51_left.bind (run row27704Orientation.signs 22 0xa284a274a472a48042a7a274a472a091a481428140818490918042a79083a481a281a0814081849082308130)) = box27704_14_gram52_run0 := by decide +kernel

private theorem box27704_14_gram52_run : box27704_14_gram51_left.bind (run row27704Orientation.signs 22 0xa284a274a472a48042a7a274a472a091a481428140818490918042a79083a481a281a0814081849082308130) = box27704_14_gram52_run0 :=
  box27704_14_gram52_run0_eq

def box27704_14_gram52 : Tree 12 := .close 22 0xa284a274a472a48042a7a274a472a091a481428140818490918042a79083a481a281a0814081849082308130
private theorem box27704_14_gram52_checked : box27704_14_gram52.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box27704_14_gram52_run (by decide +kernel)

private def box27704_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram51_right.bind (run row27704Orientation.signs 32 0x8420821021a840a842a7a1b582a4a094a274a082a472ba32a281a48042a7a094a274a382a182a082a472a480428042a7a274a082a472a48042a7a27440818490a480a472a09140818490918042a79083a481a2814281a0814081849082308130))).map Grid.toRows)
private def box27704_14_gram53_run0 : Option (Grid 12) := box27704_14_gram53_run0Rows.map Grid.ofRows
private theorem box27704_14_gram53_run0_eq : (box27704_14_gram51_right.bind (run row27704Orientation.signs 32 0x8420821021a840a842a7a1b582a4a094a274a082a472ba32a281a48042a7a094a274a382a182a082a472a480428042a7a274a082a472a48042a7a27440818490a480a472a09140818490918042a79083a481a2814281a0814081849082308130)) = box27704_14_gram53_run0 := by decide +kernel

private def box27704_14_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram53_run0.bind (run row27704Orientation.signs 16 0x8420821021a840a842a7a1b582a4a094a274a082a472ba32a281a48042a7a094))).map Grid.toRows)
private def box27704_14_gram53_run32 : Option (Grid 12) := box27704_14_gram53_run32Rows.map Grid.ofRows
private theorem box27704_14_gram53_run32_eq : (box27704_14_gram53_run0.bind (run row27704Orientation.signs 16 0x8420821021a840a842a7a1b582a4a094a274a082a472ba32a281a48042a7a094)) = box27704_14_gram53_run32 := by decide +kernel

private theorem box27704_14_gram53_run : box27704_14_gram51_right.bind (run row27704Orientation.signs 48 0x8420821021a840a842a7a1b582a4a094a274a082a472ba32a281a48042a7a094a274a382a182a082a472a480428042a7a274a082a472a48042a7a27440818490a480a472a09140818490918042a79083a481a2814281a0814081849082308130) = box27704_14_gram53_run32 :=
  run_from_eq row27704Orientation.signs 32 16 0x8420821021a840a842a7a1b582a4a094a274a082a472ba32a281a48042a7a094a274a382a182a082a472a480428042a7a274a082a472a48042a7a27440818490a480a472a09140818490918042a79083a481a2814281a0814081849082308130 box27704_14_gram53_run0_eq (box27704_14_gram53_run32_eq)

def box27704_14_gram53 : Tree 12 := .close 48 0x8420821021a840a842a7a1b582a4a094a274a082a472ba32a281a48042a7a094a274a382a182a082a472a480428042a7a274a082a472a48042a7a27440818490a480a472a09140818490918042a79083a481a2814281a0814081849082308130
private theorem box27704_14_gram53_checked : box27704_14_gram53.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram53_run (by decide +kernel)

def box27704_14_gram51 : Tree 12 := .split 5 0xa1b5ba81b132b2632130 0 8 (109985226354600) box27704_14_gram52 box27704_14_gram53
private theorem box27704_14_gram51_checked : box27704_14_gram51.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram51_run box27704_14_gram51_left_eq box27704_14_gram51_right_eq box27704_14_gram52_checked box27704_14_gram53_checked

private def box27704_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram50_right.bind (run row27704Orientation.signs 10 0x61326194a0826481b26361325231862182302130))).map Grid.toRows)
private def box27704_14_gram54_run0 : Option (Grid 12) := box27704_14_gram54_run0Rows.map Grid.ofRows
private theorem box27704_14_gram54_run0_eq : (box27704_14_gram50_right.bind (run row27704Orientation.signs 10 0x61326194a0826481b26361325231862182302130)) = box27704_14_gram54_run0 := by decide +kernel

private theorem box27704_14_gram54_run : box27704_14_gram50_right.bind (run row27704Orientation.signs 10 0x61326194a0826481b26361325231862182302130) = box27704_14_gram54_run0 :=
  box27704_14_gram54_run0_eq

private def box27704_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram54_run0 0 0 0 8 (109985226354600) false).map Grid.toRows)
private def box27704_14_gram54_left : Option (Grid 12) := box27704_14_gram54_leftRows.map Grid.ofRows
private theorem box27704_14_gram54_left_eq : splitChild? row27704Orientation.signs box27704_14_gram54_run0 0 0 0 8 (109985226354600) false = box27704_14_gram54_left := by decide +kernel

private def box27704_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram54_run0 0 0 0 8 (109985226354600) true).map Grid.toRows)
private def box27704_14_gram54_right : Option (Grid 12) := box27704_14_gram54_rightRows.map Grid.ofRows
private theorem box27704_14_gram54_right_eq : splitChild? row27704Orientation.signs box27704_14_gram54_run0 0 0 0 8 (109985226354600) true = box27704_14_gram54_right := by decide +kernel

private def box27704_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram54_left.bind (run row27704Orientation.signs 32 0x21a552a4a274a2b352b3b2a3ba73a2737382b73254a1ba5187a0a490a190a3807380a470732070a9b7a8a097a1b5b1a5a182a082ba81a2747092a182a490a970974070a9a2747092a082408187418790a49084909740a27471927092a08242814081a49084909740a2747092a08242814081a49084909740a274709242814081a49084909740b78140818490b19870924081849091809740b98692839083a08270829742428140818741923186218490a28082308130))).map Grid.toRows)
private def box27704_14_gram55_run0 : Option (Grid 12) := box27704_14_gram55_run0Rows.map Grid.ofRows
private theorem box27704_14_gram55_run0_eq : (box27704_14_gram54_left.bind (run row27704Orientation.signs 32 0x21a552a4a274a2b352b3b2a3ba73a2737382b73254a1ba5187a0a490a190a3807380a470732070a9b7a8a097a1b5b1a5a182a082ba81a2747092a182a490a970974070a9a2747092a082408187418790a49084909740a27471927092a08242814081a49084909740a2747092a08242814081a49084909740a274709242814081a49084909740b78140818490b19870924081849091809740b98692839083a08270829742428140818741923186218490a28082308130)) = box27704_14_gram55_run0 := by decide +kernel

private def box27704_14_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram55_run0.bind (run row27704Orientation.signs 32 0x21a552a4a274a2b352b3b2a3ba73a2737382b73254a1ba5187a0a490a190a3807380a470732070a9b7a8a097a1b5b1a5a182a082ba81a2747092a182a490a970974070a9a2747092a082408187418790a49084909740a27471927092a08242814081a49084909740a2747092a08242814081a4908490))).map Grid.toRows)
private def box27704_14_gram55_run32 : Option (Grid 12) := box27704_14_gram55_run32Rows.map Grid.ofRows
private theorem box27704_14_gram55_run32_eq : (box27704_14_gram55_run0.bind (run row27704Orientation.signs 32 0x21a552a4a274a2b352b3b2a3ba73a2737382b73254a1ba5187a0a490a190a3807380a470732070a9b7a8a097a1b5b1a5a182a082ba81a2747092a182a490a970974070a9a2747092a082408187418790a49084909740a27471927092a08242814081a49084909740a2747092a08242814081a4908490)) = box27704_14_gram55_run32 := by decide +kernel

private def box27704_14_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram55_run32.bind (run row27704Orientation.signs 27 0x21a552a4a274a2b352b3b2a3ba73a2737382b73254a1ba5187a0a490a190a3807380a470732070a9b7a8a097a1b5b1a5a182a082ba81))).map Grid.toRows)
private def box27704_14_gram55_run64 : Option (Grid 12) := box27704_14_gram55_run64Rows.map Grid.ofRows
private theorem box27704_14_gram55_run64_eq : (box27704_14_gram55_run32.bind (run row27704Orientation.signs 27 0x21a552a4a274a2b352b3b2a3ba73a2737382b73254a1ba5187a0a490a190a3807380a470732070a9b7a8a097a1b5b1a5a182a082ba81)) = box27704_14_gram55_run64 := by decide +kernel

private theorem box27704_14_gram55_run : box27704_14_gram54_left.bind (run row27704Orientation.signs 91 0x21a552a4a274a2b352b3b2a3ba73a2737382b73254a1ba5187a0a490a190a3807380a470732070a9b7a8a097a1b5b1a5a182a082ba81a2747092a182a490a970974070a9a2747092a082408187418790a49084909740a27471927092a08242814081a49084909740a2747092a08242814081a49084909740a274709242814081a49084909740b78140818490b19870924081849091809740b98692839083a08270829742428140818741923186218490a28082308130) = box27704_14_gram55_run64 :=
  run_from_eq row27704Orientation.signs 32 59 0x21a552a4a274a2b352b3b2a3ba73a2737382b73254a1ba5187a0a490a190a3807380a470732070a9b7a8a097a1b5b1a5a182a082ba81a2747092a182a490a970974070a9a2747092a082408187418790a49084909740a27471927092a08242814081a49084909740a2747092a08242814081a49084909740a274709242814081a49084909740b78140818490b19870924081849091809740b98692839083a08270829742428140818741923186218490a28082308130 box27704_14_gram55_run0_eq (run_from_eq row27704Orientation.signs 32 27 0x21a552a4a274a2b352b3b2a3ba73a2737382b73254a1ba5187a0a490a190a3807380a470732070a9b7a8a097a1b5b1a5a182a082ba81a2747092a182a490a970974070a9a2747092a082408187418790a49084909740a27471927092a08242814081a49084909740a2747092a08242814081a4908490 box27704_14_gram55_run32_eq (box27704_14_gram55_run64_eq))

def box27704_14_gram55 : Tree 12 := .close 91 0x21a552a4a274a2b352b3b2a3ba73a2737382b73254a1ba5187a0a490a190a3807380a470732070a9b7a8a097a1b5b1a5a182a082ba81a2747092a182a490a970974070a9a2747092a082408187418790a49084909740a27471927092a08242814081a49084909740a2747092a08242814081a49084909740a274709242814081a49084909740b78140818490b19870924081849091809740b98692839083a08270829742428140818741923186218490a28082308130
private theorem box27704_14_gram55_checked : box27704_14_gram55.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram54_left = true :=
  Tree.checkToFrom_close_eq box27704_14_gram55_run (by decide +kernel)

private def box27704_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram54_right.bind (run row27704Orientation.signs 32 0xa094a084a074a0927092a4729742a281824140314321a490924042a7a274a082a472a281a490a1b5a182a082ba81a281428140818490b198a1b5ba8140814380a2809180b1989283a0839083b982918082308130))).map Grid.toRows)
private def box27704_14_gram56_run0 : Option (Grid 12) := box27704_14_gram56_run0Rows.map Grid.ofRows
private theorem box27704_14_gram56_run0_eq : (box27704_14_gram54_right.bind (run row27704Orientation.signs 32 0xa094a084a074a0927092a4729742a281824140314321a490924042a7a274a082a472a281a490a1b5a182a082ba81a281428140818490b198a1b5ba8140814380a2809180b1989283a0839083b982918082308130)) = box27704_14_gram56_run0 := by decide +kernel

private def box27704_14_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram56_run0.bind (run row27704Orientation.signs 10 0xa094a084a074a0927092a4729742a28182414031))).map Grid.toRows)
private def box27704_14_gram56_run32 : Option (Grid 12) := box27704_14_gram56_run32Rows.map Grid.ofRows
private theorem box27704_14_gram56_run32_eq : (box27704_14_gram56_run0.bind (run row27704Orientation.signs 10 0xa094a084a074a0927092a4729742a28182414031)) = box27704_14_gram56_run32 := by decide +kernel

private theorem box27704_14_gram56_run : box27704_14_gram54_right.bind (run row27704Orientation.signs 42 0xa094a084a074a0927092a4729742a281824140314321a490924042a7a274a082a472a281a490a1b5a182a082ba81a281428140818490b198a1b5ba8140814380a2809180b1989283a0839083b982918082308130) = box27704_14_gram56_run32 :=
  run_from_eq row27704Orientation.signs 32 10 0xa094a084a074a0927092a4729742a281824140314321a490924042a7a274a082a472a281a490a1b5a182a082ba81a281428140818490b198a1b5ba8140814380a2809180b1989283a0839083b982918082308130 box27704_14_gram56_run0_eq (box27704_14_gram56_run32_eq)

def box27704_14_gram56 : Tree 12 := .close 42 0xa094a084a074a0927092a4729742a281824140314321a490924042a7a274a082a472a281a490a1b5a182a082ba81a281428140818490b198a1b5ba8140814380a2809180b1989283a0839083b982918082308130
private theorem box27704_14_gram56_checked : box27704_14_gram56.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram54_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram56_run (by decide +kernel)

def box27704_14_gram54 : Tree 12 := .split 10 0x61326194a0826481b26361325231862182302130 0 8 (109985226354600) box27704_14_gram55 box27704_14_gram56
private theorem box27704_14_gram54_checked : box27704_14_gram54.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box27704_14_gram54_run box27704_14_gram54_left_eq box27704_14_gram54_right_eq box27704_14_gram55_checked box27704_14_gram56_checked

def box27704_14_gram50 : Tree 12 := .split 7 0x61949180b283a083908382308130 2 3 (76520715428693) box27704_14_gram51 box27704_14_gram54
private theorem box27704_14_gram50_checked : box27704_14_gram50.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram42_right = true :=
  Tree.checkToFrom_split_eq box27704_14_gram50_run box27704_14_gram50_left_eq box27704_14_gram50_right_eq box27704_14_gram51_checked box27704_14_gram54_checked

def box27704_14_gram42 : Tree 12 := .split 0 0x0 0 8 (98946982422611) box27704_14_gram43 box27704_14_gram50
theorem box27704_14_gram42_checked : box27704_14_gram42.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box27704_14_gram42_run box27704_14_gram42_left_eq box27704_14_gram42_right_eq box27704_14_gram43_checked box27704_14_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
