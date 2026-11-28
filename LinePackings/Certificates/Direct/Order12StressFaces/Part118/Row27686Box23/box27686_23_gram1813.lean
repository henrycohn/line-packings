module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1812_left.bind (run row27686Orientation.signs 12 0xa17575a15471a17575a15431a175507375a1437175317031))).map Grid.toRows)
private def box27686_23_gram1813_run0 : Option (Grid 12) := box27686_23_gram1813_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1813_run0_eq : (box27686_23_gram1812_left.bind (run row27686Orientation.signs 12 0xa17575a15471a17575a15431a175507375a1437175317031)) = box27686_23_gram1813_run0 := by decide +kernel

private theorem box27686_23_gram1813_run : box27686_23_gram1812_left.bind (run row27686Orientation.signs 12 0xa17575a15471a17575a15431a175507375a1437175317031) = box27686_23_gram1813_run0 :=
  box27686_23_gram1813_run0_eq

private def box27686_23_gram1813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1813_run0 0 0 1 10 (133778622263263) false).map Grid.toRows)
private def box27686_23_gram1813_left : Option (Grid 12) := box27686_23_gram1813_leftRows.map Grid.ofRows
private theorem box27686_23_gram1813_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1813_run0 0 0 1 10 (133778622263263) false = box27686_23_gram1813_left := by decide +kernel

private def box27686_23_gram1813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1813_run0 0 0 1 10 (133778622263263) true).map Grid.toRows)
private def box27686_23_gram1813_right : Option (Grid 12) := box27686_23_gram1813_rightRows.map Grid.ofRows
private theorem box27686_23_gram1813_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1813_run0 0 0 1 10 (133778622263263) true = box27686_23_gram1813_right := by decide +kernel

private def box27686_23_gram1814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1813_left.bind (run row27686Orientation.signs 32 0x41a771a5a174a49090a8a084a983807387a084a0a4908490a39898a3a983807398a087a0a940a983a0738073a3414031984084a7a37587a380a38493a07353714351a3414031a37575a154a1a4714351a0515341))).map Grid.toRows)
private def box27686_23_gram1814_run0 : Option (Grid 12) := box27686_23_gram1814_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1814_run0_eq : (box27686_23_gram1813_left.bind (run row27686Orientation.signs 32 0x41a771a5a174a49090a8a084a983807387a084a0a4908490a39898a3a983807398a087a0a940a983a0738073a3414031984084a7a37587a380a38493a07353714351a3414031a37575a154a1a4714351a0515341)) = box27686_23_gram1814_run0 := by decide +kernel

private def box27686_23_gram1814_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1814_run0.bind (run row27686Orientation.signs 10 0x41a771a5a174a49090a8a084a983807387a084a0))).map Grid.toRows)
private def box27686_23_gram1814_run32 : Option (Grid 12) := box27686_23_gram1814_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1814_run32_eq : (box27686_23_gram1814_run0.bind (run row27686Orientation.signs 10 0x41a771a5a174a49090a8a084a983807387a084a0)) = box27686_23_gram1814_run32 := by decide +kernel

private theorem box27686_23_gram1814_run : box27686_23_gram1813_left.bind (run row27686Orientation.signs 42 0x41a771a5a174a49090a8a084a983807387a084a0a4908490a39898a3a983807398a087a0a940a983a0738073a3414031984084a7a37587a380a38493a07353714351a3414031a37575a154a1a4714351a0515341) = box27686_23_gram1814_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x41a771a5a174a49090a8a084a983807387a084a0a4908490a39898a3a983807398a087a0a940a983a0738073a3414031984084a7a37587a380a38493a07353714351a3414031a37575a154a1a4714351a0515341 box27686_23_gram1814_run0_eq (box27686_23_gram1814_run32_eq)

def box27686_23_gram1814 : Tree 12 := .close 42 0x41a771a5a174a49090a8a084a983807387a084a0a4908490a39898a3a983807398a087a0a940a983a0738073a3414031984084a7a37587a380a38493a07353714351a3414031a37575a154a1a4714351a0515341
private theorem box27686_23_gram1814_checked : box27686_23_gram1814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1813_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1814_run (by decide +kernel)

private def box27686_23_gram1815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1813_right.bind (run row27686Orientation.signs 5 0x41a771a5a17575a1a451))).map Grid.toRows)
private def box27686_23_gram1815_run0 : Option (Grid 12) := box27686_23_gram1815_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1815_run0_eq : (box27686_23_gram1813_right.bind (run row27686Orientation.signs 5 0x41a771a5a17575a1a451)) = box27686_23_gram1815_run0 := by decide +kernel

private theorem box27686_23_gram1815_run : box27686_23_gram1813_right.bind (run row27686Orientation.signs 5 0x41a771a5a17575a1a451) = box27686_23_gram1815_run0 :=
  box27686_23_gram1815_run0_eq

def box27686_23_gram1815 : Tree 12 := .close 5 0x41a771a5a17575a1a451
private theorem box27686_23_gram1815_checked : box27686_23_gram1815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1813_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1815_run (by decide +kernel)

def box27686_23_gram1813 : Tree 12 := .split 12 0xa17575a15471a17575a15431a175507375a1437175317031 1 10 (133778622263263) box27686_23_gram1814 box27686_23_gram1815
theorem box27686_23_gram1813_checked : box27686_23_gram1813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1812_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1813_run box27686_23_gram1813_left_eq box27686_23_gram1813_right_eq box27686_23_gram1814_checked box27686_23_gram1815_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
