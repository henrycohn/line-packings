module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1714_left.bind (run row27686Orientation.signs 12 0xa175547175a1a17575a15431a175507375a1437175317031))).map Grid.toRows)
private def box27686_22_gram1715_run0 : Option (Grid 12) := box27686_22_gram1715_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1715_run0_eq : (box27686_22_gram1714_left.bind (run row27686Orientation.signs 12 0xa175547175a1a17575a15431a175507375a1437175317031)) = box27686_22_gram1715_run0 := by decide +kernel

private theorem box27686_22_gram1715_run : box27686_22_gram1714_left.bind (run row27686Orientation.signs 12 0xa175547175a1a17575a15431a175507375a1437175317031) = box27686_22_gram1715_run0 :=
  box27686_22_gram1715_run0_eq

private def box27686_22_gram1715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1715_run0 0 0 1 10 (135178363503805) false).map Grid.toRows)
private def box27686_22_gram1715_left : Option (Grid 12) := box27686_22_gram1715_leftRows.map Grid.ofRows
private theorem box27686_22_gram1715_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1715_run0 0 0 1 10 (135178363503805) false = box27686_22_gram1715_left := by decide +kernel

private def box27686_22_gram1715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1715_run0 0 0 1 10 (135178363503805) true).map Grid.toRows)
private def box27686_22_gram1715_right : Option (Grid 12) := box27686_22_gram1715_rightRows.map Grid.ofRows
private theorem box27686_22_gram1715_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1715_run0 0 0 1 10 (135178363503805) true = box27686_22_gram1715_right := by decide +kernel

private def box27686_22_gram1716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1715_left.bind (run row27686Orientation.signs 32 0x93a8a398a980a940984090a880a4a084807387a084a0a4908490a9409840a084807387a084a084909840807387a084a0a4908490a940a983a0738073a341403187a098408073435184a084a7a37587a380a38493a07354715371a341a37575a1a4714351a0515341))).map Grid.toRows)
private def box27686_22_gram1716_run0 : Option (Grid 12) := box27686_22_gram1716_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1716_run0_eq : (box27686_22_gram1715_left.bind (run row27686Orientation.signs 32 0x93a8a398a980a940984090a880a4a084807387a084a0a4908490a9409840a084807387a084a084909840807387a084a0a4908490a940a983a0738073a341403187a098408073435184a084a7a37587a380a38493a07354715371a341a37575a1a4714351a0515341)) = box27686_22_gram1716_run0 := by decide +kernel

private def box27686_22_gram1716_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1716_run0.bind (run row27686Orientation.signs 20 0x93a8a398a980a940984090a880a4a084807387a084a0a4908490a9409840a084807387a084a08490))).map Grid.toRows)
private def box27686_22_gram1716_run32 : Option (Grid 12) := box27686_22_gram1716_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1716_run32_eq : (box27686_22_gram1716_run0.bind (run row27686Orientation.signs 20 0x93a8a398a980a940984090a880a4a084807387a084a0a4908490a9409840a084807387a084a08490)) = box27686_22_gram1716_run32 := by decide +kernel

private theorem box27686_22_gram1716_run : box27686_22_gram1715_left.bind (run row27686Orientation.signs 52 0x93a8a398a980a940984090a880a4a084807387a084a0a4908490a9409840a084807387a084a084909840807387a084a0a4908490a940a983a0738073a341403187a098408073435184a084a7a37587a380a38493a07354715371a341a37575a1a4714351a0515341) = box27686_22_gram1716_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x93a8a398a980a940984090a880a4a084807387a084a0a4908490a9409840a084807387a084a084909840807387a084a0a4908490a940a983a0738073a341403187a098408073435184a084a7a37587a380a38493a07354715371a341a37575a1a4714351a0515341 box27686_22_gram1716_run0_eq (box27686_22_gram1716_run32_eq)

def box27686_22_gram1716 : Tree 12 := .close 52 0x93a8a398a980a940984090a880a4a084807387a084a0a4908490a9409840a084807387a084a084909840807387a084a0a4908490a940a983a0738073a341403187a098408073435184a084a7a37587a380a38493a07354715371a341a37575a1a4714351a0515341
private theorem box27686_22_gram1716_checked : box27686_22_gram1716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1715_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1716_run (by decide +kernel)

private def box27686_22_gram1717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1715_right.bind (run row27686Orientation.signs 5 0x41a771a5a17575a1a451))).map Grid.toRows)
private def box27686_22_gram1717_run0 : Option (Grid 12) := box27686_22_gram1717_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1717_run0_eq : (box27686_22_gram1715_right.bind (run row27686Orientation.signs 5 0x41a771a5a17575a1a451)) = box27686_22_gram1717_run0 := by decide +kernel

private theorem box27686_22_gram1717_run : box27686_22_gram1715_right.bind (run row27686Orientation.signs 5 0x41a771a5a17575a1a451) = box27686_22_gram1717_run0 :=
  box27686_22_gram1717_run0_eq

def box27686_22_gram1717 : Tree 12 := .close 5 0x41a771a5a17575a1a451
private theorem box27686_22_gram1717_checked : box27686_22_gram1717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1715_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1717_run (by decide +kernel)

def box27686_22_gram1715 : Tree 12 := .split 12 0xa175547175a1a17575a15431a175507375a1437175317031 1 10 (135178363503805) box27686_22_gram1716 box27686_22_gram1717
theorem box27686_22_gram1715_checked : box27686_22_gram1715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1714_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1715_run box27686_22_gram1715_left_eq box27686_22_gram1715_right_eq box27686_22_gram1716_checked box27686_22_gram1717_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
