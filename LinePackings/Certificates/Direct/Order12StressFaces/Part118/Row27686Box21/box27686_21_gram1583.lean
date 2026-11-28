module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1582_left.bind (run row27686Orientation.signs 5 0x54315073437175317031))).map Grid.toRows)
private def box27686_21_gram1583_run0 : Option (Grid 12) := box27686_21_gram1583_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1583_run0_eq : (box27686_21_gram1582_left.bind (run row27686Orientation.signs 5 0x54315073437175317031)) = box27686_21_gram1583_run0 := by decide +kernel

private theorem box27686_21_gram1583_run : box27686_21_gram1582_left.bind (run row27686Orientation.signs 5 0x54315073437175317031) = box27686_21_gram1583_run0 :=
  box27686_21_gram1583_run0_eq

private def box27686_21_gram1583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1583_run0 0 0 1 10 (137482694485114) false).map Grid.toRows)
private def box27686_21_gram1583_left : Option (Grid 12) := box27686_21_gram1583_leftRows.map Grid.ofRows
private theorem box27686_21_gram1583_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1583_run0 0 0 1 10 (137482694485114) false = box27686_21_gram1583_left := by decide +kernel

private def box27686_21_gram1583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1583_run0 0 0 1 10 (137482694485114) true).map Grid.toRows)
private def box27686_21_gram1583_right : Option (Grid 12) := box27686_21_gram1583_rightRows.map Grid.ofRows
private theorem box27686_21_gram1583_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1583_run0 0 0 1 10 (137482694485114) true = box27686_21_gram1583_right := by decide +kernel

private def box27686_21_gram1584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1583_left.bind (run row27686Orientation.signs 32 0xa084807387a084a0a4908490a9809840a084a983807387a084909840807387a084a0807387a0807387a0807387a0807387a0807387a0a0738073a341403187a34351a34184a7a37554715371435175a154a1a471a051))).map Grid.toRows)
private def box27686_21_gram1584_run0 : Option (Grid 12) := box27686_21_gram1584_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1584_run0_eq : (box27686_21_gram1583_left.bind (run row27686Orientation.signs 32 0xa084807387a084a0a4908490a9809840a084a983807387a084909840807387a084a0807387a0807387a0807387a0807387a0807387a0a0738073a341403187a34351a34184a7a37554715371435175a154a1a471a051)) = box27686_21_gram1584_run0 := by decide +kernel

private def box27686_21_gram1584_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1584_run0.bind (run row27686Orientation.signs 11 0xa084807387a084a0a4908490a9809840a084a9838073))).map Grid.toRows)
private def box27686_21_gram1584_run32 : Option (Grid 12) := box27686_21_gram1584_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1584_run32_eq : (box27686_21_gram1584_run0.bind (run row27686Orientation.signs 11 0xa084807387a084a0a4908490a9809840a084a9838073)) = box27686_21_gram1584_run32 := by decide +kernel

private theorem box27686_21_gram1584_run : box27686_21_gram1583_left.bind (run row27686Orientation.signs 43 0xa084807387a084a0a4908490a9809840a084a983807387a084909840807387a084a0807387a0807387a0807387a0807387a0807387a0a0738073a341403187a34351a34184a7a37554715371435175a154a1a471a051) = box27686_21_gram1584_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xa084807387a084a0a4908490a9809840a084a983807387a084909840807387a084a0807387a0807387a0807387a0807387a0807387a0a0738073a341403187a34351a34184a7a37554715371435175a154a1a471a051 box27686_21_gram1584_run0_eq (box27686_21_gram1584_run32_eq)

private def box27686_21_gram1584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1584_run32 0 0 3 7 (77331724767431) false).map Grid.toRows)
private def box27686_21_gram1584_left : Option (Grid 12) := box27686_21_gram1584_leftRows.map Grid.ofRows
private theorem box27686_21_gram1584_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1584_run32 0 0 3 7 (77331724767431) false = box27686_21_gram1584_left := by decide +kernel

private def box27686_21_gram1584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1584_run32 0 0 3 7 (77331724767431) true).map Grid.toRows)
private def box27686_21_gram1584_right : Option (Grid 12) := box27686_21_gram1584_rightRows.map Grid.ofRows
private theorem box27686_21_gram1584_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1584_run32 0 0 3 7 (77331724767431) true = box27686_21_gram1584_right := by decide +kernel

private def box27686_21_gram1585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1584_left.bind (run row27686Orientation.signs 31 0xa741a490a98080a990a87194a084a174917497839173807387a084a0a4908490a980a940984090a8a084978380738741703187a084a0a4908490a9409840))).map Grid.toRows)
private def box27686_21_gram1585_run0 : Option (Grid 12) := box27686_21_gram1585_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1585_run0_eq : (box27686_21_gram1584_left.bind (run row27686Orientation.signs 31 0xa741a490a98080a990a87194a084a174917497839173807387a084a0a4908490a980a940984090a8a084978380738741703187a084a0a4908490a9409840)) = box27686_21_gram1585_run0 := by decide +kernel

private theorem box27686_21_gram1585_run : box27686_21_gram1584_left.bind (run row27686Orientation.signs 31 0xa741a490a98080a990a87194a084a174917497839173807387a084a0a4908490a980a940984090a8a084978380738741703187a084a0a4908490a9409840) = box27686_21_gram1585_run0 :=
  box27686_21_gram1585_run0_eq

def box27686_21_gram1585 : Tree 12 := .close 31 0xa741a490a98080a990a87194a084a174917497839173807387a084a0a4908490a980a940984090a8a084978380738741703187a084a0a4908490a9409840
private theorem box27686_21_gram1585_checked : box27686_21_gram1585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1584_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1585_run (by decide +kernel)

private def box27686_21_gram1586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1584_right.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_21_gram1586_run0 : Option (Grid 12) := box27686_21_gram1586_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1586_run0_eq : (box27686_21_gram1584_right.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_21_gram1586_run0 := by decide +kernel

private theorem box27686_21_gram1586_run : box27686_21_gram1584_right.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_21_gram1586_run0 :=
  box27686_21_gram1586_run0_eq

def box27686_21_gram1586 : Tree 12 := .close 2 0x71a57531
private theorem box27686_21_gram1586_checked : box27686_21_gram1586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1584_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1586_run (by decide +kernel)

def box27686_21_gram1584 : Tree 12 := .split 43 0xa084807387a084a0a4908490a9809840a084a983807387a084909840807387a084a0807387a0807387a0807387a0807387a0807387a0a0738073a341403187a34351a34184a7a37554715371435175a154a1a471a051 3 7 (77331724767431) box27686_21_gram1585 box27686_21_gram1586
private theorem box27686_21_gram1584_checked : box27686_21_gram1584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1583_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1584_run box27686_21_gram1584_left_eq box27686_21_gram1584_right_eq box27686_21_gram1585_checked box27686_21_gram1586_checked

private def box27686_21_gram1587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1583_right.bind (run row27686Orientation.signs 5 0x41a771a5a17575a1a451))).map Grid.toRows)
private def box27686_21_gram1587_run0 : Option (Grid 12) := box27686_21_gram1587_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1587_run0_eq : (box27686_21_gram1583_right.bind (run row27686Orientation.signs 5 0x41a771a5a17575a1a451)) = box27686_21_gram1587_run0 := by decide +kernel

private theorem box27686_21_gram1587_run : box27686_21_gram1583_right.bind (run row27686Orientation.signs 5 0x41a771a5a17575a1a451) = box27686_21_gram1587_run0 :=
  box27686_21_gram1587_run0_eq

def box27686_21_gram1587 : Tree 12 := .close 5 0x41a771a5a17575a1a451
private theorem box27686_21_gram1587_checked : box27686_21_gram1587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1583_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1587_run (by decide +kernel)

def box27686_21_gram1583 : Tree 12 := .split 5 0x54315073437175317031 1 10 (137482694485114) box27686_21_gram1584 box27686_21_gram1587
theorem box27686_21_gram1583_checked : box27686_21_gram1583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1582_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1583_run box27686_21_gram1583_left_eq box27686_21_gram1583_right_eq box27686_21_gram1584_checked box27686_21_gram1587_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
