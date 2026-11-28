module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box12.Bounds

/-! # Gram checks for row 19929 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19929_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram3_left.bind (run row19929Orientation.signs 4 0xb4a0b0a3a051a180))).map Grid.toRows)
private def box19929_12_gram4_run0 : Option (Grid 12) := box19929_12_gram4_run0Rows.map Grid.ofRows
private theorem box19929_12_gram4_run0_eq : (box19929_12_gram3_left.bind (run row19929Orientation.signs 4 0xb4a0b0a3a051a180)) = box19929_12_gram4_run0 := by decide +kernel

private theorem box19929_12_gram4_run : box19929_12_gram3_left.bind (run row19929Orientation.signs 4 0xb4a0b0a3a051a180) = box19929_12_gram4_run0 :=
  box19929_12_gram4_run0_eq

private def box19929_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram4_run0 0 0 0 7 (170467560315835) false).map Grid.toRows)
private def box19929_12_gram4_left : Option (Grid 12) := box19929_12_gram4_leftRows.map Grid.ofRows
private theorem box19929_12_gram4_left_eq : splitChild? row19929Orientation.signs box19929_12_gram4_run0 0 0 0 7 (170467560315835) false = box19929_12_gram4_left := by decide +kernel

private def box19929_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram4_run0 0 0 0 7 (170467560315835) true).map Grid.toRows)
private def box19929_12_gram4_right : Option (Grid 12) := box19929_12_gram4_rightRows.map Grid.ofRows
private theorem box19929_12_gram4_right_eq : splitChild? row19929Orientation.signs box19929_12_gram4_run0 0 0 0 7 (170467560315835) true = box19929_12_gram4_right := by decide +kernel

private def box19929_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram4_left.bind (run row19929Orientation.signs 9 0xa871a8b081b0a180b1a7b0838073b7307130))).map Grid.toRows)
private def box19929_12_gram5_run0 : Option (Grid 12) := box19929_12_gram5_run0Rows.map Grid.ofRows
private theorem box19929_12_gram5_run0_eq : (box19929_12_gram4_left.bind (run row19929Orientation.signs 9 0xa871a8b081b0a180b1a7b0838073b7307130)) = box19929_12_gram5_run0 := by decide +kernel

private theorem box19929_12_gram5_run : box19929_12_gram4_left.bind (run row19929Orientation.signs 9 0xa871a8b081b0a180b1a7b0838073b7307130) = box19929_12_gram5_run0 :=
  box19929_12_gram5_run0_eq

def box19929_12_gram5 : Tree 12 := .close 9 0xa871a8b081b0a180b1a7b0838073b7307130
private theorem box19929_12_gram5_checked : box19929_12_gram5.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box19929_12_gram5_run (by decide +kernel)

private def box19929_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram4_right.bind (run row19929Orientation.signs 32 0x321032b992a621a6a296619492b3a971b980918093b290b29062603260816180b94086b992a6619491749074a2b392b3b25363b26032a971403164b032b0b480a180b940a23074ba43bab7a8b3a8b0a8b25363b2a87132b0b480a18093b8b0a8a387a871a8b0a180b9408130908791749074807381707130))).map Grid.toRows)
private def box19929_12_gram6_run0 : Option (Grid 12) := box19929_12_gram6_run0Rows.map Grid.ofRows
private theorem box19929_12_gram6_run0_eq : (box19929_12_gram4_right.bind (run row19929Orientation.signs 32 0x321032b992a621a6a296619492b3a971b980918093b290b29062603260816180b94086b992a6619491749074a2b392b3b25363b26032a971403164b032b0b480a180b940a23074ba43bab7a8b3a8b0a8b25363b2a87132b0b480a18093b8b0a8a387a871a8b0a180b9408130908791749074807381707130)) = box19929_12_gram6_run0 := by decide +kernel

private def box19929_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram6_run0.bind (run row19929Orientation.signs 28 0x321032b992a621a6a296619492b3a971b980918093b290b29062603260816180b94086b992a6619491749074a2b392b3b25363b26032a971))).map Grid.toRows)
private def box19929_12_gram6_run32 : Option (Grid 12) := box19929_12_gram6_run32Rows.map Grid.ofRows
private theorem box19929_12_gram6_run32_eq : (box19929_12_gram6_run0.bind (run row19929Orientation.signs 28 0x321032b992a621a6a296619492b3a971b980918093b290b29062603260816180b94086b992a6619491749074a2b392b3b25363b26032a971)) = box19929_12_gram6_run32 := by decide +kernel

private theorem box19929_12_gram6_run : box19929_12_gram4_right.bind (run row19929Orientation.signs 60 0x321032b992a621a6a296619492b3a971b980918093b290b29062603260816180b94086b992a6619491749074a2b392b3b25363b26032a971403164b032b0b480a180b940a23074ba43bab7a8b3a8b0a8b25363b2a87132b0b480a18093b8b0a8a387a871a8b0a180b9408130908791749074807381707130) = box19929_12_gram6_run32 :=
  run_from_eq row19929Orientation.signs 32 28 0x321032b992a621a6a296619492b3a971b980918093b290b29062603260816180b94086b992a6619491749074a2b392b3b25363b26032a971403164b032b0b480a180b940a23074ba43bab7a8b3a8b0a8b25363b2a87132b0b480a18093b8b0a8a387a871a8b0a180b9408130908791749074807381707130 box19929_12_gram6_run0_eq (box19929_12_gram6_run32_eq)

def box19929_12_gram6 : Tree 12 := .close 60 0x321032b992a621a6a296619492b3a971b980918093b290b29062603260816180b94086b992a6619491749074a2b392b3b25363b26032a971403164b032b0b480a180b940a23074ba43bab7a8b3a8b0a8b25363b2a87132b0b480a18093b8b0a8a387a871a8b0a180b9408130908791749074807381707130
private theorem box19929_12_gram6_checked : box19929_12_gram6.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box19929_12_gram6_run (by decide +kernel)

def box19929_12_gram4 : Tree 12 := .split 4 0xb4a0b0a3a051a180 0 7 (170467560315835) box19929_12_gram5 box19929_12_gram6
theorem box19929_12_gram4_checked : box19929_12_gram4.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box19929_12_gram4_run box19929_12_gram4_left_eq box19929_12_gram4_right_eq box19929_12_gram5_checked box19929_12_gram6_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
