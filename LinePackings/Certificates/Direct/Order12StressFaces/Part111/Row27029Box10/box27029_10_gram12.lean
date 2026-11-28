module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box10.Bounds

/-! # Gram checks for row 27029 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram11_left.bind (run row27029Orientation.signs 32 0x21b064a9a451b251b0515410502121b05041b031b0a3a0b154a1b451a451b051a3415041a17554a1b751a451b251a05150214210a1b571b521b5ba75b175b781b751))).map Grid.toRows)
private def box27029_10_gram12_run0 : Option (Grid 12) := box27029_10_gram12_run0Rows.map Grid.ofRows
private theorem box27029_10_gram12_run0_eq : (box27029_10_gram11_left.bind (run row27029Orientation.signs 32 0x21b064a9a451b251b0515410502121b05041b031b0a3a0b154a1b451a451b051a3415041a17554a1b751a451b251a05150214210a1b571b521b5ba75b175b781b751)) = box27029_10_gram12_run0 := by decide +kernel

private def box27029_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram12_run0.bind (run row27029Orientation.signs 1 0x21b0))).map Grid.toRows)
private def box27029_10_gram12_run32 : Option (Grid 12) := box27029_10_gram12_run32Rows.map Grid.ofRows
private theorem box27029_10_gram12_run32_eq : (box27029_10_gram12_run0.bind (run row27029Orientation.signs 1 0x21b0)) = box27029_10_gram12_run32 := by decide +kernel

private theorem box27029_10_gram12_run : box27029_10_gram11_left.bind (run row27029Orientation.signs 33 0x21b064a9a451b251b0515410502121b05041b031b0a3a0b154a1b451a451b051a3415041a17554a1b751a451b251a05150214210a1b571b521b5ba75b175b781b751) = box27029_10_gram12_run32 :=
  run_from_eq row27029Orientation.signs 32 1 0x21b064a9a451b251b0515410502121b05041b031b0a3a0b154a1b451a451b051a3415041a17554a1b751a451b251a05150214210a1b571b521b5ba75b175b781b751 box27029_10_gram12_run0_eq (box27029_10_gram12_run32_eq)

private def box27029_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram12_run32 0 0 3 11 (-61277304184871) false).map Grid.toRows)
private def box27029_10_gram12_left : Option (Grid 12) := box27029_10_gram12_leftRows.map Grid.ofRows
private theorem box27029_10_gram12_left_eq : splitChild? row27029Orientation.signs box27029_10_gram12_run32 0 0 3 11 (-61277304184871) false = box27029_10_gram12_left := by decide +kernel

private def box27029_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram12_run32 0 0 3 11 (-61277304184871) true).map Grid.toRows)
private def box27029_10_gram12_right : Option (Grid 12) := box27029_10_gram12_rightRows.map Grid.ofRows
private theorem box27029_10_gram12_right_eq : splitChild? row27029Orientation.signs box27029_10_gram12_run32 0 0 3 11 (-61277304184871) true = box27029_10_gram12_right := by decide +kernel

private def box27029_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram12_left.bind (run row27029Orientation.signs 8 0x54a774a554717431742173b842313210))).map Grid.toRows)
private def box27029_10_gram13_run0 : Option (Grid 12) := box27029_10_gram13_run0Rows.map Grid.ofRows
private theorem box27029_10_gram13_run0_eq : (box27029_10_gram12_left.bind (run row27029Orientation.signs 8 0x54a774a554717431742173b842313210)) = box27029_10_gram13_run0 := by decide +kernel

private theorem box27029_10_gram13_run : box27029_10_gram12_left.bind (run row27029Orientation.signs 8 0x54a774a554717431742173b842313210) = box27029_10_gram13_run0 :=
  box27029_10_gram13_run0_eq

def box27029_10_gram13 : Tree 12 := .close 8 0x54a774a554717431742173b842313210
private theorem box27029_10_gram13_checked : box27029_10_gram13.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box27029_10_gram13_run (by decide +kernel)

private def box27029_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram12_right.bind (run row27029Orientation.signs 10 0x3240321042b621b332b1b251b431b23142313210))).map Grid.toRows)
private def box27029_10_gram14_run0 : Option (Grid 12) := box27029_10_gram14_run0Rows.map Grid.ofRows
private theorem box27029_10_gram14_run0_eq : (box27029_10_gram12_right.bind (run row27029Orientation.signs 10 0x3240321042b621b332b1b251b431b23142313210)) = box27029_10_gram14_run0 := by decide +kernel

private theorem box27029_10_gram14_run : box27029_10_gram12_right.bind (run row27029Orientation.signs 10 0x3240321042b621b332b1b251b431b23142313210) = box27029_10_gram14_run0 :=
  box27029_10_gram14_run0_eq

def box27029_10_gram14 : Tree 12 := .close 10 0x3240321042b621b332b1b251b431b23142313210
private theorem box27029_10_gram14_checked : box27029_10_gram14.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box27029_10_gram14_run (by decide +kernel)

def box27029_10_gram12 : Tree 12 := .split 33 0x21b064a9a451b251b0515410502121b05041b031b0a3a0b154a1b451a451b051a3415041a17554a1b751a451b251a05150214210a1b571b521b5ba75b175b781b751 3 11 (-61277304184871) box27029_10_gram13 box27029_10_gram14
theorem box27029_10_gram12_checked : box27029_10_gram12.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box27029_10_gram12_run box27029_10_gram12_left_eq box27029_10_gram12_right_eq box27029_10_gram13_checked box27029_10_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
