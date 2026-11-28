module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box12.Bounds

/-! # Gram checks for row 27136 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram36_right.bind (run row27136Orientation.signs 25 0x76929781927121909276a094a974814376928491978192712190917481439043849197817130639493749174847371437043))).map Grid.toRows)
private def box27136_12_gram66_run0 : Option (Grid 12) := box27136_12_gram66_run0Rows.map Grid.ofRows
private theorem box27136_12_gram66_run0_eq : (box27136_12_gram36_right.bind (run row27136Orientation.signs 25 0x76929781927121909276a094a974814376928491978192712190917481439043849197817130639493749174847371437043)) = box27136_12_gram66_run0 := by decide +kernel

private theorem box27136_12_gram66_run : box27136_12_gram36_right.bind (run row27136Orientation.signs 25 0x76929781927121909276a094a974814376928491978192712190917481439043849197817130639493749174847371437043) = box27136_12_gram66_run0 :=
  box27136_12_gram66_run0_eq

private def box27136_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram66_run0 0 0 4 7 (-68603882421915) false).map Grid.toRows)
private def box27136_12_gram66_left : Option (Grid 12) := box27136_12_gram66_leftRows.map Grid.ofRows
private theorem box27136_12_gram66_left_eq : splitChild? row27136Orientation.signs box27136_12_gram66_run0 0 0 4 7 (-68603882421915) false = box27136_12_gram66_left := by decide +kernel

private def box27136_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram66_run0 0 0 4 7 (-68603882421915) true).map Grid.toRows)
private def box27136_12_gram66_right : Option (Grid 12) := box27136_12_gram66_rightRows.map Grid.ofRows
private theorem box27136_12_gram66_right_eq : splitChild? row27136Orientation.signs box27136_12_gram66_run0 0 0 4 7 (-68603882421915) true = box27136_12_gram66_right := by decide +kernel

private def box27136_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram66_left.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_12_gram67_run0 : Option (Grid 12) := box27136_12_gram67_run0Rows.map Grid.ofRows
private theorem box27136_12_gram67_run0_eq : (box27136_12_gram66_left.bind (run row27136Orientation.signs 1 0x7043)) = box27136_12_gram67_run0 := by decide +kernel

private theorem box27136_12_gram67_run : box27136_12_gram66_left.bind (run row27136Orientation.signs 1 0x7043) = box27136_12_gram67_run0 :=
  box27136_12_gram67_run0_eq

def box27136_12_gram67 : Tree 12 := .close 1 0x7043
private theorem box27136_12_gram67_checked : box27136_12_gram67.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram66_left = true :=
  Tree.checkToFrom_close_eq box27136_12_gram67_run (by decide +kernel)

private def box27136_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram66_right.bind (run row27136Orientation.signs 32 0x609460729062706264a0a690762076a960a9a6976497a6b3ba5376926072978192712190637063a960a9a6979276a974a3749174a074769260729781927121907140))).map Grid.toRows)
private def box27136_12_gram68_run0 : Option (Grid 12) := box27136_12_gram68_run0Rows.map Grid.ofRows
private theorem box27136_12_gram68_run0_eq : (box27136_12_gram66_right.bind (run row27136Orientation.signs 32 0x609460729062706264a0a690762076a960a9a6976497a6b3ba5376926072978192712190637063a960a9a6979276a974a3749174a074769260729781927121907140)) = box27136_12_gram68_run0 := by decide +kernel

private def box27136_12_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram68_run0.bind (run row27136Orientation.signs 1 0x6094))).map Grid.toRows)
private def box27136_12_gram68_run32 : Option (Grid 12) := box27136_12_gram68_run32Rows.map Grid.ofRows
private theorem box27136_12_gram68_run32_eq : (box27136_12_gram68_run0.bind (run row27136Orientation.signs 1 0x6094)) = box27136_12_gram68_run32 := by decide +kernel

private theorem box27136_12_gram68_run : box27136_12_gram66_right.bind (run row27136Orientation.signs 33 0x609460729062706264a0a690762076a960a9a6976497a6b3ba5376926072978192712190637063a960a9a6979276a974a3749174a074769260729781927121907140) = box27136_12_gram68_run32 :=
  run_from_eq row27136Orientation.signs 32 1 0x609460729062706264a0a690762076a960a9a6976497a6b3ba5376926072978192712190637063a960a9a6979276a974a3749174a074769260729781927121907140 box27136_12_gram68_run0_eq (box27136_12_gram68_run32_eq)

def box27136_12_gram68 : Tree 12 := .close 33 0x609460729062706264a0a690762076a960a9a6976497a6b3ba5376926072978192712190637063a960a9a6979276a974a3749174a074769260729781927121907140
private theorem box27136_12_gram68_checked : box27136_12_gram68.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram66_right = true :=
  Tree.checkToFrom_close_eq box27136_12_gram68_run (by decide +kernel)

def box27136_12_gram66 : Tree 12 := .split 25 0x76929781927121909276a094a974814376928491978192712190917481439043849197817130639493749174847371437043 4 7 (-68603882421915) box27136_12_gram67 box27136_12_gram68
theorem box27136_12_gram66_checked : box27136_12_gram66.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram36_right = true :=
  Tree.checkToFrom_split_eq box27136_12_gram66_run box27136_12_gram66_left_eq box27136_12_gram66_right_eq box27136_12_gram67_checked box27136_12_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
