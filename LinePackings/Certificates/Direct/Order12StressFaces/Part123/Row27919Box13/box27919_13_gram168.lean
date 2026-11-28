module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.Bounds

/-! # Gram checks for row 27919 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_13_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram0_right.bind (run row27919Orientation.signs 5 0x32102130321021303275))).map Grid.toRows)
private def box27919_13_gram168_run0 : Option (Grid 12) := box27919_13_gram168_run0Rows.map Grid.ofRows
private theorem box27919_13_gram168_run0_eq : (box27919_13_gram0_right.bind (run row27919Orientation.signs 5 0x32102130321021303275)) = box27919_13_gram168_run0 := by decide +kernel

private theorem box27919_13_gram168_run : box27919_13_gram0_right.bind (run row27919Orientation.signs 5 0x32102130321021303275) = box27919_13_gram168_run0 :=
  box27919_13_gram168_run0_eq

private def box27919_13_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram168_run0 0 0 1 7 (-70632549400782) false).map Grid.toRows)
private def box27919_13_gram168_left : Option (Grid 12) := box27919_13_gram168_leftRows.map Grid.ofRows
private theorem box27919_13_gram168_left_eq : splitChild? row27919Orientation.signs box27919_13_gram168_run0 0 0 1 7 (-70632549400782) false = box27919_13_gram168_left := by decide +kernel

private def box27919_13_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram168_run0 0 0 1 7 (-70632549400782) true).map Grid.toRows)
private def box27919_13_gram168_right : Option (Grid 12) := box27919_13_gram168_rightRows.map Grid.ofRows
private theorem box27919_13_gram168_right_eq : splitChild? row27919Orientation.signs box27919_13_gram168_run0 0 0 1 7 (-70632549400782) true = box27919_13_gram168_right := by decide +kernel

private def box27919_13_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram168_left.bind (run row27919Orientation.signs 4 0x3210217332717321))).map Grid.toRows)
private def box27919_13_gram169_run0 : Option (Grid 12) := box27919_13_gram169_run0Rows.map Grid.ofRows
private theorem box27919_13_gram169_run0_eq : (box27919_13_gram168_left.bind (run row27919Orientation.signs 4 0x3210217332717321)) = box27919_13_gram169_run0 := by decide +kernel

private theorem box27919_13_gram169_run : box27919_13_gram168_left.bind (run row27919Orientation.signs 4 0x3210217332717321) = box27919_13_gram169_run0 :=
  box27919_13_gram169_run0_eq

def box27919_13_gram169 : Tree 12 := .close 4 0x3210217332717321
private theorem box27919_13_gram169_checked : box27919_13_gram169.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram168_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram169_run (by decide +kernel)

private def box27919_13_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram168_right.bind (run row27919Orientation.signs 2 0x51745471))).map Grid.toRows)
private def box27919_13_gram170_run0 : Option (Grid 12) := box27919_13_gram170_run0Rows.map Grid.ofRows
private theorem box27919_13_gram170_run0_eq : (box27919_13_gram168_right.bind (run row27919Orientation.signs 2 0x51745471)) = box27919_13_gram170_run0 := by decide +kernel

private theorem box27919_13_gram170_run : box27919_13_gram168_right.bind (run row27919Orientation.signs 2 0x51745471) = box27919_13_gram170_run0 :=
  box27919_13_gram170_run0_eq

def box27919_13_gram170 : Tree 12 := .close 2 0x51745471
private theorem box27919_13_gram170_checked : box27919_13_gram170.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram168_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram170_run (by decide +kernel)

def box27919_13_gram168 : Tree 12 := .split 5 0x32102130321021303275 1 7 (-70632549400782) box27919_13_gram169 box27919_13_gram170
theorem box27919_13_gram168_checked : box27919_13_gram168.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram168_run box27919_13_gram168_left_eq box27919_13_gram168_right_eq box27919_13_gram169_checked box27919_13_gram170_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
