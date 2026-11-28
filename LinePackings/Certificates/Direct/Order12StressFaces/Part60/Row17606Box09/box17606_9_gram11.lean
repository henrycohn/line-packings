module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box09.Bounds

/-! # Gram checks for row 17606 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17606_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_9_gram10_left.bind (run row17606Orientation.signs 4 0x4031431040314051))).map Grid.toRows)
private def box17606_9_gram11_run0 : Option (Grid 12) := box17606_9_gram11_run0Rows.map Grid.ofRows
private theorem box17606_9_gram11_run0_eq : (box17606_9_gram10_left.bind (run row17606Orientation.signs 4 0x4031431040314051)) = box17606_9_gram11_run0 := by decide +kernel

private theorem box17606_9_gram11_run : box17606_9_gram10_left.bind (run row17606Orientation.signs 4 0x4031431040314051) = box17606_9_gram11_run0 :=
  box17606_9_gram11_run0_eq

private def box17606_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_9_gram11_run0 0 0 1 5 (72551732516032) false).map Grid.toRows)
private def box17606_9_gram11_left : Option (Grid 12) := box17606_9_gram11_leftRows.map Grid.ofRows
private theorem box17606_9_gram11_left_eq : splitChild? row17606Orientation.signs box17606_9_gram11_run0 0 0 1 5 (72551732516032) false = box17606_9_gram11_left := by decide +kernel

private def box17606_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_9_gram11_run0 0 0 1 5 (72551732516032) true).map Grid.toRows)
private def box17606_9_gram11_right : Option (Grid 12) := box17606_9_gram11_rightRows.map Grid.ofRows
private theorem box17606_9_gram11_right_eq : splitChild? row17606Orientation.signs box17606_9_gram11_run0 0 0 1 5 (72551732516032) true = box17606_9_gram11_right := by decide +kernel

private def box17606_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_9_gram11_left.bind (run row17606Orientation.signs 9 0x946064509430431060524051504140314310))).map Grid.toRows)
private def box17606_9_gram12_run0 : Option (Grid 12) := box17606_9_gram12_run0Rows.map Grid.ofRows
private theorem box17606_9_gram12_run0_eq : (box17606_9_gram11_left.bind (run row17606Orientation.signs 9 0x946064509430431060524051504140314310)) = box17606_9_gram12_run0 := by decide +kernel

private theorem box17606_9_gram12_run : box17606_9_gram11_left.bind (run row17606Orientation.signs 9 0x946064509430431060524051504140314310) = box17606_9_gram12_run0 :=
  box17606_9_gram12_run0_eq

def box17606_9_gram12 : Tree 12 := .close 9 0x946064509430431060524051504140314310
private theorem box17606_9_gram12_checked : box17606_9_gram12.checkToFrom row17606Orientation.signs (fun _ => false) box17606_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box17606_9_gram12_run (by decide +kernel)

private def box17606_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_9_gram11_right.bind (run row17606Orientation.signs 26 0x50414031431040314310a185a851a185a875605285b1403185212150431073a582b1504140314310b15440515341403121504310))).map Grid.toRows)
private def box17606_9_gram13_run0 : Option (Grid 12) := box17606_9_gram13_run0Rows.map Grid.ofRows
private theorem box17606_9_gram13_run0_eq : (box17606_9_gram11_right.bind (run row17606Orientation.signs 26 0x50414031431040314310a185a851a185a875605285b1403185212150431073a582b1504140314310b15440515341403121504310)) = box17606_9_gram13_run0 := by decide +kernel

private theorem box17606_9_gram13_run : box17606_9_gram11_right.bind (run row17606Orientation.signs 26 0x50414031431040314310a185a851a185a875605285b1403185212150431073a582b1504140314310b15440515341403121504310) = box17606_9_gram13_run0 :=
  box17606_9_gram13_run0_eq

private def box17606_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_9_gram13_run0 0 0 0 5 (149049373542018) false).map Grid.toRows)
private def box17606_9_gram13_left : Option (Grid 12) := box17606_9_gram13_leftRows.map Grid.ofRows
private theorem box17606_9_gram13_left_eq : splitChild? row17606Orientation.signs box17606_9_gram13_run0 0 0 0 5 (149049373542018) false = box17606_9_gram13_left := by decide +kernel

private def box17606_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_9_gram13_run0 0 0 0 5 (149049373542018) true).map Grid.toRows)
private def box17606_9_gram13_right : Option (Grid 12) := box17606_9_gram13_rightRows.map Grid.ofRows
private theorem box17606_9_gram13_right_eq : splitChild? row17606Orientation.signs box17606_9_gram13_run0 0 0 0 5 (149049373542018) true = box17606_9_gram13_right := by decide +kernel

private def box17606_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_9_gram13_left.bind (run row17606Orientation.signs 25 0xa054a562a652a052a690a287a08770a5a895a09580959853703295609540324073857052605282b1a0419460425021505310))).map Grid.toRows)
private def box17606_9_gram14_run0 : Option (Grid 12) := box17606_9_gram14_run0Rows.map Grid.ofRows
private theorem box17606_9_gram14_run0_eq : (box17606_9_gram13_left.bind (run row17606Orientation.signs 25 0xa054a562a652a052a690a287a08770a5a895a09580959853703295609540324073857052605282b1a0419460425021505310)) = box17606_9_gram14_run0 := by decide +kernel

private theorem box17606_9_gram14_run : box17606_9_gram13_left.bind (run row17606Orientation.signs 25 0xa054a562a652a052a690a287a08770a5a895a09580959853703295609540324073857052605282b1a0419460425021505310) = box17606_9_gram14_run0 :=
  box17606_9_gram14_run0_eq

def box17606_9_gram14 : Tree 12 := .close 25 0xa054a562a652a052a690a287a08770a5a895a09580959853703295609540324073857052605282b1a0419460425021505310
private theorem box17606_9_gram14_checked : box17606_9_gram14.checkToFrom row17606Orientation.signs (fun _ => false) box17606_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box17606_9_gram14_run (by decide +kernel)

private def box17606_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_9_gram13_right.bind (run row17606Orientation.signs 12 0xa690a640a0526052a041504140314310a28782b140512150))).map Grid.toRows)
private def box17606_9_gram15_run0 : Option (Grid 12) := box17606_9_gram15_run0Rows.map Grid.ofRows
private theorem box17606_9_gram15_run0_eq : (box17606_9_gram13_right.bind (run row17606Orientation.signs 12 0xa690a640a0526052a041504140314310a28782b140512150)) = box17606_9_gram15_run0 := by decide +kernel

private theorem box17606_9_gram15_run : box17606_9_gram13_right.bind (run row17606Orientation.signs 12 0xa690a640a0526052a041504140314310a28782b140512150) = box17606_9_gram15_run0 :=
  box17606_9_gram15_run0_eq

def box17606_9_gram15 : Tree 12 := .close 12 0xa690a640a0526052a041504140314310a28782b140512150
private theorem box17606_9_gram15_checked : box17606_9_gram15.checkToFrom row17606Orientation.signs (fun _ => false) box17606_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box17606_9_gram15_run (by decide +kernel)

def box17606_9_gram13 : Tree 12 := .split 26 0x50414031431040314310a185a851a185a875605285b1403185212150431073a582b1504140314310b15440515341403121504310 0 5 (149049373542018) box17606_9_gram14 box17606_9_gram15
private theorem box17606_9_gram13_checked : box17606_9_gram13.checkToFrom row17606Orientation.signs (fun _ => false) box17606_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box17606_9_gram13_run box17606_9_gram13_left_eq box17606_9_gram13_right_eq box17606_9_gram14_checked box17606_9_gram15_checked

def box17606_9_gram11 : Tree 12 := .split 4 0x4031431040314051 1 5 (72551732516032) box17606_9_gram12 box17606_9_gram13
theorem box17606_9_gram11_checked : box17606_9_gram11.checkToFrom row17606Orientation.signs (fun _ => false) box17606_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box17606_9_gram11_run box17606_9_gram11_left_eq box17606_9_gram11_right_eq box17606_9_gram12_checked box17606_9_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
