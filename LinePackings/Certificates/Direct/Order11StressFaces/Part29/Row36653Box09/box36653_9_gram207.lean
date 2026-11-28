module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

/-! # Gram checks for row 36653 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_9_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram206_left.bind (run row36653Orientation.signs 6 0x53866184605265a882a581a5))).map Grid.toRows)
private def box36653_9_gram207_run0 : Option (Grid 11) := box36653_9_gram207_run0Rows.map Grid.ofRows
private theorem box36653_9_gram207_run0_eq : (box36653_9_gram206_left.bind (run row36653Orientation.signs 6 0x53866184605265a882a581a5)) = box36653_9_gram207_run0 := by decide +kernel

private theorem box36653_9_gram207_run : box36653_9_gram206_left.bind (run row36653Orientation.signs 6 0x53866184605265a882a581a5) = box36653_9_gram207_run0 :=
  box36653_9_gram207_run0_eq

private def box36653_9_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram207_run0 0 0 0 5 (173368048372834) false).map Grid.toRows)
private def box36653_9_gram207_left : Option (Grid 11) := box36653_9_gram207_leftRows.map Grid.ofRows
private theorem box36653_9_gram207_left_eq : splitChild? row36653Orientation.signs box36653_9_gram207_run0 0 0 0 5 (173368048372834) false = box36653_9_gram207_left := by decide +kernel

private def box36653_9_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram207_run0 0 0 0 5 (173368048372834) true).map Grid.toRows)
private def box36653_9_gram207_right : Option (Grid 11) := box36653_9_gram207_rightRows.map Grid.ofRows
private theorem box36653_9_gram207_right_eq : splitChild? row36653Orientation.signs box36653_9_gram207_run0 0 0 0 5 (173368048372834) true = box36653_9_gram207_right := by decide +kernel

private def box36653_9_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram207_left.bind (run row36653Orientation.signs 8 0x64a0a685a052605265206120a2854085605221506520))).map Grid.toRows)
private def box36653_9_gram208_run0 : Option (Grid 11) := box36653_9_gram208_run0Rows.map Grid.ofRows
private theorem box36653_9_gram208_run0_eq : (box36653_9_gram207_left.bind (run row36653Orientation.signs 8 0x64a0a685a052605265206120a2854085605221506520)) = box36653_9_gram208_run0 := by decide +kernel

private def box36653_9_gram208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram208_run0.bind (run row36653Orientation.signs 3 0x64a0a685a052))).map Grid.toRows)
private def box36653_9_gram208_run8 : Option (Grid 11) := box36653_9_gram208_run8Rows.map Grid.ofRows
private theorem box36653_9_gram208_run8_eq : (box36653_9_gram208_run0.bind (run row36653Orientation.signs 3 0x64a0a685a052)) = box36653_9_gram208_run8 := by decide +kernel

private theorem box36653_9_gram208_run : box36653_9_gram207_left.bind (run row36653Orientation.signs 11 0x64a0a685a052605265206120a2854085605221506520) = box36653_9_gram208_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x64a0a685a052605265206120a2854085605221506520 box36653_9_gram208_run0_eq (box36653_9_gram208_run8_eq)

private def box36653_9_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram208_run8 0 0 0 8 (72774703502950) false).map Grid.toRows)
private def box36653_9_gram208_left : Option (Grid 11) := box36653_9_gram208_leftRows.map Grid.ofRows
private theorem box36653_9_gram208_left_eq : splitChild? row36653Orientation.signs box36653_9_gram208_run8 0 0 0 8 (72774703502950) false = box36653_9_gram208_left := by decide +kernel

private def box36653_9_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram208_run8 0 0 0 8 (72774703502950) true).map Grid.toRows)
private def box36653_9_gram208_right : Option (Grid 11) := box36653_9_gram208_rightRows.map Grid.ofRows
private theorem box36653_9_gram208_right_eq : splitChild? row36653Orientation.signs box36653_9_gram208_run8 0 0 0 8 (72774703502950) true = box36653_9_gram208_right := by decide +kernel

private def box36653_9_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram208_left.bind (run row36653Orientation.signs 8 0x5062604164806180654081406410541040866184405154808150))).map Grid.toRows)
private def box36653_9_gram209_run0 : Option (Grid 11) := box36653_9_gram209_run0Rows.map Grid.ofRows
private theorem box36653_9_gram209_run0_eq : (box36653_9_gram208_left.bind (run row36653Orientation.signs 8 0x5062604164806180654081406410541040866184405154808150)) = box36653_9_gram209_run0 := by decide +kernel

private def box36653_9_gram209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram209_run0.bind (run row36653Orientation.signs 5 0x50626041648061806540))).map Grid.toRows)
private def box36653_9_gram209_run8 : Option (Grid 11) := box36653_9_gram209_run8Rows.map Grid.ofRows
private theorem box36653_9_gram209_run8_eq : (box36653_9_gram209_run0.bind (run row36653Orientation.signs 5 0x50626041648061806540)) = box36653_9_gram209_run8 := by decide +kernel

private theorem box36653_9_gram209_run : box36653_9_gram208_left.bind (run row36653Orientation.signs 13 0x5062604164806180654081406410541040866184405154808150) = box36653_9_gram209_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x5062604164806180654081406410541040866184405154808150 box36653_9_gram209_run0_eq (box36653_9_gram209_run8_eq)

def box36653_9_gram209 : Tree 11 := .close 13 0x5062604164806180654081406410541040866184405154808150
private theorem box36653_9_gram209_checked : box36653_9_gram209.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram208_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram209_run (by decide +kernel)

private def box36653_9_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram208_right.bind (run row36653Orientation.signs 6 0x504140866431438031808150))).map Grid.toRows)
private def box36653_9_gram210_run0 : Option (Grid 11) := box36653_9_gram210_run0Rows.map Grid.ofRows
private theorem box36653_9_gram210_run0_eq : (box36653_9_gram208_right.bind (run row36653Orientation.signs 6 0x504140866431438031808150)) = box36653_9_gram210_run0 := by decide +kernel

private theorem box36653_9_gram210_run : box36653_9_gram208_right.bind (run row36653Orientation.signs 6 0x504140866431438031808150) = box36653_9_gram210_run0 :=
  box36653_9_gram210_run0_eq

def box36653_9_gram210 : Tree 11 := .close 6 0x504140866431438031808150
private theorem box36653_9_gram210_checked : box36653_9_gram210.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram208_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram210_run (by decide +kernel)

def box36653_9_gram208 : Tree 11 := .split 11 0x64a0a685a052605265206120a2854085605221506520 0 8 (72774703502950) box36653_9_gram209 box36653_9_gram210
private theorem box36653_9_gram208_checked : box36653_9_gram208.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram207_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram208_run box36653_9_gram208_left_eq box36653_9_gram208_right_eq box36653_9_gram209_checked box36653_9_gram210_checked

private def box36653_9_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram207_right.bind (run row36653Orientation.signs 8 0x5041408664536052548043805360652040856052405154806520))).map Grid.toRows)
private def box36653_9_gram211_run0 : Option (Grid 11) := box36653_9_gram211_run0Rows.map Grid.ofRows
private theorem box36653_9_gram211_run0_eq : (box36653_9_gram207_right.bind (run row36653Orientation.signs 8 0x5041408664536052548043805360652040856052405154806520)) = box36653_9_gram211_run0 := by decide +kernel

private def box36653_9_gram211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram211_run0.bind (run row36653Orientation.signs 5 0x50414086645360525480))).map Grid.toRows)
private def box36653_9_gram211_run8 : Option (Grid 11) := box36653_9_gram211_run8Rows.map Grid.ofRows
private theorem box36653_9_gram211_run8_eq : (box36653_9_gram211_run0.bind (run row36653Orientation.signs 5 0x50414086645360525480)) = box36653_9_gram211_run8 := by decide +kernel

private theorem box36653_9_gram211_run : box36653_9_gram207_right.bind (run row36653Orientation.signs 13 0x5041408664536052548043805360652040856052405154806520) = box36653_9_gram211_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x5041408664536052548043805360652040856052405154806520 box36653_9_gram211_run0_eq (box36653_9_gram211_run8_eq)

def box36653_9_gram211 : Tree 11 := .close 13 0x5041408664536052548043805360652040856052405154806520
private theorem box36653_9_gram211_checked : box36653_9_gram211.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram207_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram211_run (by decide +kernel)

def box36653_9_gram207 : Tree 11 := .split 6 0x53866184605265a882a581a5 0 5 (173368048372834) box36653_9_gram208 box36653_9_gram211
theorem box36653_9_gram207_checked : box36653_9_gram207.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram206_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram207_run box36653_9_gram207_left_eq box36653_9_gram207_right_eq box36653_9_gram208_checked box36653_9_gram211_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
