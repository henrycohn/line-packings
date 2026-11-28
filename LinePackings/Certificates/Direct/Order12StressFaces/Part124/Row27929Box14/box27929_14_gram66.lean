module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box14.Bounds

/-! # Gram checks for row 27929 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27929_14_gram66_run : box27929_14_gram36_right.bind (run row27929Orientation.signs 0 0x0) = box27929_14_gram36_right :=
  run_from_zero row27929Orientation.signs 0 box27929_14_gram36_right

private def box27929_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram36_right 0 0 3 7 (55747005335960) false).map Grid.toRows)
private def box27929_14_gram66_left : Option (Grid 12) := box27929_14_gram66_leftRows.map Grid.ofRows
private theorem box27929_14_gram66_left_eq : splitChild? row27929Orientation.signs box27929_14_gram36_right 0 0 3 7 (55747005335960) false = box27929_14_gram66_left := by decide +kernel

private def box27929_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram36_right 0 0 3 7 (55747005335960) true).map Grid.toRows)
private def box27929_14_gram66_right : Option (Grid 12) := box27929_14_gram66_rightRows.map Grid.ofRows
private theorem box27929_14_gram66_right_eq : splitChild? row27929Orientation.signs box27929_14_gram36_right 0 0 3 7 (55747005335960) true = box27929_14_gram66_right := by decide +kernel

private def box27929_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram66_left.bind (run row27929Orientation.signs 2 0x90838073))).map Grid.toRows)
private def box27929_14_gram67_run0 : Option (Grid 12) := box27929_14_gram67_run0Rows.map Grid.ofRows
private theorem box27929_14_gram67_run0_eq : (box27929_14_gram66_left.bind (run row27929Orientation.signs 2 0x90838073)) = box27929_14_gram67_run0 := by decide +kernel

private theorem box27929_14_gram67_run : box27929_14_gram66_left.bind (run row27929Orientation.signs 2 0x90838073) = box27929_14_gram67_run0 :=
  box27929_14_gram67_run0_eq

private def box27929_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram67_run0 0 0 0 7 (152461801048298) false).map Grid.toRows)
private def box27929_14_gram67_left : Option (Grid 12) := box27929_14_gram67_leftRows.map Grid.ofRows
private theorem box27929_14_gram67_left_eq : splitChild? row27929Orientation.signs box27929_14_gram67_run0 0 0 0 7 (152461801048298) false = box27929_14_gram67_left := by decide +kernel

private def box27929_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram67_run0 0 0 0 7 (152461801048298) true).map Grid.toRows)
private def box27929_14_gram67_right : Option (Grid 12) := box27929_14_gram67_rightRows.map Grid.ofRows
private theorem box27929_14_gram67_right_eq : splitChild? row27929Orientation.signs box27929_14_gram67_run0 0 0 0 7 (152461801048298) true = box27929_14_gram67_right := by decide +kernel

private theorem box27929_14_gram68_run : box27929_14_gram67_left.bind (run row27929Orientation.signs 0 0x0) = box27929_14_gram67_left :=
  run_from_zero row27929Orientation.signs 0 box27929_14_gram67_left

private def box27929_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram67_left 0 0 3 7 (44750444456426) false).map Grid.toRows)
private def box27929_14_gram68_left : Option (Grid 12) := box27929_14_gram68_leftRows.map Grid.ofRows
private theorem box27929_14_gram68_left_eq : splitChild? row27929Orientation.signs box27929_14_gram67_left 0 0 3 7 (44750444456426) false = box27929_14_gram68_left := by decide +kernel

private def box27929_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram67_left 0 0 3 7 (44750444456426) true).map Grid.toRows)
private def box27929_14_gram68_right : Option (Grid 12) := box27929_14_gram68_rightRows.map Grid.ofRows
private theorem box27929_14_gram68_right_eq : splitChild? row27929Orientation.signs box27929_14_gram67_left 0 0 3 7 (44750444456426) true = box27929_14_gram68_right := by decide +kernel

private def box27929_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram68_left.bind (run row27929Orientation.signs 32 0x61b575b3b673756371636371537161b575b3b673756371636371537161b575b3b673b19891737563537171908130b38775b397839083b973807375637632537132707130))).map Grid.toRows)
private def box27929_14_gram69_run0 : Option (Grid 12) := box27929_14_gram69_run0Rows.map Grid.ofRows
private theorem box27929_14_gram69_run0_eq : (box27929_14_gram68_left.bind (run row27929Orientation.signs 32 0x61b575b3b673756371636371537161b575b3b673756371636371537161b575b3b673b19891737563537171908130b38775b397839083b973807375637632537132707130)) = box27929_14_gram69_run0 := by decide +kernel

private def box27929_14_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram69_run0.bind (run row27929Orientation.signs 2 0x61b575b3))).map Grid.toRows)
private def box27929_14_gram69_run32 : Option (Grid 12) := box27929_14_gram69_run32Rows.map Grid.ofRows
private theorem box27929_14_gram69_run32_eq : (box27929_14_gram69_run0.bind (run row27929Orientation.signs 2 0x61b575b3)) = box27929_14_gram69_run32 := by decide +kernel

private theorem box27929_14_gram69_run : box27929_14_gram68_left.bind (run row27929Orientation.signs 34 0x61b575b3b673756371636371537161b575b3b673756371636371537161b575b3b673b19891737563537171908130b38775b397839083b973807375637632537132707130) = box27929_14_gram69_run32 :=
  run_from_eq row27929Orientation.signs 32 2 0x61b575b3b673756371636371537161b575b3b673756371636371537161b575b3b673b19891737563537171908130b38775b397839083b973807375637632537132707130 box27929_14_gram69_run0_eq (box27929_14_gram69_run32_eq)

private def box27929_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram69_run32 0 0 0 7 (144583286173828) false).map Grid.toRows)
private def box27929_14_gram69_left : Option (Grid 12) := box27929_14_gram69_leftRows.map Grid.ofRows
private theorem box27929_14_gram69_left_eq : splitChild? row27929Orientation.signs box27929_14_gram69_run32 0 0 0 7 (144583286173828) false = box27929_14_gram69_left := by decide +kernel

private def box27929_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram69_run32 0 0 0 7 (144583286173828) true).map Grid.toRows)
private def box27929_14_gram69_right : Option (Grid 12) := box27929_14_gram69_rightRows.map Grid.ofRows
private theorem box27929_14_gram69_right_eq : splitChild? row27929Orientation.signs box27929_14_gram69_run32 0 0 0 7 (144583286173828) true = box27929_14_gram69_right := by decide +kernel

private def box27929_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram69_left.bind (run row27929Orientation.signs 8 0xb781b165b67361737632637132707130))).map Grid.toRows)
private def box27929_14_gram70_run0 : Option (Grid 12) := box27929_14_gram70_run0Rows.map Grid.ofRows
private theorem box27929_14_gram70_run0_eq : (box27929_14_gram69_left.bind (run row27929Orientation.signs 8 0xb781b165b67361737632637132707130)) = box27929_14_gram70_run0 := by decide +kernel

private theorem box27929_14_gram70_run : box27929_14_gram69_left.bind (run row27929Orientation.signs 8 0xb781b165b67361737632637132707130) = box27929_14_gram70_run0 :=
  box27929_14_gram70_run0_eq

def box27929_14_gram70 : Tree 12 := .close 8 0xb781b165b67361737632637132707130
private theorem box27929_14_gram70_checked : box27929_14_gram70.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram69_left = true :=
  Tree.checkToFrom_close_eq box27929_14_gram70_run (by decide +kernel)

private def box27929_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram69_right.bind (run row27929Orientation.signs 9 0x716575b36173716376326371537132707130))).map Grid.toRows)
private def box27929_14_gram71_run0 : Option (Grid 12) := box27929_14_gram71_run0Rows.map Grid.ofRows
private theorem box27929_14_gram71_run0_eq : (box27929_14_gram69_right.bind (run row27929Orientation.signs 9 0x716575b36173716376326371537132707130)) = box27929_14_gram71_run0 := by decide +kernel

private theorem box27929_14_gram71_run : box27929_14_gram69_right.bind (run row27929Orientation.signs 9 0x716575b36173716376326371537132707130) = box27929_14_gram71_run0 :=
  box27929_14_gram71_run0_eq

def box27929_14_gram71 : Tree 12 := .close 9 0x716575b36173716376326371537132707130
private theorem box27929_14_gram71_checked : box27929_14_gram71.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram69_right = true :=
  Tree.checkToFrom_close_eq box27929_14_gram71_run (by decide +kernel)

def box27929_14_gram69 : Tree 12 := .split 34 0x61b575b3b673756371636371537161b575b3b673756371636371537161b575b3b673b19891737563537171908130b38775b397839083b973807375637632537132707130 0 7 (144583286173828) box27929_14_gram70 box27929_14_gram71
private theorem box27929_14_gram69_checked : box27929_14_gram69.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram68_left = true :=
  Tree.checkToFrom_split_eq box27929_14_gram69_run box27929_14_gram69_left_eq box27929_14_gram69_right_eq box27929_14_gram70_checked box27929_14_gram71_checked

private def box27929_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram68_right.bind (run row27929Orientation.signs 32 0x7632769163713271736132619731762171906397619771962196917661b5b673917371637632b13276916371976163972196917661b5b673b2739273917390727632b132219063976197b38797839083b273917321738073763232707130))).map Grid.toRows)
private def box27929_14_gram72_run0 : Option (Grid 12) := box27929_14_gram72_run0Rows.map Grid.ofRows
private theorem box27929_14_gram72_run0_eq : (box27929_14_gram68_right.bind (run row27929Orientation.signs 32 0x7632769163713271736132619731762171906397619771962196917661b5b673917371637632b13276916371976163972196917661b5b673b2739273917390727632b132219063976197b38797839083b273917321738073763232707130)) = box27929_14_gram72_run0 := by decide +kernel

private def box27929_14_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram72_run0.bind (run row27929Orientation.signs 15 0x7632769163713271736132619731762171906397619771962196917661b5))).map Grid.toRows)
private def box27929_14_gram72_run32 : Option (Grid 12) := box27929_14_gram72_run32Rows.map Grid.ofRows
private theorem box27929_14_gram72_run32_eq : (box27929_14_gram72_run0.bind (run row27929Orientation.signs 15 0x7632769163713271736132619731762171906397619771962196917661b5)) = box27929_14_gram72_run32 := by decide +kernel

private theorem box27929_14_gram72_run : box27929_14_gram68_right.bind (run row27929Orientation.signs 47 0x7632769163713271736132619731762171906397619771962196917661b5b673917371637632b13276916371976163972196917661b5b673b2739273917390727632b132219063976197b38797839083b273917321738073763232707130) = box27929_14_gram72_run32 :=
  run_from_eq row27929Orientation.signs 32 15 0x7632769163713271736132619731762171906397619771962196917661b5b673917371637632b13276916371976163972196917661b5b673b2739273917390727632b132219063976197b38797839083b273917321738073763232707130 box27929_14_gram72_run0_eq (box27929_14_gram72_run32_eq)

def box27929_14_gram72 : Tree 12 := .close 47 0x7632769163713271736132619731762171906397619771962196917661b5b673917371637632b13276916371976163972196917661b5b673b2739273917390727632b132219063976197b38797839083b273917321738073763232707130
private theorem box27929_14_gram72_checked : box27929_14_gram72.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram68_right = true :=
  Tree.checkToFrom_close_eq box27929_14_gram72_run (by decide +kernel)

def box27929_14_gram68 : Tree 12 := .split 0 0x0 3 7 (44750444456426) box27929_14_gram69 box27929_14_gram72
private theorem box27929_14_gram68_checked : box27929_14_gram68.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram67_left = true :=
  Tree.checkToFrom_split_eq box27929_14_gram68_run box27929_14_gram68_left_eq box27929_14_gram68_right_eq box27929_14_gram69_checked box27929_14_gram72_checked

private def box27929_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram67_right.bind (run row27929Orientation.signs 32 0x70967092609290726072763276916091978132b07190927091308130b08761b58093b673b273617370929072763297817190913081309720b398b987b1878093b9739072719032709720))).map Grid.toRows)
private def box27929_14_gram73_run0 : Option (Grid 12) := box27929_14_gram73_run0Rows.map Grid.ofRows
private theorem box27929_14_gram73_run0_eq : (box27929_14_gram67_right.bind (run row27929Orientation.signs 32 0x70967092609290726072763276916091978132b07190927091308130b08761b58093b673b273617370929072763297817190913081309720b398b987b1878093b9739072719032709720)) = box27929_14_gram73_run0 := by decide +kernel

private def box27929_14_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram73_run0.bind (run row27929Orientation.signs 5 0x70967092609290726072))).map Grid.toRows)
private def box27929_14_gram73_run32 : Option (Grid 12) := box27929_14_gram73_run32Rows.map Grid.ofRows
private theorem box27929_14_gram73_run32_eq : (box27929_14_gram73_run0.bind (run row27929Orientation.signs 5 0x70967092609290726072)) = box27929_14_gram73_run32 := by decide +kernel

private theorem box27929_14_gram73_run : box27929_14_gram67_right.bind (run row27929Orientation.signs 37 0x70967092609290726072763276916091978132b07190927091308130b08761b58093b673b273617370929072763297817190913081309720b398b987b1878093b9739072719032709720) = box27929_14_gram73_run32 :=
  run_from_eq row27929Orientation.signs 32 5 0x70967092609290726072763276916091978132b07190927091308130b08761b58093b673b273617370929072763297817190913081309720b398b987b1878093b9739072719032709720 box27929_14_gram73_run0_eq (box27929_14_gram73_run32_eq)

def box27929_14_gram73 : Tree 12 := .close 37 0x70967092609290726072763276916091978132b07190927091308130b08761b58093b673b273617370929072763297817190913081309720b398b987b1878093b9739072719032709720
private theorem box27929_14_gram73_checked : box27929_14_gram73.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram67_right = true :=
  Tree.checkToFrom_close_eq box27929_14_gram73_run (by decide +kernel)

def box27929_14_gram67 : Tree 12 := .split 2 0x90838073 0 7 (152461801048298) box27929_14_gram68 box27929_14_gram73
private theorem box27929_14_gram67_checked : box27929_14_gram67.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram66_left = true :=
  Tree.checkToFrom_split_eq box27929_14_gram67_run box27929_14_gram67_left_eq box27929_14_gram67_right_eq box27929_14_gram68_checked box27929_14_gram73_checked

private def box27929_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram66_right.bind (run row27929Orientation.signs 11 0x70838073709280939083807370929072978390838073))).map Grid.toRows)
private def box27929_14_gram74_run0 : Option (Grid 12) := box27929_14_gram74_run0Rows.map Grid.ofRows
private theorem box27929_14_gram74_run0_eq : (box27929_14_gram66_right.bind (run row27929Orientation.signs 11 0x70838073709280939083807370929072978390838073)) = box27929_14_gram74_run0 := by decide +kernel

private theorem box27929_14_gram74_run : box27929_14_gram66_right.bind (run row27929Orientation.signs 11 0x70838073709280939083807370929072978390838073) = box27929_14_gram74_run0 :=
  box27929_14_gram74_run0_eq

def box27929_14_gram74 : Tree 12 := .close 11 0x70838073709280939083807370929072978390838073
private theorem box27929_14_gram74_checked : box27929_14_gram74.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram66_right = true :=
  Tree.checkToFrom_close_eq box27929_14_gram74_run (by decide +kernel)

def box27929_14_gram66 : Tree 12 := .split 0 0x0 3 7 (55747005335960) box27929_14_gram67 box27929_14_gram74
theorem box27929_14_gram66_checked : box27929_14_gram66.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram36_right = true :=
  Tree.checkToFrom_split_eq box27929_14_gram66_run box27929_14_gram66_left_eq box27929_14_gram66_right_eq box27929_14_gram67_checked box27929_14_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
