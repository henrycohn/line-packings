module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_6_gram201_run : box17503_6_gram200_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram200_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram200_left

private def box17503_6_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram200_left 0 0 8 10 (-120908491555489) false).map Grid.toRows)
private def box17503_6_gram201_left : Option (Grid 11) := box17503_6_gram201_leftRows.map Grid.ofRows
private theorem box17503_6_gram201_left_eq : splitChild? row17503Orientation.signs box17503_6_gram200_left 0 0 8 10 (-120908491555489) false = box17503_6_gram201_left := by decide +kernel

private def box17503_6_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram200_left 0 0 8 10 (-120908491555489) true).map Grid.toRows)
private def box17503_6_gram201_right : Option (Grid 11) := box17503_6_gram201_rightRows.map Grid.ofRows
private theorem box17503_6_gram201_right_eq : splitChild? row17503Orientation.signs box17503_6_gram200_left 0 0 8 10 (-120908491555489) true = box17503_6_gram201_right := by decide +kernel

private def box17503_6_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram201_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_6_gram202_run0 : Option (Grid 11) := box17503_6_gram202_run0Rows.map Grid.ofRows
private theorem box17503_6_gram202_run0_eq : (box17503_6_gram201_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_6_gram202_run0 := by decide +kernel

private theorem box17503_6_gram202_run : box17503_6_gram201_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_6_gram202_run0 :=
  box17503_6_gram202_run0_eq

private def box17503_6_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram202_run0 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram202_left : Option (Grid 11) := box17503_6_gram202_leftRows.map Grid.ofRows
private theorem box17503_6_gram202_left_eq : splitChild? row17503Orientation.signs box17503_6_gram202_run0 0 0 1 8 (172583114980650) false = box17503_6_gram202_left := by decide +kernel

private def box17503_6_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram202_run0 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram202_right : Option (Grid 11) := box17503_6_gram202_rightRows.map Grid.ofRows
private theorem box17503_6_gram202_right_eq : splitChild? row17503Orientation.signs box17503_6_gram202_run0 0 0 1 8 (172583114980650) true = box17503_6_gram202_right := by decide +kernel

private def box17503_6_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram202_left.bind (run row17503Orientation.signs 3 0x403143818031))).map Grid.toRows)
private def box17503_6_gram203_run0 : Option (Grid 11) := box17503_6_gram203_run0Rows.map Grid.ofRows
private theorem box17503_6_gram203_run0_eq : (box17503_6_gram202_left.bind (run row17503Orientation.signs 3 0x403143818031)) = box17503_6_gram203_run0 := by decide +kernel

private theorem box17503_6_gram203_run : box17503_6_gram202_left.bind (run row17503Orientation.signs 3 0x403143818031) = box17503_6_gram203_run0 :=
  box17503_6_gram203_run0_eq

private def box17503_6_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram203_run0 0 0 1 10 (57309910024795) false).map Grid.toRows)
private def box17503_6_gram203_left : Option (Grid 11) := box17503_6_gram203_leftRows.map Grid.ofRows
private theorem box17503_6_gram203_left_eq : splitChild? row17503Orientation.signs box17503_6_gram203_run0 0 0 1 10 (57309910024795) false = box17503_6_gram203_left := by decide +kernel

private def box17503_6_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram203_run0 0 0 1 10 (57309910024795) true).map Grid.toRows)
private def box17503_6_gram203_right : Option (Grid 11) := box17503_6_gram203_rightRows.map Grid.ofRows
private theorem box17503_6_gram203_right_eq : splitChild? row17503Orientation.signs box17503_6_gram203_run0 0 0 1 10 (57309910024795) true = box17503_6_gram203_right := by decide +kernel

private def box17503_6_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram203_left.bind (run row17503Orientation.signs 7 0x512075a850a887a3a381a081a041))).map Grid.toRows)
private def box17503_6_gram204_run0 : Option (Grid 11) := box17503_6_gram204_run0Rows.map Grid.ofRows
private theorem box17503_6_gram204_run0_eq : (box17503_6_gram203_left.bind (run row17503Orientation.signs 7 0x512075a850a887a3a381a081a041)) = box17503_6_gram204_run0 := by decide +kernel

private theorem box17503_6_gram204_run : box17503_6_gram203_left.bind (run row17503Orientation.signs 7 0x512075a850a887a3a381a081a041) = box17503_6_gram204_run0 :=
  box17503_6_gram204_run0_eq

private def box17503_6_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram204_run0 0 0 8 10 (-133628207861628) false).map Grid.toRows)
private def box17503_6_gram204_left : Option (Grid 11) := box17503_6_gram204_leftRows.map Grid.ofRows
private theorem box17503_6_gram204_left_eq : splitChild? row17503Orientation.signs box17503_6_gram204_run0 0 0 8 10 (-133628207861628) false = box17503_6_gram204_left := by decide +kernel

private def box17503_6_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram204_run0 0 0 8 10 (-133628207861628) true).map Grid.toRows)
private def box17503_6_gram204_right : Option (Grid 11) := box17503_6_gram204_rightRows.map Grid.ofRows
private theorem box17503_6_gram204_right_eq : splitChild? row17503Orientation.signs box17503_6_gram204_run0 0 0 8 10 (-133628207861628) true = box17503_6_gram204_right := by decide +kernel

private def box17503_6_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram204_left.bind (run row17503Orientation.signs 8 0x208482548493429342534392934254a142a1a251425140312130321021a94298518792769384a97497a175a174a154a172a1978174814381a25153a851a8518782a5a984918487a184a1))).map Grid.toRows)
private def box17503_6_gram205_run0 : Option (Grid 11) := box17503_6_gram205_run0Rows.map Grid.ofRows
private theorem box17503_6_gram205_run0_eq : (box17503_6_gram204_left.bind (run row17503Orientation.signs 8 0x208482548493429342534392934254a142a1a251425140312130321021a94298518792769384a97497a175a174a154a172a1978174814381a25153a851a8518782a5a984918487a184a1)) = box17503_6_gram205_run0 := by decide +kernel

private def box17503_6_gram205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram205_run0.bind (run row17503Orientation.signs 8 0x208482548493429342534392934254a142a1a251425140312130321021a94298518792769384a97497a175a174a154a172a1978174814381a251))).map Grid.toRows)
private def box17503_6_gram205_run8 : Option (Grid 11) := box17503_6_gram205_run8Rows.map Grid.ofRows
private theorem box17503_6_gram205_run8_eq : (box17503_6_gram205_run0.bind (run row17503Orientation.signs 8 0x208482548493429342534392934254a142a1a251425140312130321021a94298518792769384a97497a175a174a154a172a1978174814381a251)) = box17503_6_gram205_run8 := by decide +kernel

private def box17503_6_gram205_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram205_run8.bind (run row17503Orientation.signs 8 0x208482548493429342534392934254a142a1a251425140312130321021a94298518792769384a97497a1))).map Grid.toRows)
private def box17503_6_gram205_run16 : Option (Grid 11) := box17503_6_gram205_run16Rows.map Grid.ofRows
private theorem box17503_6_gram205_run16_eq : (box17503_6_gram205_run8.bind (run row17503Orientation.signs 8 0x208482548493429342534392934254a142a1a251425140312130321021a94298518792769384a97497a1)) = box17503_6_gram205_run16 := by decide +kernel

private def box17503_6_gram205_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram205_run16.bind (run row17503Orientation.signs 8 0x208482548493429342534392934254a142a1a251425140312130))).map Grid.toRows)
private def box17503_6_gram205_run24 : Option (Grid 11) := box17503_6_gram205_run24Rows.map Grid.ofRows
private theorem box17503_6_gram205_run24_eq : (box17503_6_gram205_run16.bind (run row17503Orientation.signs 8 0x208482548493429342534392934254a142a1a251425140312130)) = box17503_6_gram205_run24 := by decide +kernel

private def box17503_6_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram205_run24.bind (run row17503Orientation.signs 5 0x20848254849342934253))).map Grid.toRows)
private def box17503_6_gram205_run32 : Option (Grid 11) := box17503_6_gram205_run32Rows.map Grid.ofRows
private theorem box17503_6_gram205_run32_eq : (box17503_6_gram205_run24.bind (run row17503Orientation.signs 5 0x20848254849342934253)) = box17503_6_gram205_run32 := by decide +kernel

private theorem box17503_6_gram205_run : box17503_6_gram204_left.bind (run row17503Orientation.signs 37 0x208482548493429342534392934254a142a1a251425140312130321021a94298518792769384a97497a175a174a154a172a1978174814381a25153a851a8518782a5a984918487a184a1) = box17503_6_gram205_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x208482548493429342534392934254a142a1a251425140312130321021a94298518792769384a97497a175a174a154a172a1978174814381a25153a851a8518782a5a984918487a184a1 box17503_6_gram205_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x208482548493429342534392934254a142a1a251425140312130321021a94298518792769384a97497a175a174a154a172a1978174814381a251 box17503_6_gram205_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x208482548493429342534392934254a142a1a251425140312130321021a94298518792769384a97497a1 box17503_6_gram205_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x208482548493429342534392934254a142a1a251425140312130 box17503_6_gram205_run24_eq (box17503_6_gram205_run32_eq))))

def box17503_6_gram205 : Tree 11 := .close 37 0x208482548493429342534392934254a142a1a251425140312130321021a94298518792769384a97497a175a174a154a172a1978174814381a25153a851a8518782a5a984918487a184a1
private theorem box17503_6_gram205_checked : box17503_6_gram205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram204_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram205_run (by decide +kernel)

private def box17503_6_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram204_right.bind (run row17503Orientation.signs 8 0x512021a951879276a97475a174a172a197817481a25151a850a85187918487a184a1a081))).map Grid.toRows)
private def box17503_6_gram206_run0 : Option (Grid 11) := box17503_6_gram206_run0Rows.map Grid.ofRows
private theorem box17503_6_gram206_run0_eq : (box17503_6_gram204_right.bind (run row17503Orientation.signs 8 0x512021a951879276a97475a174a172a197817481a25151a850a85187918487a184a1a081)) = box17503_6_gram206_run0 := by decide +kernel

private def box17503_6_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram206_run0.bind (run row17503Orientation.signs 8 0x512021a951879276a97475a174a172a197817481))).map Grid.toRows)
private def box17503_6_gram206_run8 : Option (Grid 11) := box17503_6_gram206_run8Rows.map Grid.ofRows
private theorem box17503_6_gram206_run8_eq : (box17503_6_gram206_run0.bind (run row17503Orientation.signs 8 0x512021a951879276a97475a174a172a197817481)) = box17503_6_gram206_run8 := by decide +kernel

private def box17503_6_gram206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram206_run8.bind (run row17503Orientation.signs 2 0x512021a9))).map Grid.toRows)
private def box17503_6_gram206_run16 : Option (Grid 11) := box17503_6_gram206_run16Rows.map Grid.ofRows
private theorem box17503_6_gram206_run16_eq : (box17503_6_gram206_run8.bind (run row17503Orientation.signs 2 0x512021a9)) = box17503_6_gram206_run16 := by decide +kernel

private theorem box17503_6_gram206_run : box17503_6_gram204_right.bind (run row17503Orientation.signs 18 0x512021a951879276a97475a174a172a197817481a25151a850a85187918487a184a1a081) = box17503_6_gram206_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x512021a951879276a97475a174a172a197817481a25151a850a85187918487a184a1a081 box17503_6_gram206_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x512021a951879276a97475a174a172a197817481 box17503_6_gram206_run8_eq (box17503_6_gram206_run16_eq))

def box17503_6_gram206 : Tree 11 := .close 18 0x512021a951879276a97475a174a172a197817481a25151a850a85187918487a184a1a081
private theorem box17503_6_gram206_checked : box17503_6_gram206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram204_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram206_run (by decide +kernel)

def box17503_6_gram204 : Tree 11 := .split 7 0x512075a850a887a3a381a081a041 8 10 (-133628207861628) box17503_6_gram205 box17503_6_gram206
private theorem box17503_6_gram204_checked : box17503_6_gram204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram203_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram204_run box17503_6_gram204_left_eq box17503_6_gram204_right_eq box17503_6_gram205_checked box17503_6_gram206_checked

private def box17503_6_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram203_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_6_gram207_run0 : Option (Grid 11) := box17503_6_gram207_run0Rows.map Grid.ofRows
private theorem box17503_6_gram207_run0_eq : (box17503_6_gram203_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_6_gram207_run0 := by decide +kernel

private theorem box17503_6_gram207_run : box17503_6_gram203_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_6_gram207_run0 :=
  box17503_6_gram207_run0_eq

private def box17503_6_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram207_run0 0 0 8 10 (-133628207861628) false).map Grid.toRows)
private def box17503_6_gram207_left : Option (Grid 11) := box17503_6_gram207_leftRows.map Grid.ofRows
private theorem box17503_6_gram207_left_eq : splitChild? row17503Orientation.signs box17503_6_gram207_run0 0 0 8 10 (-133628207861628) false = box17503_6_gram207_left := by decide +kernel

private def box17503_6_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram207_run0 0 0 8 10 (-133628207861628) true).map Grid.toRows)
private def box17503_6_gram207_right : Option (Grid 11) := box17503_6_gram207_rightRows.map Grid.ofRows
private theorem box17503_6_gram207_right_eq : splitChild? row17503Orientation.signs box17503_6_gram207_run0 0 0 8 10 (-133628207861628) true = box17503_6_gram207_right := by decide +kernel

private def box17503_6_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram207_left.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a974976292a1a251725182a021a09276a28597a474a17451725182a075a154a1a25151a8512050a882a5918484a1a981a381a081))).map Grid.toRows)
private def box17503_6_gram208_run0 : Option (Grid 11) := box17503_6_gram208_run0Rows.map Grid.ofRows
private theorem box17503_6_gram208_run0_eq : (box17503_6_gram207_left.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a974976292a1a251725182a021a09276a28597a474a17451725182a075a154a1a25151a8512050a882a5918484a1a981a381a081)) = box17503_6_gram208_run0 := by decide +kernel

private def box17503_6_gram208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram208_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a974976292a1a251725182a021a09276a28597a474a17451725182a075a154a1a25151a8))).map Grid.toRows)
private def box17503_6_gram208_run8 : Option (Grid 11) := box17503_6_gram208_run8Rows.map Grid.ofRows
private theorem box17503_6_gram208_run8_eq : (box17503_6_gram208_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a974976292a1a251725182a021a09276a28597a474a17451725182a075a154a1a25151a8)) = box17503_6_gram208_run8 := by decide +kernel

private def box17503_6_gram208_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram208_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a974976292a1a251725182a021a09276a28597a4))).map Grid.toRows)
private def box17503_6_gram208_run16 : Option (Grid 11) := box17503_6_gram208_run16Rows.map Grid.ofRows
private theorem box17503_6_gram208_run16_eq : (box17503_6_gram208_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a974976292a1a251725182a021a09276a28597a4)) = box17503_6_gram208_run16 := by decide +kernel

private def box17503_6_gram208_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram208_run16.bind (run row17503Orientation.signs 7 0x312021a932a89276a285a9749762))).map Grid.toRows)
private def box17503_6_gram208_run24 : Option (Grid 11) := box17503_6_gram208_run24Rows.map Grid.ofRows
private theorem box17503_6_gram208_run24_eq : (box17503_6_gram208_run16.bind (run row17503Orientation.signs 7 0x312021a932a89276a285a9749762)) = box17503_6_gram208_run24 := by decide +kernel

private theorem box17503_6_gram208_run : box17503_6_gram207_left.bind (run row17503Orientation.signs 31 0x312021a932a89276a285a974976292a1a251725182a021a09276a28597a474a17451725182a075a154a1a25151a8512050a882a5918484a1a981a381a081) = box17503_6_gram208_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x312021a932a89276a285a974976292a1a251725182a021a09276a28597a474a17451725182a075a154a1a25151a8512050a882a5918484a1a981a381a081 box17503_6_gram208_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x312021a932a89276a285a974976292a1a251725182a021a09276a28597a474a17451725182a075a154a1a25151a8 box17503_6_gram208_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x312021a932a89276a285a974976292a1a251725182a021a09276a28597a4 box17503_6_gram208_run16_eq (box17503_6_gram208_run24_eq)))

def box17503_6_gram208 : Tree 11 := .close 31 0x312021a932a89276a285a974976292a1a251725182a021a09276a28597a474a17451725182a075a154a1a25151a8512050a882a5918484a1a981a381a081
private theorem box17503_6_gram208_checked : box17503_6_gram208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram207_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram208_run (by decide +kernel)

private def box17503_6_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram207_right.bind (run row17503Orientation.signs 8 0xa251a24142a021a0512021a942989276a285a97497a174a1725182a021a0518782a571a4a97475a174a197817481a25151a887a1512050a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_6_gram209_run0 : Option (Grid 11) := box17503_6_gram209_run0Rows.map Grid.ofRows
private theorem box17503_6_gram209_run0_eq : (box17503_6_gram207_right.bind (run row17503Orientation.signs 8 0xa251a24142a021a0512021a942989276a285a97497a174a1725182a021a0518782a571a4a97475a174a197817481a25151a887a1512050a8918487a384a1a381a081)) = box17503_6_gram209_run0 := by decide +kernel

private def box17503_6_gram209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram209_run0.bind (run row17503Orientation.signs 8 0xa251a24142a021a0512021a942989276a285a97497a174a1725182a021a0518782a571a4a97475a174a197817481a25151a8))).map Grid.toRows)
private def box17503_6_gram209_run8 : Option (Grid 11) := box17503_6_gram209_run8Rows.map Grid.ofRows
private theorem box17503_6_gram209_run8_eq : (box17503_6_gram209_run0.bind (run row17503Orientation.signs 8 0xa251a24142a021a0512021a942989276a285a97497a174a1725182a021a0518782a571a4a97475a174a197817481a25151a8)) = box17503_6_gram209_run8 := by decide +kernel

private def box17503_6_gram209_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram209_run8.bind (run row17503Orientation.signs 8 0xa251a24142a021a0512021a942989276a285a97497a174a1725182a021a0518782a5))).map Grid.toRows)
private def box17503_6_gram209_run16 : Option (Grid 11) := box17503_6_gram209_run16Rows.map Grid.ofRows
private theorem box17503_6_gram209_run16_eq : (box17503_6_gram209_run8.bind (run row17503Orientation.signs 8 0xa251a24142a021a0512021a942989276a285a97497a174a1725182a021a0518782a5)) = box17503_6_gram209_run16 := by decide +kernel

private def box17503_6_gram209_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram209_run16.bind (run row17503Orientation.signs 8 0xa251a24142a021a0512021a942989276a285))).map Grid.toRows)
private def box17503_6_gram209_run24 : Option (Grid 11) := box17503_6_gram209_run24Rows.map Grid.ofRows
private theorem box17503_6_gram209_run24_eq : (box17503_6_gram209_run16.bind (run row17503Orientation.signs 8 0xa251a24142a021a0512021a942989276a285)) = box17503_6_gram209_run24 := by decide +kernel

private def box17503_6_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram209_run24.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_6_gram209_run32 : Option (Grid 11) := box17503_6_gram209_run32Rows.map Grid.ofRows
private theorem box17503_6_gram209_run32_eq : (box17503_6_gram209_run24.bind (run row17503Orientation.signs 1 0xa251)) = box17503_6_gram209_run32 := by decide +kernel

private theorem box17503_6_gram209_run : box17503_6_gram207_right.bind (run row17503Orientation.signs 33 0xa251a24142a021a0512021a942989276a285a97497a174a1725182a021a0518782a571a4a97475a174a197817481a25151a887a1512050a8918487a384a1a381a081) = box17503_6_gram209_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa251a24142a021a0512021a942989276a285a97497a174a1725182a021a0518782a571a4a97475a174a197817481a25151a887a1512050a8918487a384a1a381a081 box17503_6_gram209_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa251a24142a021a0512021a942989276a285a97497a174a1725182a021a0518782a571a4a97475a174a197817481a25151a8 box17503_6_gram209_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa251a24142a021a0512021a942989276a285a97497a174a1725182a021a0518782a5 box17503_6_gram209_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa251a24142a021a0512021a942989276a285 box17503_6_gram209_run24_eq (box17503_6_gram209_run32_eq))))

def box17503_6_gram209 : Tree 11 := .close 33 0xa251a24142a021a0512021a942989276a285a97497a174a1725182a021a0518782a571a4a97475a174a197817481a25151a887a1512050a8918487a384a1a381a081
private theorem box17503_6_gram209_checked : box17503_6_gram209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram207_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram209_run (by decide +kernel)

def box17503_6_gram207 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-133628207861628) box17503_6_gram208 box17503_6_gram209
private theorem box17503_6_gram207_checked : box17503_6_gram207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram203_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram207_run box17503_6_gram207_left_eq box17503_6_gram207_right_eq box17503_6_gram208_checked box17503_6_gram209_checked

def box17503_6_gram203 : Tree 11 := .split 3 0x403143818031 1 10 (57309910024795) box17503_6_gram204 box17503_6_gram207
private theorem box17503_6_gram203_checked : box17503_6_gram203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram202_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram203_run box17503_6_gram203_left_eq box17503_6_gram203_right_eq box17503_6_gram204_checked box17503_6_gram207_checked

private def box17503_6_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram202_right.bind (run row17503Orientation.signs 3 0xa08184318031))).map Grid.toRows)
private def box17503_6_gram210_run0 : Option (Grid 11) := box17503_6_gram210_run0Rows.map Grid.ofRows
private theorem box17503_6_gram210_run0_eq : (box17503_6_gram202_right.bind (run row17503Orientation.signs 3 0xa08184318031)) = box17503_6_gram210_run0 := by decide +kernel

private theorem box17503_6_gram210_run : box17503_6_gram202_right.bind (run row17503Orientation.signs 3 0xa08184318031) = box17503_6_gram210_run0 :=
  box17503_6_gram210_run0_eq

private def box17503_6_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram210_run0 0 0 1 10 (57309910024795) false).map Grid.toRows)
private def box17503_6_gram210_left : Option (Grid 11) := box17503_6_gram210_leftRows.map Grid.ofRows
private theorem box17503_6_gram210_left_eq : splitChild? row17503Orientation.signs box17503_6_gram210_run0 0 0 1 10 (57309910024795) false = box17503_6_gram210_left := by decide +kernel

private def box17503_6_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram210_run0 0 0 1 10 (57309910024795) true).map Grid.toRows)
private def box17503_6_gram210_right : Option (Grid 11) := box17503_6_gram210_rightRows.map Grid.ofRows
private theorem box17503_6_gram210_right_eq : splitChild? row17503Orientation.signs box17503_6_gram210_run0 0 0 1 10 (57309910024795) true = box17503_6_gram210_right := by decide +kernel

private theorem box17503_6_gram211_run : box17503_6_gram210_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram210_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram210_left

private def box17503_6_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram210_left 0 0 8 10 (-133628207861628) false).map Grid.toRows)
private def box17503_6_gram211_left : Option (Grid 11) := box17503_6_gram211_leftRows.map Grid.ofRows
private theorem box17503_6_gram211_left_eq : splitChild? row17503Orientation.signs box17503_6_gram210_left 0 0 8 10 (-133628207861628) false = box17503_6_gram211_left := by decide +kernel

private def box17503_6_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram210_left 0 0 8 10 (-133628207861628) true).map Grid.toRows)
private def box17503_6_gram211_right : Option (Grid 11) := box17503_6_gram211_rightRows.map Grid.ofRows
private theorem box17503_6_gram211_right_eq : splitChild? row17503Orientation.signs box17503_6_gram210_left 0 0 8 10 (-133628207861628) true = box17503_6_gram211_right := by decide +kernel

private def box17503_6_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram211_left.bind (run row17503Orientation.signs 8 0x54a1512050a8a04140314381904153a851a8a285918484a140a1a081))).map Grid.toRows)
private def box17503_6_gram212_run0 : Option (Grid 11) := box17503_6_gram212_run0Rows.map Grid.ofRows
private theorem box17503_6_gram212_run0_eq : (box17503_6_gram211_left.bind (run row17503Orientation.signs 8 0x54a1512050a8a04140314381904153a851a8a285918484a140a1a081)) = box17503_6_gram212_run0 := by decide +kernel

private def box17503_6_gram212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram212_run0.bind (run row17503Orientation.signs 6 0x54a1512050a8a04140314381))).map Grid.toRows)
private def box17503_6_gram212_run8 : Option (Grid 11) := box17503_6_gram212_run8Rows.map Grid.ofRows
private theorem box17503_6_gram212_run8_eq : (box17503_6_gram212_run0.bind (run row17503Orientation.signs 6 0x54a1512050a8a04140314381)) = box17503_6_gram212_run8 := by decide +kernel

private theorem box17503_6_gram212_run : box17503_6_gram211_left.bind (run row17503Orientation.signs 14 0x54a1512050a8a04140314381904153a851a8a285918484a140a1a081) = box17503_6_gram212_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x54a1512050a8a04140314381904153a851a8a285918484a140a1a081 box17503_6_gram212_run0_eq (box17503_6_gram212_run8_eq)

private def box17503_6_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram212_run8 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram212_left : Option (Grid 11) := box17503_6_gram212_leftRows.map Grid.ofRows
private theorem box17503_6_gram212_left_eq : splitChild? row17503Orientation.signs box17503_6_gram212_run8 0 0 1 8 (184904952186484) false = box17503_6_gram212_left := by decide +kernel

private def box17503_6_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram212_run8 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram212_right : Option (Grid 11) := box17503_6_gram212_rightRows.map Grid.ofRows
private theorem box17503_6_gram212_right_eq : splitChild? row17503Orientation.signs box17503_6_gram212_run8 0 0 1 8 (184904952186484) true = box17503_6_gram212_right := by decide +kernel

private def box17503_6_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram212_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8908484a190a1a981a0818031))).map Grid.toRows)
private def box17503_6_gram213_run0 : Option (Grid 11) := box17503_6_gram213_run0Rows.map Grid.ofRows
private theorem box17503_6_gram213_run0_eq : (box17503_6_gram212_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8908484a190a1a981a0818031)) = box17503_6_gram213_run0 := by decide +kernel

private def box17503_6_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram213_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a25121a0))).map Grid.toRows)
private def box17503_6_gram213_run8 : Option (Grid 11) := box17503_6_gram213_run8Rows.map Grid.ofRows
private theorem box17503_6_gram213_run8_eq : (box17503_6_gram213_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a25121a0)) = box17503_6_gram213_run8 := by decide +kernel

private theorem box17503_6_gram213_run : box17503_6_gram212_left.bind (run row17503Orientation.signs 14 0x927697a192a172a1a25121a0a98051a8908484a190a1a981a0818031) = box17503_6_gram213_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927697a192a172a1a25121a0a98051a8908484a190a1a981a0818031 box17503_6_gram213_run0_eq (box17503_6_gram213_run8_eq)

def box17503_6_gram213 : Tree 11 := .close 14 0x927697a192a172a1a25121a0a98051a8908484a190a1a981a0818031
private theorem box17503_6_gram213_checked : box17503_6_gram213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram212_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram213_run (by decide +kernel)

private def box17503_6_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram212_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a051a85198a9849184954384a193814381a0818431))).map Grid.toRows)
private def box17503_6_gram214_run0 : Option (Grid 11) := box17503_6_gram214_run0Rows.map Grid.ofRows
private theorem box17503_6_gram214_run0_eq : (box17503_6_gram212_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a051a85198a9849184954384a193814381a0818431)) = box17503_6_gram214_run0 := by decide +kernel

private def box17503_6_gram214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram214_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a051a85198))).map Grid.toRows)
private def box17503_6_gram214_run8 : Option (Grid 11) := box17503_6_gram214_run8Rows.map Grid.ofRows
private theorem box17503_6_gram214_run8_eq : (box17503_6_gram214_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a051a85198)) = box17503_6_gram214_run8 := by decide +kernel

private theorem box17503_6_gram214_run : box17503_6_gram212_right.bind (run row17503Orientation.signs 16 0x927697a192a172a1a25121a051a85198a9849184954384a193814381a0818431) = box17503_6_gram214_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x927697a192a172a1a25121a051a85198a9849184954384a193814381a0818431 box17503_6_gram214_run0_eq (box17503_6_gram214_run8_eq)

def box17503_6_gram214 : Tree 11 := .close 16 0x927697a192a172a1a25121a051a85198a9849184954384a193814381a0818431
private theorem box17503_6_gram214_checked : box17503_6_gram214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram212_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram214_run (by decide +kernel)

def box17503_6_gram212 : Tree 11 := .split 14 0x54a1512050a8a04140314381904153a851a8a285918484a140a1a081 1 8 (184904952186484) box17503_6_gram213 box17503_6_gram214
private theorem box17503_6_gram212_checked : box17503_6_gram212.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram211_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram212_run box17503_6_gram212_left_eq box17503_6_gram212_right_eq box17503_6_gram213_checked box17503_6_gram214_checked

private def box17503_6_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram211_right.bind (run row17503Orientation.signs 6 0x512050a8a0414031438184a1))).map Grid.toRows)
private def box17503_6_gram215_run0 : Option (Grid 11) := box17503_6_gram215_run0Rows.map Grid.ofRows
private theorem box17503_6_gram215_run0_eq : (box17503_6_gram211_right.bind (run row17503Orientation.signs 6 0x512050a8a0414031438184a1)) = box17503_6_gram215_run0 := by decide +kernel

private theorem box17503_6_gram215_run : box17503_6_gram211_right.bind (run row17503Orientation.signs 6 0x512050a8a0414031438184a1) = box17503_6_gram215_run0 :=
  box17503_6_gram215_run0_eq

private def box17503_6_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram215_run0 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram215_left : Option (Grid 11) := box17503_6_gram215_leftRows.map Grid.ofRows
private theorem box17503_6_gram215_left_eq : splitChild? row17503Orientation.signs box17503_6_gram215_run0 0 0 1 8 (184904952186484) false = box17503_6_gram215_left := by decide +kernel

private def box17503_6_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram215_run0 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram215_right : Option (Grid 11) := box17503_6_gram215_rightRows.map Grid.ofRows
private theorem box17503_6_gram215_right_eq : splitChild? row17503Orientation.signs box17503_6_gram215_run0 0 0 1 8 (184904952186484) true = box17503_6_gram215_right := by decide +kernel

private def box17503_6_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram215_left.bind (run row17503Orientation.signs 8 0xa21021a99276a97497a174a172a17481a251a94151a8918487a384a1a381))).map Grid.toRows)
private def box17503_6_gram216_run0 : Option (Grid 11) := box17503_6_gram216_run0Rows.map Grid.ofRows
private theorem box17503_6_gram216_run0_eq : (box17503_6_gram215_left.bind (run row17503Orientation.signs 8 0xa21021a99276a97497a174a172a17481a251a94151a8918487a384a1a381)) = box17503_6_gram216_run0 := by decide +kernel

private def box17503_6_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram216_run0.bind (run row17503Orientation.signs 7 0xa21021a99276a97497a174a172a1))).map Grid.toRows)
private def box17503_6_gram216_run8 : Option (Grid 11) := box17503_6_gram216_run8Rows.map Grid.ofRows
private theorem box17503_6_gram216_run8_eq : (box17503_6_gram216_run0.bind (run row17503Orientation.signs 7 0xa21021a99276a97497a174a172a1)) = box17503_6_gram216_run8 := by decide +kernel

private theorem box17503_6_gram216_run : box17503_6_gram215_left.bind (run row17503Orientation.signs 15 0xa21021a99276a97497a174a172a17481a251a94151a8918487a384a1a381) = box17503_6_gram216_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a97497a174a172a17481a251a94151a8918487a384a1a381 box17503_6_gram216_run0_eq (box17503_6_gram216_run8_eq)

def box17503_6_gram216 : Tree 11 := .close 15 0xa21021a99276a97497a174a172a17481a251a94151a8918487a384a1a381
private theorem box17503_6_gram216_checked : box17503_6_gram216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram215_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram216_run (by decide +kernel)

private def box17503_6_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram215_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a94121a051a8918484a1a081))).map Grid.toRows)
private def box17503_6_gram217_run0 : Option (Grid 11) := box17503_6_gram217_run0Rows.map Grid.ofRows
private theorem box17503_6_gram217_run0_eq : (box17503_6_gram215_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a94121a051a8918484a1a081)) = box17503_6_gram217_run0 := by decide +kernel

private def box17503_6_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram217_run0.bind (run row17503Orientation.signs 4 0xa21021a9927697a1))).map Grid.toRows)
private def box17503_6_gram217_run8 : Option (Grid 11) := box17503_6_gram217_run8Rows.map Grid.ofRows
private theorem box17503_6_gram217_run8_eq : (box17503_6_gram217_run0.bind (run row17503Orientation.signs 4 0xa21021a9927697a1)) = box17503_6_gram217_run8 := by decide +kernel

private theorem box17503_6_gram217_run : box17503_6_gram215_right.bind (run row17503Orientation.signs 12 0xa21021a9927697a172a1a251a94121a051a8918484a1a081) = box17503_6_gram217_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa21021a9927697a172a1a251a94121a051a8918484a1a081 box17503_6_gram217_run0_eq (box17503_6_gram217_run8_eq)

def box17503_6_gram217 : Tree 11 := .close 12 0xa21021a9927697a172a1a251a94121a051a8918484a1a081
private theorem box17503_6_gram217_checked : box17503_6_gram217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram215_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram217_run (by decide +kernel)

def box17503_6_gram215 : Tree 11 := .split 6 0x512050a8a0414031438184a1 1 8 (184904952186484) box17503_6_gram216 box17503_6_gram217
private theorem box17503_6_gram215_checked : box17503_6_gram215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram211_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram215_run box17503_6_gram215_left_eq box17503_6_gram215_right_eq box17503_6_gram216_checked box17503_6_gram217_checked

def box17503_6_gram211 : Tree 11 := .split 0 0x0 8 10 (-133628207861628) box17503_6_gram212 box17503_6_gram215
private theorem box17503_6_gram211_checked : box17503_6_gram211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram210_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram211_run box17503_6_gram211_left_eq box17503_6_gram211_right_eq box17503_6_gram212_checked box17503_6_gram215_checked

private def box17503_6_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram210_right.bind (run row17503Orientation.signs 6 0xa0414031438184a140a1a081))).map Grid.toRows)
private def box17503_6_gram218_run0 : Option (Grid 11) := box17503_6_gram218_run0Rows.map Grid.ofRows
private theorem box17503_6_gram218_run0_eq : (box17503_6_gram210_right.bind (run row17503Orientation.signs 6 0xa0414031438184a140a1a081)) = box17503_6_gram218_run0 := by decide +kernel

private theorem box17503_6_gram218_run : box17503_6_gram210_right.bind (run row17503Orientation.signs 6 0xa0414031438184a140a1a081) = box17503_6_gram218_run0 :=
  box17503_6_gram218_run0_eq

private def box17503_6_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram218_run0 0 0 8 10 (-133628207861628) false).map Grid.toRows)
private def box17503_6_gram218_left : Option (Grid 11) := box17503_6_gram218_leftRows.map Grid.ofRows
private theorem box17503_6_gram218_left_eq : splitChild? row17503Orientation.signs box17503_6_gram218_run0 0 0 8 10 (-133628207861628) false = box17503_6_gram218_left := by decide +kernel

private def box17503_6_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram218_run0 0 0 8 10 (-133628207861628) true).map Grid.toRows)
private def box17503_6_gram218_right : Option (Grid 11) := box17503_6_gram218_rightRows.map Grid.ofRows
private theorem box17503_6_gram218_right_eq : splitChild? row17503Orientation.signs box17503_6_gram218_run0 0 0 8 10 (-133628207861628) true = box17503_6_gram218_right := by decide +kernel

private def box17503_6_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram218_left.bind (run row17503Orientation.signs 8 0x54a1a9419041512053a891a851a850a8a28584a1a081))).map Grid.toRows)
private def box17503_6_gram219_run0 : Option (Grid 11) := box17503_6_gram219_run0Rows.map Grid.ofRows
private theorem box17503_6_gram219_run0_eq : (box17503_6_gram218_left.bind (run row17503Orientation.signs 8 0x54a1a9419041512053a891a851a850a8a28584a1a081)) = box17503_6_gram219_run0 := by decide +kernel

private def box17503_6_gram219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram219_run0.bind (run row17503Orientation.signs 3 0x54a1a9419041))).map Grid.toRows)
private def box17503_6_gram219_run8 : Option (Grid 11) := box17503_6_gram219_run8Rows.map Grid.ofRows
private theorem box17503_6_gram219_run8_eq : (box17503_6_gram219_run0.bind (run row17503Orientation.signs 3 0x54a1a9419041)) = box17503_6_gram219_run8 := by decide +kernel

private theorem box17503_6_gram219_run : box17503_6_gram218_left.bind (run row17503Orientation.signs 11 0x54a1a9419041512053a891a851a850a8a28584a1a081) = box17503_6_gram219_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x54a1a9419041512053a891a851a850a8a28584a1a081 box17503_6_gram219_run0_eq (box17503_6_gram219_run8_eq)

private def box17503_6_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram219_run8 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram219_left : Option (Grid 11) := box17503_6_gram219_leftRows.map Grid.ofRows
private theorem box17503_6_gram219_left_eq : splitChild? row17503Orientation.signs box17503_6_gram219_run8 0 0 1 8 (184904952186484) false = box17503_6_gram219_left := by decide +kernel

private def box17503_6_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram219_run8 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram219_right : Option (Grid 11) := box17503_6_gram219_rightRows.map Grid.ofRows
private theorem box17503_6_gram219_right_eq : splitChild? row17503Orientation.signs box17503_6_gram219_run8 0 0 1 8 (184904952186484) true = box17503_6_gram219_right := by decide +kernel

private def box17503_6_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram219_left.bind (run row17503Orientation.signs 8 0x219821a77296927682a597a192a172a1a25121a0a98051a851989084954384a190a193814381a0818031))).map Grid.toRows)
private def box17503_6_gram220_run0 : Option (Grid 11) := box17503_6_gram220_run0Rows.map Grid.ofRows
private theorem box17503_6_gram220_run0_eq : (box17503_6_gram219_left.bind (run row17503Orientation.signs 8 0x219821a77296927682a597a192a172a1a25121a0a98051a851989084954384a190a193814381a0818031)) = box17503_6_gram220_run0 := by decide +kernel

private def box17503_6_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram220_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a597a192a172a1a25121a0a98051a85198))).map Grid.toRows)
private def box17503_6_gram220_run8 : Option (Grid 11) := box17503_6_gram220_run8Rows.map Grid.ofRows
private theorem box17503_6_gram220_run8_eq : (box17503_6_gram220_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a597a192a172a1a25121a0a98051a85198)) = box17503_6_gram220_run8 := by decide +kernel

private def box17503_6_gram220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram220_run8.bind (run row17503Orientation.signs 5 0x219821a77296927682a5))).map Grid.toRows)
private def box17503_6_gram220_run16 : Option (Grid 11) := box17503_6_gram220_run16Rows.map Grid.ofRows
private theorem box17503_6_gram220_run16_eq : (box17503_6_gram220_run8.bind (run row17503Orientation.signs 5 0x219821a77296927682a5)) = box17503_6_gram220_run16 := by decide +kernel

private theorem box17503_6_gram220_run : box17503_6_gram219_left.bind (run row17503Orientation.signs 21 0x219821a77296927682a597a192a172a1a25121a0a98051a851989084954384a190a193814381a0818031) = box17503_6_gram220_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x219821a77296927682a597a192a172a1a25121a0a98051a851989084954384a190a193814381a0818031 box17503_6_gram220_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x219821a77296927682a597a192a172a1a25121a0a98051a85198 box17503_6_gram220_run8_eq (box17503_6_gram220_run16_eq))

def box17503_6_gram220 : Tree 11 := .close 21 0x219821a77296927682a597a192a172a1a25121a0a98051a851989084954384a190a193814381a0818031
private theorem box17503_6_gram220_checked : box17503_6_gram220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram219_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram220_run (by decide +kernel)

private def box17503_6_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram219_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a0512091a850a8a081))).map Grid.toRows)
private def box17503_6_gram221_run0 : Option (Grid 11) := box17503_6_gram221_run0Rows.map Grid.ofRows
private theorem box17503_6_gram221_run0_eq : (box17503_6_gram219_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a0512091a850a8a081)) = box17503_6_gram221_run0 := by decide +kernel

private def box17503_6_gram221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram221_run0.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_6_gram221_run8 : Option (Grid 11) := box17503_6_gram221_run8Rows.map Grid.ofRows
private theorem box17503_6_gram221_run8_eq : (box17503_6_gram221_run0.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_6_gram221_run8 := by decide +kernel

private theorem box17503_6_gram221_run : box17503_6_gram219_right.bind (run row17503Orientation.signs 11 0x927697a192a172a1a251a94121a0512091a850a8a081) = box17503_6_gram221_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927697a192a172a1a251a94121a0512091a850a8a081 box17503_6_gram221_run0_eq (box17503_6_gram221_run8_eq)

def box17503_6_gram221 : Tree 11 := .close 11 0x927697a192a172a1a251a94121a0512091a850a8a081
private theorem box17503_6_gram221_checked : box17503_6_gram221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram219_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram221_run (by decide +kernel)

def box17503_6_gram219 : Tree 11 := .split 11 0x54a1a9419041512053a891a851a850a8a28584a1a081 1 8 (184904952186484) box17503_6_gram220 box17503_6_gram221
private theorem box17503_6_gram219_checked : box17503_6_gram219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram218_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram219_run box17503_6_gram219_left_eq box17503_6_gram219_right_eq box17503_6_gram220_checked box17503_6_gram221_checked

private def box17503_6_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram218_right.bind (run row17503Orientation.signs 3 0xa941904191a8))).map Grid.toRows)
private def box17503_6_gram222_run0 : Option (Grid 11) := box17503_6_gram222_run0Rows.map Grid.ofRows
private theorem box17503_6_gram222_run0_eq : (box17503_6_gram218_right.bind (run row17503Orientation.signs 3 0xa941904191a8)) = box17503_6_gram222_run0 := by decide +kernel

private theorem box17503_6_gram222_run : box17503_6_gram218_right.bind (run row17503Orientation.signs 3 0xa941904191a8) = box17503_6_gram222_run0 :=
  box17503_6_gram222_run0_eq

private def box17503_6_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram222_run0 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram222_left : Option (Grid 11) := box17503_6_gram222_leftRows.map Grid.ofRows
private theorem box17503_6_gram222_left_eq : splitChild? row17503Orientation.signs box17503_6_gram222_run0 0 0 1 8 (184904952186484) false = box17503_6_gram222_left := by decide +kernel

private def box17503_6_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram222_run0 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram222_right : Option (Grid 11) := box17503_6_gram222_rightRows.map Grid.ofRows
private theorem box17503_6_gram222_right_eq : splitChild? row17503Orientation.signs box17503_6_gram222_run0 0 0 1 8 (184904952186484) true = box17503_6_gram222_right := by decide +kernel

private def box17503_6_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram222_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8512050a89184908484a190a1a0818031))).map Grid.toRows)
private def box17503_6_gram223_run0 : Option (Grid 11) := box17503_6_gram223_run0Rows.map Grid.ofRows
private theorem box17503_6_gram223_run0_eq : (box17503_6_gram222_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8512050a89184908484a190a1a0818031)) = box17503_6_gram223_run0 := by decide +kernel

private def box17503_6_gram223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram223_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8))).map Grid.toRows)
private def box17503_6_gram223_run8 : Option (Grid 11) := box17503_6_gram223_run8Rows.map Grid.ofRows
private theorem box17503_6_gram223_run8_eq : (box17503_6_gram223_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8)) = box17503_6_gram223_run8 := by decide +kernel

private def box17503_6_gram223_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram223_run8.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_6_gram223_run16 : Option (Grid 11) := box17503_6_gram223_run16Rows.map Grid.ofRows
private theorem box17503_6_gram223_run16_eq : (box17503_6_gram223_run8.bind (run row17503Orientation.signs 1 0xa210)) = box17503_6_gram223_run16 := by decide +kernel

private theorem box17503_6_gram223_run : box17503_6_gram222_left.bind (run row17503Orientation.signs 17 0xa21021a9927697a172a1a25121a0a98051a8512050a89184908484a190a1a0818031) = box17503_6_gram223_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa21021a9927697a172a1a25121a0a98051a8512050a89184908484a190a1a0818031 box17503_6_gram223_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a9927697a172a1a25121a0a98051a8 box17503_6_gram223_run8_eq (box17503_6_gram223_run16_eq))

def box17503_6_gram223 : Tree 11 := .close 17 0xa21021a9927697a172a1a25121a0a98051a8512050a89184908484a190a1a0818031
private theorem box17503_6_gram223_checked : box17503_6_gram223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram222_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram223_run (by decide +kernel)

private def box17503_6_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram222_right.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a25121a0a98051a871a49084745375a154a1a251a041403121a0512053a891a851a850a884a190a140a1a3814381a08184318031))).map Grid.toRows)
private def box17503_6_gram224_run0 : Option (Grid 11) := box17503_6_gram224_run0Rows.map Grid.ofRows
private theorem box17503_6_gram224_run0_eq : (box17503_6_gram222_right.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a25121a0a98051a871a49084745375a154a1a251a041403121a0512053a891a851a850a884a190a140a1a3814381a08184318031)) = box17503_6_gram224_run0 := by decide +kernel

private def box17503_6_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram224_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a25121a0a98051a871a49084745375a154a1a251a041403121a0512053a891a851a850a8))).map Grid.toRows)
private def box17503_6_gram224_run8 : Option (Grid 11) := box17503_6_gram224_run8Rows.map Grid.ofRows
private theorem box17503_6_gram224_run8_eq : (box17503_6_gram224_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a25121a0a98051a871a49084745375a154a1a251a041403121a0512053a891a851a850a8)) = box17503_6_gram224_run8 := by decide +kernel

private def box17503_6_gram224_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram224_run8.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a25121a0a98051a871a49084745375a154a1a251))).map Grid.toRows)
private def box17503_6_gram224_run16 : Option (Grid 11) := box17503_6_gram224_run16Rows.map Grid.ofRows
private theorem box17503_6_gram224_run16_eq : (box17503_6_gram224_run8.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a25121a0a98051a871a49084745375a154a1a251)) = box17503_6_gram224_run16 := by decide +kernel

private def box17503_6_gram224_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram224_run16.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a25121a0))).map Grid.toRows)
private def box17503_6_gram224_run24 : Option (Grid 11) := box17503_6_gram224_run24Rows.map Grid.ofRows
private theorem box17503_6_gram224_run24_eq : (box17503_6_gram224_run16.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a25121a0)) = box17503_6_gram224_run24 := by decide +kernel

private def box17503_6_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram224_run24.bind (run row17503Orientation.signs 1 0x21a9))).map Grid.toRows)
private def box17503_6_gram224_run32 : Option (Grid 11) := box17503_6_gram224_run32Rows.map Grid.ofRows
private theorem box17503_6_gram224_run32_eq : (box17503_6_gram224_run24.bind (run row17503Orientation.signs 1 0x21a9)) = box17503_6_gram224_run32 := by decide +kernel

private theorem box17503_6_gram224_run : box17503_6_gram222_right.bind (run row17503Orientation.signs 33 0x21a921a77296927697a192a172a1a25121a0a98051a871a49084745375a154a1a251a041403121a0512053a891a851a850a884a190a140a1a3814381a08184318031) = box17503_6_gram224_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x21a921a77296927697a192a172a1a25121a0a98051a871a49084745375a154a1a251a041403121a0512053a891a851a850a884a190a140a1a3814381a08184318031 box17503_6_gram224_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x21a921a77296927697a192a172a1a25121a0a98051a871a49084745375a154a1a251a041403121a0512053a891a851a850a8 box17503_6_gram224_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x21a921a77296927697a192a172a1a25121a0a98051a871a49084745375a154a1a251 box17503_6_gram224_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x21a921a77296927697a192a172a1a25121a0 box17503_6_gram224_run24_eq (box17503_6_gram224_run32_eq))))

def box17503_6_gram224 : Tree 11 := .close 33 0x21a921a77296927697a192a172a1a25121a0a98051a871a49084745375a154a1a251a041403121a0512053a891a851a850a884a190a140a1a3814381a08184318031
private theorem box17503_6_gram224_checked : box17503_6_gram224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram222_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram224_run (by decide +kernel)

def box17503_6_gram222 : Tree 11 := .split 3 0xa941904191a8 1 8 (184904952186484) box17503_6_gram223 box17503_6_gram224
private theorem box17503_6_gram222_checked : box17503_6_gram222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram218_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram222_run box17503_6_gram222_left_eq box17503_6_gram222_right_eq box17503_6_gram223_checked box17503_6_gram224_checked

def box17503_6_gram218 : Tree 11 := .split 6 0xa0414031438184a140a1a081 8 10 (-133628207861628) box17503_6_gram219 box17503_6_gram222
private theorem box17503_6_gram218_checked : box17503_6_gram218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram210_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram218_run box17503_6_gram218_left_eq box17503_6_gram218_right_eq box17503_6_gram219_checked box17503_6_gram222_checked

def box17503_6_gram210 : Tree 11 := .split 3 0xa08184318031 1 10 (57309910024795) box17503_6_gram211 box17503_6_gram218
private theorem box17503_6_gram210_checked : box17503_6_gram210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram202_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram210_run box17503_6_gram210_left_eq box17503_6_gram210_right_eq box17503_6_gram211_checked box17503_6_gram218_checked

def box17503_6_gram202 : Tree 11 := .split 1 0xa285 1 8 (172583114980650) box17503_6_gram203 box17503_6_gram210
private theorem box17503_6_gram202_checked : box17503_6_gram202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram201_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram202_run box17503_6_gram202_left_eq box17503_6_gram202_right_eq box17503_6_gram203_checked box17503_6_gram210_checked

private theorem box17503_6_gram225_run : box17503_6_gram201_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram201_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram201_right

private def box17503_6_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram201_right 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram225_left : Option (Grid 11) := box17503_6_gram225_leftRows.map Grid.ofRows
private theorem box17503_6_gram225_left_eq : splitChild? row17503Orientation.signs box17503_6_gram201_right 0 0 1 8 (172583114980650) false = box17503_6_gram225_left := by decide +kernel

private def box17503_6_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram201_right 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram225_right : Option (Grid 11) := box17503_6_gram225_rightRows.map Grid.ofRows
private theorem box17503_6_gram225_right_eq : splitChild? row17503Orientation.signs box17503_6_gram201_right 0 0 1 8 (172583114980650) true = box17503_6_gram225_right := by decide +kernel

private def box17503_6_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram225_left.bind (run row17503Orientation.signs 8 0x91a491a2a251a92121a09276a2857285a97475a174a19781748182a05187a0879183708387a19381a251518787a575a151a85183a08153a8a08384a1a3818031))).map Grid.toRows)
private def box17503_6_gram226_run0 : Option (Grid 11) := box17503_6_gram226_run0Rows.map Grid.ofRows
private theorem box17503_6_gram226_run0_eq : (box17503_6_gram225_left.bind (run row17503Orientation.signs 8 0x91a491a2a251a92121a09276a2857285a97475a174a19781748182a05187a0879183708387a19381a251518787a575a151a85183a08153a8a08384a1a3818031)) = box17503_6_gram226_run0 := by decide +kernel

private def box17503_6_gram226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram226_run0.bind (run row17503Orientation.signs 8 0x91a491a2a251a92121a09276a2857285a97475a174a19781748182a05187a0879183708387a19381a251518787a575a1))).map Grid.toRows)
private def box17503_6_gram226_run8 : Option (Grid 11) := box17503_6_gram226_run8Rows.map Grid.ofRows
private theorem box17503_6_gram226_run8_eq : (box17503_6_gram226_run0.bind (run row17503Orientation.signs 8 0x91a491a2a251a92121a09276a2857285a97475a174a19781748182a05187a0879183708387a19381a251518787a575a1)) = box17503_6_gram226_run8 := by decide +kernel

private def box17503_6_gram226_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram226_run8.bind (run row17503Orientation.signs 8 0x91a491a2a251a92121a09276a2857285a97475a174a19781748182a05187a087))).map Grid.toRows)
private def box17503_6_gram226_run16 : Option (Grid 11) := box17503_6_gram226_run16Rows.map Grid.ofRows
private theorem box17503_6_gram226_run16_eq : (box17503_6_gram226_run8.bind (run row17503Orientation.signs 8 0x91a491a2a251a92121a09276a2857285a97475a174a19781748182a05187a087)) = box17503_6_gram226_run16 := by decide +kernel

private def box17503_6_gram226_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram226_run16.bind (run row17503Orientation.signs 8 0x91a491a2a251a92121a09276a2857285))).map Grid.toRows)
private def box17503_6_gram226_run24 : Option (Grid 11) := box17503_6_gram226_run24Rows.map Grid.ofRows
private theorem box17503_6_gram226_run24_eq : (box17503_6_gram226_run16.bind (run row17503Orientation.signs 8 0x91a491a2a251a92121a09276a2857285)) = box17503_6_gram226_run24 := by decide +kernel

private theorem box17503_6_gram226_run : box17503_6_gram225_left.bind (run row17503Orientation.signs 32 0x91a491a2a251a92121a09276a2857285a97475a174a19781748182a05187a0879183708387a19381a251518787a575a151a85183a08153a8a08384a1a3818031) = box17503_6_gram226_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x91a491a2a251a92121a09276a2857285a97475a174a19781748182a05187a0879183708387a19381a251518787a575a151a85183a08153a8a08384a1a3818031 box17503_6_gram226_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x91a491a2a251a92121a09276a2857285a97475a174a19781748182a05187a0879183708387a19381a251518787a575a1 box17503_6_gram226_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x91a491a2a251a92121a09276a2857285a97475a174a19781748182a05187a087 box17503_6_gram226_run16_eq (box17503_6_gram226_run24_eq)))

def box17503_6_gram226 : Tree 11 := .close 32 0x91a491a2a251a92121a09276a2857285a97475a174a19781748182a05187a0879183708387a19381a251518787a575a151a85183a08153a8a08384a1a3818031
private theorem box17503_6_gram226_checked : box17503_6_gram226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram225_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram226_run (by decide +kernel)

private def box17503_6_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram225_right.bind (run row17503Orientation.signs 5 0x4031438184a184318031))).map Grid.toRows)
private def box17503_6_gram227_run0 : Option (Grid 11) := box17503_6_gram227_run0Rows.map Grid.ofRows
private theorem box17503_6_gram227_run0_eq : (box17503_6_gram225_right.bind (run row17503Orientation.signs 5 0x4031438184a184318031)) = box17503_6_gram227_run0 := by decide +kernel

private theorem box17503_6_gram227_run : box17503_6_gram225_right.bind (run row17503Orientation.signs 5 0x4031438184a184318031) = box17503_6_gram227_run0 :=
  box17503_6_gram227_run0_eq

private def box17503_6_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram227_run0 0 0 1 10 (57309910024795) false).map Grid.toRows)
private def box17503_6_gram227_left : Option (Grid 11) := box17503_6_gram227_leftRows.map Grid.ofRows
private theorem box17503_6_gram227_left_eq : splitChild? row17503Orientation.signs box17503_6_gram227_run0 0 0 1 10 (57309910024795) false = box17503_6_gram227_left := by decide +kernel

private def box17503_6_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram227_run0 0 0 1 10 (57309910024795) true).map Grid.toRows)
private def box17503_6_gram227_right : Option (Grid 11) := box17503_6_gram227_rightRows.map Grid.ofRows
private theorem box17503_6_gram227_right_eq : splitChild? row17503Orientation.signs box17503_6_gram227_run0 0 0 1 10 (57309910024795) true = box17503_6_gram227_right := by decide +kernel

private def box17503_6_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram227_left.bind (run row17503Orientation.signs 7 0x75a1518375a853a851a8a381a041))).map Grid.toRows)
private def box17503_6_gram228_run0 : Option (Grid 11) := box17503_6_gram228_run0Rows.map Grid.ofRows
private theorem box17503_6_gram228_run0_eq : (box17503_6_gram227_left.bind (run row17503Orientation.signs 7 0x75a1518375a853a851a8a381a041)) = box17503_6_gram228_run0 := by decide +kernel

private theorem box17503_6_gram228_run : box17503_6_gram227_left.bind (run row17503Orientation.signs 7 0x75a1518375a853a851a8a381a041) = box17503_6_gram228_run0 :=
  box17503_6_gram228_run0_eq

private def box17503_6_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram228_run0 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram228_left : Option (Grid 11) := box17503_6_gram228_leftRows.map Grid.ofRows
private theorem box17503_6_gram228_left_eq : splitChild? row17503Orientation.signs box17503_6_gram228_run0 0 0 8 10 (-108188775249351) false = box17503_6_gram228_left := by decide +kernel

private def box17503_6_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram228_run0 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram228_right : Option (Grid 11) := box17503_6_gram228_rightRows.map Grid.ofRows
private theorem box17503_6_gram228_right_eq : splitChild? row17503Orientation.signs box17503_6_gram228_run0 0 0 8 10 (-108188775249351) true = box17503_6_gram228_right := by decide +kernel

private def box17503_6_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram228_left.bind (run row17503Orientation.signs 8 0x907390a2709297629052934297a192a142a190a19381a25172514251a94121a0321021a94298927691a2a251725182a021a09276a974a251725121a05187a087508797a4708387a174a17451a25121a087a582a575a154a1a251904151a8518353a8a081))).map Grid.toRows)
private def box17503_6_gram229_run0 : Option (Grid 11) := box17503_6_gram229_run0Rows.map Grid.ofRows
private theorem box17503_6_gram229_run0_eq : (box17503_6_gram228_left.bind (run row17503Orientation.signs 8 0x907390a2709297629052934297a192a142a190a19381a25172514251a94121a0321021a94298927691a2a251725182a021a09276a974a251725121a05187a087508797a4708387a174a17451a25121a087a582a575a154a1a251904151a8518353a8a081)) = box17503_6_gram229_run0 := by decide +kernel

private def box17503_6_gram229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram229_run0.bind (run row17503Orientation.signs 8 0x907390a2709297629052934297a192a142a190a19381a25172514251a94121a0321021a94298927691a2a251725182a021a09276a974a251725121a05187a087508797a4708387a174a17451a25121a087a582a5))).map Grid.toRows)
private def box17503_6_gram229_run8 : Option (Grid 11) := box17503_6_gram229_run8Rows.map Grid.ofRows
private theorem box17503_6_gram229_run8_eq : (box17503_6_gram229_run0.bind (run row17503Orientation.signs 8 0x907390a2709297629052934297a192a142a190a19381a25172514251a94121a0321021a94298927691a2a251725182a021a09276a974a251725121a05187a087508797a4708387a174a17451a25121a087a582a5)) = box17503_6_gram229_run8 := by decide +kernel

private def box17503_6_gram229_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram229_run8.bind (run row17503Orientation.signs 8 0x907390a2709297629052934297a192a142a190a19381a25172514251a94121a0321021a94298927691a2a251725182a021a09276a974a251725121a05187a087508797a4))).map Grid.toRows)
private def box17503_6_gram229_run16 : Option (Grid 11) := box17503_6_gram229_run16Rows.map Grid.ofRows
private theorem box17503_6_gram229_run16_eq : (box17503_6_gram229_run8.bind (run row17503Orientation.signs 8 0x907390a2709297629052934297a192a142a190a19381a25172514251a94121a0321021a94298927691a2a251725182a021a09276a974a251725121a05187a087508797a4)) = box17503_6_gram229_run16 := by decide +kernel

private def box17503_6_gram229_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram229_run16.bind (run row17503Orientation.signs 8 0x907390a2709297629052934297a192a142a190a19381a25172514251a94121a0321021a94298927691a2a251725182a021a09276))).map Grid.toRows)
private def box17503_6_gram229_run24 : Option (Grid 11) := box17503_6_gram229_run24Rows.map Grid.ofRows
private theorem box17503_6_gram229_run24_eq : (box17503_6_gram229_run16.bind (run row17503Orientation.signs 8 0x907390a2709297629052934297a192a142a190a19381a25172514251a94121a0321021a94298927691a2a251725182a021a09276)) = box17503_6_gram229_run24 := by decide +kernel

private def box17503_6_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram229_run24.bind (run row17503Orientation.signs 8 0x907390a2709297629052934297a192a142a190a19381a25172514251a94121a0321021a9))).map Grid.toRows)
private def box17503_6_gram229_run32 : Option (Grid 11) := box17503_6_gram229_run32Rows.map Grid.ofRows
private theorem box17503_6_gram229_run32_eq : (box17503_6_gram229_run24.bind (run row17503Orientation.signs 8 0x907390a2709297629052934297a192a142a190a19381a25172514251a94121a0321021a9)) = box17503_6_gram229_run32 := by decide +kernel

private def box17503_6_gram229_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram229_run32.bind (run row17503Orientation.signs 8 0x907390a2709297629052934297a192a142a190a1))).map Grid.toRows)
private def box17503_6_gram229_run40 : Option (Grid 11) := box17503_6_gram229_run40Rows.map Grid.ofRows
private theorem box17503_6_gram229_run40_eq : (box17503_6_gram229_run32.bind (run row17503Orientation.signs 8 0x907390a2709297629052934297a192a142a190a1)) = box17503_6_gram229_run40 := by decide +kernel

private def box17503_6_gram229_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram229_run40.bind (run row17503Orientation.signs 2 0x907390a2))).map Grid.toRows)
private def box17503_6_gram229_run48 : Option (Grid 11) := box17503_6_gram229_run48Rows.map Grid.ofRows
private theorem box17503_6_gram229_run48_eq : (box17503_6_gram229_run40.bind (run row17503Orientation.signs 2 0x907390a2)) = box17503_6_gram229_run48 := by decide +kernel

private theorem box17503_6_gram229_run : box17503_6_gram228_left.bind (run row17503Orientation.signs 50 0x907390a2709297629052934297a192a142a190a19381a25172514251a94121a0321021a94298927691a2a251725182a021a09276a974a251725121a05187a087508797a4708387a174a17451a25121a087a582a575a154a1a251904151a8518353a8a081) = box17503_6_gram229_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x907390a2709297629052934297a192a142a190a19381a25172514251a94121a0321021a94298927691a2a251725182a021a09276a974a251725121a05187a087508797a4708387a174a17451a25121a087a582a575a154a1a251904151a8518353a8a081 box17503_6_gram229_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x907390a2709297629052934297a192a142a190a19381a25172514251a94121a0321021a94298927691a2a251725182a021a09276a974a251725121a05187a087508797a4708387a174a17451a25121a087a582a5 box17503_6_gram229_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x907390a2709297629052934297a192a142a190a19381a25172514251a94121a0321021a94298927691a2a251725182a021a09276a974a251725121a05187a087508797a4 box17503_6_gram229_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x907390a2709297629052934297a192a142a190a19381a25172514251a94121a0321021a94298927691a2a251725182a021a09276 box17503_6_gram229_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x907390a2709297629052934297a192a142a190a19381a25172514251a94121a0321021a9 box17503_6_gram229_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x907390a2709297629052934297a192a142a190a1 box17503_6_gram229_run40_eq (box17503_6_gram229_run48_eq))))))

def box17503_6_gram229 : Tree 11 := .close 50 0x907390a2709297629052934297a192a142a190a19381a25172514251a94121a0321021a94298927691a2a251725182a021a09276a974a251725121a05187a087508797a4708387a174a17451a25121a087a582a575a154a1a251904151a8518353a8a081
private theorem box17503_6_gram229_checked : box17503_6_gram229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram228_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram229_run (by decide +kernel)

private def box17503_6_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram228_right.bind (run row17503Orientation.signs 8 0x9142913242a1a251425121a0321021a9429892769785954375a154a192a1a251725182a021a05187a087938487a175a14381a25153a851a85187a984918487a384a1a381a081))).map Grid.toRows)
private def box17503_6_gram230_run0 : Option (Grid 11) := box17503_6_gram230_run0Rows.map Grid.ofRows
private theorem box17503_6_gram230_run0_eq : (box17503_6_gram228_right.bind (run row17503Orientation.signs 8 0x9142913242a1a251425121a0321021a9429892769785954375a154a192a1a251725182a021a05187a087938487a175a14381a25153a851a85187a984918487a384a1a381a081)) = box17503_6_gram230_run0 := by decide +kernel

private def box17503_6_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram230_run0.bind (run row17503Orientation.signs 8 0x9142913242a1a251425121a0321021a9429892769785954375a154a192a1a251725182a021a05187a087938487a175a14381a25153a8))).map Grid.toRows)
private def box17503_6_gram230_run8 : Option (Grid 11) := box17503_6_gram230_run8Rows.map Grid.ofRows
private theorem box17503_6_gram230_run8_eq : (box17503_6_gram230_run0.bind (run row17503Orientation.signs 8 0x9142913242a1a251425121a0321021a9429892769785954375a154a192a1a251725182a021a05187a087938487a175a14381a25153a8)) = box17503_6_gram230_run8 := by decide +kernel

private def box17503_6_gram230_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram230_run8.bind (run row17503Orientation.signs 8 0x9142913242a1a251425121a0321021a9429892769785954375a154a192a1a251725182a021a0))).map Grid.toRows)
private def box17503_6_gram230_run16 : Option (Grid 11) := box17503_6_gram230_run16Rows.map Grid.ofRows
private theorem box17503_6_gram230_run16_eq : (box17503_6_gram230_run8.bind (run row17503Orientation.signs 8 0x9142913242a1a251425121a0321021a9429892769785954375a154a192a1a251725182a021a0)) = box17503_6_gram230_run16 := by decide +kernel

private def box17503_6_gram230_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram230_run16.bind (run row17503Orientation.signs 8 0x9142913242a1a251425121a0321021a9429892769785))).map Grid.toRows)
private def box17503_6_gram230_run24 : Option (Grid 11) := box17503_6_gram230_run24Rows.map Grid.ofRows
private theorem box17503_6_gram230_run24_eq : (box17503_6_gram230_run16.bind (run row17503Orientation.signs 8 0x9142913242a1a251425121a0321021a9429892769785)) = box17503_6_gram230_run24 := by decide +kernel

private def box17503_6_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram230_run24.bind (run row17503Orientation.signs 3 0x9142913242a1))).map Grid.toRows)
private def box17503_6_gram230_run32 : Option (Grid 11) := box17503_6_gram230_run32Rows.map Grid.ofRows
private theorem box17503_6_gram230_run32_eq : (box17503_6_gram230_run24.bind (run row17503Orientation.signs 3 0x9142913242a1)) = box17503_6_gram230_run32 := by decide +kernel

private theorem box17503_6_gram230_run : box17503_6_gram228_right.bind (run row17503Orientation.signs 35 0x9142913242a1a251425121a0321021a9429892769785954375a154a192a1a251725182a021a05187a087938487a175a14381a25153a851a85187a984918487a384a1a381a081) = box17503_6_gram230_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9142913242a1a251425121a0321021a9429892769785954375a154a192a1a251725182a021a05187a087938487a175a14381a25153a851a85187a984918487a384a1a381a081 box17503_6_gram230_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9142913242a1a251425121a0321021a9429892769785954375a154a192a1a251725182a021a05187a087938487a175a14381a25153a8 box17503_6_gram230_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9142913242a1a251425121a0321021a9429892769785954375a154a192a1a251725182a021a0 box17503_6_gram230_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x9142913242a1a251425121a0321021a9429892769785 box17503_6_gram230_run24_eq (box17503_6_gram230_run32_eq))))

def box17503_6_gram230 : Tree 11 := .close 35 0x9142913242a1a251425121a0321021a9429892769785954375a154a192a1a251725182a021a05187a087938487a175a14381a25153a851a85187a984918487a384a1a381a081
private theorem box17503_6_gram230_checked : box17503_6_gram230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram228_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram230_run (by decide +kernel)

def box17503_6_gram228 : Tree 11 := .split 7 0x75a1518375a853a851a8a381a041 8 10 (-108188775249351) box17503_6_gram229 box17503_6_gram230
private theorem box17503_6_gram228_checked : box17503_6_gram228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram227_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram228_run box17503_6_gram228_left_eq box17503_6_gram228_right_eq box17503_6_gram229_checked box17503_6_gram230_checked

private def box17503_6_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram227_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_6_gram231_run0 : Option (Grid 11) := box17503_6_gram231_run0Rows.map Grid.ofRows
private theorem box17503_6_gram231_run0_eq : (box17503_6_gram227_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_6_gram231_run0 := by decide +kernel

private theorem box17503_6_gram231_run : box17503_6_gram227_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_6_gram231_run0 :=
  box17503_6_gram231_run0_eq

private def box17503_6_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram231_run0 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram231_left : Option (Grid 11) := box17503_6_gram231_leftRows.map Grid.ofRows
private theorem box17503_6_gram231_left_eq : splitChild? row17503Orientation.signs box17503_6_gram231_run0 0 0 8 10 (-108188775249351) false = box17503_6_gram231_left := by decide +kernel

private def box17503_6_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram231_run0 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram231_right : Option (Grid 11) := box17503_6_gram231_rightRows.map Grid.ofRows
private theorem box17503_6_gram231_right_eq : splitChild? row17503Orientation.signs box17503_6_gram231_run0 0 0 8 10 (-108188775249351) true = box17503_6_gram231_right := by decide +kernel

private def box17503_6_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram231_left.bind (run row17503Orientation.signs 3 0x53a884a1a381))).map Grid.toRows)
private def box17503_6_gram232_run0 : Option (Grid 11) := box17503_6_gram232_run0Rows.map Grid.ofRows
private theorem box17503_6_gram232_run0_eq : (box17503_6_gram231_left.bind (run row17503Orientation.signs 3 0x53a884a1a381)) = box17503_6_gram232_run0 := by decide +kernel

private theorem box17503_6_gram232_run : box17503_6_gram231_left.bind (run row17503Orientation.signs 3 0x53a884a1a381) = box17503_6_gram232_run0 :=
  box17503_6_gram232_run0_eq

private def box17503_6_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram232_run0 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram232_left : Option (Grid 11) := box17503_6_gram232_leftRows.map Grid.ofRows
private theorem box17503_6_gram232_left_eq : splitChild? row17503Orientation.signs box17503_6_gram232_run0 0 0 1 8 (184904952186484) false = box17503_6_gram232_left := by decide +kernel

private def box17503_6_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram232_run0 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram232_right : Option (Grid 11) := box17503_6_gram232_rightRows.map Grid.ofRows
private theorem box17503_6_gram232_right_eq : splitChild? row17503Orientation.signs box17503_6_gram232_run0 0 0 1 8 (184904952186484) true = box17503_6_gram232_right := by decide +kernel

private def box17503_6_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram232_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a981a251215051a850a89184518384a1a0818031))).map Grid.toRows)
private def box17503_6_gram233_run0 : Option (Grid 11) := box17503_6_gram233_run0Rows.map Grid.ofRows
private theorem box17503_6_gram233_run0_eq : (box17503_6_gram232_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a981a251215051a850a89184518384a1a0818031)) = box17503_6_gram233_run0 := by decide +kernel

private def box17503_6_gram233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram233_run0.bind (run row17503Orientation.signs 7 0xa21021a9927697a172a1a981a251))).map Grid.toRows)
private def box17503_6_gram233_run8 : Option (Grid 11) := box17503_6_gram233_run8Rows.map Grid.ofRows
private theorem box17503_6_gram233_run8_eq : (box17503_6_gram233_run0.bind (run row17503Orientation.signs 7 0xa21021a9927697a172a1a981a251)) = box17503_6_gram233_run8 := by decide +kernel

private theorem box17503_6_gram233_run : box17503_6_gram232_left.bind (run row17503Orientation.signs 15 0xa21021a9927697a172a1a981a251215051a850a89184518384a1a0818031) = box17503_6_gram233_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa21021a9927697a172a1a981a251215051a850a89184518384a1a0818031 box17503_6_gram233_run0_eq (box17503_6_gram233_run8_eq)

def box17503_6_gram233 : Tree 11 := .close 15 0xa21021a9927697a172a1a981a251215051a850a89184518384a1a0818031
private theorem box17503_6_gram233_checked : box17503_6_gram233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram232_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram233_run (by decide +kernel)

private def box17503_6_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram232_right.bind (run row17503Orientation.signs 8 0x439292a142a1a25142a021a0321021a94296927697a172a1a251a98051a871a49384908474a174814381904140312150512051a850a8918487a384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_6_gram234_run0 : Option (Grid 11) := box17503_6_gram234_run0Rows.map Grid.ofRows
private theorem box17503_6_gram234_run0_eq : (box17503_6_gram232_right.bind (run row17503Orientation.signs 8 0x439292a142a1a25142a021a0321021a94296927697a172a1a251a98051a871a49384908474a174814381904140312150512051a850a8918487a384a140a1a3814381a0818031)) = box17503_6_gram234_run0 := by decide +kernel

private def box17503_6_gram234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram234_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a25142a021a0321021a94296927697a172a1a251a98051a871a49384908474a174814381904140312150512051a850a8))).map Grid.toRows)
private def box17503_6_gram234_run8 : Option (Grid 11) := box17503_6_gram234_run8Rows.map Grid.ofRows
private theorem box17503_6_gram234_run8_eq : (box17503_6_gram234_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a25142a021a0321021a94296927697a172a1a251a98051a871a49384908474a174814381904140312150512051a850a8)) = box17503_6_gram234_run8 := by decide +kernel

private def box17503_6_gram234_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram234_run8.bind (run row17503Orientation.signs 8 0x439292a142a1a25142a021a0321021a94296927697a172a1a251a98051a871a49384908474a1))).map Grid.toRows)
private def box17503_6_gram234_run16 : Option (Grid 11) := box17503_6_gram234_run16Rows.map Grid.ofRows
private theorem box17503_6_gram234_run16_eq : (box17503_6_gram234_run8.bind (run row17503Orientation.signs 8 0x439292a142a1a25142a021a0321021a94296927697a172a1a251a98051a871a49384908474a1)) = box17503_6_gram234_run16 := by decide +kernel

private def box17503_6_gram234_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram234_run16.bind (run row17503Orientation.signs 8 0x439292a142a1a25142a021a0321021a94296927697a1))).map Grid.toRows)
private def box17503_6_gram234_run24 : Option (Grid 11) := box17503_6_gram234_run24Rows.map Grid.ofRows
private theorem box17503_6_gram234_run24_eq : (box17503_6_gram234_run16.bind (run row17503Orientation.signs 8 0x439292a142a1a25142a021a0321021a94296927697a1)) = box17503_6_gram234_run24 := by decide +kernel

private def box17503_6_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram234_run24.bind (run row17503Orientation.signs 3 0x439292a142a1))).map Grid.toRows)
private def box17503_6_gram234_run32 : Option (Grid 11) := box17503_6_gram234_run32Rows.map Grid.ofRows
private theorem box17503_6_gram234_run32_eq : (box17503_6_gram234_run24.bind (run row17503Orientation.signs 3 0x439292a142a1)) = box17503_6_gram234_run32 := by decide +kernel

private theorem box17503_6_gram234_run : box17503_6_gram232_right.bind (run row17503Orientation.signs 35 0x439292a142a1a25142a021a0321021a94296927697a172a1a251a98051a871a49384908474a174814381904140312150512051a850a8918487a384a140a1a3814381a0818031) = box17503_6_gram234_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x439292a142a1a25142a021a0321021a94296927697a172a1a251a98051a871a49384908474a174814381904140312150512051a850a8918487a384a140a1a3814381a0818031 box17503_6_gram234_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x439292a142a1a25142a021a0321021a94296927697a172a1a251a98051a871a49384908474a174814381904140312150512051a850a8 box17503_6_gram234_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x439292a142a1a25142a021a0321021a94296927697a172a1a251a98051a871a49384908474a1 box17503_6_gram234_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x439292a142a1a25142a021a0321021a94296927697a1 box17503_6_gram234_run24_eq (box17503_6_gram234_run32_eq))))

def box17503_6_gram234 : Tree 11 := .close 35 0x439292a142a1a25142a021a0321021a94296927697a172a1a251a98051a871a49384908474a174814381904140312150512051a850a8918487a384a140a1a3814381a0818031
private theorem box17503_6_gram234_checked : box17503_6_gram234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram232_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram234_run (by decide +kernel)

def box17503_6_gram232 : Tree 11 := .split 3 0x53a884a1a381 1 8 (184904952186484) box17503_6_gram233 box17503_6_gram234
private theorem box17503_6_gram232_checked : box17503_6_gram232.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram231_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram232_run box17503_6_gram232_left_eq box17503_6_gram232_right_eq box17503_6_gram233_checked box17503_6_gram234_checked

private def box17503_6_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram231_right.bind (run row17503Orientation.signs 8 0x934242a19381a251425121305120321021a942989276a28591a297a192a1a2517251a94182a021a09276a28591a2a251725182a021a09276a251725121a0a974a25121a097a474a1a25121a050a85187a08771a4708387a1745187a575a154a1a25151a8518353a8a381a081))).map Grid.toRows)
private def box17503_6_gram235_run0 : Option (Grid 11) := box17503_6_gram235_run0Rows.map Grid.ofRows
private theorem box17503_6_gram235_run0_eq : (box17503_6_gram231_right.bind (run row17503Orientation.signs 8 0x934242a19381a251425121305120321021a942989276a28591a297a192a1a2517251a94182a021a09276a28591a2a251725182a021a09276a251725121a0a974a25121a097a474a1a25121a050a85187a08771a4708387a1745187a575a154a1a25151a8518353a8a381a081)) = box17503_6_gram235_run0 := by decide +kernel

private def box17503_6_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram235_run0.bind (run row17503Orientation.signs 8 0x934242a19381a251425121305120321021a942989276a28591a297a192a1a2517251a94182a021a09276a28591a2a251725182a021a09276a251725121a0a974a25121a097a474a1a25121a050a85187a08771a4708387a1745187a5))).map Grid.toRows)
private def box17503_6_gram235_run8 : Option (Grid 11) := box17503_6_gram235_run8Rows.map Grid.ofRows
private theorem box17503_6_gram235_run8_eq : (box17503_6_gram235_run0.bind (run row17503Orientation.signs 8 0x934242a19381a251425121305120321021a942989276a28591a297a192a1a2517251a94182a021a09276a28591a2a251725182a021a09276a251725121a0a974a25121a097a474a1a25121a050a85187a08771a4708387a1745187a5)) = box17503_6_gram235_run8 := by decide +kernel

private def box17503_6_gram235_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram235_run8.bind (run row17503Orientation.signs 8 0x934242a19381a251425121305120321021a942989276a28591a297a192a1a2517251a94182a021a09276a28591a2a251725182a021a09276a251725121a0a974a25121a097a474a1a25121a0))).map Grid.toRows)
private def box17503_6_gram235_run16 : Option (Grid 11) := box17503_6_gram235_run16Rows.map Grid.ofRows
private theorem box17503_6_gram235_run16_eq : (box17503_6_gram235_run8.bind (run row17503Orientation.signs 8 0x934242a19381a251425121305120321021a942989276a28591a297a192a1a2517251a94182a021a09276a28591a2a251725182a021a09276a251725121a0a974a25121a097a474a1a25121a0)) = box17503_6_gram235_run16 := by decide +kernel

private def box17503_6_gram235_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram235_run16.bind (run row17503Orientation.signs 8 0x934242a19381a251425121305120321021a942989276a28591a297a192a1a2517251a94182a021a09276a28591a2a251725182a021a09276a2517251))).map Grid.toRows)
private def box17503_6_gram235_run24 : Option (Grid 11) := box17503_6_gram235_run24Rows.map Grid.ofRows
private theorem box17503_6_gram235_run24_eq : (box17503_6_gram235_run16.bind (run row17503Orientation.signs 8 0x934242a19381a251425121305120321021a942989276a28591a297a192a1a2517251a94182a021a09276a28591a2a251725182a021a09276a2517251)) = box17503_6_gram235_run24 := by decide +kernel

private def box17503_6_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram235_run24.bind (run row17503Orientation.signs 8 0x934242a19381a251425121305120321021a942989276a28591a297a192a1a2517251a94182a021a09276a285))).map Grid.toRows)
private def box17503_6_gram235_run32 : Option (Grid 11) := box17503_6_gram235_run32Rows.map Grid.ofRows
private theorem box17503_6_gram235_run32_eq : (box17503_6_gram235_run24.bind (run row17503Orientation.signs 8 0x934242a19381a251425121305120321021a942989276a28591a297a192a1a2517251a94182a021a09276a285)) = box17503_6_gram235_run32 := by decide +kernel

private def box17503_6_gram235_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram235_run32.bind (run row17503Orientation.signs 8 0x934242a19381a251425121305120321021a942989276a28591a297a1))).map Grid.toRows)
private def box17503_6_gram235_run40 : Option (Grid 11) := box17503_6_gram235_run40Rows.map Grid.ofRows
private theorem box17503_6_gram235_run40_eq : (box17503_6_gram235_run32.bind (run row17503Orientation.signs 8 0x934242a19381a251425121305120321021a942989276a28591a297a1)) = box17503_6_gram235_run40 := by decide +kernel

private def box17503_6_gram235_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram235_run40.bind (run row17503Orientation.signs 6 0x934242a19381a25142512130))).map Grid.toRows)
private def box17503_6_gram235_run48 : Option (Grid 11) := box17503_6_gram235_run48Rows.map Grid.ofRows
private theorem box17503_6_gram235_run48_eq : (box17503_6_gram235_run40.bind (run row17503Orientation.signs 6 0x934242a19381a25142512130)) = box17503_6_gram235_run48 := by decide +kernel

private theorem box17503_6_gram235_run : box17503_6_gram231_right.bind (run row17503Orientation.signs 54 0x934242a19381a251425121305120321021a942989276a28591a297a192a1a2517251a94182a021a09276a28591a2a251725182a021a09276a251725121a0a974a25121a097a474a1a25121a050a85187a08771a4708387a1745187a575a154a1a25151a8518353a8a381a081) = box17503_6_gram235_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x934242a19381a251425121305120321021a942989276a28591a297a192a1a2517251a94182a021a09276a28591a2a251725182a021a09276a251725121a0a974a25121a097a474a1a25121a050a85187a08771a4708387a1745187a575a154a1a25151a8518353a8a381a081 box17503_6_gram235_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x934242a19381a251425121305120321021a942989276a28591a297a192a1a2517251a94182a021a09276a28591a2a251725182a021a09276a251725121a0a974a25121a097a474a1a25121a050a85187a08771a4708387a1745187a5 box17503_6_gram235_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x934242a19381a251425121305120321021a942989276a28591a297a192a1a2517251a94182a021a09276a28591a2a251725182a021a09276a251725121a0a974a25121a097a474a1a25121a0 box17503_6_gram235_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x934242a19381a251425121305120321021a942989276a28591a297a192a1a2517251a94182a021a09276a28591a2a251725182a021a09276a2517251 box17503_6_gram235_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x934242a19381a251425121305120321021a942989276a28591a297a192a1a2517251a94182a021a09276a285 box17503_6_gram235_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x934242a19381a251425121305120321021a942989276a28591a297a1 box17503_6_gram235_run40_eq (box17503_6_gram235_run48_eq))))))

def box17503_6_gram235 : Tree 11 := .close 54 0x934242a19381a251425121305120321021a942989276a28591a297a192a1a2517251a94182a021a09276a28591a2a251725182a021a09276a251725121a0a974a25121a097a474a1a25121a050a85187a08771a4708387a1745187a575a154a1a25151a8518353a8a381a081
private theorem box17503_6_gram235_checked : box17503_6_gram235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram231_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram235_run (by decide +kernel)

def box17503_6_gram231 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-108188775249351) box17503_6_gram232 box17503_6_gram235
private theorem box17503_6_gram231_checked : box17503_6_gram231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram227_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram231_run box17503_6_gram231_left_eq box17503_6_gram231_right_eq box17503_6_gram232_checked box17503_6_gram235_checked

def box17503_6_gram227 : Tree 11 := .split 5 0x4031438184a184318031 1 10 (57309910024795) box17503_6_gram228 box17503_6_gram231
private theorem box17503_6_gram227_checked : box17503_6_gram227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram225_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram227_run box17503_6_gram227_left_eq box17503_6_gram227_right_eq box17503_6_gram228_checked box17503_6_gram231_checked

def box17503_6_gram225 : Tree 11 := .split 0 0x0 1 8 (172583114980650) box17503_6_gram226 box17503_6_gram227
private theorem box17503_6_gram225_checked : box17503_6_gram225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram201_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram225_run box17503_6_gram225_left_eq box17503_6_gram225_right_eq box17503_6_gram226_checked box17503_6_gram227_checked

def box17503_6_gram201 : Tree 11 := .split 0 0x0 8 10 (-120908491555489) box17503_6_gram202 box17503_6_gram225
theorem box17503_6_gram201_checked : box17503_6_gram201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram200_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram201_run box17503_6_gram201_left_eq box17503_6_gram201_right_eq box17503_6_gram202_checked box17503_6_gram225_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
