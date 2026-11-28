module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box09.Bounds

/-! # Gram checks for row 29512 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_9_gram44_run : box29512_9_gram43_left.bind (run row29512Orientation.signs 0 0x0) = box29512_9_gram43_left :=
  run_from_zero row29512Orientation.signs 0 box29512_9_gram43_left

private def box29512_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram43_left 0 0 4 8 (-92379220116637) false).map Grid.toRows)
private def box29512_9_gram44_left : Option (Grid 12) := box29512_9_gram44_leftRows.map Grid.ofRows
private theorem box29512_9_gram44_left_eq : splitChild? row29512Orientation.signs box29512_9_gram43_left 0 0 4 8 (-92379220116637) false = box29512_9_gram44_left := by decide +kernel

private def box29512_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram43_left 0 0 4 8 (-92379220116637) true).map Grid.toRows)
private def box29512_9_gram44_right : Option (Grid 12) := box29512_9_gram44_rightRows.map Grid.ofRows
private theorem box29512_9_gram44_right_eq : splitChild? row29512Orientation.signs box29512_9_gram43_left 0 0 4 8 (-92379220116637) true = box29512_9_gram44_right := by decide +kernel

private theorem box29512_9_gram45_run : box29512_9_gram44_left.bind (run row29512Orientation.signs 0 0x0) = box29512_9_gram44_left :=
  run_from_zero row29512Orientation.signs 0 box29512_9_gram44_left

private def box29512_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram44_left 0 0 0 8 (140016987361936) false).map Grid.toRows)
private def box29512_9_gram45_left : Option (Grid 12) := box29512_9_gram45_leftRows.map Grid.ofRows
private theorem box29512_9_gram45_left_eq : splitChild? row29512Orientation.signs box29512_9_gram44_left 0 0 0 8 (140016987361936) false = box29512_9_gram45_left := by decide +kernel

private def box29512_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram44_left 0 0 0 8 (140016987361936) true).map Grid.toRows)
private def box29512_9_gram45_right : Option (Grid 12) := box29512_9_gram45_rightRows.map Grid.ofRows
private theorem box29512_9_gram45_right_eq : splitChild? row29512Orientation.signs box29512_9_gram44_left 0 0 0 8 (140016987361936) true = box29512_9_gram45_right := by decide +kernel

private def box29512_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram45_left.bind (run row29512Orientation.signs 7 0xa874a7808740a784874242808720))).map Grid.toRows)
private def box29512_9_gram46_run0 : Option (Grid 12) := box29512_9_gram46_run0Rows.map Grid.ofRows
private theorem box29512_9_gram46_run0_eq : (box29512_9_gram45_left.bind (run row29512Orientation.signs 7 0xa874a7808740a784874242808720)) = box29512_9_gram46_run0 := by decide +kernel

private theorem box29512_9_gram46_run : box29512_9_gram45_left.bind (run row29512Orientation.signs 7 0xa874a7808740a784874242808720) = box29512_9_gram46_run0 :=
  box29512_9_gram46_run0_eq

def box29512_9_gram46 : Tree 12 := .close 7 0xa874a7808740a784874242808720
private theorem box29512_9_gram46_checked : box29512_9_gram46.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram45_left = true :=
  Tree.checkToFrom_close_eq box29512_9_gram46_run (by decide +kernel)

private def box29512_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram45_right.bind (run row29512Orientation.signs 32 0x41a8817661a5a16581a47684a18471846481a651872184a0a1408140618761a581a480a4a184a084a653a041634071406487a187a08760877682a08270826472768087406320a685a784a2848742872142803280834081408130))).map Grid.toRows)
private def box29512_9_gram47_run0 : Option (Grid 12) := box29512_9_gram47_run0Rows.map Grid.ofRows
private theorem box29512_9_gram47_run0_eq : (box29512_9_gram45_right.bind (run row29512Orientation.signs 32 0x41a8817661a5a16581a47684a18471846481a651872184a0a1408140618761a581a480a4a184a084a653a041634071406487a187a08760877682a08270826472768087406320a685a784a2848742872142803280834081408130)) = box29512_9_gram47_run0 := by decide +kernel

private def box29512_9_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram47_run0.bind (run row29512Orientation.signs 13 0x41a8817661a5a16581a47684a18471846481a651872184a0a140))).map Grid.toRows)
private def box29512_9_gram47_run32 : Option (Grid 12) := box29512_9_gram47_run32Rows.map Grid.ofRows
private theorem box29512_9_gram47_run32_eq : (box29512_9_gram47_run0.bind (run row29512Orientation.signs 13 0x41a8817661a5a16581a47684a18471846481a651872184a0a140)) = box29512_9_gram47_run32 := by decide +kernel

private theorem box29512_9_gram47_run : box29512_9_gram45_right.bind (run row29512Orientation.signs 45 0x41a8817661a5a16581a47684a18471846481a651872184a0a1408140618761a581a480a4a184a084a653a041634071406487a187a08760877682a08270826472768087406320a685a784a2848742872142803280834081408130) = box29512_9_gram47_run32 :=
  run_from_eq row29512Orientation.signs 32 13 0x41a8817661a5a16581a47684a18471846481a651872184a0a1408140618761a581a480a4a184a084a653a041634071406487a187a08760877682a08270826472768087406320a685a784a2848742872142803280834081408130 box29512_9_gram47_run0_eq (box29512_9_gram47_run32_eq)

def box29512_9_gram47 : Tree 12 := .close 45 0x41a8817661a5a16581a47684a18471846481a651872184a0a1408140618761a581a480a4a184a084a653a041634071406487a187a08760877682a08270826472768087406320a685a784a2848742872142803280834081408130
private theorem box29512_9_gram47_checked : box29512_9_gram47.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram45_right = true :=
  Tree.checkToFrom_close_eq box29512_9_gram47_run (by decide +kernel)

def box29512_9_gram45 : Tree 12 := .split 0 0x0 0 8 (140016987361936) box29512_9_gram46 box29512_9_gram47
private theorem box29512_9_gram45_checked : box29512_9_gram45.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram44_left = true :=
  Tree.checkToFrom_split_eq box29512_9_gram45_run box29512_9_gram45_left_eq box29512_9_gram45_right_eq box29512_9_gram46_checked box29512_9_gram47_checked

private theorem box29512_9_gram48_run : box29512_9_gram44_right.bind (run row29512Orientation.signs 0 0x0) = box29512_9_gram44_right :=
  run_from_zero row29512Orientation.signs 0 box29512_9_gram44_right

private def box29512_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram44_right 0 0 0 8 (140016987361936) false).map Grid.toRows)
private def box29512_9_gram48_left : Option (Grid 12) := box29512_9_gram48_leftRows.map Grid.ofRows
private theorem box29512_9_gram48_left_eq : splitChild? row29512Orientation.signs box29512_9_gram44_right 0 0 0 8 (140016987361936) false = box29512_9_gram48_left := by decide +kernel

private def box29512_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram44_right 0 0 0 8 (140016987361936) true).map Grid.toRows)
private def box29512_9_gram48_right : Option (Grid 12) := box29512_9_gram48_rightRows.map Grid.ofRows
private theorem box29512_9_gram48_right_eq : splitChild? row29512Orientation.signs box29512_9_gram44_right 0 0 0 8 (140016987361936) true = box29512_9_gram48_right := by decide +kernel

private def box29512_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram48_left.bind (run row29512Orientation.signs 5 0x87408720708487424280))).map Grid.toRows)
private def box29512_9_gram49_run0 : Option (Grid 12) := box29512_9_gram49_run0Rows.map Grid.ofRows
private theorem box29512_9_gram49_run0_eq : (box29512_9_gram48_left.bind (run row29512Orientation.signs 5 0x87408720708487424280)) = box29512_9_gram49_run0 := by decide +kernel

private theorem box29512_9_gram49_run : box29512_9_gram48_left.bind (run row29512Orientation.signs 5 0x87408720708487424280) = box29512_9_gram49_run0 :=
  box29512_9_gram49_run0_eq

def box29512_9_gram49 : Tree 12 := .close 5 0x87408720708487424280
private theorem box29512_9_gram49_checked : box29512_9_gram49.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram48_left = true :=
  Tree.checkToFrom_close_eq box29512_9_gram49_run (by decide +kernel)

private def box29512_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram48_right.bind (run row29512Orientation.signs 32 0x81a77186817661a5a16581a4a6536380a740a3406340a1407140762063106487a187618760877184a0847682a082708264728740a784a28487314280834081408130))).map Grid.toRows)
private def box29512_9_gram50_run0 : Option (Grid 12) := box29512_9_gram50_run0Rows.map Grid.ofRows
private theorem box29512_9_gram50_run0_eq : (box29512_9_gram48_right.bind (run row29512Orientation.signs 32 0x81a77186817661a5a16581a4a6536380a740a3406340a1407140762063106487a187618760877184a0847682a082708264728740a784a28487314280834081408130)) = box29512_9_gram50_run0 := by decide +kernel

private def box29512_9_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram50_run0.bind (run row29512Orientation.signs 1 0x81a7))).map Grid.toRows)
private def box29512_9_gram50_run32 : Option (Grid 12) := box29512_9_gram50_run32Rows.map Grid.ofRows
private theorem box29512_9_gram50_run32_eq : (box29512_9_gram50_run0.bind (run row29512Orientation.signs 1 0x81a7)) = box29512_9_gram50_run32 := by decide +kernel

private theorem box29512_9_gram50_run : box29512_9_gram48_right.bind (run row29512Orientation.signs 33 0x81a77186817661a5a16581a4a6536380a740a3406340a1407140762063106487a187618760877184a0847682a082708264728740a784a28487314280834081408130) = box29512_9_gram50_run32 :=
  run_from_eq row29512Orientation.signs 32 1 0x81a77186817661a5a16581a4a6536380a740a3406340a1407140762063106487a187618760877184a0847682a082708264728740a784a28487314280834081408130 box29512_9_gram50_run0_eq (box29512_9_gram50_run32_eq)

def box29512_9_gram50 : Tree 12 := .close 33 0x81a77186817661a5a16581a4a6536380a740a3406340a1407140762063106487a187618760877184a0847682a082708264728740a784a28487314280834081408130
private theorem box29512_9_gram50_checked : box29512_9_gram50.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram48_right = true :=
  Tree.checkToFrom_close_eq box29512_9_gram50_run (by decide +kernel)

def box29512_9_gram48 : Tree 12 := .split 0 0x0 0 8 (140016987361936) box29512_9_gram49 box29512_9_gram50
private theorem box29512_9_gram48_checked : box29512_9_gram48.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram44_right = true :=
  Tree.checkToFrom_split_eq box29512_9_gram48_run box29512_9_gram48_left_eq box29512_9_gram48_right_eq box29512_9_gram49_checked box29512_9_gram50_checked

def box29512_9_gram44 : Tree 12 := .split 0 0x0 4 8 (-92379220116637) box29512_9_gram45 box29512_9_gram48
theorem box29512_9_gram44_checked : box29512_9_gram44.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram43_left = true :=
  Tree.checkToFrom_split_eq box29512_9_gram44_run box29512_9_gram44_left_eq box29512_9_gram44_right_eq box29512_9_gram45_checked box29512_9_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
