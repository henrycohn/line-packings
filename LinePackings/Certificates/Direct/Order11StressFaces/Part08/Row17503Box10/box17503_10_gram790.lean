module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram762_right.bind (run row17503Orientation.signs 3 0x91a891a451a4))).map Grid.toRows)
private def box17503_10_gram790_run0 : Option (Grid 11) := box17503_10_gram790_run0Rows.map Grid.ofRows
private theorem box17503_10_gram790_run0_eq : (box17503_10_gram762_right.bind (run row17503Orientation.signs 3 0x91a891a451a4)) = box17503_10_gram790_run0 := by decide +kernel

private theorem box17503_10_gram790_run : box17503_10_gram762_right.bind (run row17503Orientation.signs 3 0x91a891a451a4) = box17503_10_gram790_run0 :=
  box17503_10_gram790_run0_eq

private def box17503_10_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram790_run0 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram790_left : Option (Grid 11) := box17503_10_gram790_leftRows.map Grid.ofRows
private theorem box17503_10_gram790_left_eq : splitChild? row17503Orientation.signs box17503_10_gram790_run0 0 0 1 8 (126034387028458) false = box17503_10_gram790_left := by decide +kernel

private def box17503_10_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram790_run0 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram790_right : Option (Grid 11) := box17503_10_gram790_rightRows.map Grid.ofRows
private theorem box17503_10_gram790_right_eq : splitChild? row17503Orientation.signs box17503_10_gram790_run0 0 0 1 8 (126034387028458) true = box17503_10_gram790_right := by decide +kernel

private def box17503_10_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram790_left.bind (run row17503Orientation.signs 3 0x903193818031))).map Grid.toRows)
private def box17503_10_gram791_run0 : Option (Grid 11) := box17503_10_gram791_run0Rows.map Grid.ofRows
private theorem box17503_10_gram791_run0_eq : (box17503_10_gram790_left.bind (run row17503Orientation.signs 3 0x903193818031)) = box17503_10_gram791_run0 := by decide +kernel

private theorem box17503_10_gram791_run : box17503_10_gram790_left.bind (run row17503Orientation.signs 3 0x903193818031) = box17503_10_gram791_run0 :=
  box17503_10_gram791_run0_eq

private def box17503_10_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram791_run0 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram791_left : Option (Grid 11) := box17503_10_gram791_leftRows.map Grid.ofRows
private theorem box17503_10_gram791_left_eq : splitChild? row17503Orientation.signs box17503_10_gram791_run0 0 0 1 10 (136319630653016) false = box17503_10_gram791_left := by decide +kernel

private def box17503_10_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram791_run0 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram791_right : Option (Grid 11) := box17503_10_gram791_rightRows.map Grid.ofRows
private theorem box17503_10_gram791_right_eq : splitChild? row17503Orientation.signs box17503_10_gram791_run0 0 0 1 10 (136319630653016) true = box17503_10_gram791_right := by decide +kernel

private def box17503_10_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram791_left.bind (run row17503Orientation.signs 4 0xa041408184a1a981))).map Grid.toRows)
private def box17503_10_gram792_run0 : Option (Grid 11) := box17503_10_gram792_run0Rows.map Grid.ofRows
private theorem box17503_10_gram792_run0_eq : (box17503_10_gram791_left.bind (run row17503Orientation.signs 4 0xa041408184a1a981)) = box17503_10_gram792_run0 := by decide +kernel

private theorem box17503_10_gram792_run : box17503_10_gram791_left.bind (run row17503Orientation.signs 4 0xa041408184a1a981) = box17503_10_gram792_run0 :=
  box17503_10_gram792_run0_eq

private def box17503_10_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram792_run0 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram792_left : Option (Grid 11) := box17503_10_gram792_leftRows.map Grid.ofRows
private theorem box17503_10_gram792_left_eq : splitChild? row17503Orientation.signs box17503_10_gram792_run0 0 0 8 10 (-136319630653018) false = box17503_10_gram792_left := by decide +kernel

private def box17503_10_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram792_run0 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram792_right : Option (Grid 11) := box17503_10_gram792_rightRows.map Grid.ofRows
private theorem box17503_10_gram792_right_eq : splitChild? row17503Orientation.signs box17503_10_gram792_run0 0 0 8 10 (-136319630653018) true = box17503_10_gram792_right := by decide +kernel

private def box17503_10_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram792_left.bind (run row17503Orientation.signs 3 0x91a882a5a285))).map Grid.toRows)
private def box17503_10_gram793_run0 : Option (Grid 11) := box17503_10_gram793_run0Rows.map Grid.ofRows
private theorem box17503_10_gram793_run0_eq : (box17503_10_gram792_left.bind (run row17503Orientation.signs 3 0x91a882a5a285)) = box17503_10_gram793_run0 := by decide +kernel

private theorem box17503_10_gram793_run : box17503_10_gram792_left.bind (run row17503Orientation.signs 3 0x91a882a5a285) = box17503_10_gram793_run0 :=
  box17503_10_gram793_run0_eq

private def box17503_10_gram793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram793_run0 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram793_left : Option (Grid 11) := box17503_10_gram793_leftRows.map Grid.ofRows
private theorem box17503_10_gram793_left_eq : splitChild? row17503Orientation.signs box17503_10_gram793_run0 0 0 1 8 (113882409923818) false = box17503_10_gram793_left := by decide +kernel

private def box17503_10_gram793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram793_run0 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram793_right : Option (Grid 11) := box17503_10_gram793_rightRows.map Grid.ofRows
private theorem box17503_10_gram793_right_eq : splitChild? row17503Orientation.signs box17503_10_gram793_run0 0 0 1 8 (113882409923818) true = box17503_10_gram793_right := by decide +kernel

private def box17503_10_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram793_left.bind (run row17503Orientation.signs 8 0xa092905292a1a94191802180a920a285a082905292a1a25182a0a9809580218051a850a8a08190818031))).map Grid.toRows)
private def box17503_10_gram794_run0 : Option (Grid 11) := box17503_10_gram794_run0Rows.map Grid.ofRows
private theorem box17503_10_gram794_run0_eq : (box17503_10_gram793_left.bind (run row17503Orientation.signs 8 0xa092905292a1a94191802180a920a285a082905292a1a25182a0a9809580218051a850a8a08190818031)) = box17503_10_gram794_run0 := by decide +kernel

private def box17503_10_gram794_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram794_run0.bind (run row17503Orientation.signs 8 0xa092905292a1a94191802180a920a285a082905292a1a25182a0))).map Grid.toRows)
private def box17503_10_gram794_run8 : Option (Grid 11) := box17503_10_gram794_run8Rows.map Grid.ofRows
private theorem box17503_10_gram794_run8_eq : (box17503_10_gram794_run0.bind (run row17503Orientation.signs 8 0xa092905292a1a94191802180a920a285a082905292a1a25182a0)) = box17503_10_gram794_run8 := by decide +kernel

private def box17503_10_gram794_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram794_run8.bind (run row17503Orientation.signs 5 0xa092905292a1a9419180))).map Grid.toRows)
private def box17503_10_gram794_run16 : Option (Grid 11) := box17503_10_gram794_run16Rows.map Grid.ofRows
private theorem box17503_10_gram794_run16_eq : (box17503_10_gram794_run8.bind (run row17503Orientation.signs 5 0xa092905292a1a9419180)) = box17503_10_gram794_run16 := by decide +kernel

private theorem box17503_10_gram794_run : box17503_10_gram793_left.bind (run row17503Orientation.signs 21 0xa092905292a1a94191802180a920a285a082905292a1a25182a0a9809580218051a850a8a08190818031) = box17503_10_gram794_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa092905292a1a94191802180a920a285a082905292a1a25182a0a9809580218051a850a8a08190818031 box17503_10_gram794_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa092905292a1a94191802180a920a285a082905292a1a25182a0 box17503_10_gram794_run8_eq (box17503_10_gram794_run16_eq))

def box17503_10_gram794 : Tree 11 := .close 21 0xa092905292a1a94191802180a920a285a082905292a1a25182a0a9809580218051a850a8a08190818031
private theorem box17503_10_gram794_checked : box17503_10_gram794.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram793_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram794_run (by decide +kernel)

private def box17503_10_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram793_right.bind (run row17503Orientation.signs 8 0x82102176619491a2615272a16480218051a85198a2856052408182a021a0a980958050a8718387a184a1a08190818031))).map Grid.toRows)
private def box17503_10_gram795_run0 : Option (Grid 11) := box17503_10_gram795_run0Rows.map Grid.ofRows
private theorem box17503_10_gram795_run0_eq : (box17503_10_gram793_right.bind (run row17503Orientation.signs 8 0x82102176619491a2615272a16480218051a85198a2856052408182a021a0a980958050a8718387a184a1a08190818031)) = box17503_10_gram795_run0 := by decide +kernel

private def box17503_10_gram795_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram795_run0.bind (run row17503Orientation.signs 8 0x82102176619491a2615272a16480218051a85198a2856052408182a021a0a980))).map Grid.toRows)
private def box17503_10_gram795_run8 : Option (Grid 11) := box17503_10_gram795_run8Rows.map Grid.ofRows
private theorem box17503_10_gram795_run8_eq : (box17503_10_gram795_run0.bind (run row17503Orientation.signs 8 0x82102176619491a2615272a16480218051a85198a2856052408182a021a0a980)) = box17503_10_gram795_run8 := by decide +kernel

private def box17503_10_gram795_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram795_run8.bind (run row17503Orientation.signs 8 0x82102176619491a2615272a164802180))).map Grid.toRows)
private def box17503_10_gram795_run16 : Option (Grid 11) := box17503_10_gram795_run16Rows.map Grid.ofRows
private theorem box17503_10_gram795_run16_eq : (box17503_10_gram795_run8.bind (run row17503Orientation.signs 8 0x82102176619491a2615272a164802180)) = box17503_10_gram795_run16 := by decide +kernel

private theorem box17503_10_gram795_run : box17503_10_gram793_right.bind (run row17503Orientation.signs 24 0x82102176619491a2615272a16480218051a85198a2856052408182a021a0a980958050a8718387a184a1a08190818031) = box17503_10_gram795_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x82102176619491a2615272a16480218051a85198a2856052408182a021a0a980958050a8718387a184a1a08190818031 box17503_10_gram795_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x82102176619491a2615272a16480218051a85198a2856052408182a021a0a980 box17503_10_gram795_run8_eq (box17503_10_gram795_run16_eq))

def box17503_10_gram795 : Tree 11 := .close 24 0x82102176619491a2615272a16480218051a85198a2856052408182a021a0a980958050a8718387a184a1a08190818031
private theorem box17503_10_gram795_checked : box17503_10_gram795.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram793_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram795_run (by decide +kernel)

def box17503_10_gram793 : Tree 11 := .split 3 0x91a882a5a285 1 8 (113882409923818) box17503_10_gram794 box17503_10_gram795
private theorem box17503_10_gram793_checked : box17503_10_gram793.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram792_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram793_run box17503_10_gram793_left_eq box17503_10_gram793_right_eq box17503_10_gram794_checked box17503_10_gram795_checked

private def box17503_10_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram792_right.bind (run row17503Orientation.signs 7 0x54a1a25153a851a884a190a1a081))).map Grid.toRows)
private def box17503_10_gram796_run0 : Option (Grid 11) := box17503_10_gram796_run0Rows.map Grid.ofRows
private theorem box17503_10_gram796_run0_eq : (box17503_10_gram792_right.bind (run row17503Orientation.signs 7 0x54a1a25153a851a884a190a1a081)) = box17503_10_gram796_run0 := by decide +kernel

private theorem box17503_10_gram796_run : box17503_10_gram792_right.bind (run row17503Orientation.signs 7 0x54a1a25153a851a884a190a1a081) = box17503_10_gram796_run0 :=
  box17503_10_gram796_run0_eq

private def box17503_10_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram796_run0 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram796_left : Option (Grid 11) := box17503_10_gram796_leftRows.map Grid.ofRows
private theorem box17503_10_gram796_left_eq : splitChild? row17503Orientation.signs box17503_10_gram796_run0 0 0 1 8 (113882409923818) false = box17503_10_gram796_left := by decide +kernel

private def box17503_10_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram796_run0 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram796_right : Option (Grid 11) := box17503_10_gram796_rightRows.map Grid.ofRows
private theorem box17503_10_gram796_right_eq : splitChild? row17503Orientation.signs box17503_10_gram796_run0 0 0 1 8 (113882409923818) true = box17503_10_gram796_right := by decide +kernel

private def box17503_10_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram796_left.bind (run row17503Orientation.signs 8 0xa92191802180a940a920821021a9a2859184a082905292a1a25184a082a0a98095802180215051a850a8918484a1a081908140818031))).map Grid.toRows)
private def box17503_10_gram797_run0 : Option (Grid 11) := box17503_10_gram797_run0Rows.map Grid.ofRows
private theorem box17503_10_gram797_run0_eq : (box17503_10_gram796_left.bind (run row17503Orientation.signs 8 0xa92191802180a940a920821021a9a2859184a082905292a1a25184a082a0a98095802180215051a850a8918484a1a081908140818031)) = box17503_10_gram797_run0 := by decide +kernel

private def box17503_10_gram797_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram797_run0.bind (run row17503Orientation.signs 8 0xa92191802180a940a920821021a9a2859184a082905292a1a25184a082a0a980958021802150))).map Grid.toRows)
private def box17503_10_gram797_run8 : Option (Grid 11) := box17503_10_gram797_run8Rows.map Grid.ofRows
private theorem box17503_10_gram797_run8_eq : (box17503_10_gram797_run0.bind (run row17503Orientation.signs 8 0xa92191802180a940a920821021a9a2859184a082905292a1a25184a082a0a980958021802150)) = box17503_10_gram797_run8 := by decide +kernel

private def box17503_10_gram797_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram797_run8.bind (run row17503Orientation.signs 8 0xa92191802180a940a920821021a9a2859184a0829052))).map Grid.toRows)
private def box17503_10_gram797_run16 : Option (Grid 11) := box17503_10_gram797_run16Rows.map Grid.ofRows
private theorem box17503_10_gram797_run16_eq : (box17503_10_gram797_run8.bind (run row17503Orientation.signs 8 0xa92191802180a940a920821021a9a2859184a0829052)) = box17503_10_gram797_run16 := by decide +kernel

private def box17503_10_gram797_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram797_run16.bind (run row17503Orientation.signs 3 0xa92191802180))).map Grid.toRows)
private def box17503_10_gram797_run24 : Option (Grid 11) := box17503_10_gram797_run24Rows.map Grid.ofRows
private theorem box17503_10_gram797_run24_eq : (box17503_10_gram797_run16.bind (run row17503Orientation.signs 3 0xa92191802180)) = box17503_10_gram797_run24 := by decide +kernel

private theorem box17503_10_gram797_run : box17503_10_gram796_left.bind (run row17503Orientation.signs 27 0xa92191802180a940a920821021a9a2859184a082905292a1a25184a082a0a98095802180215051a850a8918484a1a081908140818031) = box17503_10_gram797_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa92191802180a940a920821021a9a2859184a082905292a1a25184a082a0a98095802180215051a850a8918484a1a081908140818031 box17503_10_gram797_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa92191802180a940a920821021a9a2859184a082905292a1a25184a082a0a980958021802150 box17503_10_gram797_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa92191802180a940a920821021a9a2859184a0829052 box17503_10_gram797_run16_eq (box17503_10_gram797_run24_eq)))

def box17503_10_gram797 : Tree 11 := .close 27 0xa92191802180a940a920821021a9a2859184a082905292a1a25184a082a0a98095802180215051a850a8918484a1a081908140818031
private theorem box17503_10_gram797_checked : box17503_10_gram797.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram796_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram797_run (by decide +kernel)

private def box17503_10_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram796_right.bind (run row17503Orientation.signs 8 0x109891a490a2905292a1a920a285905292a1a25182a0a9802180215091a851a850a895434381a08190818031))).map Grid.toRows)
private def box17503_10_gram798_run0 : Option (Grid 11) := box17503_10_gram798_run0Rows.map Grid.ofRows
private theorem box17503_10_gram798_run0_eq : (box17503_10_gram796_right.bind (run row17503Orientation.signs 8 0x109891a490a2905292a1a920a285905292a1a25182a0a9802180215091a851a850a895434381a08190818031)) = box17503_10_gram798_run0 := by decide +kernel

private def box17503_10_gram798_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram798_run0.bind (run row17503Orientation.signs 8 0x109891a490a2905292a1a920a285905292a1a25182a0a98021802150))).map Grid.toRows)
private def box17503_10_gram798_run8 : Option (Grid 11) := box17503_10_gram798_run8Rows.map Grid.ofRows
private theorem box17503_10_gram798_run8_eq : (box17503_10_gram798_run0.bind (run row17503Orientation.signs 8 0x109891a490a2905292a1a920a285905292a1a25182a0a98021802150)) = box17503_10_gram798_run8 := by decide +kernel

private def box17503_10_gram798_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram798_run8.bind (run row17503Orientation.signs 6 0x109891a490a2905292a1a920))).map Grid.toRows)
private def box17503_10_gram798_run16 : Option (Grid 11) := box17503_10_gram798_run16Rows.map Grid.ofRows
private theorem box17503_10_gram798_run16_eq : (box17503_10_gram798_run8.bind (run row17503Orientation.signs 6 0x109891a490a2905292a1a920)) = box17503_10_gram798_run16 := by decide +kernel

private theorem box17503_10_gram798_run : box17503_10_gram796_right.bind (run row17503Orientation.signs 22 0x109891a490a2905292a1a920a285905292a1a25182a0a9802180215091a851a850a895434381a08190818031) = box17503_10_gram798_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x109891a490a2905292a1a920a285905292a1a25182a0a9802180215091a851a850a895434381a08190818031 box17503_10_gram798_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x109891a490a2905292a1a920a285905292a1a25182a0a98021802150 box17503_10_gram798_run8_eq (box17503_10_gram798_run16_eq))

def box17503_10_gram798 : Tree 11 := .close 22 0x109891a490a2905292a1a920a285905292a1a25182a0a9802180215091a851a850a895434381a08190818031
private theorem box17503_10_gram798_checked : box17503_10_gram798.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram796_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram798_run (by decide +kernel)

def box17503_10_gram796 : Tree 11 := .split 7 0x54a1a25153a851a884a190a1a081 1 8 (113882409923818) box17503_10_gram797 box17503_10_gram798
private theorem box17503_10_gram796_checked : box17503_10_gram796.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram792_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram796_run box17503_10_gram796_left_eq box17503_10_gram796_right_eq box17503_10_gram797_checked box17503_10_gram798_checked

def box17503_10_gram792 : Tree 11 := .split 4 0xa041408184a1a981 8 10 (-136319630653018) box17503_10_gram793 box17503_10_gram796
private theorem box17503_10_gram792_checked : box17503_10_gram792.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram791_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram792_run box17503_10_gram792_left_eq box17503_10_gram792_right_eq box17503_10_gram793_checked box17503_10_gram796_checked

private def box17503_10_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram791_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_10_gram799_run0 : Option (Grid 11) := box17503_10_gram799_run0Rows.map Grid.ofRows
private theorem box17503_10_gram799_run0_eq : (box17503_10_gram791_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_10_gram799_run0 := by decide +kernel

private theorem box17503_10_gram799_run : box17503_10_gram791_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_10_gram799_run0 :=
  box17503_10_gram799_run0_eq

private def box17503_10_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram799_run0 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram799_left : Option (Grid 11) := box17503_10_gram799_leftRows.map Grid.ofRows
private theorem box17503_10_gram799_left_eq : splitChild? row17503Orientation.signs box17503_10_gram799_run0 0 0 8 10 (-136319630653018) false = box17503_10_gram799_left := by decide +kernel

private def box17503_10_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram799_run0 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram799_right : Option (Grid 11) := box17503_10_gram799_rightRows.map Grid.ofRows
private theorem box17503_10_gram799_right_eq : splitChild? row17503Orientation.signs box17503_10_gram799_run0 0 0 8 10 (-136319630653018) true = box17503_10_gram799_right := by decide +kernel

private def box17503_10_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram799_left.bind (run row17503Orientation.signs 4 0x53a891a882a5a381))).map Grid.toRows)
private def box17503_10_gram800_run0 : Option (Grid 11) := box17503_10_gram800_run0Rows.map Grid.ofRows
private theorem box17503_10_gram800_run0_eq : (box17503_10_gram799_left.bind (run row17503Orientation.signs 4 0x53a891a882a5a381)) = box17503_10_gram800_run0 := by decide +kernel

private theorem box17503_10_gram800_run : box17503_10_gram799_left.bind (run row17503Orientation.signs 4 0x53a891a882a5a381) = box17503_10_gram800_run0 :=
  box17503_10_gram800_run0_eq

private def box17503_10_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram800_run0 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram800_left : Option (Grid 11) := box17503_10_gram800_leftRows.map Grid.ofRows
private theorem box17503_10_gram800_left_eq : splitChild? row17503Orientation.signs box17503_10_gram800_run0 0 0 1 8 (113882409923818) false = box17503_10_gram800_left := by decide +kernel

private def box17503_10_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram800_run0 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram800_right : Option (Grid 11) := box17503_10_gram800_rightRows.map Grid.ofRows
private theorem box17503_10_gram800_right_eq : splitChild? row17503Orientation.signs box17503_10_gram800_run0 0 0 1 8 (113882409923818) true = box17503_10_gram800_right := by decide +kernel

private def box17503_10_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram800_left.bind (run row17503Orientation.signs 8 0x321032a92176a285619491a2615272a19381a94182a0648091802180a285869265929052605292a1a0814081a2518231a9802180321051a850a85198a09895a3718387a184a1a981a381a081908180312180))).map Grid.toRows)
private def box17503_10_gram801_run0 : Option (Grid 11) := box17503_10_gram801_run0Rows.map Grid.ofRows
private theorem box17503_10_gram801_run0_eq : (box17503_10_gram800_left.bind (run row17503Orientation.signs 8 0x321032a92176a285619491a2615272a19381a94182a0648091802180a285869265929052605292a1a0814081a2518231a9802180321051a850a85198a09895a3718387a184a1a981a381a081908180312180)) = box17503_10_gram801_run0 := by decide +kernel

private def box17503_10_gram801_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram801_run0.bind (run row17503Orientation.signs 8 0x321032a92176a285619491a2615272a19381a94182a0648091802180a285869265929052605292a1a0814081a2518231a9802180321051a850a85198a09895a37183))).map Grid.toRows)
private def box17503_10_gram801_run8 : Option (Grid 11) := box17503_10_gram801_run8Rows.map Grid.ofRows
private theorem box17503_10_gram801_run8_eq : (box17503_10_gram801_run0.bind (run row17503Orientation.signs 8 0x321032a92176a285619491a2615272a19381a94182a0648091802180a285869265929052605292a1a0814081a2518231a9802180321051a850a85198a09895a37183)) = box17503_10_gram801_run8 := by decide +kernel

private def box17503_10_gram801_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram801_run8.bind (run row17503Orientation.signs 8 0x321032a92176a285619491a2615272a19381a94182a0648091802180a285869265929052605292a1a0814081a2518231a980))).map Grid.toRows)
private def box17503_10_gram801_run16 : Option (Grid 11) := box17503_10_gram801_run16Rows.map Grid.ofRows
private theorem box17503_10_gram801_run16_eq : (box17503_10_gram801_run8.bind (run row17503Orientation.signs 8 0x321032a92176a285619491a2615272a19381a94182a0648091802180a285869265929052605292a1a0814081a2518231a980)) = box17503_10_gram801_run16 := by decide +kernel

private def box17503_10_gram801_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram801_run16.bind (run row17503Orientation.signs 8 0x321032a92176a285619491a2615272a19381a94182a0648091802180a28586926592))).map Grid.toRows)
private def box17503_10_gram801_run24 : Option (Grid 11) := box17503_10_gram801_run24Rows.map Grid.ofRows
private theorem box17503_10_gram801_run24_eq : (box17503_10_gram801_run16.bind (run row17503Orientation.signs 8 0x321032a92176a285619491a2615272a19381a94182a0648091802180a28586926592)) = box17503_10_gram801_run24 := by decide +kernel

private def box17503_10_gram801_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram801_run24.bind (run row17503Orientation.signs 8 0x321032a92176a285619491a2615272a19381))).map Grid.toRows)
private def box17503_10_gram801_run32 : Option (Grid 11) := box17503_10_gram801_run32Rows.map Grid.ofRows
private theorem box17503_10_gram801_run32_eq : (box17503_10_gram801_run24.bind (run row17503Orientation.signs 8 0x321032a92176a285619491a2615272a19381)) = box17503_10_gram801_run32 := by decide +kernel

private def box17503_10_gram801_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram801_run32.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_10_gram801_run40 : Option (Grid 11) := box17503_10_gram801_run40Rows.map Grid.ofRows
private theorem box17503_10_gram801_run40_eq : (box17503_10_gram801_run32.bind (run row17503Orientation.signs 1 0x3210)) = box17503_10_gram801_run40 := by decide +kernel

private theorem box17503_10_gram801_run : box17503_10_gram800_left.bind (run row17503Orientation.signs 41 0x321032a92176a285619491a2615272a19381a94182a0648091802180a285869265929052605292a1a0814081a2518231a9802180321051a850a85198a09895a3718387a184a1a981a381a081908180312180) = box17503_10_gram801_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x321032a92176a285619491a2615272a19381a94182a0648091802180a285869265929052605292a1a0814081a2518231a9802180321051a850a85198a09895a3718387a184a1a981a381a081908180312180 box17503_10_gram801_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x321032a92176a285619491a2615272a19381a94182a0648091802180a285869265929052605292a1a0814081a2518231a9802180321051a850a85198a09895a37183 box17503_10_gram801_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a92176a285619491a2615272a19381a94182a0648091802180a285869265929052605292a1a0814081a2518231a980 box17503_10_gram801_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a92176a285619491a2615272a19381a94182a0648091802180a28586926592 box17503_10_gram801_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a92176a285619491a2615272a19381 box17503_10_gram801_run32_eq (box17503_10_gram801_run40_eq)))))

def box17503_10_gram801 : Tree 11 := .close 41 0x321032a92176a285619491a2615272a19381a94182a0648091802180a285869265929052605292a1a0814081a2518231a9802180321051a850a85198a09895a3718387a184a1a981a381a081908180312180
private theorem box17503_10_gram801_checked : box17503_10_gram801.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram800_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram801_run (by decide +kernel)

private def box17503_10_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram800_right.bind (run row17503Orientation.signs 8 0x90767092609297629052605292a16571a2717261a2517251612072966194605297a175a192a12180215064a975a891a851a870a850a85198a09895a3718387a1a981a3819381a081908170818031))).map Grid.toRows)
private def box17503_10_gram802_run0 : Option (Grid 11) := box17503_10_gram802_run0Rows.map Grid.ofRows
private theorem box17503_10_gram802_run0_eq : (box17503_10_gram800_right.bind (run row17503Orientation.signs 8 0x90767092609297629052605292a16571a2717261a2517251612072966194605297a175a192a12180215064a975a891a851a870a850a85198a09895a3718387a1a981a3819381a081908170818031)) = box17503_10_gram802_run0 := by decide +kernel

private def box17503_10_gram802_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram802_run0.bind (run row17503Orientation.signs 8 0x90767092609297629052605292a16571a2717261a2517251612072966194605297a175a192a12180215064a975a891a851a870a850a85198a09895a37183))).map Grid.toRows)
private def box17503_10_gram802_run8 : Option (Grid 11) := box17503_10_gram802_run8Rows.map Grid.ofRows
private theorem box17503_10_gram802_run8_eq : (box17503_10_gram802_run0.bind (run row17503Orientation.signs 8 0x90767092609297629052605292a16571a2717261a2517251612072966194605297a175a192a12180215064a975a891a851a870a850a85198a09895a37183)) = box17503_10_gram802_run8 := by decide +kernel

private def box17503_10_gram802_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram802_run8.bind (run row17503Orientation.signs 8 0x90767092609297629052605292a16571a2717261a2517251612072966194605297a175a192a12180215064a975a8))).map Grid.toRows)
private def box17503_10_gram802_run16 : Option (Grid 11) := box17503_10_gram802_run16Rows.map Grid.ofRows
private theorem box17503_10_gram802_run16_eq : (box17503_10_gram802_run8.bind (run row17503Orientation.signs 8 0x90767092609297629052605292a16571a2717261a2517251612072966194605297a175a192a12180215064a975a8)) = box17503_10_gram802_run16 := by decide +kernel

private def box17503_10_gram802_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram802_run16.bind (run row17503Orientation.signs 8 0x90767092609297629052605292a16571a2717261a2517251612072966194))).map Grid.toRows)
private def box17503_10_gram802_run24 : Option (Grid 11) := box17503_10_gram802_run24Rows.map Grid.ofRows
private theorem box17503_10_gram802_run24_eq : (box17503_10_gram802_run16.bind (run row17503Orientation.signs 8 0x90767092609297629052605292a16571a2717261a2517251612072966194)) = box17503_10_gram802_run24 := by decide +kernel

private def box17503_10_gram802_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram802_run24.bind (run row17503Orientation.signs 7 0x90767092609297629052605292a1))).map Grid.toRows)
private def box17503_10_gram802_run32 : Option (Grid 11) := box17503_10_gram802_run32Rows.map Grid.ofRows
private theorem box17503_10_gram802_run32_eq : (box17503_10_gram802_run24.bind (run row17503Orientation.signs 7 0x90767092609297629052605292a1)) = box17503_10_gram802_run32 := by decide +kernel

private theorem box17503_10_gram802_run : box17503_10_gram800_right.bind (run row17503Orientation.signs 39 0x90767092609297629052605292a16571a2717261a2517251612072966194605297a175a192a12180215064a975a891a851a870a850a85198a09895a3718387a1a981a3819381a081908170818031) = box17503_10_gram802_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x90767092609297629052605292a16571a2717261a2517251612072966194605297a175a192a12180215064a975a891a851a870a850a85198a09895a3718387a1a981a3819381a081908170818031 box17503_10_gram802_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x90767092609297629052605292a16571a2717261a2517251612072966194605297a175a192a12180215064a975a891a851a870a850a85198a09895a37183 box17503_10_gram802_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x90767092609297629052605292a16571a2717261a2517251612072966194605297a175a192a12180215064a975a8 box17503_10_gram802_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x90767092609297629052605292a16571a2717261a2517251612072966194 box17503_10_gram802_run24_eq (box17503_10_gram802_run32_eq))))

def box17503_10_gram802 : Tree 11 := .close 39 0x90767092609297629052605292a16571a2717261a2517251612072966194605297a175a192a12180215064a975a891a851a870a850a85198a09895a3718387a1a981a3819381a081908170818031
private theorem box17503_10_gram802_checked : box17503_10_gram802.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram800_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram802_run (by decide +kernel)

def box17503_10_gram800 : Tree 11 := .split 4 0x53a891a882a5a381 1 8 (113882409923818) box17503_10_gram801 box17503_10_gram802
private theorem box17503_10_gram800_checked : box17503_10_gram800.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram799_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram800_run box17503_10_gram800_left_eq box17503_10_gram800_right_eq box17503_10_gram801_checked box17503_10_gram802_checked

private def box17503_10_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram799_right.bind (run row17503Orientation.signs 6 0xa041408153a891a884a1a381))).map Grid.toRows)
private def box17503_10_gram803_run0 : Option (Grid 11) := box17503_10_gram803_run0Rows.map Grid.ofRows
private theorem box17503_10_gram803_run0_eq : (box17503_10_gram799_right.bind (run row17503Orientation.signs 6 0xa041408153a891a884a1a381)) = box17503_10_gram803_run0 := by decide +kernel

private theorem box17503_10_gram803_run : box17503_10_gram799_right.bind (run row17503Orientation.signs 6 0xa041408153a891a884a1a381) = box17503_10_gram803_run0 :=
  box17503_10_gram803_run0_eq

private def box17503_10_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram803_run0 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram803_left : Option (Grid 11) := box17503_10_gram803_leftRows.map Grid.ofRows
private theorem box17503_10_gram803_left_eq : splitChild? row17503Orientation.signs box17503_10_gram803_run0 0 0 1 8 (113882409923818) false = box17503_10_gram803_left := by decide +kernel

private def box17503_10_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram803_run0 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram803_right : Option (Grid 11) := box17503_10_gram803_rightRows.map Grid.ofRows
private theorem box17503_10_gram803_right_eq : splitChild? row17503Orientation.signs box17503_10_gram803_run0 0 0 1 8 (113882409923818) true = box17503_10_gram803_right := by decide +kernel

private def box17503_10_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram803_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a920a285905292a1a25182a0a98095802180215051a850a8a08190818031))).map Grid.toRows)
private def box17503_10_gram804_run0 : Option (Grid 11) := box17503_10_gram804_run0Rows.map Grid.ofRows
private theorem box17503_10_gram804_run0_eq : (box17503_10_gram803_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a920a285905292a1a25182a0a98095802180215051a850a8a08190818031)) = box17503_10_gram804_run0 := by decide +kernel

private def box17503_10_gram804_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram804_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a920a285905292a1a25182a0a980))).map Grid.toRows)
private def box17503_10_gram804_run8 : Option (Grid 11) := box17503_10_gram804_run8Rows.map Grid.ofRows
private theorem box17503_10_gram804_run8_eq : (box17503_10_gram804_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a920a285905292a1a25182a0a980)) = box17503_10_gram804_run8 := by decide +kernel

private def box17503_10_gram804_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram804_run8.bind (run row17503Orientation.signs 3 0x90a2a0929052))).map Grid.toRows)
private def box17503_10_gram804_run16 : Option (Grid 11) := box17503_10_gram804_run16Rows.map Grid.ofRows
private theorem box17503_10_gram804_run16_eq : (box17503_10_gram804_run8.bind (run row17503Orientation.signs 3 0x90a2a0929052)) = box17503_10_gram804_run16 := by decide +kernel

private theorem box17503_10_gram804_run : box17503_10_gram803_left.bind (run row17503Orientation.signs 19 0x90a2a092905292a1a920a285905292a1a25182a0a98095802180215051a850a8a08190818031) = box17503_10_gram804_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x90a2a092905292a1a920a285905292a1a25182a0a98095802180215051a850a8a08190818031 box17503_10_gram804_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x90a2a092905292a1a920a285905292a1a25182a0a980 box17503_10_gram804_run8_eq (box17503_10_gram804_run16_eq))

def box17503_10_gram804 : Tree 11 := .close 19 0x90a2a092905292a1a920a285905292a1a25182a0a98095802180215051a850a8a08190818031
private theorem box17503_10_gram804_checked : box17503_10_gram804.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram803_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram804_run (by decide +kernel)

private def box17503_10_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram803_right.bind (run row17503Orientation.signs 8 0xa291a2717261a9419180218082404296a2856194905292a182a06480428021806120a285605242a182a042a02180215091a851a850a8519895a3718387a184a1a981a3819381a08140818031))).map Grid.toRows)
private def box17503_10_gram805_run0 : Option (Grid 11) := box17503_10_gram805_run0Rows.map Grid.ofRows
private theorem box17503_10_gram805_run0_eq : (box17503_10_gram803_right.bind (run row17503Orientation.signs 8 0xa291a2717261a9419180218082404296a2856194905292a182a06480428021806120a285605242a182a042a02180215091a851a850a8519895a3718387a184a1a981a3819381a08140818031)) = box17503_10_gram805_run0 := by decide +kernel

private def box17503_10_gram805_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram805_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a9419180218082404296a2856194905292a182a06480428021806120a285605242a182a042a02180215091a851a850a8519895a37183))).map Grid.toRows)
private def box17503_10_gram805_run8 : Option (Grid 11) := box17503_10_gram805_run8Rows.map Grid.ofRows
private theorem box17503_10_gram805_run8_eq : (box17503_10_gram805_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a9419180218082404296a2856194905292a182a06480428021806120a285605242a182a042a02180215091a851a850a8519895a37183)) = box17503_10_gram805_run8 := by decide +kernel

private def box17503_10_gram805_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram805_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a9419180218082404296a2856194905292a182a06480428021806120a285605242a182a042a0))).map Grid.toRows)
private def box17503_10_gram805_run16 : Option (Grid 11) := box17503_10_gram805_run16Rows.map Grid.ofRows
private theorem box17503_10_gram805_run16_eq : (box17503_10_gram805_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a9419180218082404296a2856194905292a182a06480428021806120a285605242a182a042a0)) = box17503_10_gram805_run16 := by decide +kernel

private def box17503_10_gram805_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram805_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a9419180218082404296a2856194905292a182a06480))).map Grid.toRows)
private def box17503_10_gram805_run24 : Option (Grid 11) := box17503_10_gram805_run24Rows.map Grid.ofRows
private theorem box17503_10_gram805_run24_eq : (box17503_10_gram805_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a9419180218082404296a2856194905292a182a06480)) = box17503_10_gram805_run24 := by decide +kernel

private def box17503_10_gram805_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram805_run24.bind (run row17503Orientation.signs 6 0xa291a2717261a94191802180))).map Grid.toRows)
private def box17503_10_gram805_run32 : Option (Grid 11) := box17503_10_gram805_run32Rows.map Grid.ofRows
private theorem box17503_10_gram805_run32_eq : (box17503_10_gram805_run24.bind (run row17503Orientation.signs 6 0xa291a2717261a94191802180)) = box17503_10_gram805_run32 := by decide +kernel

private theorem box17503_10_gram805_run : box17503_10_gram803_right.bind (run row17503Orientation.signs 38 0xa291a2717261a9419180218082404296a2856194905292a182a06480428021806120a285605242a182a042a02180215091a851a850a8519895a3718387a184a1a981a3819381a08140818031) = box17503_10_gram805_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa291a2717261a9419180218082404296a2856194905292a182a06480428021806120a285605242a182a042a02180215091a851a850a8519895a3718387a184a1a981a3819381a08140818031 box17503_10_gram805_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa291a2717261a9419180218082404296a2856194905292a182a06480428021806120a285605242a182a042a02180215091a851a850a8519895a37183 box17503_10_gram805_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa291a2717261a9419180218082404296a2856194905292a182a06480428021806120a285605242a182a042a0 box17503_10_gram805_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa291a2717261a9419180218082404296a2856194905292a182a06480 box17503_10_gram805_run24_eq (box17503_10_gram805_run32_eq))))

def box17503_10_gram805 : Tree 11 := .close 38 0xa291a2717261a9419180218082404296a2856194905292a182a06480428021806120a285605242a182a042a02180215091a851a850a8519895a3718387a184a1a981a3819381a08140818031
private theorem box17503_10_gram805_checked : box17503_10_gram805.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram803_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram805_run (by decide +kernel)

def box17503_10_gram803 : Tree 11 := .split 6 0xa041408153a891a884a1a381 1 8 (113882409923818) box17503_10_gram804 box17503_10_gram805
private theorem box17503_10_gram803_checked : box17503_10_gram803.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram799_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram803_run box17503_10_gram803_left_eq box17503_10_gram803_right_eq box17503_10_gram804_checked box17503_10_gram805_checked

def box17503_10_gram799 : Tree 11 := .split 1 0x91a4 8 10 (-136319630653018) box17503_10_gram800 box17503_10_gram803
private theorem box17503_10_gram799_checked : box17503_10_gram799.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram791_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram799_run box17503_10_gram799_left_eq box17503_10_gram799_right_eq box17503_10_gram800_checked box17503_10_gram803_checked

def box17503_10_gram791 : Tree 11 := .split 3 0x903193818031 1 10 (136319630653016) box17503_10_gram792 box17503_10_gram799
private theorem box17503_10_gram791_checked : box17503_10_gram791.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram790_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram791_run box17503_10_gram791_left_eq box17503_10_gram791_right_eq box17503_10_gram792_checked box17503_10_gram799_checked

private def box17503_10_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram790_right.bind (run row17503Orientation.signs 5 0x9081903191a893818031))).map Grid.toRows)
private def box17503_10_gram806_run0 : Option (Grid 11) := box17503_10_gram806_run0Rows.map Grid.ofRows
private theorem box17503_10_gram806_run0_eq : (box17503_10_gram790_right.bind (run row17503Orientation.signs 5 0x9081903191a893818031)) = box17503_10_gram806_run0 := by decide +kernel

private theorem box17503_10_gram806_run : box17503_10_gram790_right.bind (run row17503Orientation.signs 5 0x9081903191a893818031) = box17503_10_gram806_run0 :=
  box17503_10_gram806_run0_eq

private def box17503_10_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram806_run0 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram806_left : Option (Grid 11) := box17503_10_gram806_leftRows.map Grid.ofRows
private theorem box17503_10_gram806_left_eq : splitChild? row17503Orientation.signs box17503_10_gram806_run0 0 0 1 10 (136319630653016) false = box17503_10_gram806_left := by decide +kernel

private def box17503_10_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram806_run0 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram806_right : Option (Grid 11) := box17503_10_gram806_rightRows.map Grid.ofRows
private theorem box17503_10_gram806_right_eq : splitChild? row17503Orientation.signs box17503_10_gram806_run0 0 0 1 10 (136319630653016) true = box17503_10_gram806_right := by decide +kernel

private def box17503_10_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram806_left.bind (run row17503Orientation.signs 7 0x403174834381a371718387a184a1))).map Grid.toRows)
private def box17503_10_gram807_run0 : Option (Grid 11) := box17503_10_gram807_run0Rows.map Grid.ofRows
private theorem box17503_10_gram807_run0_eq : (box17503_10_gram806_left.bind (run row17503Orientation.signs 7 0x403174834381a371718387a184a1)) = box17503_10_gram807_run0 := by decide +kernel

private theorem box17503_10_gram807_run : box17503_10_gram806_left.bind (run row17503Orientation.signs 7 0x403174834381a371718387a184a1) = box17503_10_gram807_run0 :=
  box17503_10_gram807_run0_eq

private def box17503_10_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram807_run0 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram807_left : Option (Grid 11) := box17503_10_gram807_leftRows.map Grid.ofRows
private theorem box17503_10_gram807_left_eq : splitChild? row17503Orientation.signs box17503_10_gram807_run0 0 0 8 10 (-136319630653018) false = box17503_10_gram807_left := by decide +kernel

private def box17503_10_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram807_run0 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram807_right : Option (Grid 11) := box17503_10_gram807_rightRows.map Grid.ofRows
private theorem box17503_10_gram807_right_eq : splitChild? row17503Orientation.signs box17503_10_gram807_run0 0 0 8 10 (-136319630653018) true = box17503_10_gram807_right := by decide +kernel

private def box17503_10_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram807_left.bind (run row17503Orientation.signs 8 0x60526081657186905098907661946152605265716480612061946052657164806120605286716571612060526571504375a154a151986194403164a961a995a853a895a397a193814381a371a941703153a891a851a8718387a184a1))).map Grid.toRows)
private def box17503_10_gram808_run0 : Option (Grid 11) := box17503_10_gram808_run0Rows.map Grid.ofRows
private theorem box17503_10_gram808_run0_eq : (box17503_10_gram807_left.bind (run row17503Orientation.signs 8 0x60526081657186905098907661946152605265716480612061946052657164806120605286716571612060526571504375a154a151986194403164a961a995a853a895a397a193814381a371a941703153a891a851a8718387a184a1)) = box17503_10_gram808_run0 := by decide +kernel

private def box17503_10_gram808_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram808_run0.bind (run row17503Orientation.signs 8 0x60526081657186905098907661946152605265716480612061946052657164806120605286716571612060526571504375a154a151986194403164a961a995a853a895a397a193814381a371))).map Grid.toRows)
private def box17503_10_gram808_run8 : Option (Grid 11) := box17503_10_gram808_run8Rows.map Grid.ofRows
private theorem box17503_10_gram808_run8_eq : (box17503_10_gram808_run0.bind (run row17503Orientation.signs 8 0x60526081657186905098907661946152605265716480612061946052657164806120605286716571612060526571504375a154a151986194403164a961a995a853a895a397a193814381a371)) = box17503_10_gram808_run8 := by decide +kernel

private def box17503_10_gram808_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram808_run8.bind (run row17503Orientation.signs 8 0x60526081657186905098907661946152605265716480612061946052657164806120605286716571612060526571504375a154a151986194403164a9))).map Grid.toRows)
private def box17503_10_gram808_run16 : Option (Grid 11) := box17503_10_gram808_run16Rows.map Grid.ofRows
private theorem box17503_10_gram808_run16_eq : (box17503_10_gram808_run8.bind (run row17503Orientation.signs 8 0x60526081657186905098907661946152605265716480612061946052657164806120605286716571612060526571504375a154a151986194403164a9)) = box17503_10_gram808_run16 := by decide +kernel

private def box17503_10_gram808_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram808_run16.bind (run row17503Orientation.signs 8 0x6052608165718690509890766194615260526571648061206194605265716480612060528671657161206052))).map Grid.toRows)
private def box17503_10_gram808_run24 : Option (Grid 11) := box17503_10_gram808_run24Rows.map Grid.ofRows
private theorem box17503_10_gram808_run24_eq : (box17503_10_gram808_run16.bind (run row17503Orientation.signs 8 0x6052608165718690509890766194615260526571648061206194605265716480612060528671657161206052)) = box17503_10_gram808_run24 := by decide +kernel

private def box17503_10_gram808_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram808_run24.bind (run row17503Orientation.signs 8 0x60526081657186905098907661946152605265716480612061946052))).map Grid.toRows)
private def box17503_10_gram808_run32 : Option (Grid 11) := box17503_10_gram808_run32Rows.map Grid.ofRows
private theorem box17503_10_gram808_run32_eq : (box17503_10_gram808_run24.bind (run row17503Orientation.signs 8 0x60526081657186905098907661946152605265716480612061946052)) = box17503_10_gram808_run32 := by decide +kernel

private def box17503_10_gram808_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram808_run32.bind (run row17503Orientation.signs 6 0x605260816571869050989076))).map Grid.toRows)
private def box17503_10_gram808_run40 : Option (Grid 11) := box17503_10_gram808_run40Rows.map Grid.ofRows
private theorem box17503_10_gram808_run40_eq : (box17503_10_gram808_run32.bind (run row17503Orientation.signs 6 0x605260816571869050989076)) = box17503_10_gram808_run40 := by decide +kernel

private theorem box17503_10_gram808_run : box17503_10_gram807_left.bind (run row17503Orientation.signs 46 0x60526081657186905098907661946152605265716480612061946052657164806120605286716571612060526571504375a154a151986194403164a961a995a853a895a397a193814381a371a941703153a891a851a8718387a184a1) = box17503_10_gram808_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x60526081657186905098907661946152605265716480612061946052657164806120605286716571612060526571504375a154a151986194403164a961a995a853a895a397a193814381a371a941703153a891a851a8718387a184a1 box17503_10_gram808_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x60526081657186905098907661946152605265716480612061946052657164806120605286716571612060526571504375a154a151986194403164a961a995a853a895a397a193814381a371 box17503_10_gram808_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x60526081657186905098907661946152605265716480612061946052657164806120605286716571612060526571504375a154a151986194403164a9 box17503_10_gram808_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x6052608165718690509890766194615260526571648061206194605265716480612060528671657161206052 box17503_10_gram808_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x60526081657186905098907661946152605265716480612061946052 box17503_10_gram808_run32_eq (box17503_10_gram808_run40_eq)))))

def box17503_10_gram808 : Tree 11 := .close 46 0x60526081657186905098907661946152605265716480612061946052657164806120605286716571612060526571504375a154a151986194403164a961a995a853a895a397a193814381a371a941703153a891a851a8718387a184a1
private theorem box17503_10_gram808_checked : box17503_10_gram808.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram807_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram808_run (by decide +kernel)

private def box17503_10_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram807_right.bind (run row17503Orientation.signs 5 0x504354a153a891a851a8))).map Grid.toRows)
private def box17503_10_gram809_run0 : Option (Grid 11) := box17503_10_gram809_run0Rows.map Grid.ofRows
private theorem box17503_10_gram809_run0_eq : (box17503_10_gram807_right.bind (run row17503Orientation.signs 5 0x504354a153a891a851a8)) = box17503_10_gram809_run0 := by decide +kernel

private theorem box17503_10_gram809_run : box17503_10_gram807_right.bind (run row17503Orientation.signs 5 0x504354a153a891a851a8) = box17503_10_gram809_run0 :=
  box17503_10_gram809_run0_eq

private def box17503_10_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram809_run0 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram809_left : Option (Grid 11) := box17503_10_gram809_leftRows.map Grid.ofRows
private theorem box17503_10_gram809_left_eq : splitChild? row17503Orientation.signs box17503_10_gram809_run0 0 0 1 8 (138186364133098) false = box17503_10_gram809_left := by decide +kernel

private def box17503_10_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram809_run0 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram809_right : Option (Grid 11) := box17503_10_gram809_rightRows.map Grid.ofRows
private theorem box17503_10_gram809_right_eq : splitChild? row17503Orientation.signs box17503_10_gram809_run0 0 0 1 8 (138186364133098) true = box17503_10_gram809_right := by decide +kernel

private def box17503_10_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram809_left.bind (run row17503Orientation.signs 8 0x321032a8217682a56194a27164a77296a692976292a172a1a941918021807296a285905292a182a021a06120a285605282a0215050a8954397a174a14381a081a251a031a98051a87481a381a08190818031))).map Grid.toRows)
private def box17503_10_gram810_run0 : Option (Grid 11) := box17503_10_gram810_run0Rows.map Grid.ofRows
private theorem box17503_10_gram810_run0_eq : (box17503_10_gram809_left.bind (run row17503Orientation.signs 8 0x321032a8217682a56194a27164a77296a692976292a172a1a941918021807296a285905292a182a021a06120a285605282a0215050a8954397a174a14381a081a251a031a98051a87481a381a08190818031)) = box17503_10_gram810_run0 := by decide +kernel

private def box17503_10_gram810_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram810_run0.bind (run row17503Orientation.signs 8 0x321032a8217682a56194a27164a77296a692976292a172a1a941918021807296a285905292a182a021a06120a285605282a0215050a8954397a174a14381a081a251))).map Grid.toRows)
private def box17503_10_gram810_run8 : Option (Grid 11) := box17503_10_gram810_run8Rows.map Grid.ofRows
private theorem box17503_10_gram810_run8_eq : (box17503_10_gram810_run0.bind (run row17503Orientation.signs 8 0x321032a8217682a56194a27164a77296a692976292a172a1a941918021807296a285905292a182a021a06120a285605282a0215050a8954397a174a14381a081a251)) = box17503_10_gram810_run8 := by decide +kernel

private def box17503_10_gram810_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram810_run8.bind (run row17503Orientation.signs 8 0x321032a8217682a56194a27164a77296a692976292a172a1a941918021807296a285905292a182a021a06120a285605282a0))).map Grid.toRows)
private def box17503_10_gram810_run16 : Option (Grid 11) := box17503_10_gram810_run16Rows.map Grid.ofRows
private theorem box17503_10_gram810_run16_eq : (box17503_10_gram810_run8.bind (run row17503Orientation.signs 8 0x321032a8217682a56194a27164a77296a692976292a172a1a941918021807296a285905292a182a021a06120a285605282a0)) = box17503_10_gram810_run16 := by decide +kernel

private def box17503_10_gram810_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram810_run16.bind (run row17503Orientation.signs 8 0x321032a8217682a56194a27164a77296a692976292a172a1a941918021807296a285))).map Grid.toRows)
private def box17503_10_gram810_run24 : Option (Grid 11) := box17503_10_gram810_run24Rows.map Grid.ofRows
private theorem box17503_10_gram810_run24_eq : (box17503_10_gram810_run16.bind (run row17503Orientation.signs 8 0x321032a8217682a56194a27164a77296a692976292a172a1a941918021807296a285)) = box17503_10_gram810_run24 := by decide +kernel

private def box17503_10_gram810_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram810_run24.bind (run row17503Orientation.signs 8 0x321032a8217682a56194a27164a77296a692))).map Grid.toRows)
private def box17503_10_gram810_run32 : Option (Grid 11) := box17503_10_gram810_run32Rows.map Grid.ofRows
private theorem box17503_10_gram810_run32_eq : (box17503_10_gram810_run24.bind (run row17503Orientation.signs 8 0x321032a8217682a56194a27164a77296a692)) = box17503_10_gram810_run32 := by decide +kernel

private def box17503_10_gram810_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram810_run32.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_10_gram810_run40 : Option (Grid 11) := box17503_10_gram810_run40Rows.map Grid.ofRows
private theorem box17503_10_gram810_run40_eq : (box17503_10_gram810_run32.bind (run row17503Orientation.signs 1 0x3210)) = box17503_10_gram810_run40 := by decide +kernel

private theorem box17503_10_gram810_run : box17503_10_gram809_left.bind (run row17503Orientation.signs 41 0x321032a8217682a56194a27164a77296a692976292a172a1a941918021807296a285905292a182a021a06120a285605282a0215050a8954397a174a14381a081a251a031a98051a87481a381a08190818031) = box17503_10_gram810_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x321032a8217682a56194a27164a77296a692976292a172a1a941918021807296a285905292a182a021a06120a285605282a0215050a8954397a174a14381a081a251a031a98051a87481a381a08190818031 box17503_10_gram810_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x321032a8217682a56194a27164a77296a692976292a172a1a941918021807296a285905292a182a021a06120a285605282a0215050a8954397a174a14381a081a251 box17503_10_gram810_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a8217682a56194a27164a77296a692976292a172a1a941918021807296a285905292a182a021a06120a285605282a0 box17503_10_gram810_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a8217682a56194a27164a77296a692976292a172a1a941918021807296a285 box17503_10_gram810_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a8217682a56194a27164a77296a692 box17503_10_gram810_run32_eq (box17503_10_gram810_run40_eq)))))

def box17503_10_gram810 : Tree 11 := .close 41 0x321032a8217682a56194a27164a77296a692976292a172a1a941918021807296a285905292a182a021a06120a285605282a0215050a8954397a174a14381a081a251a031a98051a87481a381a08190818031
private theorem box17503_10_gram810_checked : box17503_10_gram810.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram809_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram810_run (by decide +kernel)

private def box17503_10_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram809_right.bind (run row17503Orientation.signs 8 0x42104096217690766194608461526052657186906480918061209076605286716571725142515198619475a1612064a995a851989543605297a154a193814381a9417031849053a891a851a850a85198a09895a3718387a184a140a1a981a3819381a081908140818031))).map Grid.toRows)
private def box17503_10_gram811_run0 : Option (Grid 11) := box17503_10_gram811_run0Rows.map Grid.ofRows
private theorem box17503_10_gram811_run0_eq : (box17503_10_gram809_right.bind (run row17503Orientation.signs 8 0x42104096217690766194608461526052657186906480918061209076605286716571725142515198619475a1612064a995a851989543605297a154a193814381a9417031849053a891a851a850a85198a09895a3718387a184a140a1a981a3819381a081908140818031)) = box17503_10_gram811_run0 := by decide +kernel

private def box17503_10_gram811_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram811_run0.bind (run row17503Orientation.signs 8 0x42104096217690766194608461526052657186906480918061209076605286716571725142515198619475a1612064a995a851989543605297a154a193814381a9417031849053a891a851a850a85198a09895a3718387a184a1))).map Grid.toRows)
private def box17503_10_gram811_run8 : Option (Grid 11) := box17503_10_gram811_run8Rows.map Grid.ofRows
private theorem box17503_10_gram811_run8_eq : (box17503_10_gram811_run0.bind (run row17503Orientation.signs 8 0x42104096217690766194608461526052657186906480918061209076605286716571725142515198619475a1612064a995a851989543605297a154a193814381a9417031849053a891a851a850a85198a09895a3718387a184a1)) = box17503_10_gram811_run8 := by decide +kernel

private def box17503_10_gram811_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram811_run8.bind (run row17503Orientation.signs 8 0x42104096217690766194608461526052657186906480918061209076605286716571725142515198619475a1612064a995a851989543605297a154a193814381a9417031849053a891a8))).map Grid.toRows)
private def box17503_10_gram811_run16 : Option (Grid 11) := box17503_10_gram811_run16Rows.map Grid.ofRows
private theorem box17503_10_gram811_run16_eq : (box17503_10_gram811_run8.bind (run row17503Orientation.signs 8 0x42104096217690766194608461526052657186906480918061209076605286716571725142515198619475a1612064a995a851989543605297a154a193814381a9417031849053a891a8)) = box17503_10_gram811_run16 := by decide +kernel

private def box17503_10_gram811_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram811_run16.bind (run row17503Orientation.signs 8 0x42104096217690766194608461526052657186906480918061209076605286716571725142515198619475a1612064a995a851989543605297a1))).map Grid.toRows)
private def box17503_10_gram811_run24 : Option (Grid 11) := box17503_10_gram811_run24Rows.map Grid.ofRows
private theorem box17503_10_gram811_run24_eq : (box17503_10_gram811_run16.bind (run row17503Orientation.signs 8 0x42104096217690766194608461526052657186906480918061209076605286716571725142515198619475a1612064a995a851989543605297a1)) = box17503_10_gram811_run24 := by decide +kernel

private def box17503_10_gram811_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram811_run24.bind (run row17503Orientation.signs 8 0x421040962176907661946084615260526571869064809180612090766052867165717251425151986194))).map Grid.toRows)
private def box17503_10_gram811_run32 : Option (Grid 11) := box17503_10_gram811_run32Rows.map Grid.ofRows
private theorem box17503_10_gram811_run32_eq : (box17503_10_gram811_run24.bind (run row17503Orientation.signs 8 0x421040962176907661946084615260526571869064809180612090766052867165717251425151986194)) = box17503_10_gram811_run32 := by decide +kernel

private def box17503_10_gram811_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram811_run32.bind (run row17503Orientation.signs 8 0x4210409621769076619460846152605265718690648091806120))).map Grid.toRows)
private def box17503_10_gram811_run40 : Option (Grid 11) := box17503_10_gram811_run40Rows.map Grid.ofRows
private theorem box17503_10_gram811_run40_eq : (box17503_10_gram811_run32.bind (run row17503Orientation.signs 8 0x4210409621769076619460846152605265718690648091806120)) = box17503_10_gram811_run40 := by decide +kernel

private def box17503_10_gram811_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram811_run40.bind (run row17503Orientation.signs 5 0x42104096217690766194))).map Grid.toRows)
private def box17503_10_gram811_run48 : Option (Grid 11) := box17503_10_gram811_run48Rows.map Grid.ofRows
private theorem box17503_10_gram811_run48_eq : (box17503_10_gram811_run40.bind (run row17503Orientation.signs 5 0x42104096217690766194)) = box17503_10_gram811_run48 := by decide +kernel

private theorem box17503_10_gram811_run : box17503_10_gram809_right.bind (run row17503Orientation.signs 53 0x42104096217690766194608461526052657186906480918061209076605286716571725142515198619475a1612064a995a851989543605297a154a193814381a9417031849053a891a851a850a85198a09895a3718387a184a140a1a981a3819381a081908140818031) = box17503_10_gram811_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x42104096217690766194608461526052657186906480918061209076605286716571725142515198619475a1612064a995a851989543605297a154a193814381a9417031849053a891a851a850a85198a09895a3718387a184a140a1a981a3819381a081908140818031 box17503_10_gram811_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x42104096217690766194608461526052657186906480918061209076605286716571725142515198619475a1612064a995a851989543605297a154a193814381a9417031849053a891a851a850a85198a09895a3718387a184a1 box17503_10_gram811_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x42104096217690766194608461526052657186906480918061209076605286716571725142515198619475a1612064a995a851989543605297a154a193814381a9417031849053a891a8 box17503_10_gram811_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x42104096217690766194608461526052657186906480918061209076605286716571725142515198619475a1612064a995a851989543605297a1 box17503_10_gram811_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x421040962176907661946084615260526571869064809180612090766052867165717251425151986194 box17503_10_gram811_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x4210409621769076619460846152605265718690648091806120 box17503_10_gram811_run40_eq (box17503_10_gram811_run48_eq))))))

def box17503_10_gram811 : Tree 11 := .close 53 0x42104096217690766194608461526052657186906480918061209076605286716571725142515198619475a1612064a995a851989543605297a154a193814381a9417031849053a891a851a850a85198a09895a3718387a184a140a1a981a3819381a081908140818031
private theorem box17503_10_gram811_checked : box17503_10_gram811.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram809_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram811_run (by decide +kernel)

def box17503_10_gram809 : Tree 11 := .split 5 0x504354a153a891a851a8 1 8 (138186364133098) box17503_10_gram810 box17503_10_gram811
private theorem box17503_10_gram809_checked : box17503_10_gram809.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram807_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram809_run box17503_10_gram809_left_eq box17503_10_gram809_right_eq box17503_10_gram810_checked box17503_10_gram811_checked

def box17503_10_gram807 : Tree 11 := .split 7 0x403174834381a371718387a184a1 8 10 (-136319630653018) box17503_10_gram808 box17503_10_gram809
private theorem box17503_10_gram807_checked : box17503_10_gram807.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram806_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram807_run box17503_10_gram807_left_eq box17503_10_gram807_right_eq box17503_10_gram808_checked box17503_10_gram809_checked

private def box17503_10_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram806_right.bind (run row17503Orientation.signs 8 0x75a15198619495a364a953a893819081a371a94175a891a891a4718387a1))).map Grid.toRows)
private def box17503_10_gram812_run0 : Option (Grid 11) := box17503_10_gram812_run0Rows.map Grid.ofRows
private theorem box17503_10_gram812_run0_eq : (box17503_10_gram806_right.bind (run row17503Orientation.signs 8 0x75a15198619495a364a953a893819081a371a94175a891a891a4718387a1)) = box17503_10_gram812_run0 := by decide +kernel

private def box17503_10_gram812_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram812_run0.bind (run row17503Orientation.signs 7 0x75a15198619495a364a953a89381))).map Grid.toRows)
private def box17503_10_gram812_run8 : Option (Grid 11) := box17503_10_gram812_run8Rows.map Grid.ofRows
private theorem box17503_10_gram812_run8_eq : (box17503_10_gram812_run0.bind (run row17503Orientation.signs 7 0x75a15198619495a364a953a89381)) = box17503_10_gram812_run8 := by decide +kernel

private theorem box17503_10_gram812_run : box17503_10_gram806_right.bind (run row17503Orientation.signs 15 0x75a15198619495a364a953a893819081a371a94175a891a891a4718387a1) = box17503_10_gram812_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x75a15198619495a364a953a893819081a371a94175a891a891a4718387a1 box17503_10_gram812_run0_eq (box17503_10_gram812_run8_eq)

private def box17503_10_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram812_run8 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram812_left : Option (Grid 11) := box17503_10_gram812_leftRows.map Grid.ofRows
private theorem box17503_10_gram812_left_eq : splitChild? row17503Orientation.signs box17503_10_gram812_run8 0 0 8 10 (-136319630653018) false = box17503_10_gram812_left := by decide +kernel

private def box17503_10_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram812_run8 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram812_right : Option (Grid 11) := box17503_10_gram812_rightRows.map Grid.ofRows
private theorem box17503_10_gram812_right_eq : splitChild? row17503Orientation.signs box17503_10_gram812_run8 0 0 8 10 (-136319630653018) true = box17503_10_gram812_right := by decide +kernel

private def box17503_10_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram812_left.bind (run row17503Orientation.signs 8 0x80646052657186906480613063a9a6979076619460845084605297a175a154a140a1849186716571a941703164a961a991a851a850a8a098718387a184a150a1a981a081))).map Grid.toRows)
private def box17503_10_gram813_run0 : Option (Grid 11) := box17503_10_gram813_run0Rows.map Grid.ofRows
private theorem box17503_10_gram813_run0_eq : (box17503_10_gram812_left.bind (run row17503Orientation.signs 8 0x80646052657186906480613063a9a6979076619460845084605297a175a154a140a1849186716571a941703164a961a991a851a850a8a098718387a184a150a1a981a081)) = box17503_10_gram813_run0 := by decide +kernel

private def box17503_10_gram813_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram813_run0.bind (run row17503Orientation.signs 8 0x80646052657186906480613063a9a6979076619460845084605297a175a154a140a1849186716571a941703164a961a991a851a8))).map Grid.toRows)
private def box17503_10_gram813_run8 : Option (Grid 11) := box17503_10_gram813_run8Rows.map Grid.ofRows
private theorem box17503_10_gram813_run8_eq : (box17503_10_gram813_run0.bind (run row17503Orientation.signs 8 0x80646052657186906480613063a9a6979076619460845084605297a175a154a140a1849186716571a941703164a961a991a851a8)) = box17503_10_gram813_run8 := by decide +kernel

private def box17503_10_gram813_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram813_run8.bind (run row17503Orientation.signs 8 0x80646052657186906480613063a9a6979076619460845084605297a175a154a140a18491))).map Grid.toRows)
private def box17503_10_gram813_run16 : Option (Grid 11) := box17503_10_gram813_run16Rows.map Grid.ofRows
private theorem box17503_10_gram813_run16_eq : (box17503_10_gram813_run8.bind (run row17503Orientation.signs 8 0x80646052657186906480613063a9a6979076619460845084605297a175a154a140a18491)) = box17503_10_gram813_run16 := by decide +kernel

private def box17503_10_gram813_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram813_run16.bind (run row17503Orientation.signs 8 0x80646052657186906480613063a9a69790766194))).map Grid.toRows)
private def box17503_10_gram813_run24 : Option (Grid 11) := box17503_10_gram813_run24Rows.map Grid.ofRows
private theorem box17503_10_gram813_run24_eq : (box17503_10_gram813_run16.bind (run row17503Orientation.signs 8 0x80646052657186906480613063a9a69790766194)) = box17503_10_gram813_run24 := by decide +kernel

private def box17503_10_gram813_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram813_run24.bind (run row17503Orientation.signs 2 0x80646052))).map Grid.toRows)
private def box17503_10_gram813_run32 : Option (Grid 11) := box17503_10_gram813_run32Rows.map Grid.ofRows
private theorem box17503_10_gram813_run32_eq : (box17503_10_gram813_run24.bind (run row17503Orientation.signs 2 0x80646052)) = box17503_10_gram813_run32 := by decide +kernel

private theorem box17503_10_gram813_run : box17503_10_gram812_left.bind (run row17503Orientation.signs 34 0x80646052657186906480613063a9a6979076619460845084605297a175a154a140a1849186716571a941703164a961a991a851a850a8a098718387a184a150a1a981a081) = box17503_10_gram813_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x80646052657186906480613063a9a6979076619460845084605297a175a154a140a1849186716571a941703164a961a991a851a850a8a098718387a184a150a1a981a081 box17503_10_gram813_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x80646052657186906480613063a9a6979076619460845084605297a175a154a140a1849186716571a941703164a961a991a851a8 box17503_10_gram813_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x80646052657186906480613063a9a6979076619460845084605297a175a154a140a18491 box17503_10_gram813_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x80646052657186906480613063a9a69790766194 box17503_10_gram813_run24_eq (box17503_10_gram813_run32_eq))))

def box17503_10_gram813 : Tree 11 := .close 34 0x80646052657186906480613063a9a6979076619460845084605297a175a154a140a1849186716571a941703164a961a991a851a850a8a098718387a184a150a1a981a081
private theorem box17503_10_gram813_checked : box17503_10_gram813.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram812_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram813_run (by decide +kernel)

private def box17503_10_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram812_right.bind (run row17503Orientation.signs 2 0x54a195a8))).map Grid.toRows)
private def box17503_10_gram814_run0 : Option (Grid 11) := box17503_10_gram814_run0Rows.map Grid.ofRows
private theorem box17503_10_gram814_run0_eq : (box17503_10_gram812_right.bind (run row17503Orientation.signs 2 0x54a195a8)) = box17503_10_gram814_run0 := by decide +kernel

private theorem box17503_10_gram814_run : box17503_10_gram812_right.bind (run row17503Orientation.signs 2 0x54a195a8) = box17503_10_gram814_run0 :=
  box17503_10_gram814_run0_eq

private def box17503_10_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram814_run0 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram814_left : Option (Grid 11) := box17503_10_gram814_leftRows.map Grid.ofRows
private theorem box17503_10_gram814_left_eq : splitChild? row17503Orientation.signs box17503_10_gram814_run0 0 0 1 8 (138186364133098) false = box17503_10_gram814_left := by decide +kernel

private def box17503_10_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram814_run0 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram814_right : Option (Grid 11) := box17503_10_gram814_rightRows.map Grid.ofRows
private theorem box17503_10_gram814_right_eq : splitChild? row17503Orientation.signs box17503_10_gram814_run0 0 0 1 8 (138186364133098) true = box17503_10_gram814_right := by decide +kernel

private def box17503_10_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram814_left.bind (run row17503Orientation.signs 8 0x512050982176619490626152605292a16571a251725164806120605275a1215050a85198a0986084504384a14381a0819081408186718031))).map Grid.toRows)
private def box17503_10_gram815_run0 : Option (Grid 11) := box17503_10_gram815_run0Rows.map Grid.ofRows
private theorem box17503_10_gram815_run0_eq : (box17503_10_gram814_left.bind (run row17503Orientation.signs 8 0x512050982176619490626152605292a16571a251725164806120605275a1215050a85198a0986084504384a14381a0819081408186718031)) = box17503_10_gram815_run0 := by decide +kernel

private def box17503_10_gram815_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram815_run0.bind (run row17503Orientation.signs 8 0x512050982176619490626152605292a16571a251725164806120605275a1215050a85198a0986084))).map Grid.toRows)
private def box17503_10_gram815_run8 : Option (Grid 11) := box17503_10_gram815_run8Rows.map Grid.ofRows
private theorem box17503_10_gram815_run8_eq : (box17503_10_gram815_run0.bind (run row17503Orientation.signs 8 0x512050982176619490626152605292a16571a251725164806120605275a1215050a85198a0986084)) = box17503_10_gram815_run8 := by decide +kernel

private def box17503_10_gram815_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram815_run8.bind (run row17503Orientation.signs 8 0x512050982176619490626152605292a16571a25172516480))).map Grid.toRows)
private def box17503_10_gram815_run16 : Option (Grid 11) := box17503_10_gram815_run16Rows.map Grid.ofRows
private theorem box17503_10_gram815_run16_eq : (box17503_10_gram815_run8.bind (run row17503Orientation.signs 8 0x512050982176619490626152605292a16571a25172516480)) = box17503_10_gram815_run16 := by decide +kernel

private def box17503_10_gram815_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram815_run16.bind (run row17503Orientation.signs 4 0x5120509821766194))).map Grid.toRows)
private def box17503_10_gram815_run24 : Option (Grid 11) := box17503_10_gram815_run24Rows.map Grid.ofRows
private theorem box17503_10_gram815_run24_eq : (box17503_10_gram815_run16.bind (run row17503Orientation.signs 4 0x5120509821766194)) = box17503_10_gram815_run24 := by decide +kernel

private theorem box17503_10_gram815_run : box17503_10_gram814_left.bind (run row17503Orientation.signs 28 0x512050982176619490626152605292a16571a251725164806120605275a1215050a85198a0986084504384a14381a0819081408186718031) = box17503_10_gram815_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x512050982176619490626152605292a16571a251725164806120605275a1215050a85198a0986084504384a14381a0819081408186718031 box17503_10_gram815_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x512050982176619490626152605292a16571a251725164806120605275a1215050a85198a0986084 box17503_10_gram815_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x512050982176619490626152605292a16571a25172516480 box17503_10_gram815_run16_eq (box17503_10_gram815_run24_eq)))

def box17503_10_gram815 : Tree 11 := .close 28 0x512050982176619490626152605292a16571a251725164806120605275a1215050a85198a0986084504384a14381a0819081408186718031
private theorem box17503_10_gram815_checked : box17503_10_gram815.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram814_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram815_run (by decide +kernel)

private def box17503_10_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram814_right.bind (run row17503Orientation.signs 8 0x321032a9927621766194615297a193816571a2517251a941215064a991a861a851a850a85198a098504340a1a9814381a08190818031))).map Grid.toRows)
private def box17503_10_gram816_run0 : Option (Grid 11) := box17503_10_gram816_run0Rows.map Grid.ofRows
private theorem box17503_10_gram816_run0_eq : (box17503_10_gram814_right.bind (run row17503Orientation.signs 8 0x321032a9927621766194615297a193816571a2517251a941215064a991a861a851a850a85198a098504340a1a9814381a08190818031)) = box17503_10_gram816_run0 := by decide +kernel

private def box17503_10_gram816_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram816_run0.bind (run row17503Orientation.signs 8 0x321032a9927621766194615297a193816571a2517251a941215064a991a861a851a850a85198))).map Grid.toRows)
private def box17503_10_gram816_run8 : Option (Grid 11) := box17503_10_gram816_run8Rows.map Grid.ofRows
private theorem box17503_10_gram816_run8_eq : (box17503_10_gram816_run0.bind (run row17503Orientation.signs 8 0x321032a9927621766194615297a193816571a2517251a941215064a991a861a851a850a85198)) = box17503_10_gram816_run8 := by decide +kernel

private def box17503_10_gram816_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram816_run8.bind (run row17503Orientation.signs 8 0x321032a9927621766194615297a193816571a2517251))).map Grid.toRows)
private def box17503_10_gram816_run16 : Option (Grid 11) := box17503_10_gram816_run16Rows.map Grid.ofRows
private theorem box17503_10_gram816_run16_eq : (box17503_10_gram816_run8.bind (run row17503Orientation.signs 8 0x321032a9927621766194615297a193816571a2517251)) = box17503_10_gram816_run16 := by decide +kernel

private def box17503_10_gram816_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram816_run16.bind (run row17503Orientation.signs 3 0x321032a99276))).map Grid.toRows)
private def box17503_10_gram816_run24 : Option (Grid 11) := box17503_10_gram816_run24Rows.map Grid.ofRows
private theorem box17503_10_gram816_run24_eq : (box17503_10_gram816_run16.bind (run row17503Orientation.signs 3 0x321032a99276)) = box17503_10_gram816_run24 := by decide +kernel

private theorem box17503_10_gram816_run : box17503_10_gram814_right.bind (run row17503Orientation.signs 27 0x321032a9927621766194615297a193816571a2517251a941215064a991a861a851a850a85198a098504340a1a9814381a08190818031) = box17503_10_gram816_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x321032a9927621766194615297a193816571a2517251a941215064a991a861a851a850a85198a098504340a1a9814381a08190818031 box17503_10_gram816_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a9927621766194615297a193816571a2517251a941215064a991a861a851a850a85198 box17503_10_gram816_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a9927621766194615297a193816571a2517251 box17503_10_gram816_run16_eq (box17503_10_gram816_run24_eq)))

def box17503_10_gram816 : Tree 11 := .close 27 0x321032a9927621766194615297a193816571a2517251a941215064a991a861a851a850a85198a098504340a1a9814381a08190818031
private theorem box17503_10_gram816_checked : box17503_10_gram816.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram814_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram816_run (by decide +kernel)

def box17503_10_gram814 : Tree 11 := .split 2 0x54a195a8 1 8 (138186364133098) box17503_10_gram815 box17503_10_gram816
private theorem box17503_10_gram814_checked : box17503_10_gram814.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram812_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram814_run box17503_10_gram814_left_eq box17503_10_gram814_right_eq box17503_10_gram815_checked box17503_10_gram816_checked

def box17503_10_gram812 : Tree 11 := .split 15 0x75a15198619495a364a953a893819081a371a94175a891a891a4718387a1 8 10 (-136319630653018) box17503_10_gram813 box17503_10_gram814
private theorem box17503_10_gram812_checked : box17503_10_gram812.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram806_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram812_run box17503_10_gram812_left_eq box17503_10_gram812_right_eq box17503_10_gram813_checked box17503_10_gram814_checked

def box17503_10_gram806 : Tree 11 := .split 5 0x9081903191a893818031 1 10 (136319630653016) box17503_10_gram807 box17503_10_gram812
private theorem box17503_10_gram806_checked : box17503_10_gram806.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram790_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram806_run box17503_10_gram806_left_eq box17503_10_gram806_right_eq box17503_10_gram807_checked box17503_10_gram812_checked

def box17503_10_gram790 : Tree 11 := .split 3 0x91a891a451a4 1 8 (126034387028458) box17503_10_gram791 box17503_10_gram806
theorem box17503_10_gram790_checked : box17503_10_gram790.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram762_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram790_run box17503_10_gram790_left_eq box17503_10_gram790_right_eq box17503_10_gram791_checked box17503_10_gram806_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
