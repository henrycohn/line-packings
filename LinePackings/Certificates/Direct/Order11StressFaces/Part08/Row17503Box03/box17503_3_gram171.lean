module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_3_gram171_run : box17503_3_gram170_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram170_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram170_left

private def box17503_3_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram170_left 0 0 8 10 (-118754469714583) false).map Grid.toRows)
private def box17503_3_gram171_left : Option (Grid 11) := box17503_3_gram171_leftRows.map Grid.ofRows
private theorem box17503_3_gram171_left_eq : splitChild? row17503Orientation.signs box17503_3_gram170_left 0 0 8 10 (-118754469714583) false = box17503_3_gram171_left := by decide +kernel

private def box17503_3_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram170_left 0 0 8 10 (-118754469714583) true).map Grid.toRows)
private def box17503_3_gram171_right : Option (Grid 11) := box17503_3_gram171_rightRows.map Grid.ofRows
private theorem box17503_3_gram171_right_eq : splitChild? row17503Orientation.signs box17503_3_gram170_left 0 0 8 10 (-118754469714583) true = box17503_3_gram171_right := by decide +kernel

private def box17503_3_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram171_left.bind (run row17503Orientation.signs 2 0x75a8a285))).map Grid.toRows)
private def box17503_3_gram172_run0 : Option (Grid 11) := box17503_3_gram172_run0Rows.map Grid.ofRows
private theorem box17503_3_gram172_run0_eq : (box17503_3_gram171_left.bind (run row17503Orientation.signs 2 0x75a8a285)) = box17503_3_gram172_run0 := by decide +kernel

private theorem box17503_3_gram172_run : box17503_3_gram171_left.bind (run row17503Orientation.signs 2 0x75a8a285) = box17503_3_gram172_run0 :=
  box17503_3_gram172_run0_eq

private def box17503_3_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram172_run0 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram172_left : Option (Grid 11) := box17503_3_gram172_leftRows.map Grid.ofRows
private theorem box17503_3_gram172_left_eq : splitChild? row17503Orientation.signs box17503_3_gram172_run0 0 0 1 8 (171043600849265) false = box17503_3_gram172_left := by decide +kernel

private def box17503_3_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram172_run0 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram172_right : Option (Grid 11) := box17503_3_gram172_rightRows.map Grid.ofRows
private theorem box17503_3_gram172_right_eq : splitChild? row17503Orientation.signs box17503_3_gram172_run0 0 0 1 8 (171043600849265) true = box17503_3_gram172_right := by decide +kernel

private def box17503_3_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram172_left.bind (run row17503Orientation.signs 5 0xa0414031438184a18031))).map Grid.toRows)
private def box17503_3_gram173_run0 : Option (Grid 11) := box17503_3_gram173_run0Rows.map Grid.ofRows
private theorem box17503_3_gram173_run0_eq : (box17503_3_gram172_left.bind (run row17503Orientation.signs 5 0xa0414031438184a18031)) = box17503_3_gram173_run0 := by decide +kernel

private theorem box17503_3_gram173_run : box17503_3_gram172_left.bind (run row17503Orientation.signs 5 0xa0414031438184a18031) = box17503_3_gram173_run0 :=
  box17503_3_gram173_run0_eq

private def box17503_3_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram173_run0 0 0 1 10 (54435532648122) false).map Grid.toRows)
private def box17503_3_gram173_left : Option (Grid 11) := box17503_3_gram173_leftRows.map Grid.ofRows
private theorem box17503_3_gram173_left_eq : splitChild? row17503Orientation.signs box17503_3_gram173_run0 0 0 1 10 (54435532648122) false = box17503_3_gram173_left := by decide +kernel

private def box17503_3_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram173_run0 0 0 1 10 (54435532648122) true).map Grid.toRows)
private def box17503_3_gram173_right : Option (Grid 11) := box17503_3_gram173_rightRows.map Grid.ofRows
private theorem box17503_3_gram173_right_eq : splitChild? row17503Orientation.signs box17503_3_gram173_run0 0 0 1 10 (54435532648122) true = box17503_3_gram173_right := by decide +kernel

private def box17503_3_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram173_left.bind (run row17503Orientation.signs 8 0x512021a9518750879276a97475a172a19781a251518771a487a175a174a17481512051a850a8918487a384a1a381a081a041))).map Grid.toRows)
private def box17503_3_gram174_run0 : Option (Grid 11) := box17503_3_gram174_run0Rows.map Grid.ofRows
private theorem box17503_3_gram174_run0_eq : (box17503_3_gram173_left.bind (run row17503Orientation.signs 8 0x512021a9518750879276a97475a172a19781a251518771a487a175a174a17481512051a850a8918487a384a1a381a081a041)) = box17503_3_gram174_run0 := by decide +kernel

private def box17503_3_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram174_run0.bind (run row17503Orientation.signs 8 0x512021a9518750879276a97475a172a19781a251518771a487a175a174a174815120))).map Grid.toRows)
private def box17503_3_gram174_run8 : Option (Grid 11) := box17503_3_gram174_run8Rows.map Grid.ofRows
private theorem box17503_3_gram174_run8_eq : (box17503_3_gram174_run0.bind (run row17503Orientation.signs 8 0x512021a9518750879276a97475a172a19781a251518771a487a175a174a174815120)) = box17503_3_gram174_run8 := by decide +kernel

private def box17503_3_gram174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram174_run8.bind (run row17503Orientation.signs 8 0x512021a9518750879276a97475a172a19781))).map Grid.toRows)
private def box17503_3_gram174_run16 : Option (Grid 11) := box17503_3_gram174_run16Rows.map Grid.ofRows
private theorem box17503_3_gram174_run16_eq : (box17503_3_gram174_run8.bind (run row17503Orientation.signs 8 0x512021a9518750879276a97475a172a19781)) = box17503_3_gram174_run16 := by decide +kernel

private def box17503_3_gram174_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram174_run16.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_3_gram174_run24 : Option (Grid 11) := box17503_3_gram174_run24Rows.map Grid.ofRows
private theorem box17503_3_gram174_run24_eq : (box17503_3_gram174_run16.bind (run row17503Orientation.signs 1 0x5120)) = box17503_3_gram174_run24 := by decide +kernel

private theorem box17503_3_gram174_run : box17503_3_gram173_left.bind (run row17503Orientation.signs 25 0x512021a9518750879276a97475a172a19781a251518771a487a175a174a17481512051a850a8918487a384a1a381a081a041) = box17503_3_gram174_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x512021a9518750879276a97475a172a19781a251518771a487a175a174a17481512051a850a8918487a384a1a381a081a041 box17503_3_gram174_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x512021a9518750879276a97475a172a19781a251518771a487a175a174a174815120 box17503_3_gram174_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x512021a9518750879276a97475a172a19781 box17503_3_gram174_run16_eq (box17503_3_gram174_run24_eq)))

def box17503_3_gram174 : Tree 11 := .close 25 0x512021a9518750879276a97475a172a19781a251518771a487a175a174a17481512051a850a8918487a384a1a381a081a041
private theorem box17503_3_gram174_checked : box17503_3_gram174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram173_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram174_run (by decide +kernel)

private def box17503_3_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram173_right.bind (run row17503Orientation.signs 5 0x75a1512051a850a8a081))).map Grid.toRows)
private def box17503_3_gram175_run0 : Option (Grid 11) := box17503_3_gram175_run0Rows.map Grid.ofRows
private theorem box17503_3_gram175_run0_eq : (box17503_3_gram173_right.bind (run row17503Orientation.signs 5 0x75a1512051a850a8a081)) = box17503_3_gram175_run0 := by decide +kernel

private theorem box17503_3_gram175_run : box17503_3_gram173_right.bind (run row17503Orientation.signs 5 0x75a1512051a850a8a081) = box17503_3_gram175_run0 :=
  box17503_3_gram175_run0_eq

private def box17503_3_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram175_run0 0 0 8 10 (-131618257127875) false).map Grid.toRows)
private def box17503_3_gram175_left : Option (Grid 11) := box17503_3_gram175_leftRows.map Grid.ofRows
private theorem box17503_3_gram175_left_eq : splitChild? row17503Orientation.signs box17503_3_gram175_run0 0 0 8 10 (-131618257127875) false = box17503_3_gram175_left := by decide +kernel

private def box17503_3_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram175_run0 0 0 8 10 (-131618257127875) true).map Grid.toRows)
private def box17503_3_gram175_right : Option (Grid 11) := box17503_3_gram175_rightRows.map Grid.ofRows
private theorem box17503_3_gram175_right_eq : splitChild? row17503Orientation.signs box17503_3_gram175_run0 0 0 8 10 (-131618257127875) true = box17503_3_gram175_right := by decide +kernel

private def box17503_3_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram175_left.bind (run row17503Orientation.signs 8 0x321021a932a89276a285a97497a1a371725182a021a097a471a475a174a17451a25151a875a154a1512051a850a882a5a984918484a1a381a081))).map Grid.toRows)
private def box17503_3_gram176_run0 : Option (Grid 11) := box17503_3_gram176_run0Rows.map Grid.ofRows
private theorem box17503_3_gram176_run0_eq : (box17503_3_gram175_left.bind (run row17503Orientation.signs 8 0x321021a932a89276a285a97497a1a371725182a021a097a471a475a174a17451a25151a875a154a1512051a850a882a5a984918484a1a381a081)) = box17503_3_gram176_run0 := by decide +kernel

private def box17503_3_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram176_run0.bind (run row17503Orientation.signs 8 0x321021a932a89276a285a97497a1a371725182a021a097a471a475a174a17451a25151a875a154a15120))).map Grid.toRows)
private def box17503_3_gram176_run8 : Option (Grid 11) := box17503_3_gram176_run8Rows.map Grid.ofRows
private theorem box17503_3_gram176_run8_eq : (box17503_3_gram176_run0.bind (run row17503Orientation.signs 8 0x321021a932a89276a285a97497a1a371725182a021a097a471a475a174a17451a25151a875a154a15120)) = box17503_3_gram176_run8 := by decide +kernel

private def box17503_3_gram176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram176_run8.bind (run row17503Orientation.signs 8 0x321021a932a89276a285a97497a1a371725182a021a097a471a4))).map Grid.toRows)
private def box17503_3_gram176_run16 : Option (Grid 11) := box17503_3_gram176_run16Rows.map Grid.ofRows
private theorem box17503_3_gram176_run16_eq : (box17503_3_gram176_run8.bind (run row17503Orientation.signs 8 0x321021a932a89276a285a97497a1a371725182a021a097a471a4)) = box17503_3_gram176_run16 := by decide +kernel

private def box17503_3_gram176_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram176_run16.bind (run row17503Orientation.signs 5 0x321021a932a89276a285))).map Grid.toRows)
private def box17503_3_gram176_run24 : Option (Grid 11) := box17503_3_gram176_run24Rows.map Grid.ofRows
private theorem box17503_3_gram176_run24_eq : (box17503_3_gram176_run16.bind (run row17503Orientation.signs 5 0x321021a932a89276a285)) = box17503_3_gram176_run24 := by decide +kernel

private theorem box17503_3_gram176_run : box17503_3_gram175_left.bind (run row17503Orientation.signs 29 0x321021a932a89276a285a97497a1a371725182a021a097a471a475a174a17451a25151a875a154a1512051a850a882a5a984918484a1a381a081) = box17503_3_gram176_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x321021a932a89276a285a97497a1a371725182a021a097a471a475a174a17451a25151a875a154a1512051a850a882a5a984918484a1a381a081 box17503_3_gram176_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x321021a932a89276a285a97497a1a371725182a021a097a471a475a174a17451a25151a875a154a15120 box17503_3_gram176_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x321021a932a89276a285a97497a1a371725182a021a097a471a4 box17503_3_gram176_run16_eq (box17503_3_gram176_run24_eq)))

def box17503_3_gram176 : Tree 11 := .close 29 0x321021a932a89276a285a97497a1a371725182a021a097a471a475a174a17451a25151a875a154a1512051a850a882a5a984918484a1a381a081
private theorem box17503_3_gram176_checked : box17503_3_gram176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram175_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram176_run (by decide +kernel)

private def box17503_3_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram175_right.bind (run row17503Orientation.signs 8 0x92769285728582949543924354a142a1a251425182a021a042985187a087927682a597a4938487a175a174a154a172a174814381a25153a851a8518787a384a1a381a081))).map Grid.toRows)
private def box17503_3_gram177_run0 : Option (Grid 11) := box17503_3_gram177_run0Rows.map Grid.ofRows
private theorem box17503_3_gram177_run0_eq : (box17503_3_gram175_right.bind (run row17503Orientation.signs 8 0x92769285728582949543924354a142a1a251425182a021a042985187a087927682a597a4938487a175a174a154a172a174814381a25153a851a8518787a384a1a381a081)) = box17503_3_gram177_run0 := by decide +kernel

private def box17503_3_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram177_run0.bind (run row17503Orientation.signs 8 0x92769285728582949543924354a142a1a251425182a021a042985187a087927682a597a4938487a175a174a154a172a174814381))).map Grid.toRows)
private def box17503_3_gram177_run8 : Option (Grid 11) := box17503_3_gram177_run8Rows.map Grid.ofRows
private theorem box17503_3_gram177_run8_eq : (box17503_3_gram177_run0.bind (run row17503Orientation.signs 8 0x92769285728582949543924354a142a1a251425182a021a042985187a087927682a597a4938487a175a174a154a172a174814381)) = box17503_3_gram177_run8 := by decide +kernel

private def box17503_3_gram177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram177_run8.bind (run row17503Orientation.signs 8 0x92769285728582949543924354a142a1a251425182a021a042985187a087927682a597a4))).map Grid.toRows)
private def box17503_3_gram177_run16 : Option (Grid 11) := box17503_3_gram177_run16Rows.map Grid.ofRows
private theorem box17503_3_gram177_run16_eq : (box17503_3_gram177_run8.bind (run row17503Orientation.signs 8 0x92769285728582949543924354a142a1a251425182a021a042985187a087927682a597a4)) = box17503_3_gram177_run16 := by decide +kernel

private def box17503_3_gram177_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram177_run16.bind (run row17503Orientation.signs 8 0x92769285728582949543924354a142a1a2514251))).map Grid.toRows)
private def box17503_3_gram177_run24 : Option (Grid 11) := box17503_3_gram177_run24Rows.map Grid.ofRows
private theorem box17503_3_gram177_run24_eq : (box17503_3_gram177_run16.bind (run row17503Orientation.signs 8 0x92769285728582949543924354a142a1a2514251)) = box17503_3_gram177_run24 := by decide +kernel

private def box17503_3_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram177_run24.bind (run row17503Orientation.signs 2 0x92769285))).map Grid.toRows)
private def box17503_3_gram177_run32 : Option (Grid 11) := box17503_3_gram177_run32Rows.map Grid.ofRows
private theorem box17503_3_gram177_run32_eq : (box17503_3_gram177_run24.bind (run row17503Orientation.signs 2 0x92769285)) = box17503_3_gram177_run32 := by decide +kernel

private theorem box17503_3_gram177_run : box17503_3_gram175_right.bind (run row17503Orientation.signs 34 0x92769285728582949543924354a142a1a251425182a021a042985187a087927682a597a4938487a175a174a154a172a174814381a25153a851a8518787a384a1a381a081) = box17503_3_gram177_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x92769285728582949543924354a142a1a251425182a021a042985187a087927682a597a4938487a175a174a154a172a174814381a25153a851a8518787a384a1a381a081 box17503_3_gram177_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x92769285728582949543924354a142a1a251425182a021a042985187a087927682a597a4938487a175a174a154a172a174814381 box17503_3_gram177_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x92769285728582949543924354a142a1a251425182a021a042985187a087927682a597a4 box17503_3_gram177_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x92769285728582949543924354a142a1a2514251 box17503_3_gram177_run24_eq (box17503_3_gram177_run32_eq))))

def box17503_3_gram177 : Tree 11 := .close 34 0x92769285728582949543924354a142a1a251425182a021a042985187a087927682a597a4938487a175a174a154a172a174814381a25153a851a8518787a384a1a381a081
private theorem box17503_3_gram177_checked : box17503_3_gram177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram175_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram177_run (by decide +kernel)

def box17503_3_gram175 : Tree 11 := .split 5 0x75a1512051a850a8a081 8 10 (-131618257127875) box17503_3_gram176 box17503_3_gram177
private theorem box17503_3_gram175_checked : box17503_3_gram175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram173_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram175_run box17503_3_gram175_left_eq box17503_3_gram175_right_eq box17503_3_gram176_checked box17503_3_gram177_checked

def box17503_3_gram173 : Tree 11 := .split 5 0xa0414031438184a18031 1 10 (54435532648122) box17503_3_gram174 box17503_3_gram175
private theorem box17503_3_gram173_checked : box17503_3_gram173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram172_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram173_run box17503_3_gram173_left_eq box17503_3_gram173_right_eq box17503_3_gram174_checked box17503_3_gram175_checked

private def box17503_3_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram172_right.bind (run row17503Orientation.signs 3 0xa08184318031))).map Grid.toRows)
private def box17503_3_gram178_run0 : Option (Grid 11) := box17503_3_gram178_run0Rows.map Grid.ofRows
private theorem box17503_3_gram178_run0_eq : (box17503_3_gram172_right.bind (run row17503Orientation.signs 3 0xa08184318031)) = box17503_3_gram178_run0 := by decide +kernel

private theorem box17503_3_gram178_run : box17503_3_gram172_right.bind (run row17503Orientation.signs 3 0xa08184318031) = box17503_3_gram178_run0 :=
  box17503_3_gram178_run0_eq

private def box17503_3_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram178_run0 0 0 1 10 (54435532648122) false).map Grid.toRows)
private def box17503_3_gram178_left : Option (Grid 11) := box17503_3_gram178_leftRows.map Grid.ofRows
private theorem box17503_3_gram178_left_eq : splitChild? row17503Orientation.signs box17503_3_gram178_run0 0 0 1 10 (54435532648122) false = box17503_3_gram178_left := by decide +kernel

private def box17503_3_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram178_run0 0 0 1 10 (54435532648122) true).map Grid.toRows)
private def box17503_3_gram178_right : Option (Grid 11) := box17503_3_gram178_rightRows.map Grid.ofRows
private theorem box17503_3_gram178_right_eq : splitChild? row17503Orientation.signs box17503_3_gram178_run0 0 0 1 10 (54435532648122) true = box17503_3_gram178_right := by decide +kernel

private def box17503_3_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram178_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_3_gram179_run0 : Option (Grid 11) := box17503_3_gram179_run0Rows.map Grid.ofRows
private theorem box17503_3_gram179_run0_eq : (box17503_3_gram178_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_3_gram179_run0 := by decide +kernel

private theorem box17503_3_gram179_run : box17503_3_gram178_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_3_gram179_run0 :=
  box17503_3_gram179_run0_eq

private def box17503_3_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram179_run0 0 0 8 10 (-131618257127875) false).map Grid.toRows)
private def box17503_3_gram179_left : Option (Grid 11) := box17503_3_gram179_leftRows.map Grid.ofRows
private theorem box17503_3_gram179_left_eq : splitChild? row17503Orientation.signs box17503_3_gram179_run0 0 0 8 10 (-131618257127875) false = box17503_3_gram179_left := by decide +kernel

private def box17503_3_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram179_run0 0 0 8 10 (-131618257127875) true).map Grid.toRows)
private def box17503_3_gram179_right : Option (Grid 11) := box17503_3_gram179_rightRows.map Grid.ofRows
private theorem box17503_3_gram179_right_eq : splitChild? row17503Orientation.signs box17503_3_gram179_run0 0 0 8 10 (-131618257127875) true = box17503_3_gram179_right := by decide +kernel

private def box17503_3_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram179_left.bind (run row17503Orientation.signs 8 0xa21021a99276a97497a1a251725121a097a475a174a17451a25151a875a154a1a941512051a850a8918484a1a081))).map Grid.toRows)
private def box17503_3_gram180_run0 : Option (Grid 11) := box17503_3_gram180_run0Rows.map Grid.ofRows
private theorem box17503_3_gram180_run0_eq : (box17503_3_gram179_left.bind (run row17503Orientation.signs 8 0xa21021a99276a97497a1a251725121a097a475a174a17451a25151a875a154a1a941512051a850a8918484a1a081)) = box17503_3_gram180_run0 := by decide +kernel

private def box17503_3_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram180_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a97497a1a251725121a097a475a174a17451a25151a875a1))).map Grid.toRows)
private def box17503_3_gram180_run8 : Option (Grid 11) := box17503_3_gram180_run8Rows.map Grid.ofRows
private theorem box17503_3_gram180_run8_eq : (box17503_3_gram180_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a97497a1a251725121a097a475a174a17451a25151a875a1)) = box17503_3_gram180_run8 := by decide +kernel

private def box17503_3_gram180_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram180_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a97497a1a2517251))).map Grid.toRows)
private def box17503_3_gram180_run16 : Option (Grid 11) := box17503_3_gram180_run16Rows.map Grid.ofRows
private theorem box17503_3_gram180_run16_eq : (box17503_3_gram180_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a97497a1a2517251)) = box17503_3_gram180_run16 := by decide +kernel

private theorem box17503_3_gram180_run : box17503_3_gram179_left.bind (run row17503Orientation.signs 23 0xa21021a99276a97497a1a251725121a097a475a174a17451a25151a875a154a1a941512051a850a8918484a1a081) = box17503_3_gram180_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa21021a99276a97497a1a251725121a097a475a174a17451a25151a875a154a1a941512051a850a8918484a1a081 box17503_3_gram180_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a97497a1a251725121a097a475a174a17451a25151a875a1 box17503_3_gram180_run8_eq (box17503_3_gram180_run16_eq))

def box17503_3_gram180 : Tree 11 := .close 23 0xa21021a99276a97497a1a251725121a097a475a174a17451a25151a875a154a1a941512051a850a8918484a1a081
private theorem box17503_3_gram180_checked : box17503_3_gram180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram179_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram180_run (by decide +kernel)

private def box17503_3_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram179_right.bind (run row17503Orientation.signs 8 0x8051512021a950879276a97487a174a1a251725121a097a471a4875375a174a17451a25151a875a154a1512053a851a850a8))).map Grid.toRows)
private def box17503_3_gram181_run0 : Option (Grid 11) := box17503_3_gram181_run0Rows.map Grid.ofRows
private theorem box17503_3_gram181_run0_eq : (box17503_3_gram179_right.bind (run row17503Orientation.signs 8 0x8051512021a950879276a97487a174a1a251725121a097a471a4875375a174a17451a25151a875a154a1512053a851a850a8)) = box17503_3_gram181_run0 := by decide +kernel

private def box17503_3_gram181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram181_run0.bind (run row17503Orientation.signs 8 0x8051512021a950879276a97487a174a1a251725121a097a471a4875375a174a17451))).map Grid.toRows)
private def box17503_3_gram181_run8 : Option (Grid 11) := box17503_3_gram181_run8Rows.map Grid.ofRows
private theorem box17503_3_gram181_run8_eq : (box17503_3_gram181_run0.bind (run row17503Orientation.signs 8 0x8051512021a950879276a97487a174a1a251725121a097a471a4875375a174a17451)) = box17503_3_gram181_run8 := by decide +kernel

private def box17503_3_gram181_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram181_run8.bind (run row17503Orientation.signs 8 0x8051512021a950879276a97487a174a1a251))).map Grid.toRows)
private def box17503_3_gram181_run16 : Option (Grid 11) := box17503_3_gram181_run16Rows.map Grid.ofRows
private theorem box17503_3_gram181_run16_eq : (box17503_3_gram181_run8.bind (run row17503Orientation.signs 8 0x8051512021a950879276a97487a174a1a251)) = box17503_3_gram181_run16 := by decide +kernel

private def box17503_3_gram181_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram181_run16.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_3_gram181_run24 : Option (Grid 11) := box17503_3_gram181_run24Rows.map Grid.ofRows
private theorem box17503_3_gram181_run24_eq : (box17503_3_gram181_run16.bind (run row17503Orientation.signs 1 0x8051)) = box17503_3_gram181_run24 := by decide +kernel

private theorem box17503_3_gram181_run : box17503_3_gram179_right.bind (run row17503Orientation.signs 25 0x8051512021a950879276a97487a174a1a251725121a097a471a4875375a174a17451a25151a875a154a1512053a851a850a8) = box17503_3_gram181_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x8051512021a950879276a97487a174a1a251725121a097a471a4875375a174a17451a25151a875a154a1512053a851a850a8 box17503_3_gram181_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x8051512021a950879276a97487a174a1a251725121a097a471a4875375a174a17451 box17503_3_gram181_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x8051512021a950879276a97487a174a1a251 box17503_3_gram181_run16_eq (box17503_3_gram181_run24_eq)))

def box17503_3_gram181 : Tree 11 := .close 25 0x8051512021a950879276a97487a174a1a251725121a097a471a4875375a174a17451a25151a875a154a1512053a851a850a8
private theorem box17503_3_gram181_checked : box17503_3_gram181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram179_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram181_run (by decide +kernel)

def box17503_3_gram179 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-131618257127875) box17503_3_gram180 box17503_3_gram181
private theorem box17503_3_gram179_checked : box17503_3_gram179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram178_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram179_run box17503_3_gram179_left_eq box17503_3_gram179_right_eq box17503_3_gram180_checked box17503_3_gram181_checked

private theorem box17503_3_gram182_run : box17503_3_gram178_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram178_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram178_right

private def box17503_3_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram178_right 0 0 8 10 (-131618257127875) false).map Grid.toRows)
private def box17503_3_gram182_left : Option (Grid 11) := box17503_3_gram182_leftRows.map Grid.ofRows
private theorem box17503_3_gram182_left_eq : splitChild? row17503Orientation.signs box17503_3_gram178_right 0 0 8 10 (-131618257127875) false = box17503_3_gram182_left := by decide +kernel

private def box17503_3_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram178_right 0 0 8 10 (-131618257127875) true).map Grid.toRows)
private def box17503_3_gram182_right : Option (Grid 11) := box17503_3_gram182_rightRows.map Grid.ofRows
private theorem box17503_3_gram182_right_eq : splitChild? row17503Orientation.signs box17503_3_gram178_right 0 0 8 10 (-131618257127875) true = box17503_3_gram182_right := by decide +kernel

private def box17503_3_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram182_left.bind (run row17503Orientation.signs 8 0x512050a8a04140314381a9419041a285918484a140a1a081))).map Grid.toRows)
private def box17503_3_gram183_run0 : Option (Grid 11) := box17503_3_gram183_run0Rows.map Grid.ofRows
private theorem box17503_3_gram183_run0_eq : (box17503_3_gram182_left.bind (run row17503Orientation.signs 8 0x512050a8a04140314381a9419041a285918484a140a1a081)) = box17503_3_gram183_run0 := by decide +kernel

private def box17503_3_gram183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram183_run0.bind (run row17503Orientation.signs 4 0x512050a8a0414031))).map Grid.toRows)
private def box17503_3_gram183_run8 : Option (Grid 11) := box17503_3_gram183_run8Rows.map Grid.ofRows
private theorem box17503_3_gram183_run8_eq : (box17503_3_gram183_run0.bind (run row17503Orientation.signs 4 0x512050a8a0414031)) = box17503_3_gram183_run8 := by decide +kernel

private theorem box17503_3_gram183_run : box17503_3_gram182_left.bind (run row17503Orientation.signs 12 0x512050a8a04140314381a9419041a285918484a140a1a081) = box17503_3_gram183_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x512050a8a04140314381a9419041a285918484a140a1a081 box17503_3_gram183_run0_eq (box17503_3_gram183_run8_eq)

private def box17503_3_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram183_run8 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram183_left : Option (Grid 11) := box17503_3_gram183_leftRows.map Grid.ofRows
private theorem box17503_3_gram183_left_eq : splitChild? row17503Orientation.signs box17503_3_gram183_run8 0 0 1 8 (183490397521799) false = box17503_3_gram183_left := by decide +kernel

private def box17503_3_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram183_run8 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram183_right : Option (Grid 11) := box17503_3_gram183_rightRows.map Grid.ofRows
private theorem box17503_3_gram183_right_eq : splitChild? row17503Orientation.signs box17503_3_gram183_run8 0 0 1 8 (183490397521799) true = box17503_3_gram183_right := by decide +kernel

private def box17503_3_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram183_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8908484a190a140a1a0818031))).map Grid.toRows)
private def box17503_3_gram184_run0 : Option (Grid 11) := box17503_3_gram184_run0Rows.map Grid.ofRows
private theorem box17503_3_gram184_run0_eq : (box17503_3_gram183_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8908484a190a140a1a0818031)) = box17503_3_gram184_run0 := by decide +kernel

private def box17503_3_gram184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram184_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a25121a0))).map Grid.toRows)
private def box17503_3_gram184_run8 : Option (Grid 11) := box17503_3_gram184_run8Rows.map Grid.ofRows
private theorem box17503_3_gram184_run8_eq : (box17503_3_gram184_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a25121a0)) = box17503_3_gram184_run8 := by decide +kernel

private theorem box17503_3_gram184_run : box17503_3_gram183_left.bind (run row17503Orientation.signs 14 0x927697a192a172a1a25121a0a98051a8908484a190a140a1a0818031) = box17503_3_gram184_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927697a192a172a1a25121a0a98051a8908484a190a140a1a0818031 box17503_3_gram184_run0_eq (box17503_3_gram184_run8_eq)

def box17503_3_gram184 : Tree 11 := .close 14 0x927697a192a172a1a25121a0a98051a8908484a190a140a1a0818031
private theorem box17503_3_gram184_checked : box17503_3_gram184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram183_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram184_run (by decide +kernel)

private def box17503_3_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram183_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8918484a1a981a08184318031))).map Grid.toRows)
private def box17503_3_gram185_run0 : Option (Grid 11) := box17503_3_gram185_run0Rows.map Grid.ofRows
private theorem box17503_3_gram185_run0_eq : (box17503_3_gram183_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8918484a1a981a08184318031)) = box17503_3_gram185_run0 := by decide +kernel

private def box17503_3_gram185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram185_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a05120))).map Grid.toRows)
private def box17503_3_gram185_run8 : Option (Grid 11) := box17503_3_gram185_run8Rows.map Grid.ofRows
private theorem box17503_3_gram185_run8_eq : (box17503_3_gram185_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a05120)) = box17503_3_gram185_run8 := by decide +kernel

private theorem box17503_3_gram185_run : box17503_3_gram183_right.bind (run row17503Orientation.signs 15 0x927697a192a172a1a25121a0512051a850a8918484a1a981a08184318031) = box17503_3_gram185_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a172a1a25121a0512051a850a8918484a1a981a08184318031 box17503_3_gram185_run0_eq (box17503_3_gram185_run8_eq)

def box17503_3_gram185 : Tree 11 := .close 15 0x927697a192a172a1a25121a0512051a850a8918484a1a981a08184318031
private theorem box17503_3_gram185_checked : box17503_3_gram185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram183_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram185_run (by decide +kernel)

def box17503_3_gram183 : Tree 11 := .split 12 0x512050a8a04140314381a9419041a285918484a140a1a081 1 8 (183490397521799) box17503_3_gram184 box17503_3_gram185
private theorem box17503_3_gram183_checked : box17503_3_gram183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram182_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram183_run box17503_3_gram183_left_eq box17503_3_gram183_right_eq box17503_3_gram184_checked box17503_3_gram185_checked

private def box17503_3_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram182_right.bind (run row17503Orientation.signs 8 0x75a1512050a8a0414031438151a884a1))).map Grid.toRows)
private def box17503_3_gram186_run0 : Option (Grid 11) := box17503_3_gram186_run0Rows.map Grid.ofRows
private theorem box17503_3_gram186_run0_eq : (box17503_3_gram182_right.bind (run row17503Orientation.signs 8 0x75a1512050a8a0414031438151a884a1)) = box17503_3_gram186_run0 := by decide +kernel

private theorem box17503_3_gram186_run : box17503_3_gram182_right.bind (run row17503Orientation.signs 8 0x75a1512050a8a0414031438151a884a1) = box17503_3_gram186_run0 :=
  box17503_3_gram186_run0_eq

private def box17503_3_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram186_run0 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram186_left : Option (Grid 11) := box17503_3_gram186_leftRows.map Grid.ofRows
private theorem box17503_3_gram186_left_eq : splitChild? row17503Orientation.signs box17503_3_gram186_run0 0 0 1 8 (183490397521799) false = box17503_3_gram186_left := by decide +kernel

private def box17503_3_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram186_run0 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram186_right : Option (Grid 11) := box17503_3_gram186_rightRows.map Grid.ofRows
private theorem box17503_3_gram186_right_eq : splitChild? row17503Orientation.signs box17503_3_gram186_run0 0 0 1 8 (183490397521799) true = box17503_3_gram186_right := by decide +kernel

private def box17503_3_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram186_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a172a1a251a941215051a850a85187918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_3_gram187_run0 : Option (Grid 11) := box17503_3_gram187_run0Rows.map Grid.ofRows
private theorem box17503_3_gram187_run0_eq : (box17503_3_gram186_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a172a1a251a941215051a850a85187918487a384a1a381a0818031)) = box17503_3_gram187_run0 := by decide +kernel

private def box17503_3_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram187_run0.bind (run row17503Orientation.signs 8 0x21a7729697a192a172a1a251a941215051a8))).map Grid.toRows)
private def box17503_3_gram187_run8 : Option (Grid 11) := box17503_3_gram187_run8Rows.map Grid.ofRows
private theorem box17503_3_gram187_run8_eq : (box17503_3_gram187_run0.bind (run row17503Orientation.signs 8 0x21a7729697a192a172a1a251a941215051a8)) = box17503_3_gram187_run8 := by decide +kernel

private def box17503_3_gram187_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram187_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_3_gram187_run16 : Option (Grid 11) := box17503_3_gram187_run16Rows.map Grid.ofRows
private theorem box17503_3_gram187_run16_eq : (box17503_3_gram187_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_3_gram187_run16 := by decide +kernel

private theorem box17503_3_gram187_run : box17503_3_gram186_left.bind (run row17503Orientation.signs 17 0x21a7729697a192a172a1a251a941215051a850a85187918487a384a1a381a0818031) = box17503_3_gram187_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a7729697a192a172a1a251a941215051a850a85187918487a384a1a381a0818031 box17503_3_gram187_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a7729697a192a172a1a251a941215051a8 box17503_3_gram187_run8_eq (box17503_3_gram187_run16_eq))

def box17503_3_gram187 : Tree 11 := .close 17 0x21a7729697a192a172a1a251a941215051a850a85187918487a384a1a381a0818031
private theorem box17503_3_gram187_checked : box17503_3_gram187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram186_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram187_run (by decide +kernel)

private def box17503_3_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram186_right.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a0a980321021a951a8429692769384908497a154a172a14381a251a9419041403121a0512091a851a850a884a140a14381a08184318031))).map Grid.toRows)
private def box17503_3_gram188_run0 : Option (Grid 11) := box17503_3_gram188_run0Rows.map Grid.ofRows
private theorem box17503_3_gram188_run0_eq : (box17503_3_gram186_right.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a0a980321021a951a8429692769384908497a154a172a14381a251a9419041403121a0512091a851a850a884a140a14381a08184318031)) = box17503_3_gram188_run0 := by decide +kernel

private def box17503_3_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram188_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a0a980321021a951a8429692769384908497a154a172a14381a251a9419041403121a0512091a8))).map Grid.toRows)
private def box17503_3_gram188_run8 : Option (Grid 11) := box17503_3_gram188_run8Rows.map Grid.ofRows
private theorem box17503_3_gram188_run8_eq : (box17503_3_gram188_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a0a980321021a951a8429692769384908497a154a172a14381a251a9419041403121a0512091a8)) = box17503_3_gram188_run8 := by decide +kernel

private def box17503_3_gram188_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram188_run8.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a0a980321021a951a8429692769384908497a154a172a1))).map Grid.toRows)
private def box17503_3_gram188_run16 : Option (Grid 11) := box17503_3_gram188_run16Rows.map Grid.ofRows
private theorem box17503_3_gram188_run16_eq : (box17503_3_gram188_run8.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a0a980321021a951a8429692769384908497a154a172a1)) = box17503_3_gram188_run16 := by decide +kernel

private def box17503_3_gram188_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram188_run16.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a0a980321021a9))).map Grid.toRows)
private def box17503_3_gram188_run24 : Option (Grid 11) := box17503_3_gram188_run24Rows.map Grid.ofRows
private theorem box17503_3_gram188_run24_eq : (box17503_3_gram188_run16.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a0a980321021a9)) = box17503_3_gram188_run24 := by decide +kernel

private def box17503_3_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram188_run24.bind (run row17503Orientation.signs 1 0x4392))).map Grid.toRows)
private def box17503_3_gram188_run32 : Option (Grid 11) := box17503_3_gram188_run32Rows.map Grid.ofRows
private theorem box17503_3_gram188_run32_eq : (box17503_3_gram188_run24.bind (run row17503Orientation.signs 1 0x4392)) = box17503_3_gram188_run32 := by decide +kernel

private theorem box17503_3_gram188_run : box17503_3_gram186_right.bind (run row17503Orientation.signs 33 0x439292a142a1a251425121a0a980321021a951a8429692769384908497a154a172a14381a251a9419041403121a0512091a851a850a884a140a14381a08184318031) = box17503_3_gram188_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x439292a142a1a251425121a0a980321021a951a8429692769384908497a154a172a14381a251a9419041403121a0512091a851a850a884a140a14381a08184318031 box17503_3_gram188_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x439292a142a1a251425121a0a980321021a951a8429692769384908497a154a172a14381a251a9419041403121a0512091a8 box17503_3_gram188_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x439292a142a1a251425121a0a980321021a951a8429692769384908497a154a172a1 box17503_3_gram188_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x439292a142a1a251425121a0a980321021a9 box17503_3_gram188_run24_eq (box17503_3_gram188_run32_eq))))

def box17503_3_gram188 : Tree 11 := .close 33 0x439292a142a1a251425121a0a980321021a951a8429692769384908497a154a172a14381a251a9419041403121a0512091a851a850a884a140a14381a08184318031
private theorem box17503_3_gram188_checked : box17503_3_gram188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram186_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram188_run (by decide +kernel)

def box17503_3_gram186 : Tree 11 := .split 8 0x75a1512050a8a0414031438151a884a1 1 8 (183490397521799) box17503_3_gram187 box17503_3_gram188
private theorem box17503_3_gram186_checked : box17503_3_gram186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram182_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram186_run box17503_3_gram186_left_eq box17503_3_gram186_right_eq box17503_3_gram187_checked box17503_3_gram188_checked

def box17503_3_gram182 : Tree 11 := .split 0 0x0 8 10 (-131618257127875) box17503_3_gram183 box17503_3_gram186
private theorem box17503_3_gram182_checked : box17503_3_gram182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram178_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram182_run box17503_3_gram182_left_eq box17503_3_gram182_right_eq box17503_3_gram183_checked box17503_3_gram186_checked

def box17503_3_gram178 : Tree 11 := .split 3 0xa08184318031 1 10 (54435532648122) box17503_3_gram179 box17503_3_gram182
private theorem box17503_3_gram178_checked : box17503_3_gram178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram172_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram178_run box17503_3_gram178_left_eq box17503_3_gram178_right_eq box17503_3_gram179_checked box17503_3_gram182_checked

def box17503_3_gram172 : Tree 11 := .split 2 0x75a8a285 1 8 (171043600849265) box17503_3_gram173 box17503_3_gram178
private theorem box17503_3_gram172_checked : box17503_3_gram172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram171_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram172_run box17503_3_gram172_left_eq box17503_3_gram172_right_eq box17503_3_gram173_checked box17503_3_gram178_checked

private theorem box17503_3_gram189_run : box17503_3_gram171_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram171_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram171_right

private def box17503_3_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram171_right 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram189_left : Option (Grid 11) := box17503_3_gram189_leftRows.map Grid.ofRows
private theorem box17503_3_gram189_left_eq : splitChild? row17503Orientation.signs box17503_3_gram171_right 0 0 1 8 (171043600849265) false = box17503_3_gram189_left := by decide +kernel

private def box17503_3_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram171_right 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram189_right : Option (Grid 11) := box17503_3_gram189_rightRows.map Grid.ofRows
private theorem box17503_3_gram189_right_eq : splitChild? row17503Orientation.signs box17503_3_gram171_right 0 0 1 8 (171043600849265) true = box17503_3_gram189_right := by decide +kernel

private def box17503_3_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram189_left.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a2514251a92121a021a9518742969276a97475a174a154a197817481a251725175a851a85187a08787a1a08175a870a887a39183a08384a1a3819381a0818031))).map Grid.toRows)
private def box17503_3_gram190_run0 : Option (Grid 11) := box17503_3_gram190_run0Rows.map Grid.ofRows
private theorem box17503_3_gram190_run0_eq : (box17503_3_gram189_left.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a2514251a92121a021a9518742969276a97475a174a154a197817481a251725175a851a85187a08787a1a08175a870a887a39183a08384a1a3819381a0818031)) = box17503_3_gram190_run0 := by decide +kernel

private def box17503_3_gram190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram190_run0.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a2514251a92121a021a9518742969276a97475a174a154a197817481a251725175a851a85187a08787a1a08175a870a8))).map Grid.toRows)
private def box17503_3_gram190_run8 : Option (Grid 11) := box17503_3_gram190_run8Rows.map Grid.ofRows
private theorem box17503_3_gram190_run8_eq : (box17503_3_gram190_run0.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a2514251a92121a021a9518742969276a97475a174a154a197817481a251725175a851a85187a08787a1a08175a870a8)) = box17503_3_gram190_run8 := by decide +kernel

private def box17503_3_gram190_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram190_run8.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a2514251a92121a021a9518742969276a97475a174a154a197817481a2517251))).map Grid.toRows)
private def box17503_3_gram190_run16 : Option (Grid 11) := box17503_3_gram190_run16Rows.map Grid.ofRows
private theorem box17503_3_gram190_run16_eq : (box17503_3_gram190_run8.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a2514251a92121a021a9518742969276a97475a174a154a197817481a2517251)) = box17503_3_gram190_run16 := by decide +kernel

private def box17503_3_gram190_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram190_run16.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a2514251a92121a021a9518742969276))).map Grid.toRows)
private def box17503_3_gram190_run24 : Option (Grid 11) := box17503_3_gram190_run24Rows.map Grid.ofRows
private theorem box17503_3_gram190_run24_eq : (box17503_3_gram190_run16.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a2514251a92121a021a9518742969276)) = box17503_3_gram190_run24 := by decide +kernel

private def box17503_3_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram190_run24.bind (run row17503Orientation.signs 4 0xa192a94292a142a1))).map Grid.toRows)
private def box17503_3_gram190_run32 : Option (Grid 11) := box17503_3_gram190_run32Rows.map Grid.ofRows
private theorem box17503_3_gram190_run32_eq : (box17503_3_gram190_run24.bind (run row17503Orientation.signs 4 0xa192a94292a142a1)) = box17503_3_gram190_run32 := by decide +kernel

private theorem box17503_3_gram190_run : box17503_3_gram189_left.bind (run row17503Orientation.signs 36 0xa192a94292a142a1a2514251a92121a021a9518742969276a97475a174a154a197817481a251725175a851a85187a08787a1a08175a870a887a39183a08384a1a3819381a0818031) = box17503_3_gram190_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa192a94292a142a1a2514251a92121a021a9518742969276a97475a174a154a197817481a251725175a851a85187a08787a1a08175a870a887a39183a08384a1a3819381a0818031 box17503_3_gram190_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa192a94292a142a1a2514251a92121a021a9518742969276a97475a174a154a197817481a251725175a851a85187a08787a1a08175a870a8 box17503_3_gram190_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa192a94292a142a1a2514251a92121a021a9518742969276a97475a174a154a197817481a2517251 box17503_3_gram190_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa192a94292a142a1a2514251a92121a021a9518742969276 box17503_3_gram190_run24_eq (box17503_3_gram190_run32_eq))))

def box17503_3_gram190 : Tree 11 := .close 36 0xa192a94292a142a1a2514251a92121a021a9518742969276a97475a174a154a197817481a251725175a851a85187a08787a1a08175a870a887a39183a08384a1a3819381a0818031
private theorem box17503_3_gram190_checked : box17503_3_gram190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram189_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram190_run (by decide +kernel)

private def box17503_3_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram189_right.bind (run row17503Orientation.signs 3 0xa08184318031))).map Grid.toRows)
private def box17503_3_gram191_run0 : Option (Grid 11) := box17503_3_gram191_run0Rows.map Grid.ofRows
private theorem box17503_3_gram191_run0_eq : (box17503_3_gram189_right.bind (run row17503Orientation.signs 3 0xa08184318031)) = box17503_3_gram191_run0 := by decide +kernel

private theorem box17503_3_gram191_run : box17503_3_gram189_right.bind (run row17503Orientation.signs 3 0xa08184318031) = box17503_3_gram191_run0 :=
  box17503_3_gram191_run0_eq

private def box17503_3_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram191_run0 0 0 8 10 (-105890682301291) false).map Grid.toRows)
private def box17503_3_gram191_left : Option (Grid 11) := box17503_3_gram191_leftRows.map Grid.ofRows
private theorem box17503_3_gram191_left_eq : splitChild? row17503Orientation.signs box17503_3_gram191_run0 0 0 8 10 (-105890682301291) false = box17503_3_gram191_left := by decide +kernel

private def box17503_3_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram191_run0 0 0 8 10 (-105890682301291) true).map Grid.toRows)
private def box17503_3_gram191_right : Option (Grid 11) := box17503_3_gram191_rightRows.map Grid.ofRows
private theorem box17503_3_gram191_right_eq : splitChild? row17503Orientation.signs box17503_3_gram191_run0 0 0 8 10 (-105890682301291) true = box17503_3_gram191_right := by decide +kernel

private def box17503_3_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram191_left.bind (run row17503Orientation.signs 8 0x75a140315183438175a853a851a884a1a381))).map Grid.toRows)
private def box17503_3_gram192_run0 : Option (Grid 11) := box17503_3_gram192_run0Rows.map Grid.ofRows
private theorem box17503_3_gram192_run0_eq : (box17503_3_gram191_left.bind (run row17503Orientation.signs 8 0x75a140315183438175a853a851a884a1a381)) = box17503_3_gram192_run0 := by decide +kernel

private def box17503_3_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram192_run0.bind (run row17503Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box17503_3_gram192_run8 : Option (Grid 11) := box17503_3_gram192_run8Rows.map Grid.ofRows
private theorem box17503_3_gram192_run8_eq : (box17503_3_gram192_run0.bind (run row17503Orientation.signs 1 0x75a1)) = box17503_3_gram192_run8 := by decide +kernel

private theorem box17503_3_gram192_run : box17503_3_gram191_left.bind (run row17503Orientation.signs 9 0x75a140315183438175a853a851a884a1a381) = box17503_3_gram192_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x75a140315183438175a853a851a884a1a381 box17503_3_gram192_run0_eq (box17503_3_gram192_run8_eq)

private def box17503_3_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram192_run8 0 0 1 10 (54435532648122) false).map Grid.toRows)
private def box17503_3_gram192_left : Option (Grid 11) := box17503_3_gram192_leftRows.map Grid.ofRows
private theorem box17503_3_gram192_left_eq : splitChild? row17503Orientation.signs box17503_3_gram192_run8 0 0 1 10 (54435532648122) false = box17503_3_gram192_left := by decide +kernel

private def box17503_3_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram192_run8 0 0 1 10 (54435532648122) true).map Grid.toRows)
private def box17503_3_gram192_right : Option (Grid 11) := box17503_3_gram192_rightRows.map Grid.ofRows
private theorem box17503_3_gram192_right_eq : splitChild? row17503Orientation.signs box17503_3_gram192_run8 0 0 1 10 (54435532648122) true = box17503_3_gram192_right := by decide +kernel

private def box17503_3_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram192_left.bind (run row17503Orientation.signs 8 0x9285829495439243934254a192a142a1a251425182a021a042985187a087927682a597a471a4938487a175a174a154a172a143817451a25153a851a8a98487a384a154a1a381a081a041))).map Grid.toRows)
private def box17503_3_gram193_run0 : Option (Grid 11) := box17503_3_gram193_run0Rows.map Grid.ofRows
private theorem box17503_3_gram193_run0_eq : (box17503_3_gram192_left.bind (run row17503Orientation.signs 8 0x9285829495439243934254a192a142a1a251425182a021a042985187a087927682a597a471a4938487a175a174a154a172a143817451a25153a851a8a98487a384a154a1a381a081a041)) = box17503_3_gram193_run0 := by decide +kernel

private def box17503_3_gram193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram193_run0.bind (run row17503Orientation.signs 8 0x9285829495439243934254a192a142a1a251425182a021a042985187a087927682a597a471a4938487a175a174a154a172a143817451a25153a8))).map Grid.toRows)
private def box17503_3_gram193_run8 : Option (Grid 11) := box17503_3_gram193_run8Rows.map Grid.ofRows
private theorem box17503_3_gram193_run8_eq : (box17503_3_gram193_run0.bind (run row17503Orientation.signs 8 0x9285829495439243934254a192a142a1a251425182a021a042985187a087927682a597a471a4938487a175a174a154a172a143817451a25153a8)) = box17503_3_gram193_run8 := by decide +kernel

private def box17503_3_gram193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram193_run8.bind (run row17503Orientation.signs 8 0x9285829495439243934254a192a142a1a251425182a021a042985187a087927682a597a471a4938487a1))).map Grid.toRows)
private def box17503_3_gram193_run16 : Option (Grid 11) := box17503_3_gram193_run16Rows.map Grid.ofRows
private theorem box17503_3_gram193_run16_eq : (box17503_3_gram193_run8.bind (run row17503Orientation.signs 8 0x9285829495439243934254a192a142a1a251425182a021a042985187a087927682a597a471a4938487a1)) = box17503_3_gram193_run16 := by decide +kernel

private def box17503_3_gram193_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram193_run16.bind (run row17503Orientation.signs 8 0x9285829495439243934254a192a142a1a251425182a021a04298))).map Grid.toRows)
private def box17503_3_gram193_run24 : Option (Grid 11) := box17503_3_gram193_run24Rows.map Grid.ofRows
private theorem box17503_3_gram193_run24_eq : (box17503_3_gram193_run16.bind (run row17503Orientation.signs 8 0x9285829495439243934254a192a142a1a251425182a021a04298)) = box17503_3_gram193_run24 := by decide +kernel

private def box17503_3_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram193_run24.bind (run row17503Orientation.signs 5 0x92858294954392439342))).map Grid.toRows)
private def box17503_3_gram193_run32 : Option (Grid 11) := box17503_3_gram193_run32Rows.map Grid.ofRows
private theorem box17503_3_gram193_run32_eq : (box17503_3_gram193_run24.bind (run row17503Orientation.signs 5 0x92858294954392439342)) = box17503_3_gram193_run32 := by decide +kernel

private theorem box17503_3_gram193_run : box17503_3_gram192_left.bind (run row17503Orientation.signs 37 0x9285829495439243934254a192a142a1a251425182a021a042985187a087927682a597a471a4938487a175a174a154a172a143817451a25153a851a8a98487a384a154a1a381a081a041) = box17503_3_gram193_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x9285829495439243934254a192a142a1a251425182a021a042985187a087927682a597a471a4938487a175a174a154a172a143817451a25153a851a8a98487a384a154a1a381a081a041 box17503_3_gram193_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x9285829495439243934254a192a142a1a251425182a021a042985187a087927682a597a471a4938487a175a174a154a172a143817451a25153a8 box17503_3_gram193_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x9285829495439243934254a192a142a1a251425182a021a042985187a087927682a597a471a4938487a1 box17503_3_gram193_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x9285829495439243934254a192a142a1a251425182a021a04298 box17503_3_gram193_run24_eq (box17503_3_gram193_run32_eq))))

def box17503_3_gram193 : Tree 11 := .close 37 0x9285829495439243934254a192a142a1a251425182a021a042985187a087927682a597a471a4938487a175a174a154a172a143817451a25153a851a8a98487a384a154a1a381a081a041
private theorem box17503_3_gram193_checked : box17503_3_gram193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram192_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram193_run (by decide +kernel)

private def box17503_3_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram192_right.bind (run row17503Orientation.signs 8 0x439292a142a1a25142512130321021a94298927697a4a97474a1a251725121a082a597a471a475a174a154a1a0817451a251a041403151a89384518354a1438153a884a1a381))).map Grid.toRows)
private def box17503_3_gram194_run0 : Option (Grid 11) := box17503_3_gram194_run0Rows.map Grid.ofRows
private theorem box17503_3_gram194_run0_eq : (box17503_3_gram192_right.bind (run row17503Orientation.signs 8 0x439292a142a1a25142512130321021a94298927697a4a97474a1a251725121a082a597a471a475a174a154a1a0817451a251a041403151a89384518354a1438153a884a1a381)) = box17503_3_gram194_run0 := by decide +kernel

private def box17503_3_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram194_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a25142512130321021a94298927697a4a97474a1a251725121a082a597a471a475a174a154a1a0817451a251a0414031))).map Grid.toRows)
private def box17503_3_gram194_run8 : Option (Grid 11) := box17503_3_gram194_run8Rows.map Grid.ofRows
private theorem box17503_3_gram194_run8_eq : (box17503_3_gram194_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a25142512130321021a94298927697a4a97474a1a251725121a082a597a471a475a174a154a1a0817451a251a0414031)) = box17503_3_gram194_run8 := by decide +kernel

private def box17503_3_gram194_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram194_run8.bind (run row17503Orientation.signs 8 0x439292a142a1a25142512130321021a94298927697a4a97474a1a251725121a082a597a471a4))).map Grid.toRows)
private def box17503_3_gram194_run16 : Option (Grid 11) := box17503_3_gram194_run16Rows.map Grid.ofRows
private theorem box17503_3_gram194_run16_eq : (box17503_3_gram194_run8.bind (run row17503Orientation.signs 8 0x439292a142a1a25142512130321021a94298927697a4a97474a1a251725121a082a597a471a4)) = box17503_3_gram194_run16 := by decide +kernel

private def box17503_3_gram194_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram194_run16.bind (run row17503Orientation.signs 8 0x439292a142a1a25142512130321021a94298927697a4))).map Grid.toRows)
private def box17503_3_gram194_run24 : Option (Grid 11) := box17503_3_gram194_run24Rows.map Grid.ofRows
private theorem box17503_3_gram194_run24_eq : (box17503_3_gram194_run16.bind (run row17503Orientation.signs 8 0x439292a142a1a25142512130321021a94298927697a4)) = box17503_3_gram194_run24 := by decide +kernel

private def box17503_3_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram194_run24.bind (run row17503Orientation.signs 3 0x439292a142a1))).map Grid.toRows)
private def box17503_3_gram194_run32 : Option (Grid 11) := box17503_3_gram194_run32Rows.map Grid.ofRows
private theorem box17503_3_gram194_run32_eq : (box17503_3_gram194_run24.bind (run row17503Orientation.signs 3 0x439292a142a1)) = box17503_3_gram194_run32 := by decide +kernel

private theorem box17503_3_gram194_run : box17503_3_gram192_right.bind (run row17503Orientation.signs 35 0x439292a142a1a25142512130321021a94298927697a4a97474a1a251725121a082a597a471a475a174a154a1a0817451a251a041403151a89384518354a1438153a884a1a381) = box17503_3_gram194_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x439292a142a1a25142512130321021a94298927697a4a97474a1a251725121a082a597a471a475a174a154a1a0817451a251a041403151a89384518354a1438153a884a1a381 box17503_3_gram194_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x439292a142a1a25142512130321021a94298927697a4a97474a1a251725121a082a597a471a475a174a154a1a0817451a251a0414031 box17503_3_gram194_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x439292a142a1a25142512130321021a94298927697a4a97474a1a251725121a082a597a471a4 box17503_3_gram194_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x439292a142a1a25142512130321021a94298927697a4 box17503_3_gram194_run24_eq (box17503_3_gram194_run32_eq))))

def box17503_3_gram194 : Tree 11 := .close 35 0x439292a142a1a25142512130321021a94298927697a4a97474a1a251725121a082a597a471a475a174a154a1a0817451a251a041403151a89384518354a1438153a884a1a381
private theorem box17503_3_gram194_checked : box17503_3_gram194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram192_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram194_run (by decide +kernel)

def box17503_3_gram192 : Tree 11 := .split 9 0x75a140315183438175a853a851a884a1a381 1 10 (54435532648122) box17503_3_gram193 box17503_3_gram194
private theorem box17503_3_gram192_checked : box17503_3_gram192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram191_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram192_run box17503_3_gram192_left_eq box17503_3_gram192_right_eq box17503_3_gram193_checked box17503_3_gram194_checked

private def box17503_3_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram191_right.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a251a94121a05087927691a2a251725121a09276a974a251725121a05187a08797a471a487a174a17451a25187a575a154a19041403151a85183438153a8a08384a1a381))).map Grid.toRows)
private def box17503_3_gram195_run0 : Option (Grid 11) := box17503_3_gram195_run0Rows.map Grid.ofRows
private theorem box17503_3_gram195_run0_eq : (box17503_3_gram191_right.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a251a94121a05087927691a2a251725121a09276a974a251725121a05187a08797a471a487a174a17451a25187a575a154a19041403151a85183438153a8a08384a1a381)) = box17503_3_gram195_run0 := by decide +kernel

private def box17503_3_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram195_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a251a94121a05087927691a2a251725121a09276a974a251725121a05187a08797a471a487a174a17451a25187a575a154a19041))).map Grid.toRows)
private def box17503_3_gram195_run8 : Option (Grid 11) := box17503_3_gram195_run8Rows.map Grid.ofRows
private theorem box17503_3_gram195_run8_eq : (box17503_3_gram195_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a251a94121a05087927691a2a251725121a09276a974a251725121a05187a08797a471a487a174a17451a25187a575a154a19041)) = box17503_3_gram195_run8 := by decide +kernel

private def box17503_3_gram195_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram195_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a251a94121a05087927691a2a251725121a09276a974a251725121a05187a08797a471a4))).map Grid.toRows)
private def box17503_3_gram195_run16 : Option (Grid 11) := box17503_3_gram195_run16Rows.map Grid.ofRows
private theorem box17503_3_gram195_run16_eq : (box17503_3_gram195_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a251a94121a05087927691a2a251725121a09276a974a251725121a05187a08797a471a4)) = box17503_3_gram195_run16 := by decide +kernel

private def box17503_3_gram195_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram195_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a251a94121a05087927691a2a251725121a09276))).map Grid.toRows)
private def box17503_3_gram195_run24 : Option (Grid 11) := box17503_3_gram195_run24Rows.map Grid.ofRows
private theorem box17503_3_gram195_run24_eq : (box17503_3_gram195_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a251a94121a05087927691a2a251725121a09276)) = box17503_3_gram195_run24 := by decide +kernel

private def box17503_3_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram195_run24.bind (run row17503Orientation.signs 7 0x809490a2905292a190a1a251a941))).map Grid.toRows)
private def box17503_3_gram195_run32 : Option (Grid 11) := box17503_3_gram195_run32Rows.map Grid.ofRows
private theorem box17503_3_gram195_run32_eq : (box17503_3_gram195_run24.bind (run row17503Orientation.signs 7 0x809490a2905292a190a1a251a941)) = box17503_3_gram195_run32 := by decide +kernel

private theorem box17503_3_gram195_run : box17503_3_gram191_right.bind (run row17503Orientation.signs 39 0x809490a2905292a190a1a251a94121a05087927691a2a251725121a09276a974a251725121a05187a08797a471a487a174a17451a25187a575a154a19041403151a85183438153a8a08384a1a381) = box17503_3_gram195_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x809490a2905292a190a1a251a94121a05087927691a2a251725121a09276a974a251725121a05187a08797a471a487a174a17451a25187a575a154a19041403151a85183438153a8a08384a1a381 box17503_3_gram195_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x809490a2905292a190a1a251a94121a05087927691a2a251725121a09276a974a251725121a05187a08797a471a487a174a17451a25187a575a154a19041 box17503_3_gram195_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x809490a2905292a190a1a251a94121a05087927691a2a251725121a09276a974a251725121a05187a08797a471a4 box17503_3_gram195_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a190a1a251a94121a05087927691a2a251725121a09276 box17503_3_gram195_run24_eq (box17503_3_gram195_run32_eq))))

def box17503_3_gram195 : Tree 11 := .close 39 0x809490a2905292a190a1a251a94121a05087927691a2a251725121a09276a974a251725121a05187a08797a471a487a174a17451a25187a575a154a19041403151a85183438153a8a08384a1a381
private theorem box17503_3_gram195_checked : box17503_3_gram195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram191_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram195_run (by decide +kernel)

def box17503_3_gram191 : Tree 11 := .split 3 0xa08184318031 8 10 (-105890682301291) box17503_3_gram192 box17503_3_gram195
private theorem box17503_3_gram191_checked : box17503_3_gram191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram189_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram191_run box17503_3_gram191_left_eq box17503_3_gram191_right_eq box17503_3_gram192_checked box17503_3_gram195_checked

def box17503_3_gram189 : Tree 11 := .split 0 0x0 1 8 (171043600849265) box17503_3_gram190 box17503_3_gram191
private theorem box17503_3_gram189_checked : box17503_3_gram189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram171_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram189_run box17503_3_gram189_left_eq box17503_3_gram189_right_eq box17503_3_gram190_checked box17503_3_gram191_checked

def box17503_3_gram171 : Tree 11 := .split 0 0x0 8 10 (-118754469714583) box17503_3_gram172 box17503_3_gram189
theorem box17503_3_gram171_checked : box17503_3_gram171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram170_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram171_run box17503_3_gram171_left_eq box17503_3_gram171_right_eq box17503_3_gram172_checked box17503_3_gram189_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
