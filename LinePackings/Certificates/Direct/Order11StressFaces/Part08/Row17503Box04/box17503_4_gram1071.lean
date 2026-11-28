module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_4_gram1071_run : box17503_4_gram1070_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram1070_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram1070_left

private def box17503_4_gram1071_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1070_left 0 0 1 10 (170735203596235) false).map Grid.toRows)
private def box17503_4_gram1071_left : Option (Grid 11) := box17503_4_gram1071_leftRows.map Grid.ofRows
private theorem box17503_4_gram1071_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1070_left 0 0 1 10 (170735203596235) false = box17503_4_gram1071_left := by decide +kernel

private def box17503_4_gram1071_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1070_left 0 0 1 10 (170735203596235) true).map Grid.toRows)
private def box17503_4_gram1071_right : Option (Grid 11) := box17503_4_gram1071_rightRows.map Grid.ofRows
private theorem box17503_4_gram1071_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1070_left 0 0 1 10 (170735203596235) true = box17503_4_gram1071_right := by decide +kernel

private def box17503_4_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1071_left.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_4_gram1072_run0 : Option (Grid 11) := box17503_4_gram1072_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1072_run0_eq : (box17503_4_gram1071_left.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_4_gram1072_run0 := by decide +kernel

private theorem box17503_4_gram1072_run : box17503_4_gram1071_left.bind (run row17503Orientation.signs 1 0x91a4) = box17503_4_gram1072_run0 :=
  box17503_4_gram1072_run0_eq

private def box17503_4_gram1072_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1072_run0 0 0 8 10 (-16944069611683) false).map Grid.toRows)
private def box17503_4_gram1072_left : Option (Grid 11) := box17503_4_gram1072_leftRows.map Grid.ofRows
private theorem box17503_4_gram1072_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1072_run0 0 0 8 10 (-16944069611683) false = box17503_4_gram1072_left := by decide +kernel

private def box17503_4_gram1072_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1072_run0 0 0 8 10 (-16944069611683) true).map Grid.toRows)
private def box17503_4_gram1072_right : Option (Grid 11) := box17503_4_gram1072_rightRows.map Grid.ofRows
private theorem box17503_4_gram1072_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1072_run0 0 0 8 10 (-16944069611683) true = box17503_4_gram1072_right := by decide +kernel

private theorem box17503_4_gram1073_run : box17503_4_gram1072_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram1072_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram1072_left

private def box17503_4_gram1073_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1072_left 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram1073_left : Option (Grid 11) := box17503_4_gram1073_leftRows.map Grid.ofRows
private theorem box17503_4_gram1073_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1072_left 0 0 1 8 (121934801418028) false = box17503_4_gram1073_left := by decide +kernel

private def box17503_4_gram1073_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1072_left 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram1073_right : Option (Grid 11) := box17503_4_gram1073_rightRows.map Grid.ofRows
private theorem box17503_4_gram1073_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1072_left 0 0 1 8 (121934801418028) true = box17503_4_gram1073_right := by decide +kernel

private def box17503_4_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1073_left.bind (run row17503Orientation.signs 8 0x4098809490529231403132a021a0958021a8a2859184908493814381408184a082a0a380a250431050a891a490a440a1a981a0818031))).map Grid.toRows)
private def box17503_4_gram1074_run0 : Option (Grid 11) := box17503_4_gram1074_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1074_run0_eq : (box17503_4_gram1073_left.bind (run row17503Orientation.signs 8 0x4098809490529231403132a021a0958021a8a2859184908493814381408184a082a0a380a250431050a891a490a440a1a981a0818031)) = box17503_4_gram1074_run0 := by decide +kernel

private def box17503_4_gram1074_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1074_run0.bind (run row17503Orientation.signs 8 0x4098809490529231403132a021a0958021a8a2859184908493814381408184a082a0a380a250))).map Grid.toRows)
private def box17503_4_gram1074_run8 : Option (Grid 11) := box17503_4_gram1074_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1074_run8_eq : (box17503_4_gram1074_run0.bind (run row17503Orientation.signs 8 0x4098809490529231403132a021a0958021a8a2859184908493814381408184a082a0a380a250)) = box17503_4_gram1074_run8 := by decide +kernel

private def box17503_4_gram1074_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1074_run8.bind (run row17503Orientation.signs 8 0x4098809490529231403132a021a0958021a8a2859184))).map Grid.toRows)
private def box17503_4_gram1074_run16 : Option (Grid 11) := box17503_4_gram1074_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1074_run16_eq : (box17503_4_gram1074_run8.bind (run row17503Orientation.signs 8 0x4098809490529231403132a021a0958021a8a2859184)) = box17503_4_gram1074_run16 := by decide +kernel

private def box17503_4_gram1074_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1074_run16.bind (run row17503Orientation.signs 3 0x409880949052))).map Grid.toRows)
private def box17503_4_gram1074_run24 : Option (Grid 11) := box17503_4_gram1074_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1074_run24_eq : (box17503_4_gram1074_run16.bind (run row17503Orientation.signs 3 0x409880949052)) = box17503_4_gram1074_run24 := by decide +kernel

private theorem box17503_4_gram1074_run : box17503_4_gram1073_left.bind (run row17503Orientation.signs 27 0x4098809490529231403132a021a0958021a8a2859184908493814381408184a082a0a380a250431050a891a490a440a1a981a0818031) = box17503_4_gram1074_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x4098809490529231403132a021a0958021a8a2859184908493814381408184a082a0a380a250431050a891a490a440a1a981a0818031 box17503_4_gram1074_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x4098809490529231403132a021a0958021a8a2859184908493814381408184a082a0a380a250 box17503_4_gram1074_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x4098809490529231403132a021a0958021a8a2859184 box17503_4_gram1074_run16_eq (box17503_4_gram1074_run24_eq)))

def box17503_4_gram1074 : Tree 11 := .close 27 0x4098809490529231403132a021a0958021a8a2859184908493814381408184a082a0a380a250431050a891a490a440a1a981a0818031
private theorem box17503_4_gram1074_checked : box17503_4_gram1074.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1073_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1074_run (by decide +kernel)

private def box17503_4_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1073_right.bind (run row17503Orientation.signs 8 0x51a490319184518384a19381a0818031))).map Grid.toRows)
private def box17503_4_gram1075_run0 : Option (Grid 11) := box17503_4_gram1075_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1075_run0_eq : (box17503_4_gram1073_right.bind (run row17503Orientation.signs 8 0x51a490319184518384a19381a0818031)) = box17503_4_gram1075_run0 := by decide +kernel

private theorem box17503_4_gram1075_run : box17503_4_gram1073_right.bind (run row17503Orientation.signs 8 0x51a490319184518384a19381a0818031) = box17503_4_gram1075_run0 :=
  box17503_4_gram1075_run0_eq

private def box17503_4_gram1075_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1075_run0 0 0 1 10 (157919275764189) false).map Grid.toRows)
private def box17503_4_gram1075_left : Option (Grid 11) := box17503_4_gram1075_leftRows.map Grid.ofRows
private theorem box17503_4_gram1075_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1075_run0 0 0 1 10 (157919275764189) false = box17503_4_gram1075_left := by decide +kernel

private def box17503_4_gram1075_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1075_run0 0 0 1 10 (157919275764189) true).map Grid.toRows)
private def box17503_4_gram1075_right : Option (Grid 11) := box17503_4_gram1075_rightRows.map Grid.ofRows
private theorem box17503_4_gram1075_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1075_run0 0 0 1 10 (157919275764189) true = box17503_4_gram1075_right := by decide +kernel

private def box17503_4_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1075_left.bind (run row17503Orientation.signs 8 0x21a442939381923121a032404298a28591a4a982923182a042a021a032a8a28582a0a285938182a091844381a25184a051a840a1a381a081))).map Grid.toRows)
private def box17503_4_gram1076_run0 : Option (Grid 11) := box17503_4_gram1076_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1076_run0_eq : (box17503_4_gram1075_left.bind (run row17503Orientation.signs 8 0x21a442939381923121a032404298a28591a4a982923182a042a021a032a8a28582a0a285938182a091844381a25184a051a840a1a381a081)) = box17503_4_gram1076_run0 := by decide +kernel

private def box17503_4_gram1076_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1076_run0.bind (run row17503Orientation.signs 8 0x21a442939381923121a032404298a28591a4a982923182a042a021a032a8a28582a0a285938182a0))).map Grid.toRows)
private def box17503_4_gram1076_run8 : Option (Grid 11) := box17503_4_gram1076_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1076_run8_eq : (box17503_4_gram1076_run0.bind (run row17503Orientation.signs 8 0x21a442939381923121a032404298a28591a4a982923182a042a021a032a8a28582a0a285938182a0)) = box17503_4_gram1076_run8 := by decide +kernel

private def box17503_4_gram1076_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1076_run8.bind (run row17503Orientation.signs 8 0x21a442939381923121a032404298a28591a4a982923182a0))).map Grid.toRows)
private def box17503_4_gram1076_run16 : Option (Grid 11) := box17503_4_gram1076_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1076_run16_eq : (box17503_4_gram1076_run8.bind (run row17503Orientation.signs 8 0x21a442939381923121a032404298a28591a4a982923182a0)) = box17503_4_gram1076_run16 := by decide +kernel

private def box17503_4_gram1076_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1076_run16.bind (run row17503Orientation.signs 4 0x21a4429393819231))).map Grid.toRows)
private def box17503_4_gram1076_run24 : Option (Grid 11) := box17503_4_gram1076_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1076_run24_eq : (box17503_4_gram1076_run16.bind (run row17503Orientation.signs 4 0x21a4429393819231)) = box17503_4_gram1076_run24 := by decide +kernel

private theorem box17503_4_gram1076_run : box17503_4_gram1075_left.bind (run row17503Orientation.signs 28 0x21a442939381923121a032404298a28591a4a982923182a042a021a032a8a28582a0a285938182a091844381a25184a051a840a1a381a081) = box17503_4_gram1076_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x21a442939381923121a032404298a28591a4a982923182a042a021a032a8a28582a0a285938182a091844381a25184a051a840a1a381a081 box17503_4_gram1076_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x21a442939381923121a032404298a28591a4a982923182a042a021a032a8a28582a0a285938182a0 box17503_4_gram1076_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x21a442939381923121a032404298a28591a4a982923182a0 box17503_4_gram1076_run16_eq (box17503_4_gram1076_run24_eq)))

def box17503_4_gram1076 : Tree 11 := .close 28 0x21a442939381923121a032404298a28591a4a982923182a042a021a032a8a28582a0a285938182a091844381a25184a051a840a1a381a081
private theorem box17503_4_gram1076_checked : box17503_4_gram1076.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1075_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1076_run (by decide +kernel)

private def box17503_4_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1075_right.bind (run row17503Orientation.signs 8 0xa094a943905240a1a391a9819381a0419580a9204310409891a49052a981908192319580a92091a49243a98193819081a98091a49052a981a980958090529081958091a4a98295829052924342a021a0324032a84298a285928582a042a0a28582a0a28582a0958050a850a1a98193814381a251431051a851a49184908484a154a140a1a041))).map Grid.toRows)
private def box17503_4_gram1077_run0 : Option (Grid 11) := box17503_4_gram1077_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1077_run0_eq : (box17503_4_gram1075_right.bind (run row17503Orientation.signs 8 0xa094a943905240a1a391a9819381a0419580a9204310409891a49052a981908192319580a92091a49243a98193819081a98091a49052a981a980958090529081958091a4a98295829052924342a021a0324032a84298a285928582a042a0a28582a0a28582a0958050a850a1a98193814381a251431051a851a49184908484a154a140a1a041)) = box17503_4_gram1077_run0 := by decide +kernel

private def box17503_4_gram1077_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1077_run0.bind (run row17503Orientation.signs 8 0xa094a943905240a1a391a9819381a0419580a9204310409891a49052a981908192319580a92091a49243a98193819081a98091a49052a981a980958090529081958091a4a98295829052924342a021a0324032a84298a285928582a042a0a28582a0a28582a0958050a850a1a98193814381a2514310))).map Grid.toRows)
private def box17503_4_gram1077_run8 : Option (Grid 11) := box17503_4_gram1077_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1077_run8_eq : (box17503_4_gram1077_run0.bind (run row17503Orientation.signs 8 0xa094a943905240a1a391a9819381a0419580a9204310409891a49052a981908192319580a92091a49243a98193819081a98091a49052a981a980958090529081958091a4a98295829052924342a021a0324032a84298a285928582a042a0a28582a0a28582a0958050a850a1a98193814381a2514310)) = box17503_4_gram1077_run8 := by decide +kernel

private def box17503_4_gram1077_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1077_run8.bind (run row17503Orientation.signs 8 0xa094a943905240a1a391a9819381a0419580a9204310409891a49052a981908192319580a92091a49243a98193819081a98091a49052a981a980958090529081958091a4a98295829052924342a021a0324032a84298a285928582a042a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_4_gram1077_run16 : Option (Grid 11) := box17503_4_gram1077_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1077_run16_eq : (box17503_4_gram1077_run8.bind (run row17503Orientation.signs 8 0xa094a943905240a1a391a9819381a0419580a9204310409891a49052a981908192319580a92091a49243a98193819081a98091a49052a981a980958090529081958091a4a98295829052924342a021a0324032a84298a285928582a042a0a28582a0a28582a0)) = box17503_4_gram1077_run16 := by decide +kernel

private def box17503_4_gram1077_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1077_run16.bind (run row17503Orientation.signs 8 0xa094a943905240a1a391a9819381a0419580a9204310409891a49052a981908192319580a92091a49243a98193819081a98091a49052a981a980958090529081958091a4a98295829052924342a021a0324032a84298))).map Grid.toRows)
private def box17503_4_gram1077_run24 : Option (Grid 11) := box17503_4_gram1077_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1077_run24_eq : (box17503_4_gram1077_run16.bind (run row17503Orientation.signs 8 0xa094a943905240a1a391a9819381a0419580a9204310409891a49052a981908192319580a92091a49243a98193819081a98091a49052a981a980958090529081958091a4a98295829052924342a021a0324032a84298)) = box17503_4_gram1077_run24 := by decide +kernel

private def box17503_4_gram1077_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1077_run24.bind (run row17503Orientation.signs 8 0xa094a943905240a1a391a9819381a0419580a9204310409891a49052a981908192319580a92091a49243a98193819081a98091a49052a981a980958090529081958091a4a982))).map Grid.toRows)
private def box17503_4_gram1077_run32 : Option (Grid 11) := box17503_4_gram1077_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1077_run32_eq : (box17503_4_gram1077_run24.bind (run row17503Orientation.signs 8 0xa094a943905240a1a391a9819381a0419580a9204310409891a49052a981908192319580a92091a49243a98193819081a98091a49052a981a980958090529081958091a4a982)) = box17503_4_gram1077_run32 := by decide +kernel

private def box17503_4_gram1077_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1077_run32.bind (run row17503Orientation.signs 8 0xa094a943905240a1a391a9819381a0419580a9204310409891a49052a981908192319580a92091a49243a98193819081a98091a49052))).map Grid.toRows)
private def box17503_4_gram1077_run40 : Option (Grid 11) := box17503_4_gram1077_run40Rows.map Grid.ofRows
private theorem box17503_4_gram1077_run40_eq : (box17503_4_gram1077_run32.bind (run row17503Orientation.signs 8 0xa094a943905240a1a391a9819381a0419580a9204310409891a49052a981908192319580a92091a49243a98193819081a98091a49052)) = box17503_4_gram1077_run40 := by decide +kernel

private def box17503_4_gram1077_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1077_run40.bind (run row17503Orientation.signs 8 0xa094a943905240a1a391a9819381a0419580a9204310409891a49052a981908192319580a920))).map Grid.toRows)
private def box17503_4_gram1077_run48 : Option (Grid 11) := box17503_4_gram1077_run48Rows.map Grid.ofRows
private theorem box17503_4_gram1077_run48_eq : (box17503_4_gram1077_run40.bind (run row17503Orientation.signs 8 0xa094a943905240a1a391a9819381a0419580a9204310409891a49052a981908192319580a920)) = box17503_4_gram1077_run48 := by decide +kernel

private def box17503_4_gram1077_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1077_run48.bind (run row17503Orientation.signs 8 0xa094a943905240a1a391a9819381a0419580a9204310))).map Grid.toRows)
private def box17503_4_gram1077_run56 : Option (Grid 11) := box17503_4_gram1077_run56Rows.map Grid.ofRows
private theorem box17503_4_gram1077_run56_eq : (box17503_4_gram1077_run48.bind (run row17503Orientation.signs 8 0xa094a943905240a1a391a9819381a0419580a9204310)) = box17503_4_gram1077_run56 := by decide +kernel

private def box17503_4_gram1077_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1077_run56.bind (run row17503Orientation.signs 3 0xa094a9439052))).map Grid.toRows)
private def box17503_4_gram1077_run64 : Option (Grid 11) := box17503_4_gram1077_run64Rows.map Grid.ofRows
private theorem box17503_4_gram1077_run64_eq : (box17503_4_gram1077_run56.bind (run row17503Orientation.signs 3 0xa094a9439052)) = box17503_4_gram1077_run64 := by decide +kernel

private theorem box17503_4_gram1077_run : box17503_4_gram1075_right.bind (run row17503Orientation.signs 67 0xa094a943905240a1a391a9819381a0419580a9204310409891a49052a981908192319580a92091a49243a98193819081a98091a49052a981a980958090529081958091a4a98295829052924342a021a0324032a84298a285928582a042a0a28582a0a28582a0958050a850a1a98193814381a251431051a851a49184908484a154a140a1a041) = box17503_4_gram1077_run64 :=
  run_from_eq row17503Orientation.signs 8 59 0xa094a943905240a1a391a9819381a0419580a9204310409891a49052a981908192319580a92091a49243a98193819081a98091a49052a981a980958090529081958091a4a98295829052924342a021a0324032a84298a285928582a042a0a28582a0a28582a0958050a850a1a98193814381a251431051a851a49184908484a154a140a1a041 box17503_4_gram1077_run0_eq (run_from_eq row17503Orientation.signs 8 51 0xa094a943905240a1a391a9819381a0419580a9204310409891a49052a981908192319580a92091a49243a98193819081a98091a49052a981a980958090529081958091a4a98295829052924342a021a0324032a84298a285928582a042a0a28582a0a28582a0958050a850a1a98193814381a2514310 box17503_4_gram1077_run8_eq (run_from_eq row17503Orientation.signs 8 43 0xa094a943905240a1a391a9819381a0419580a9204310409891a49052a981908192319580a92091a49243a98193819081a98091a49052a981a980958090529081958091a4a98295829052924342a021a0324032a84298a285928582a042a0a28582a0a28582a0 box17503_4_gram1077_run16_eq (run_from_eq row17503Orientation.signs 8 35 0xa094a943905240a1a391a9819381a0419580a9204310409891a49052a981908192319580a92091a49243a98193819081a98091a49052a981a980958090529081958091a4a98295829052924342a021a0324032a84298 box17503_4_gram1077_run24_eq (run_from_eq row17503Orientation.signs 8 27 0xa094a943905240a1a391a9819381a0419580a9204310409891a49052a981908192319580a92091a49243a98193819081a98091a49052a981a980958090529081958091a4a982 box17503_4_gram1077_run32_eq (run_from_eq row17503Orientation.signs 8 19 0xa094a943905240a1a391a9819381a0419580a9204310409891a49052a981908192319580a92091a49243a98193819081a98091a49052 box17503_4_gram1077_run40_eq (run_from_eq row17503Orientation.signs 8 11 0xa094a943905240a1a391a9819381a0419580a9204310409891a49052a981908192319580a920 box17503_4_gram1077_run48_eq (run_from_eq row17503Orientation.signs 8 3 0xa094a943905240a1a391a9819381a0419580a9204310 box17503_4_gram1077_run56_eq (box17503_4_gram1077_run64_eq))))))))

def box17503_4_gram1077 : Tree 11 := .close 67 0xa094a943905240a1a391a9819381a0419580a9204310409891a49052a981908192319580a92091a49243a98193819081a98091a49052a981a980958090529081958091a4a98295829052924342a021a0324032a84298a285928582a042a0a28582a0a28582a0958050a850a1a98193814381a251431051a851a49184908484a154a140a1a041
private theorem box17503_4_gram1077_checked : box17503_4_gram1077.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1075_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1077_run (by decide +kernel)

def box17503_4_gram1075 : Tree 11 := .split 8 0x51a490319184518384a19381a0818031 1 10 (157919275764189) box17503_4_gram1076 box17503_4_gram1077
private theorem box17503_4_gram1075_checked : box17503_4_gram1075.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1073_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1075_run box17503_4_gram1075_left_eq box17503_4_gram1075_right_eq box17503_4_gram1076_checked box17503_4_gram1077_checked

def box17503_4_gram1073 : Tree 11 := .split 0 0x0 1 8 (121934801418028) box17503_4_gram1074 box17503_4_gram1075
private theorem box17503_4_gram1073_checked : box17503_4_gram1073.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1072_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1073_run box17503_4_gram1073_left_eq box17503_4_gram1073_right_eq box17503_4_gram1074_checked box17503_4_gram1075_checked

private def box17503_4_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1072_right.bind (run row17503Orientation.signs 5 0x84a040a1a081a285a083))).map Grid.toRows)
private def box17503_4_gram1078_run0 : Option (Grid 11) := box17503_4_gram1078_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1078_run0_eq : (box17503_4_gram1072_right.bind (run row17503Orientation.signs 5 0x84a040a1a081a285a083)) = box17503_4_gram1078_run0 := by decide +kernel

private theorem box17503_4_gram1078_run : box17503_4_gram1072_right.bind (run row17503Orientation.signs 5 0x84a040a1a081a285a083) = box17503_4_gram1078_run0 :=
  box17503_4_gram1078_run0_eq

private def box17503_4_gram1078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1078_run0 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram1078_left : Option (Grid 11) := box17503_4_gram1078_leftRows.map Grid.ofRows
private theorem box17503_4_gram1078_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1078_run0 0 0 1 8 (121934801418028) false = box17503_4_gram1078_left := by decide +kernel

private def box17503_4_gram1078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1078_run0 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram1078_right : Option (Grid 11) := box17503_4_gram1078_rightRows.map Grid.ofRows
private theorem box17503_4_gram1078_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1078_run0 0 0 1 8 (121934801418028) true = box17503_4_gram1078_right := by decide +kernel

private def box17503_4_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1078_left.bind (run row17503Orientation.signs 8 0x907690846054659260929062904180419231403154a032a021a09580a380a18021304310a210321095a850a8a2859384918490844381a0419031403184a021a0a180a8404310a98193814381a081708140818031))).map Grid.toRows)
private def box17503_4_gram1079_run0 : Option (Grid 11) := box17503_4_gram1079_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1079_run0_eq : (box17503_4_gram1078_left.bind (run row17503Orientation.signs 8 0x907690846054659260929062904180419231403154a032a021a09580a380a18021304310a210321095a850a8a2859384918490844381a0419031403184a021a0a180a8404310a98193814381a081708140818031)) = box17503_4_gram1079_run0 := by decide +kernel

private def box17503_4_gram1079_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1079_run0.bind (run row17503Orientation.signs 8 0x907690846054659260929062904180419231403154a032a021a09580a380a18021304310a210321095a850a8a2859384918490844381a0419031403184a021a0a180a840))).map Grid.toRows)
private def box17503_4_gram1079_run8 : Option (Grid 11) := box17503_4_gram1079_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1079_run8_eq : (box17503_4_gram1079_run0.bind (run row17503Orientation.signs 8 0x907690846054659260929062904180419231403154a032a021a09580a380a18021304310a210321095a850a8a2859384918490844381a0419031403184a021a0a180a840)) = box17503_4_gram1079_run8 := by decide +kernel

private def box17503_4_gram1079_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1079_run8.bind (run row17503Orientation.signs 8 0x907690846054659260929062904180419231403154a032a021a09580a380a18021304310a210321095a850a8a285938491849084))).map Grid.toRows)
private def box17503_4_gram1079_run16 : Option (Grid 11) := box17503_4_gram1079_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1079_run16_eq : (box17503_4_gram1079_run8.bind (run row17503Orientation.signs 8 0x907690846054659260929062904180419231403154a032a021a09580a380a18021304310a210321095a850a8a285938491849084)) = box17503_4_gram1079_run16 := by decide +kernel

private def box17503_4_gram1079_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1079_run16.bind (run row17503Orientation.signs 8 0x907690846054659260929062904180419231403154a032a021a09580a380a18021304310))).map Grid.toRows)
private def box17503_4_gram1079_run24 : Option (Grid 11) := box17503_4_gram1079_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1079_run24_eq : (box17503_4_gram1079_run16.bind (run row17503Orientation.signs 8 0x907690846054659260929062904180419231403154a032a021a09580a380a18021304310)) = box17503_4_gram1079_run24 := by decide +kernel

private def box17503_4_gram1079_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1079_run24.bind (run row17503Orientation.signs 8 0x9076908460546592609290629041804192314031))).map Grid.toRows)
private def box17503_4_gram1079_run32 : Option (Grid 11) := box17503_4_gram1079_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1079_run32_eq : (box17503_4_gram1079_run24.bind (run row17503Orientation.signs 8 0x9076908460546592609290629041804192314031)) = box17503_4_gram1079_run32 := by decide +kernel

private def box17503_4_gram1079_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1079_run32.bind (run row17503Orientation.signs 2 0x90769084))).map Grid.toRows)
private def box17503_4_gram1079_run40 : Option (Grid 11) := box17503_4_gram1079_run40Rows.map Grid.ofRows
private theorem box17503_4_gram1079_run40_eq : (box17503_4_gram1079_run32.bind (run row17503Orientation.signs 2 0x90769084)) = box17503_4_gram1079_run40 := by decide +kernel

private theorem box17503_4_gram1079_run : box17503_4_gram1078_left.bind (run row17503Orientation.signs 42 0x907690846054659260929062904180419231403154a032a021a09580a380a18021304310a210321095a850a8a2859384918490844381a0419031403184a021a0a180a8404310a98193814381a081708140818031) = box17503_4_gram1079_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x907690846054659260929062904180419231403154a032a021a09580a380a18021304310a210321095a850a8a2859384918490844381a0419031403184a021a0a180a8404310a98193814381a081708140818031 box17503_4_gram1079_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x907690846054659260929062904180419231403154a032a021a09580a380a18021304310a210321095a850a8a2859384918490844381a0419031403184a021a0a180a840 box17503_4_gram1079_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x907690846054659260929062904180419231403154a032a021a09580a380a18021304310a210321095a850a8a285938491849084 box17503_4_gram1079_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x907690846054659260929062904180419231403154a032a021a09580a380a18021304310 box17503_4_gram1079_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x9076908460546592609290629041804192314031 box17503_4_gram1079_run32_eq (box17503_4_gram1079_run40_eq)))))

def box17503_4_gram1079 : Tree 11 := .close 42 0x907690846054659260929062904180419231403154a032a021a09580a380a18021304310a210321095a850a8a2859384918490844381a0419031403184a021a0a180a8404310a98193814381a081708140818031
private theorem box17503_4_gram1079_checked : box17503_4_gram1079.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1078_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1079_run (by decide +kernel)

private def box17503_4_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1078_right.bind (run row17503Orientation.signs 8 0x438184a0403143104031438184a0a08140818031))).map Grid.toRows)
private def box17503_4_gram1080_run0 : Option (Grid 11) := box17503_4_gram1080_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1080_run0_eq : (box17503_4_gram1078_right.bind (run row17503Orientation.signs 8 0x438184a0403143104031438184a0a08140818031)) = box17503_4_gram1080_run0 := by decide +kernel

private def box17503_4_gram1080_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1080_run0.bind (run row17503Orientation.signs 2 0x438184a0))).map Grid.toRows)
private def box17503_4_gram1080_run8 : Option (Grid 11) := box17503_4_gram1080_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1080_run8_eq : (box17503_4_gram1080_run0.bind (run row17503Orientation.signs 2 0x438184a0)) = box17503_4_gram1080_run8 := by decide +kernel

private theorem box17503_4_gram1080_run : box17503_4_gram1078_right.bind (run row17503Orientation.signs 10 0x438184a0403143104031438184a0a08140818031) = box17503_4_gram1080_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x438184a0403143104031438184a0a08140818031 box17503_4_gram1080_run0_eq (box17503_4_gram1080_run8_eq)

private def box17503_4_gram1080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1080_run8 0 0 8 10 (-4128141779637) false).map Grid.toRows)
private def box17503_4_gram1080_left : Option (Grid 11) := box17503_4_gram1080_leftRows.map Grid.ofRows
private theorem box17503_4_gram1080_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1080_run8 0 0 8 10 (-4128141779637) false = box17503_4_gram1080_left := by decide +kernel

private def box17503_4_gram1080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1080_run8 0 0 8 10 (-4128141779637) true).map Grid.toRows)
private def box17503_4_gram1080_right : Option (Grid 11) := box17503_4_gram1080_rightRows.map Grid.ofRows
private theorem box17503_4_gram1080_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1080_run8 0 0 8 10 (-4128141779637) true = box17503_4_gram1080_right := by decide +kernel

private def box17503_4_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1080_left.bind (run row17503Orientation.signs 5 0x9381903154a851a49184))).map Grid.toRows)
private def box17503_4_gram1081_run0 : Option (Grid 11) := box17503_4_gram1081_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1081_run0_eq : (box17503_4_gram1080_left.bind (run row17503Orientation.signs 5 0x9381903154a851a49184)) = box17503_4_gram1081_run0 := by decide +kernel

private theorem box17503_4_gram1081_run : box17503_4_gram1080_left.bind (run row17503Orientation.signs 5 0x9381903154a851a49184) = box17503_4_gram1081_run0 :=
  box17503_4_gram1081_run0_eq

private def box17503_4_gram1081_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1081_run0 0 0 1 10 (157919275764189) false).map Grid.toRows)
private def box17503_4_gram1081_left : Option (Grid 11) := box17503_4_gram1081_leftRows.map Grid.ofRows
private theorem box17503_4_gram1081_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1081_run0 0 0 1 10 (157919275764189) false = box17503_4_gram1081_left := by decide +kernel

private def box17503_4_gram1081_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1081_run0 0 0 1 10 (157919275764189) true).map Grid.toRows)
private def box17503_4_gram1081_right : Option (Grid 11) := box17503_4_gram1081_rightRows.map Grid.ofRows
private theorem box17503_4_gram1081_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1081_run0 0 0 1 10 (157919275764189) true = box17503_4_gram1081_right := by decide +kernel

private def box17503_4_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1081_left.bind (run row17503Orientation.signs 8 0x40988094905295819231403132a0a250215050a84398918450a184a0a380431095a851a840a1a981a081))).map Grid.toRows)
private def box17503_4_gram1082_run0 : Option (Grid 11) := box17503_4_gram1082_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1082_run0_eq : (box17503_4_gram1081_left.bind (run row17503Orientation.signs 8 0x40988094905295819231403132a0a250215050a84398918450a184a0a380431095a851a840a1a981a081)) = box17503_4_gram1082_run0 := by decide +kernel

private def box17503_4_gram1082_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1082_run0.bind (run row17503Orientation.signs 8 0x40988094905295819231403132a0a250215050a84398918450a1))).map Grid.toRows)
private def box17503_4_gram1082_run8 : Option (Grid 11) := box17503_4_gram1082_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1082_run8_eq : (box17503_4_gram1082_run0.bind (run row17503Orientation.signs 8 0x40988094905295819231403132a0a250215050a84398918450a1)) = box17503_4_gram1082_run8 := by decide +kernel

private def box17503_4_gram1082_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1082_run8.bind (run row17503Orientation.signs 5 0x40988094905295819231))).map Grid.toRows)
private def box17503_4_gram1082_run16 : Option (Grid 11) := box17503_4_gram1082_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1082_run16_eq : (box17503_4_gram1082_run8.bind (run row17503Orientation.signs 5 0x40988094905295819231)) = box17503_4_gram1082_run16 := by decide +kernel

private theorem box17503_4_gram1082_run : box17503_4_gram1081_left.bind (run row17503Orientation.signs 21 0x40988094905295819231403132a0a250215050a84398918450a184a0a380431095a851a840a1a981a081) = box17503_4_gram1082_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x40988094905295819231403132a0a250215050a84398918450a184a0a380431095a851a840a1a981a081 box17503_4_gram1082_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x40988094905295819231403132a0a250215050a84398918450a1 box17503_4_gram1082_run8_eq (box17503_4_gram1082_run16_eq))

def box17503_4_gram1082 : Tree 11 := .close 21 0x40988094905295819231403132a0a250215050a84398918450a184a0a380431095a851a840a1a981a081
private theorem box17503_4_gram1082_checked : box17503_4_gram1082.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1081_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1082_run (by decide +kernel)

private def box17503_4_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1081_right.bind (run row17503Orientation.signs 8 0x80949052923121a032404298a2859285954382a0a25053a850a854a150a1425184a0a380431051a851a440a1a041))).map Grid.toRows)
private def box17503_4_gram1083_run0 : Option (Grid 11) := box17503_4_gram1083_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1083_run0_eq : (box17503_4_gram1081_right.bind (run row17503Orientation.signs 8 0x80949052923121a032404298a2859285954382a0a25053a850a854a150a1425184a0a380431051a851a440a1a041)) = box17503_4_gram1083_run0 := by decide +kernel

private def box17503_4_gram1083_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1083_run0.bind (run row17503Orientation.signs 8 0x80949052923121a032404298a2859285954382a0a25053a850a854a150a1))).map Grid.toRows)
private def box17503_4_gram1083_run8 : Option (Grid 11) := box17503_4_gram1083_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1083_run8_eq : (box17503_4_gram1083_run0.bind (run row17503Orientation.signs 8 0x80949052923121a032404298a2859285954382a0a25053a850a854a150a1)) = box17503_4_gram1083_run8 := by decide +kernel

private def box17503_4_gram1083_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1083_run8.bind (run row17503Orientation.signs 7 0x80949052923121a032404298a285))).map Grid.toRows)
private def box17503_4_gram1083_run16 : Option (Grid 11) := box17503_4_gram1083_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1083_run16_eq : (box17503_4_gram1083_run8.bind (run row17503Orientation.signs 7 0x80949052923121a032404298a285)) = box17503_4_gram1083_run16 := by decide +kernel

private theorem box17503_4_gram1083_run : box17503_4_gram1081_right.bind (run row17503Orientation.signs 23 0x80949052923121a032404298a2859285954382a0a25053a850a854a150a1425184a0a380431051a851a440a1a041) = box17503_4_gram1083_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x80949052923121a032404298a2859285954382a0a25053a850a854a150a1425184a0a380431051a851a440a1a041 box17503_4_gram1083_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x80949052923121a032404298a2859285954382a0a25053a850a854a150a1 box17503_4_gram1083_run8_eq (box17503_4_gram1083_run16_eq))

def box17503_4_gram1083 : Tree 11 := .close 23 0x80949052923121a032404298a2859285954382a0a25053a850a854a150a1425184a0a380431051a851a440a1a041
private theorem box17503_4_gram1083_checked : box17503_4_gram1083.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1081_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1083_run (by decide +kernel)

def box17503_4_gram1081 : Tree 11 := .split 5 0x9381903154a851a49184 1 10 (157919275764189) box17503_4_gram1082 box17503_4_gram1083
private theorem box17503_4_gram1081_checked : box17503_4_gram1081.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1080_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1081_run box17503_4_gram1081_left_eq box17503_4_gram1081_right_eq box17503_4_gram1082_checked box17503_4_gram1083_checked

private def box17503_4_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1080_right.bind (run row17503Orientation.signs 8 0x109390629271903193a872969184a94360729271a34184a0a380431097a870a87296a08487a3a943a34192314031a380431097a893a843989184a08487a3a943a341403184a0a380431093a84398a084a941a341403184a0431043989184a084403184a043104398403184a04310a98193814381a081403184a04310))).map Grid.toRows)
private def box17503_4_gram1084_run0 : Option (Grid 11) := box17503_4_gram1084_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1084_run0_eq : (box17503_4_gram1080_right.bind (run row17503Orientation.signs 8 0x109390629271903193a872969184a94360729271a34184a0a380431097a870a87296a08487a3a943a34192314031a380431097a893a843989184a08487a3a943a341403184a0a380431093a84398a084a941a341403184a0431043989184a084403184a043104398403184a04310a98193814381a081403184a04310)) = box17503_4_gram1084_run0 := by decide +kernel

private def box17503_4_gram1084_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1084_run0.bind (run row17503Orientation.signs 8 0x109390629271903193a872969184a94360729271a34184a0a380431097a870a87296a08487a3a943a34192314031a380431097a893a843989184a08487a3a943a341403184a0a380431093a84398a084a941a341403184a0431043989184a084403184a043104398403184a0))).map Grid.toRows)
private def box17503_4_gram1084_run8 : Option (Grid 11) := box17503_4_gram1084_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1084_run8_eq : (box17503_4_gram1084_run0.bind (run row17503Orientation.signs 8 0x109390629271903193a872969184a94360729271a34184a0a380431097a870a87296a08487a3a943a34192314031a380431097a893a843989184a08487a3a943a341403184a0a380431093a84398a084a941a341403184a0431043989184a084403184a043104398403184a0)) = box17503_4_gram1084_run8 := by decide +kernel

private def box17503_4_gram1084_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1084_run8.bind (run row17503Orientation.signs 8 0x109390629271903193a872969184a94360729271a34184a0a380431097a870a87296a08487a3a943a34192314031a380431097a893a843989184a08487a3a943a341403184a0a380431093a84398a084a941a341403184a043104398))).map Grid.toRows)
private def box17503_4_gram1084_run16 : Option (Grid 11) := box17503_4_gram1084_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1084_run16_eq : (box17503_4_gram1084_run8.bind (run row17503Orientation.signs 8 0x109390629271903193a872969184a94360729271a34184a0a380431097a870a87296a08487a3a943a34192314031a380431097a893a843989184a08487a3a943a341403184a0a380431093a84398a084a941a341403184a043104398)) = box17503_4_gram1084_run16 := by decide +kernel

private def box17503_4_gram1084_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1084_run16.bind (run row17503Orientation.signs 8 0x109390629271903193a872969184a94360729271a34184a0a380431097a870a87296a08487a3a943a34192314031a380431097a893a843989184a08487a3a943a341403184a0a380431093a8))).map Grid.toRows)
private def box17503_4_gram1084_run24 : Option (Grid 11) := box17503_4_gram1084_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1084_run24_eq : (box17503_4_gram1084_run16.bind (run row17503Orientation.signs 8 0x109390629271903193a872969184a94360729271a34184a0a380431097a870a87296a08487a3a943a34192314031a380431097a893a843989184a08487a3a943a341403184a0a380431093a8)) = box17503_4_gram1084_run24 := by decide +kernel

private def box17503_4_gram1084_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1084_run24.bind (run row17503Orientation.signs 8 0x109390629271903193a872969184a94360729271a34184a0a380431097a870a87296a08487a3a943a34192314031a380431097a893a843989184a084))).map Grid.toRows)
private def box17503_4_gram1084_run32 : Option (Grid 11) := box17503_4_gram1084_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1084_run32_eq : (box17503_4_gram1084_run24.bind (run row17503Orientation.signs 8 0x109390629271903193a872969184a94360729271a34184a0a380431097a870a87296a08487a3a943a34192314031a380431097a893a843989184a084)) = box17503_4_gram1084_run32 := by decide +kernel

private def box17503_4_gram1084_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1084_run32.bind (run row17503Orientation.signs 8 0x109390629271903193a872969184a94360729271a34184a0a380431097a870a87296a08487a3a943a3419231))).map Grid.toRows)
private def box17503_4_gram1084_run40 : Option (Grid 11) := box17503_4_gram1084_run40Rows.map Grid.ofRows
private theorem box17503_4_gram1084_run40_eq : (box17503_4_gram1084_run32.bind (run row17503Orientation.signs 8 0x109390629271903193a872969184a94360729271a34184a0a380431097a870a87296a08487a3a943a3419231)) = box17503_4_gram1084_run40 := by decide +kernel

private def box17503_4_gram1084_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1084_run40.bind (run row17503Orientation.signs 8 0x109390629271903193a872969184a94360729271a34184a0a3804310))).map Grid.toRows)
private def box17503_4_gram1084_run48 : Option (Grid 11) := box17503_4_gram1084_run48Rows.map Grid.ofRows
private theorem box17503_4_gram1084_run48_eq : (box17503_4_gram1084_run40.bind (run row17503Orientation.signs 8 0x109390629271903193a872969184a94360729271a34184a0a3804310)) = box17503_4_gram1084_run48 := by decide +kernel

private def box17503_4_gram1084_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1084_run48.bind (run row17503Orientation.signs 6 0x109390629271903193a87296))).map Grid.toRows)
private def box17503_4_gram1084_run56 : Option (Grid 11) := box17503_4_gram1084_run56Rows.map Grid.ofRows
private theorem box17503_4_gram1084_run56_eq : (box17503_4_gram1084_run48.bind (run row17503Orientation.signs 6 0x109390629271903193a87296)) = box17503_4_gram1084_run56 := by decide +kernel

private theorem box17503_4_gram1084_run : box17503_4_gram1080_right.bind (run row17503Orientation.signs 62 0x109390629271903193a872969184a94360729271a34184a0a380431097a870a87296a08487a3a943a34192314031a380431097a893a843989184a08487a3a943a341403184a0a380431093a84398a084a941a341403184a0431043989184a084403184a043104398403184a04310a98193814381a081403184a04310) = box17503_4_gram1084_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x109390629271903193a872969184a94360729271a34184a0a380431097a870a87296a08487a3a943a34192314031a380431097a893a843989184a08487a3a943a341403184a0a380431093a84398a084a941a341403184a0431043989184a084403184a043104398403184a04310a98193814381a081403184a04310 box17503_4_gram1084_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x109390629271903193a872969184a94360729271a34184a0a380431097a870a87296a08487a3a943a34192314031a380431097a893a843989184a08487a3a943a341403184a0a380431093a84398a084a941a341403184a0431043989184a084403184a043104398403184a0 box17503_4_gram1084_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x109390629271903193a872969184a94360729271a34184a0a380431097a870a87296a08487a3a943a34192314031a380431097a893a843989184a08487a3a943a341403184a0a380431093a84398a084a941a341403184a043104398 box17503_4_gram1084_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x109390629271903193a872969184a94360729271a34184a0a380431097a870a87296a08487a3a943a34192314031a380431097a893a843989184a08487a3a943a341403184a0a380431093a8 box17503_4_gram1084_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x109390629271903193a872969184a94360729271a34184a0a380431097a870a87296a08487a3a943a34192314031a380431097a893a843989184a084 box17503_4_gram1084_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x109390629271903193a872969184a94360729271a34184a0a380431097a870a87296a08487a3a943a3419231 box17503_4_gram1084_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x109390629271903193a872969184a94360729271a34184a0a3804310 box17503_4_gram1084_run48_eq (box17503_4_gram1084_run56_eq)))))))

def box17503_4_gram1084 : Tree 11 := .close 62 0x109390629271903193a872969184a94360729271a34184a0a380431097a870a87296a08487a3a943a34192314031a380431097a893a843989184a08487a3a943a341403184a0a380431093a84398a084a941a341403184a0431043989184a084403184a043104398403184a04310a98193814381a081403184a04310
private theorem box17503_4_gram1084_checked : box17503_4_gram1084.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1080_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1084_run (by decide +kernel)

def box17503_4_gram1080 : Tree 11 := .split 10 0x438184a0403143104031438184a0a08140818031 8 10 (-4128141779637) box17503_4_gram1081 box17503_4_gram1084
private theorem box17503_4_gram1080_checked : box17503_4_gram1080.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1078_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1080_run box17503_4_gram1080_left_eq box17503_4_gram1080_right_eq box17503_4_gram1081_checked box17503_4_gram1084_checked

def box17503_4_gram1078 : Tree 11 := .split 5 0x84a040a1a081a285a083 1 8 (121934801418028) box17503_4_gram1079 box17503_4_gram1080
private theorem box17503_4_gram1078_checked : box17503_4_gram1078.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1072_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1078_run box17503_4_gram1078_left_eq box17503_4_gram1078_right_eq box17503_4_gram1079_checked box17503_4_gram1080_checked

def box17503_4_gram1072 : Tree 11 := .split 1 0x91a4 8 10 (-16944069611683) box17503_4_gram1073 box17503_4_gram1078
private theorem box17503_4_gram1072_checked : box17503_4_gram1072.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1071_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1072_run box17503_4_gram1072_left_eq box17503_4_gram1072_right_eq box17503_4_gram1073_checked box17503_4_gram1078_checked

private def box17503_4_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1071_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_4_gram1085_run0 : Option (Grid 11) := box17503_4_gram1085_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1085_run0_eq : (box17503_4_gram1071_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_4_gram1085_run0 := by decide +kernel

private theorem box17503_4_gram1085_run : box17503_4_gram1071_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_4_gram1085_run0 :=
  box17503_4_gram1085_run0_eq

private def box17503_4_gram1085_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1085_run0 0 0 8 10 (-16944069611683) false).map Grid.toRows)
private def box17503_4_gram1085_left : Option (Grid 11) := box17503_4_gram1085_leftRows.map Grid.ofRows
private theorem box17503_4_gram1085_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1085_run0 0 0 8 10 (-16944069611683) false = box17503_4_gram1085_left := by decide +kernel

private def box17503_4_gram1085_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1085_run0 0 0 8 10 (-16944069611683) true).map Grid.toRows)
private def box17503_4_gram1085_right : Option (Grid 11) := box17503_4_gram1085_rightRows.map Grid.ofRows
private theorem box17503_4_gram1085_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1085_run0 0 0 8 10 (-16944069611683) true = box17503_4_gram1085_right := by decide +kernel

private theorem box17503_4_gram1086_run : box17503_4_gram1085_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram1085_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram1085_left

private def box17503_4_gram1086_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1085_left 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram1086_left : Option (Grid 11) := box17503_4_gram1086_leftRows.map Grid.ofRows
private theorem box17503_4_gram1086_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1085_left 0 0 1 8 (121934801418028) false = box17503_4_gram1086_left := by decide +kernel

private def box17503_4_gram1086_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1085_left 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram1086_right : Option (Grid 11) := box17503_4_gram1086_rightRows.map Grid.ofRows
private theorem box17503_4_gram1086_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1085_left 0 0 1 8 (121934801418028) true = box17503_4_gram1086_right := by decide +kernel

private def box17503_4_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1086_left.bind (run row17503Orientation.signs 8 0x4098809490529231403121a09580a2403240431050a84298a28550a295829231403182a042a021a032804310a28593819081403182a04310a2859184908443814081904184a082a0918484a140a1a0818031))).map Grid.toRows)
private def box17503_4_gram1087_run0 : Option (Grid 11) := box17503_4_gram1087_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1087_run0_eq : (box17503_4_gram1086_left.bind (run row17503Orientation.signs 8 0x4098809490529231403121a09580a2403240431050a84298a28550a295829231403182a042a021a032804310a28593819081403182a04310a2859184908443814081904184a082a0918484a140a1a0818031)) = box17503_4_gram1087_run0 := by decide +kernel

private def box17503_4_gram1087_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1087_run0.bind (run row17503Orientation.signs 8 0x4098809490529231403121a09580a2403240431050a84298a28550a295829231403182a042a021a032804310a28593819081403182a04310a2859184908443814081))).map Grid.toRows)
private def box17503_4_gram1087_run8 : Option (Grid 11) := box17503_4_gram1087_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1087_run8_eq : (box17503_4_gram1087_run0.bind (run row17503Orientation.signs 8 0x4098809490529231403121a09580a2403240431050a84298a28550a295829231403182a042a021a032804310a28593819081403182a04310a2859184908443814081)) = box17503_4_gram1087_run8 := by decide +kernel

private def box17503_4_gram1087_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1087_run8.bind (run row17503Orientation.signs 8 0x4098809490529231403121a09580a2403240431050a84298a28550a295829231403182a042a021a032804310a28593819081))).map Grid.toRows)
private def box17503_4_gram1087_run16 : Option (Grid 11) := box17503_4_gram1087_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1087_run16_eq : (box17503_4_gram1087_run8.bind (run row17503Orientation.signs 8 0x4098809490529231403121a09580a2403240431050a84298a28550a295829231403182a042a021a032804310a28593819081)) = box17503_4_gram1087_run16 := by decide +kernel

private def box17503_4_gram1087_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1087_run16.bind (run row17503Orientation.signs 8 0x4098809490529231403121a09580a2403240431050a84298a28550a2958292314031))).map Grid.toRows)
private def box17503_4_gram1087_run24 : Option (Grid 11) := box17503_4_gram1087_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1087_run24_eq : (box17503_4_gram1087_run16.bind (run row17503Orientation.signs 8 0x4098809490529231403121a09580a2403240431050a84298a28550a2958292314031)) = box17503_4_gram1087_run24 := by decide +kernel

private def box17503_4_gram1087_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1087_run24.bind (run row17503Orientation.signs 8 0x4098809490529231403121a09580a2403240))).map Grid.toRows)
private def box17503_4_gram1087_run32 : Option (Grid 11) := box17503_4_gram1087_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1087_run32_eq : (box17503_4_gram1087_run24.bind (run row17503Orientation.signs 8 0x4098809490529231403121a09580a2403240)) = box17503_4_gram1087_run32 := by decide +kernel

private def box17503_4_gram1087_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1087_run32.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_4_gram1087_run40 : Option (Grid 11) := box17503_4_gram1087_run40Rows.map Grid.ofRows
private theorem box17503_4_gram1087_run40_eq : (box17503_4_gram1087_run32.bind (run row17503Orientation.signs 1 0x4098)) = box17503_4_gram1087_run40 := by decide +kernel

private theorem box17503_4_gram1087_run : box17503_4_gram1086_left.bind (run row17503Orientation.signs 41 0x4098809490529231403121a09580a2403240431050a84298a28550a295829231403182a042a021a032804310a28593819081403182a04310a2859184908443814081904184a082a0918484a140a1a0818031) = box17503_4_gram1087_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x4098809490529231403121a09580a2403240431050a84298a28550a295829231403182a042a021a032804310a28593819081403182a04310a2859184908443814081904184a082a0918484a140a1a0818031 box17503_4_gram1087_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x4098809490529231403121a09580a2403240431050a84298a28550a295829231403182a042a021a032804310a28593819081403182a04310a2859184908443814081 box17503_4_gram1087_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x4098809490529231403121a09580a2403240431050a84298a28550a295829231403182a042a021a032804310a28593819081 box17503_4_gram1087_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x4098809490529231403121a09580a2403240431050a84298a28550a2958292314031 box17503_4_gram1087_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x4098809490529231403121a09580a2403240 box17503_4_gram1087_run32_eq (box17503_4_gram1087_run40_eq)))))

def box17503_4_gram1087 : Tree 11 := .close 41 0x4098809490529231403121a09580a2403240431050a84298a28550a295829231403182a042a021a032804310a28593819081403182a04310a2859184908443814081904184a082a0918484a140a1a0818031
private theorem box17503_4_gram1087_checked : box17503_4_gram1087.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1086_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1087_run (by decide +kernel)

private def box17503_4_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1086_right.bind (run row17503Orientation.signs 4 0x51a451a8a0818031))).map Grid.toRows)
private def box17503_4_gram1088_run0 : Option (Grid 11) := box17503_4_gram1088_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1088_run0_eq : (box17503_4_gram1086_right.bind (run row17503Orientation.signs 4 0x51a451a8a0818031)) = box17503_4_gram1088_run0 := by decide +kernel

private theorem box17503_4_gram1088_run : box17503_4_gram1086_right.bind (run row17503Orientation.signs 4 0x51a451a8a0818031) = box17503_4_gram1088_run0 :=
  box17503_4_gram1088_run0_eq

private def box17503_4_gram1088_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1088_run0 0 0 1 10 (183551131428281) false).map Grid.toRows)
private def box17503_4_gram1088_left : Option (Grid 11) := box17503_4_gram1088_leftRows.map Grid.ofRows
private theorem box17503_4_gram1088_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1088_run0 0 0 1 10 (183551131428281) false = box17503_4_gram1088_left := by decide +kernel

private def box17503_4_gram1088_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1088_run0 0 0 1 10 (183551131428281) true).map Grid.toRows)
private def box17503_4_gram1088_right : Option (Grid 11) := box17503_4_gram1088_rightRows.map Grid.ofRows
private theorem box17503_4_gram1088_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1088_run0 0 0 1 10 (183551131428281) true = box17503_4_gram1088_right := by decide +kernel

private def box17503_4_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1088_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28550a1904182a0a31051a851a4918484a154a140a1a081))).map Grid.toRows)
private def box17503_4_gram1089_run0 : Option (Grid 11) := box17503_4_gram1089_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1089_run0_eq : (box17503_4_gram1088_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28550a1904182a0a31051a851a4918484a154a140a1a081)) = box17503_4_gram1089_run0 := by decide +kernel

private def box17503_4_gram1089_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1089_run0.bind (run row17503Orientation.signs 7 0x82a0a28582a0a28550a1904182a0))).map Grid.toRows)
private def box17503_4_gram1089_run8 : Option (Grid 11) := box17503_4_gram1089_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1089_run8_eq : (box17503_4_gram1089_run0.bind (run row17503Orientation.signs 7 0x82a0a28582a0a28550a1904182a0)) = box17503_4_gram1089_run8 := by decide +kernel

private theorem box17503_4_gram1089_run : box17503_4_gram1088_left.bind (run row17503Orientation.signs 15 0x82a0a28582a0a28550a1904182a0a31051a851a4918484a154a140a1a081) = box17503_4_gram1089_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x82a0a28582a0a28550a1904182a0a31051a851a4918484a154a140a1a081 box17503_4_gram1089_run0_eq (box17503_4_gram1089_run8_eq)

private def box17503_4_gram1089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1089_run8 0 0 8 10 (-29759997443729) false).map Grid.toRows)
private def box17503_4_gram1089_left : Option (Grid 11) := box17503_4_gram1089_leftRows.map Grid.ofRows
private theorem box17503_4_gram1089_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1089_run8 0 0 8 10 (-29759997443729) false = box17503_4_gram1089_left := by decide +kernel

private def box17503_4_gram1089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1089_run8 0 0 8 10 (-29759997443729) true).map Grid.toRows)
private def box17503_4_gram1089_right : Option (Grid 11) := box17503_4_gram1089_rightRows.map Grid.ofRows
private theorem box17503_4_gram1089_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1089_run8 0 0 8 10 (-29759997443729) true = box17503_4_gram1089_right := by decide +kernel

private def box17503_4_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1089_left.bind (run row17503Orientation.signs 4 0x54a153a851a8a285))).map Grid.toRows)
private def box17503_4_gram1090_run0 : Option (Grid 11) := box17503_4_gram1090_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1090_run0_eq : (box17503_4_gram1089_left.bind (run row17503Orientation.signs 4 0x54a153a851a8a285)) = box17503_4_gram1090_run0 := by decide +kernel

private theorem box17503_4_gram1090_run : box17503_4_gram1089_left.bind (run row17503Orientation.signs 4 0x54a153a851a8a285) = box17503_4_gram1090_run0 :=
  box17503_4_gram1090_run0_eq

private def box17503_4_gram1090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1090_run0 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram1090_left : Option (Grid 11) := box17503_4_gram1090_leftRows.map Grid.ofRows
private theorem box17503_4_gram1090_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1090_run0 0 0 1 8 (134340177725078) false = box17503_4_gram1090_left := by decide +kernel

private def box17503_4_gram1090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1090_run0 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram1090_right : Option (Grid 11) := box17503_4_gram1090_rightRows.map Grid.ofRows
private theorem box17503_4_gram1090_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1090_run0 0 0 1 8 (134340177725078) true = box17503_4_gram1090_right := by decide +kernel

private def box17503_4_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1090_left.bind (run row17503Orientation.signs 8 0x8094905250a89285954384a140a193814381a0818031))).map Grid.toRows)
private def box17503_4_gram1091_run0 : Option (Grid 11) := box17503_4_gram1091_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1091_run0_eq : (box17503_4_gram1090_left.bind (run row17503Orientation.signs 8 0x8094905250a89285954384a140a193814381a0818031)) = box17503_4_gram1091_run0 := by decide +kernel

private def box17503_4_gram1091_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1091_run0.bind (run row17503Orientation.signs 3 0x8094905250a8))).map Grid.toRows)
private def box17503_4_gram1091_run8 : Option (Grid 11) := box17503_4_gram1091_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1091_run8_eq : (box17503_4_gram1091_run0.bind (run row17503Orientation.signs 3 0x8094905250a8)) = box17503_4_gram1091_run8 := by decide +kernel

private theorem box17503_4_gram1091_run : box17503_4_gram1090_left.bind (run row17503Orientation.signs 11 0x8094905250a89285954384a140a193814381a0818031) = box17503_4_gram1091_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x8094905250a89285954384a140a193814381a0818031 box17503_4_gram1091_run0_eq (box17503_4_gram1091_run8_eq)

def box17503_4_gram1091 : Tree 11 := .close 11 0x8094905250a89285954384a140a193814381a0818031
private theorem box17503_4_gram1091_checked : box17503_4_gram1091.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1090_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1091_run (by decide +kernel)

private def box17503_4_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1090_right.bind (run row17503Orientation.signs 8 0x905292a890a850a892a3a9439543a981a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram1092_run0 : Option (Grid 11) := box17503_4_gram1092_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1092_run0_eq : (box17503_4_gram1090_right.bind (run row17503Orientation.signs 8 0x905292a890a850a892a3a9439543a981a38193814381a0818031)) = box17503_4_gram1092_run0 := by decide +kernel

private def box17503_4_gram1092_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1092_run0.bind (run row17503Orientation.signs 5 0x905292a890a850a892a3))).map Grid.toRows)
private def box17503_4_gram1092_run8 : Option (Grid 11) := box17503_4_gram1092_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1092_run8_eq : (box17503_4_gram1092_run0.bind (run row17503Orientation.signs 5 0x905292a890a850a892a3)) = box17503_4_gram1092_run8 := by decide +kernel

private theorem box17503_4_gram1092_run : box17503_4_gram1090_right.bind (run row17503Orientation.signs 13 0x905292a890a850a892a3a9439543a981a38193814381a0818031) = box17503_4_gram1092_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x905292a890a850a892a3a9439543a981a38193814381a0818031 box17503_4_gram1092_run0_eq (box17503_4_gram1092_run8_eq)

def box17503_4_gram1092 : Tree 11 := .close 13 0x905292a890a850a892a3a9439543a981a38193814381a0818031
private theorem box17503_4_gram1092_checked : box17503_4_gram1092.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1090_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1092_run (by decide +kernel)

def box17503_4_gram1090 : Tree 11 := .split 4 0x54a153a851a8a285 1 8 (134340177725078) box17503_4_gram1091 box17503_4_gram1092
private theorem box17503_4_gram1090_checked : box17503_4_gram1090.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1089_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1090_run box17503_4_gram1090_left_eq box17503_4_gram1090_right_eq box17503_4_gram1091_checked box17503_4_gram1092_checked

private def box17503_4_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1089_right.bind (run row17503Orientation.signs 8 0x4098809490529285954354a19381438182a0431053a851a850a8a285918484a140a1a081))).map Grid.toRows)
private def box17503_4_gram1093_run0 : Option (Grid 11) := box17503_4_gram1093_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1093_run0_eq : (box17503_4_gram1089_right.bind (run row17503Orientation.signs 8 0x4098809490529285954354a19381438182a0431053a851a850a8a285918484a140a1a081)) = box17503_4_gram1093_run0 := by decide +kernel

private def box17503_4_gram1093_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1093_run0.bind (run row17503Orientation.signs 8 0x4098809490529285954354a19381438182a04310))).map Grid.toRows)
private def box17503_4_gram1093_run8 : Option (Grid 11) := box17503_4_gram1093_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1093_run8_eq : (box17503_4_gram1093_run0.bind (run row17503Orientation.signs 8 0x4098809490529285954354a19381438182a04310)) = box17503_4_gram1093_run8 := by decide +kernel

private def box17503_4_gram1093_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1093_run8.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_4_gram1093_run16 : Option (Grid 11) := box17503_4_gram1093_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1093_run16_eq : (box17503_4_gram1093_run8.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_4_gram1093_run16 := by decide +kernel

private theorem box17503_4_gram1093_run : box17503_4_gram1089_right.bind (run row17503Orientation.signs 18 0x4098809490529285954354a19381438182a0431053a851a850a8a285918484a140a1a081) = box17503_4_gram1093_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x4098809490529285954354a19381438182a0431053a851a850a8a285918484a140a1a081 box17503_4_gram1093_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x4098809490529285954354a19381438182a04310 box17503_4_gram1093_run8_eq (box17503_4_gram1093_run16_eq))

def box17503_4_gram1093 : Tree 11 := .close 18 0x4098809490529285954354a19381438182a0431053a851a850a8a285918484a140a1a081
private theorem box17503_4_gram1093_checked : box17503_4_gram1093.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1089_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1093_run (by decide +kernel)

def box17503_4_gram1089 : Tree 11 := .split 15 0x82a0a28582a0a28550a1904182a0a31051a851a4918484a154a140a1a081 8 10 (-29759997443729) box17503_4_gram1090 box17503_4_gram1093
private theorem box17503_4_gram1089_checked : box17503_4_gram1089.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1088_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1089_run box17503_4_gram1089_left_eq box17503_4_gram1089_right_eq box17503_4_gram1090_checked box17503_4_gram1093_checked

private def box17503_4_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1088_right.bind (run row17503Orientation.signs 8 0x82a0a28551a454a182a0a28582a0a041))).map Grid.toRows)
private def box17503_4_gram1094_run0 : Option (Grid 11) := box17503_4_gram1094_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1094_run0_eq : (box17503_4_gram1088_right.bind (run row17503Orientation.signs 8 0x82a0a28551a454a182a0a28582a0a041)) = box17503_4_gram1094_run0 := by decide +kernel

private theorem box17503_4_gram1094_run : box17503_4_gram1088_right.bind (run row17503Orientation.signs 8 0x82a0a28551a454a182a0a28582a0a041) = box17503_4_gram1094_run0 :=
  box17503_4_gram1094_run0_eq

private def box17503_4_gram1094_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1094_run0 0 0 8 10 (-29759997443729) false).map Grid.toRows)
private def box17503_4_gram1094_left : Option (Grid 11) := box17503_4_gram1094_leftRows.map Grid.ofRows
private theorem box17503_4_gram1094_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1094_run0 0 0 8 10 (-29759997443729) false = box17503_4_gram1094_left := by decide +kernel

private def box17503_4_gram1094_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1094_run0 0 0 8 10 (-29759997443729) true).map Grid.toRows)
private def box17503_4_gram1094_right : Option (Grid 11) := box17503_4_gram1094_rightRows.map Grid.ofRows
private theorem box17503_4_gram1094_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1094_run0 0 0 8 10 (-29759997443729) true = box17503_4_gram1094_right := by decide +kernel

private def box17503_4_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1094_left.bind (run row17503Orientation.signs 3 0x50a151a8a285))).map Grid.toRows)
private def box17503_4_gram1095_run0 : Option (Grid 11) := box17503_4_gram1095_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1095_run0_eq : (box17503_4_gram1094_left.bind (run row17503Orientation.signs 3 0x50a151a8a285)) = box17503_4_gram1095_run0 := by decide +kernel

private theorem box17503_4_gram1095_run : box17503_4_gram1094_left.bind (run row17503Orientation.signs 3 0x50a151a8a285) = box17503_4_gram1095_run0 :=
  box17503_4_gram1095_run0_eq

private def box17503_4_gram1095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1095_run0 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram1095_left : Option (Grid 11) := box17503_4_gram1095_leftRows.map Grid.ofRows
private theorem box17503_4_gram1095_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1095_run0 0 0 1 8 (134340177725078) false = box17503_4_gram1095_left := by decide +kernel

private def box17503_4_gram1095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1095_run0 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram1095_right : Option (Grid 11) := box17503_4_gram1095_rightRows.map Grid.ofRows
private theorem box17503_4_gram1095_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1095_run0 0 0 1 8 (134340177725078) true = box17503_4_gram1095_right := by decide +kernel

private def box17503_4_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1095_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a28592a3a943a9819381438182a032a0918484a1a381a0818031))).map Grid.toRows)
private def box17503_4_gram1096_run0 : Option (Grid 11) := box17503_4_gram1096_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1096_run0_eq : (box17503_4_gram1095_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a28592a3a943a9819381438182a032a0918484a1a381a0818031)) = box17503_4_gram1096_run0 := by decide +kernel

private def box17503_4_gram1096_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1096_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a28592a3a943a9819381))).map Grid.toRows)
private def box17503_4_gram1096_run8 : Option (Grid 11) := box17503_4_gram1096_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1096_run8_eq : (box17503_4_gram1096_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a28592a3a943a9819381)) = box17503_4_gram1096_run8 := by decide +kernel

private theorem box17503_4_gram1096_run : box17503_4_gram1095_left.bind (run row17503Orientation.signs 16 0x82a992a8a298a28592a3a943a9819381438182a032a0918484a1a381a0818031) = box17503_4_gram1096_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x82a992a8a298a28592a3a943a9819381438182a032a0918484a1a381a0818031 box17503_4_gram1096_run0_eq (box17503_4_gram1096_run8_eq)

def box17503_4_gram1096 : Tree 11 := .close 16 0x82a992a8a298a28592a3a943a9819381438182a032a0918484a1a381a0818031
private theorem box17503_4_gram1096_checked : box17503_4_gram1096.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1095_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1096_run (by decide +kernel)

private def box17503_4_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1095_right.bind (run row17503Orientation.signs 8 0x8094905292a8a285928595a3a943a98193814381408182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_4_gram1097_run0 : Option (Grid 11) := box17503_4_gram1097_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1097_run0_eq : (box17503_4_gram1095_right.bind (run row17503Orientation.signs 8 0x8094905292a8a285928595a3a943a98193814381408182a053a850a8918484a1a381a0818031)) = box17503_4_gram1097_run0 := by decide +kernel

private def box17503_4_gram1097_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1097_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a285928595a3a943a981938143814081))).map Grid.toRows)
private def box17503_4_gram1097_run8 : Option (Grid 11) := box17503_4_gram1097_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1097_run8_eq : (box17503_4_gram1097_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a285928595a3a943a981938143814081)) = box17503_4_gram1097_run8 := by decide +kernel

private def box17503_4_gram1097_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1097_run8.bind (run row17503Orientation.signs 3 0x8094905292a8))).map Grid.toRows)
private def box17503_4_gram1097_run16 : Option (Grid 11) := box17503_4_gram1097_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1097_run16_eq : (box17503_4_gram1097_run8.bind (run row17503Orientation.signs 3 0x8094905292a8)) = box17503_4_gram1097_run16 := by decide +kernel

private theorem box17503_4_gram1097_run : box17503_4_gram1095_right.bind (run row17503Orientation.signs 19 0x8094905292a8a285928595a3a943a98193814381408182a053a850a8918484a1a381a0818031) = box17503_4_gram1097_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8094905292a8a285928595a3a943a98193814381408182a053a850a8918484a1a381a0818031 box17503_4_gram1097_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8094905292a8a285928595a3a943a981938143814081 box17503_4_gram1097_run8_eq (box17503_4_gram1097_run16_eq))

def box17503_4_gram1097 : Tree 11 := .close 19 0x8094905292a8a285928595a3a943a98193814381408182a053a850a8918484a1a381a0818031
private theorem box17503_4_gram1097_checked : box17503_4_gram1097.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1095_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1097_run (by decide +kernel)

def box17503_4_gram1095 : Tree 11 := .split 3 0x50a151a8a285 1 8 (134340177725078) box17503_4_gram1096 box17503_4_gram1097
private theorem box17503_4_gram1095_checked : box17503_4_gram1095.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1094_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1095_run box17503_4_gram1095_left_eq box17503_4_gram1095_right_eq box17503_4_gram1096_checked box17503_4_gram1097_checked

private def box17503_4_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1094_right.bind (run row17503Orientation.signs 8 0x53a832a8a28582a0a310a285918484a1a08182a0))).map Grid.toRows)
private def box17503_4_gram1098_run0 : Option (Grid 11) := box17503_4_gram1098_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1098_run0_eq : (box17503_4_gram1094_right.bind (run row17503Orientation.signs 8 0x53a832a8a28582a0a310a285918484a1a08182a0)) = box17503_4_gram1098_run0 := by decide +kernel

private def box17503_4_gram1098_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1098_run0.bind (run row17503Orientation.signs 2 0x53a832a8))).map Grid.toRows)
private def box17503_4_gram1098_run8 : Option (Grid 11) := box17503_4_gram1098_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1098_run8_eq : (box17503_4_gram1098_run0.bind (run row17503Orientation.signs 2 0x53a832a8)) = box17503_4_gram1098_run8 := by decide +kernel

private theorem box17503_4_gram1098_run : box17503_4_gram1094_right.bind (run row17503Orientation.signs 10 0x53a832a8a28582a0a310a285918484a1a08182a0) = box17503_4_gram1098_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x53a832a8a28582a0a310a285918484a1a08182a0 box17503_4_gram1098_run0_eq (box17503_4_gram1098_run8_eq)

private def box17503_4_gram1098_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1098_run8 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram1098_left : Option (Grid 11) := box17503_4_gram1098_leftRows.map Grid.ofRows
private theorem box17503_4_gram1098_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1098_run8 0 0 1 8 (134340177725078) false = box17503_4_gram1098_left := by decide +kernel

private def box17503_4_gram1098_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1098_run8 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram1098_right : Option (Grid 11) := box17503_4_gram1098_rightRows.map Grid.ofRows
private theorem box17503_4_gram1098_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1098_run8 0 0 1 8 (134340177725078) true = box17503_4_gram1098_right := by decide +kernel

private def box17503_4_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1098_left.bind (run row17503Orientation.signs 8 0x803282913291923132a0213032a993a89184a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram1099_run0 : Option (Grid 11) := box17503_4_gram1099_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1099_run0_eq : (box17503_4_gram1098_left.bind (run row17503Orientation.signs 8 0x803282913291923132a0213032a993a89184a94384a1a981a38193814381a0818031)) = box17503_4_gram1099_run0 := by decide +kernel

private def box17503_4_gram1099_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1099_run0.bind (run row17503Orientation.signs 8 0x803282913291923132a0213032a993a89184))).map Grid.toRows)
private def box17503_4_gram1099_run8 : Option (Grid 11) := box17503_4_gram1099_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1099_run8_eq : (box17503_4_gram1099_run0.bind (run row17503Orientation.signs 8 0x803282913291923132a0213032a993a89184)) = box17503_4_gram1099_run8 := by decide +kernel

private def box17503_4_gram1099_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1099_run8.bind (run row17503Orientation.signs 1 0x8032))).map Grid.toRows)
private def box17503_4_gram1099_run16 : Option (Grid 11) := box17503_4_gram1099_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1099_run16_eq : (box17503_4_gram1099_run8.bind (run row17503Orientation.signs 1 0x8032)) = box17503_4_gram1099_run16 := by decide +kernel

private theorem box17503_4_gram1099_run : box17503_4_gram1098_left.bind (run row17503Orientation.signs 17 0x803282913291923132a0213032a993a89184a94384a1a981a38193814381a0818031) = box17503_4_gram1099_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x803282913291923132a0213032a993a89184a94384a1a981a38193814381a0818031 box17503_4_gram1099_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x803282913291923132a0213032a993a89184 box17503_4_gram1099_run8_eq (box17503_4_gram1099_run16_eq))

def box17503_4_gram1099 : Tree 11 := .close 17 0x803282913291923132a0213032a993a89184a94384a1a981a38193814381a0818031
private theorem box17503_4_gram1099_checked : box17503_4_gram1099.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1098_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1099_run (by decide +kernel)

private def box17503_4_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1098_right.bind (run row17503Orientation.signs 8 0x913292a132913251a921932132a0a2808230213032a993a891a851a8a298928595a3a943a981a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram1100_run0 : Option (Grid 11) := box17503_4_gram1100_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1100_run0_eq : (box17503_4_gram1098_right.bind (run row17503Orientation.signs 8 0x913292a132913251a921932132a0a2808230213032a993a891a851a8a298928595a3a943a981a38193814381a0818031)) = box17503_4_gram1100_run0 := by decide +kernel

private def box17503_4_gram1100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1100_run0.bind (run row17503Orientation.signs 8 0x913292a132913251a921932132a0a2808230213032a993a891a851a8a2989285))).map Grid.toRows)
private def box17503_4_gram1100_run8 : Option (Grid 11) := box17503_4_gram1100_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1100_run8_eq : (box17503_4_gram1100_run0.bind (run row17503Orientation.signs 8 0x913292a132913251a921932132a0a2808230213032a993a891a851a8a2989285)) = box17503_4_gram1100_run8 := by decide +kernel

private def box17503_4_gram1100_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1100_run8.bind (run row17503Orientation.signs 8 0x913292a132913251a921932132a0a280))).map Grid.toRows)
private def box17503_4_gram1100_run16 : Option (Grid 11) := box17503_4_gram1100_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1100_run16_eq : (box17503_4_gram1100_run8.bind (run row17503Orientation.signs 8 0x913292a132913251a921932132a0a280)) = box17503_4_gram1100_run16 := by decide +kernel

private theorem box17503_4_gram1100_run : box17503_4_gram1098_right.bind (run row17503Orientation.signs 24 0x913292a132913251a921932132a0a2808230213032a993a891a851a8a298928595a3a943a981a38193814381a0818031) = box17503_4_gram1100_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x913292a132913251a921932132a0a2808230213032a993a891a851a8a298928595a3a943a981a38193814381a0818031 box17503_4_gram1100_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x913292a132913251a921932132a0a2808230213032a993a891a851a8a2989285 box17503_4_gram1100_run8_eq (box17503_4_gram1100_run16_eq))

def box17503_4_gram1100 : Tree 11 := .close 24 0x913292a132913251a921932132a0a2808230213032a993a891a851a8a298928595a3a943a981a38193814381a0818031
private theorem box17503_4_gram1100_checked : box17503_4_gram1100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1098_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1100_run (by decide +kernel)

def box17503_4_gram1098 : Tree 11 := .split 10 0x53a832a8a28582a0a310a285918484a1a08182a0 1 8 (134340177725078) box17503_4_gram1099 box17503_4_gram1100
private theorem box17503_4_gram1098_checked : box17503_4_gram1098.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1094_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1098_run box17503_4_gram1098_left_eq box17503_4_gram1098_right_eq box17503_4_gram1099_checked box17503_4_gram1100_checked

def box17503_4_gram1094 : Tree 11 := .split 8 0x82a0a28551a454a182a0a28582a0a041 8 10 (-29759997443729) box17503_4_gram1095 box17503_4_gram1098
private theorem box17503_4_gram1094_checked : box17503_4_gram1094.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1088_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1094_run box17503_4_gram1094_left_eq box17503_4_gram1094_right_eq box17503_4_gram1095_checked box17503_4_gram1098_checked

def box17503_4_gram1088 : Tree 11 := .split 4 0x51a451a8a0818031 1 10 (183551131428281) box17503_4_gram1089 box17503_4_gram1094
private theorem box17503_4_gram1088_checked : box17503_4_gram1088.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1086_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1088_run box17503_4_gram1088_left_eq box17503_4_gram1088_right_eq box17503_4_gram1089_checked box17503_4_gram1094_checked

def box17503_4_gram1086 : Tree 11 := .split 0 0x0 1 8 (121934801418028) box17503_4_gram1087 box17503_4_gram1088
private theorem box17503_4_gram1086_checked : box17503_4_gram1086.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1085_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1086_run box17503_4_gram1086_left_eq box17503_4_gram1086_right_eq box17503_4_gram1087_checked box17503_4_gram1088_checked

private def box17503_4_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1085_right.bind (run row17503Orientation.signs 2 0x904140a1))).map Grid.toRows)
private def box17503_4_gram1101_run0 : Option (Grid 11) := box17503_4_gram1101_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1101_run0_eq : (box17503_4_gram1085_right.bind (run row17503Orientation.signs 2 0x904140a1)) = box17503_4_gram1101_run0 := by decide +kernel

private theorem box17503_4_gram1101_run : box17503_4_gram1085_right.bind (run row17503Orientation.signs 2 0x904140a1) = box17503_4_gram1101_run0 :=
  box17503_4_gram1101_run0_eq

private def box17503_4_gram1101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1101_run0 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram1101_left : Option (Grid 11) := box17503_4_gram1101_leftRows.map Grid.ofRows
private theorem box17503_4_gram1101_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1101_run0 0 0 1 8 (121934801418028) false = box17503_4_gram1101_left := by decide +kernel

private def box17503_4_gram1101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1101_run0 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram1101_right : Option (Grid 11) := box17503_4_gram1101_rightRows.map Grid.ofRows
private theorem box17503_4_gram1101_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1101_run0 0 0 1 8 (121934801418028) true = box17503_4_gram1101_right := by decide +kernel

private def box17503_4_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1101_left.bind (run row17503Orientation.signs 8 0x9052923121a0a29095803240431090a842a550a49184a293a9434251a341843192314031431093a8a9434381a341403184a054a04310a9414031431051a4938491844381408184a054a050a8a08140818031))).map Grid.toRows)
private def box17503_4_gram1102_run0 : Option (Grid 11) := box17503_4_gram1102_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1102_run0_eq : (box17503_4_gram1101_left.bind (run row17503Orientation.signs 8 0x9052923121a0a29095803240431090a842a550a49184a293a9434251a341843192314031431093a8a9434381a341403184a054a04310a9414031431051a4938491844381408184a054a050a8a08140818031)) = box17503_4_gram1102_run0 := by decide +kernel

private def box17503_4_gram1102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1102_run0.bind (run row17503Orientation.signs 8 0x9052923121a0a29095803240431090a842a550a49184a293a9434251a341843192314031431093a8a9434381a341403184a054a04310a9414031431051a493849184))).map Grid.toRows)
private def box17503_4_gram1102_run8 : Option (Grid 11) := box17503_4_gram1102_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1102_run8_eq : (box17503_4_gram1102_run0.bind (run row17503Orientation.signs 8 0x9052923121a0a29095803240431090a842a550a49184a293a9434251a341843192314031431093a8a9434381a341403184a054a04310a9414031431051a493849184)) = box17503_4_gram1102_run8 := by decide +kernel

private def box17503_4_gram1102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1102_run8.bind (run row17503Orientation.signs 8 0x9052923121a0a29095803240431090a842a550a49184a293a9434251a341843192314031431093a8a9434381a341403184a0))).map Grid.toRows)
private def box17503_4_gram1102_run16 : Option (Grid 11) := box17503_4_gram1102_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1102_run16_eq : (box17503_4_gram1102_run8.bind (run row17503Orientation.signs 8 0x9052923121a0a29095803240431090a842a550a49184a293a9434251a341843192314031431093a8a9434381a341403184a0)) = box17503_4_gram1102_run16 := by decide +kernel

private def box17503_4_gram1102_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1102_run16.bind (run row17503Orientation.signs 8 0x9052923121a0a29095803240431090a842a550a49184a293a9434251a34184319231))).map Grid.toRows)
private def box17503_4_gram1102_run24 : Option (Grid 11) := box17503_4_gram1102_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1102_run24_eq : (box17503_4_gram1102_run16.bind (run row17503Orientation.signs 8 0x9052923121a0a29095803240431090a842a550a49184a293a9434251a34184319231)) = box17503_4_gram1102_run24 := by decide +kernel

private def box17503_4_gram1102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1102_run24.bind (run row17503Orientation.signs 8 0x9052923121a0a29095803240431090a842a5))).map Grid.toRows)
private def box17503_4_gram1102_run32 : Option (Grid 11) := box17503_4_gram1102_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1102_run32_eq : (box17503_4_gram1102_run24.bind (run row17503Orientation.signs 8 0x9052923121a0a29095803240431090a842a5)) = box17503_4_gram1102_run32 := by decide +kernel

private def box17503_4_gram1102_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1102_run32.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_4_gram1102_run40 : Option (Grid 11) := box17503_4_gram1102_run40Rows.map Grid.ofRows
private theorem box17503_4_gram1102_run40_eq : (box17503_4_gram1102_run32.bind (run row17503Orientation.signs 1 0x9052)) = box17503_4_gram1102_run40 := by decide +kernel

private theorem box17503_4_gram1102_run : box17503_4_gram1101_left.bind (run row17503Orientation.signs 41 0x9052923121a0a29095803240431090a842a550a49184a293a9434251a341843192314031431093a8a9434381a341403184a054a04310a9414031431051a4938491844381408184a054a050a8a08140818031) = box17503_4_gram1102_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x9052923121a0a29095803240431090a842a550a49184a293a9434251a341843192314031431093a8a9434381a341403184a054a04310a9414031431051a4938491844381408184a054a050a8a08140818031 box17503_4_gram1102_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x9052923121a0a29095803240431090a842a550a49184a293a9434251a341843192314031431093a8a9434381a341403184a054a04310a9414031431051a493849184 box17503_4_gram1102_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x9052923121a0a29095803240431090a842a550a49184a293a9434251a341843192314031431093a8a9434381a341403184a0 box17503_4_gram1102_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x9052923121a0a29095803240431090a842a550a49184a293a9434251a34184319231 box17503_4_gram1102_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x9052923121a0a29095803240431090a842a5 box17503_4_gram1102_run32_eq (box17503_4_gram1102_run40_eq)))))

def box17503_4_gram1102 : Tree 11 := .close 41 0x9052923121a0a29095803240431090a842a550a49184a293a9434251a341843192314031431093a8a9434381a341403184a054a04310a9414031431051a4938491844381408184a054a050a8a08140818031
private theorem box17503_4_gram1102_checked : box17503_4_gram1102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1101_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1102_run (by decide +kernel)

private def box17503_4_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1101_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_4_gram1103_run0 : Option (Grid 11) := box17503_4_gram1103_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1103_run0_eq : (box17503_4_gram1101_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_4_gram1103_run0 := by decide +kernel

private theorem box17503_4_gram1103_run : box17503_4_gram1101_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_4_gram1103_run0 :=
  box17503_4_gram1103_run0_eq

private def box17503_4_gram1103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1103_run0 0 0 1 10 (183551131428281) false).map Grid.toRows)
private def box17503_4_gram1103_left : Option (Grid 11) := box17503_4_gram1103_leftRows.map Grid.ofRows
private theorem box17503_4_gram1103_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1103_run0 0 0 1 10 (183551131428281) false = box17503_4_gram1103_left := by decide +kernel

private def box17503_4_gram1103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1103_run0 0 0 1 10 (183551131428281) true).map Grid.toRows)
private def box17503_4_gram1103_right : Option (Grid 11) := box17503_4_gram1103_rightRows.map Grid.ofRows
private theorem box17503_4_gram1103_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1103_run0 0 0 1 10 (183551131428281) true = box17503_4_gram1103_right := by decide +kernel

private def box17503_4_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1103_left.bind (run row17503Orientation.signs 8 0xa25151a454a151a454a151a454a193814380431051a851a4918484a140a1a081))).map Grid.toRows)
private def box17503_4_gram1104_run0 : Option (Grid 11) := box17503_4_gram1104_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1104_run0_eq : (box17503_4_gram1103_left.bind (run row17503Orientation.signs 8 0xa25151a454a151a454a151a454a193814380431051a851a4918484a140a1a081)) = box17503_4_gram1104_run0 := by decide +kernel

private def box17503_4_gram1104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1104_run0.bind (run row17503Orientation.signs 8 0xa25151a454a151a454a151a454a19381))).map Grid.toRows)
private def box17503_4_gram1104_run8 : Option (Grid 11) := box17503_4_gram1104_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1104_run8_eq : (box17503_4_gram1104_run0.bind (run row17503Orientation.signs 8 0xa25151a454a151a454a151a454a19381)) = box17503_4_gram1104_run8 := by decide +kernel

private theorem box17503_4_gram1104_run : box17503_4_gram1103_left.bind (run row17503Orientation.signs 16 0xa25151a454a151a454a151a454a193814380431051a851a4918484a140a1a081) = box17503_4_gram1104_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa25151a454a151a454a151a454a193814380431051a851a4918484a140a1a081 box17503_4_gram1104_run0_eq (box17503_4_gram1104_run8_eq)

private def box17503_4_gram1104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1104_run8 0 0 8 10 (-4128141779637) false).map Grid.toRows)
private def box17503_4_gram1104_left : Option (Grid 11) := box17503_4_gram1104_leftRows.map Grid.ofRows
private theorem box17503_4_gram1104_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1104_run8 0 0 8 10 (-4128141779637) false = box17503_4_gram1104_left := by decide +kernel

private def box17503_4_gram1104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1104_run8 0 0 8 10 (-4128141779637) true).map Grid.toRows)
private def box17503_4_gram1104_right : Option (Grid 11) := box17503_4_gram1104_rightRows.map Grid.ofRows
private theorem box17503_4_gram1104_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1104_run8 0 0 8 10 (-4128141779637) true = box17503_4_gram1104_right := by decide +kernel

private def box17503_4_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1104_left.bind (run row17503Orientation.signs 8 0x409880949052923121a0324050a84298a2859285954354a150a182a042a053a851a8a28582a0a380))).map Grid.toRows)
private def box17503_4_gram1105_run0 : Option (Grid 11) := box17503_4_gram1105_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1105_run0_eq : (box17503_4_gram1104_left.bind (run row17503Orientation.signs 8 0x409880949052923121a0324050a84298a2859285954354a150a182a042a053a851a8a28582a0a380)) = box17503_4_gram1105_run0 := by decide +kernel

private def box17503_4_gram1105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1105_run0.bind (run row17503Orientation.signs 8 0x409880949052923121a0324050a84298a2859285954354a1))).map Grid.toRows)
private def box17503_4_gram1105_run8 : Option (Grid 11) := box17503_4_gram1105_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1105_run8_eq : (box17503_4_gram1105_run0.bind (run row17503Orientation.signs 8 0x409880949052923121a0324050a84298a2859285954354a1)) = box17503_4_gram1105_run8 := by decide +kernel

private def box17503_4_gram1105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1105_run8.bind (run row17503Orientation.signs 4 0x4098809490529231))).map Grid.toRows)
private def box17503_4_gram1105_run16 : Option (Grid 11) := box17503_4_gram1105_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1105_run16_eq : (box17503_4_gram1105_run8.bind (run row17503Orientation.signs 4 0x4098809490529231)) = box17503_4_gram1105_run16 := by decide +kernel

private theorem box17503_4_gram1105_run : box17503_4_gram1104_left.bind (run row17503Orientation.signs 20 0x409880949052923121a0324050a84298a2859285954354a150a182a042a053a851a8a28582a0a380) = box17503_4_gram1105_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x409880949052923121a0324050a84298a2859285954354a150a182a042a053a851a8a28582a0a380 box17503_4_gram1105_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x409880949052923121a0324050a84298a2859285954354a1 box17503_4_gram1105_run8_eq (box17503_4_gram1105_run16_eq))

def box17503_4_gram1105 : Tree 11 := .close 20 0x409880949052923121a0324050a84298a2859285954354a150a182a042a053a851a8a28582a0a380
private theorem box17503_4_gram1105_checked : box17503_4_gram1105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1104_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1105_run (by decide +kernel)

private def box17503_4_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1104_right.bind (run row17503Orientation.signs 8 0x54212130321051a42154429354a192313240213042983285923182a093a853a89184a9434381a2514251a94184a0a380431051a840a1a081))).map Grid.toRows)
private def box17503_4_gram1106_run0 : Option (Grid 11) := box17503_4_gram1106_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1106_run0_eq : (box17503_4_gram1104_right.bind (run row17503Orientation.signs 8 0x54212130321051a42154429354a192313240213042983285923182a093a853a89184a9434381a2514251a94184a0a380431051a840a1a081)) = box17503_4_gram1106_run0 := by decide +kernel

private def box17503_4_gram1106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1106_run0.bind (run row17503Orientation.signs 8 0x54212130321051a42154429354a192313240213042983285923182a093a853a89184a9434381a251))).map Grid.toRows)
private def box17503_4_gram1106_run8 : Option (Grid 11) := box17503_4_gram1106_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1106_run8_eq : (box17503_4_gram1106_run0.bind (run row17503Orientation.signs 8 0x54212130321051a42154429354a192313240213042983285923182a093a853a89184a9434381a251)) = box17503_4_gram1106_run8 := by decide +kernel

private def box17503_4_gram1106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1106_run8.bind (run row17503Orientation.signs 8 0x54212130321051a42154429354a192313240213042983285))).map Grid.toRows)
private def box17503_4_gram1106_run16 : Option (Grid 11) := box17503_4_gram1106_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1106_run16_eq : (box17503_4_gram1106_run8.bind (run row17503Orientation.signs 8 0x54212130321051a42154429354a192313240213042983285)) = box17503_4_gram1106_run16 := by decide +kernel

private def box17503_4_gram1106_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1106_run16.bind (run row17503Orientation.signs 4 0x54212130321051a4))).map Grid.toRows)
private def box17503_4_gram1106_run24 : Option (Grid 11) := box17503_4_gram1106_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1106_run24_eq : (box17503_4_gram1106_run16.bind (run row17503Orientation.signs 4 0x54212130321051a4)) = box17503_4_gram1106_run24 := by decide +kernel

private theorem box17503_4_gram1106_run : box17503_4_gram1104_right.bind (run row17503Orientation.signs 28 0x54212130321051a42154429354a192313240213042983285923182a093a853a89184a9434381a2514251a94184a0a380431051a840a1a081) = box17503_4_gram1106_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x54212130321051a42154429354a192313240213042983285923182a093a853a89184a9434381a2514251a94184a0a380431051a840a1a081 box17503_4_gram1106_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x54212130321051a42154429354a192313240213042983285923182a093a853a89184a9434381a251 box17503_4_gram1106_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x54212130321051a42154429354a192313240213042983285 box17503_4_gram1106_run16_eq (box17503_4_gram1106_run24_eq)))

def box17503_4_gram1106 : Tree 11 := .close 28 0x54212130321051a42154429354a192313240213042983285923182a093a853a89184a9434381a2514251a94184a0a380431051a840a1a081
private theorem box17503_4_gram1106_checked : box17503_4_gram1106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1104_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1106_run (by decide +kernel)

def box17503_4_gram1104 : Tree 11 := .split 16 0xa25151a454a151a454a151a454a193814380431051a851a4918484a140a1a081 8 10 (-4128141779637) box17503_4_gram1105 box17503_4_gram1106
private theorem box17503_4_gram1104_checked : box17503_4_gram1104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1103_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1104_run box17503_4_gram1104_left_eq box17503_4_gram1104_right_eq box17503_4_gram1105_checked box17503_4_gram1106_checked

private def box17503_4_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1103_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a193a851a454a193814381a941a310431051a851a4918484a140a1a041))).map Grid.toRows)
private def box17503_4_gram1107_run0 : Option (Grid 11) := box17503_4_gram1107_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1107_run0_eq : (box17503_4_gram1103_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a193a851a454a193814381a941a310431051a851a4918484a140a1a041)) = box17503_4_gram1107_run0 := by decide +kernel

private def box17503_4_gram1107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1107_run0.bind (run row17503Orientation.signs 8 0x51a454a151a454a193a851a454a193814381a941))).map Grid.toRows)
private def box17503_4_gram1107_run8 : Option (Grid 11) := box17503_4_gram1107_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1107_run8_eq : (box17503_4_gram1107_run0.bind (run row17503Orientation.signs 8 0x51a454a151a454a193a851a454a193814381a941)) = box17503_4_gram1107_run8 := by decide +kernel

private def box17503_4_gram1107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1107_run8.bind (run row17503Orientation.signs 2 0x51a454a1))).map Grid.toRows)
private def box17503_4_gram1107_run16 : Option (Grid 11) := box17503_4_gram1107_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1107_run16_eq : (box17503_4_gram1107_run8.bind (run row17503Orientation.signs 2 0x51a454a1)) = box17503_4_gram1107_run16 := by decide +kernel

private theorem box17503_4_gram1107_run : box17503_4_gram1103_right.bind (run row17503Orientation.signs 18 0x51a454a151a454a193a851a454a193814381a941a310431051a851a4918484a140a1a041) = box17503_4_gram1107_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x51a454a151a454a193a851a454a193814381a941a310431051a851a4918484a140a1a041 box17503_4_gram1107_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x51a454a151a454a193a851a454a193814381a941 box17503_4_gram1107_run8_eq (box17503_4_gram1107_run16_eq))

private def box17503_4_gram1107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1107_run16 0 0 8 10 (-4128141779637) false).map Grid.toRows)
private def box17503_4_gram1107_left : Option (Grid 11) := box17503_4_gram1107_leftRows.map Grid.ofRows
private theorem box17503_4_gram1107_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1107_run16 0 0 8 10 (-4128141779637) false = box17503_4_gram1107_left := by decide +kernel

private def box17503_4_gram1107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1107_run16 0 0 8 10 (-4128141779637) true).map Grid.toRows)
private def box17503_4_gram1107_right : Option (Grid 11) := box17503_4_gram1107_rightRows.map Grid.ofRows
private theorem box17503_4_gram1107_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1107_run16 0 0 8 10 (-4128141779637) true = box17503_4_gram1107_right := by decide +kernel

private def box17503_4_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1107_left.bind (run row17503Orientation.signs 8 0x932132402130432032a993a8a943a98191a4a93232404298a285928582a042a0a285954382a053a8a28582a0))).map Grid.toRows)
private def box17503_4_gram1108_run0 : Option (Grid 11) := box17503_4_gram1108_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1108_run0_eq : (box17503_4_gram1107_left.bind (run row17503Orientation.signs 8 0x932132402130432032a993a8a943a98191a4a93232404298a285928582a042a0a285954382a053a8a28582a0)) = box17503_4_gram1108_run0 := by decide +kernel

private def box17503_4_gram1108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1108_run0.bind (run row17503Orientation.signs 8 0x932132402130432032a993a8a943a98191a4a93232404298a2859285))).map Grid.toRows)
private def box17503_4_gram1108_run8 : Option (Grid 11) := box17503_4_gram1108_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1108_run8_eq : (box17503_4_gram1108_run0.bind (run row17503Orientation.signs 8 0x932132402130432032a993a8a943a98191a4a93232404298a2859285)) = box17503_4_gram1108_run8 := by decide +kernel

private def box17503_4_gram1108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1108_run8.bind (run row17503Orientation.signs 6 0x932132402130432032a993a8))).map Grid.toRows)
private def box17503_4_gram1108_run16 : Option (Grid 11) := box17503_4_gram1108_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1108_run16_eq : (box17503_4_gram1108_run8.bind (run row17503Orientation.signs 6 0x932132402130432032a993a8)) = box17503_4_gram1108_run16 := by decide +kernel

private theorem box17503_4_gram1108_run : box17503_4_gram1107_left.bind (run row17503Orientation.signs 22 0x932132402130432032a993a8a943a98191a4a93232404298a285928582a042a0a285954382a053a8a28582a0) = box17503_4_gram1108_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x932132402130432032a993a8a943a98191a4a93232404298a285928582a042a0a285954382a053a8a28582a0 box17503_4_gram1108_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x932132402130432032a993a8a943a98191a4a93232404298a2859285 box17503_4_gram1108_run8_eq (box17503_4_gram1108_run16_eq))

def box17503_4_gram1108 : Tree 11 := .close 22 0x932132402130432032a993a8a943a98191a4a93232404298a285928582a042a0a285954382a053a8a28582a0
private theorem box17503_4_gram1108_checked : box17503_4_gram1108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1107_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1108_run (by decide +kernel)

private def box17503_4_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1107_right.bind (run row17503Orientation.signs 8 0x943292a142a14391a291a251a94191302130321042a521a5a293905292313240213042a5328551a450a4a293425182a095a893a853a891a8a94354a1a251a380431093a851a890a8a94340a1a081a380))).map Grid.toRows)
private def box17503_4_gram1109_run0 : Option (Grid 11) := box17503_4_gram1109_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1109_run0_eq : (box17503_4_gram1107_right.bind (run row17503Orientation.signs 8 0x943292a142a14391a291a251a94191302130321042a521a5a293905292313240213042a5328551a450a4a293425182a095a893a853a891a8a94354a1a251a380431093a851a890a8a94340a1a081a380)) = box17503_4_gram1109_run0 := by decide +kernel

private def box17503_4_gram1109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1109_run0.bind (run row17503Orientation.signs 8 0x943292a142a14391a291a251a94191302130321042a521a5a293905292313240213042a5328551a450a4a293425182a095a893a853a891a8a94354a1a251a380))).map Grid.toRows)
private def box17503_4_gram1109_run8 : Option (Grid 11) := box17503_4_gram1109_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1109_run8_eq : (box17503_4_gram1109_run0.bind (run row17503Orientation.signs 8 0x943292a142a14391a291a251a94191302130321042a521a5a293905292313240213042a5328551a450a4a293425182a095a893a853a891a8a94354a1a251a380)) = box17503_4_gram1109_run8 := by decide +kernel

private def box17503_4_gram1109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1109_run8.bind (run row17503Orientation.signs 8 0x943292a142a14391a291a251a94191302130321042a521a5a293905292313240213042a5328551a450a4a293425182a0))).map Grid.toRows)
private def box17503_4_gram1109_run16 : Option (Grid 11) := box17503_4_gram1109_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1109_run16_eq : (box17503_4_gram1109_run8.bind (run row17503Orientation.signs 8 0x943292a142a14391a291a251a94191302130321042a521a5a293905292313240213042a5328551a450a4a293425182a0)) = box17503_4_gram1109_run16 := by decide +kernel

private def box17503_4_gram1109_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1109_run16.bind (run row17503Orientation.signs 8 0x943292a142a14391a291a251a94191302130321042a521a5a293905292313240))).map Grid.toRows)
private def box17503_4_gram1109_run24 : Option (Grid 11) := box17503_4_gram1109_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1109_run24_eq : (box17503_4_gram1109_run16.bind (run row17503Orientation.signs 8 0x943292a142a14391a291a251a94191302130321042a521a5a293905292313240)) = box17503_4_gram1109_run24 := by decide +kernel

private def box17503_4_gram1109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1109_run24.bind (run row17503Orientation.signs 8 0x943292a142a14391a291a251a9419130))).map Grid.toRows)
private def box17503_4_gram1109_run32 : Option (Grid 11) := box17503_4_gram1109_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1109_run32_eq : (box17503_4_gram1109_run24.bind (run row17503Orientation.signs 8 0x943292a142a14391a291a251a9419130)) = box17503_4_gram1109_run32 := by decide +kernel

private theorem box17503_4_gram1109_run : box17503_4_gram1107_right.bind (run row17503Orientation.signs 40 0x943292a142a14391a291a251a94191302130321042a521a5a293905292313240213042a5328551a450a4a293425182a095a893a853a891a8a94354a1a251a380431093a851a890a8a94340a1a081a380) = box17503_4_gram1109_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x943292a142a14391a291a251a94191302130321042a521a5a293905292313240213042a5328551a450a4a293425182a095a893a853a891a8a94354a1a251a380431093a851a890a8a94340a1a081a380 box17503_4_gram1109_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x943292a142a14391a291a251a94191302130321042a521a5a293905292313240213042a5328551a450a4a293425182a095a893a853a891a8a94354a1a251a380 box17503_4_gram1109_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x943292a142a14391a291a251a94191302130321042a521a5a293905292313240213042a5328551a450a4a293425182a0 box17503_4_gram1109_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x943292a142a14391a291a251a94191302130321042a521a5a293905292313240 box17503_4_gram1109_run24_eq (box17503_4_gram1109_run32_eq))))

def box17503_4_gram1109 : Tree 11 := .close 40 0x943292a142a14391a291a251a94191302130321042a521a5a293905292313240213042a5328551a450a4a293425182a095a893a853a891a8a94354a1a251a380431093a851a890a8a94340a1a081a380
private theorem box17503_4_gram1109_checked : box17503_4_gram1109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1107_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1109_run (by decide +kernel)

def box17503_4_gram1107 : Tree 11 := .split 18 0x51a454a151a454a193a851a454a193814381a941a310431051a851a4918484a140a1a041 8 10 (-4128141779637) box17503_4_gram1108 box17503_4_gram1109
private theorem box17503_4_gram1107_checked : box17503_4_gram1107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1103_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1107_run box17503_4_gram1107_left_eq box17503_4_gram1107_right_eq box17503_4_gram1108_checked box17503_4_gram1109_checked

def box17503_4_gram1103 : Tree 11 := .split 2 0xa0818031 1 10 (183551131428281) box17503_4_gram1104 box17503_4_gram1107
private theorem box17503_4_gram1103_checked : box17503_4_gram1103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1101_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1103_run box17503_4_gram1103_left_eq box17503_4_gram1103_right_eq box17503_4_gram1104_checked box17503_4_gram1107_checked

def box17503_4_gram1101 : Tree 11 := .split 2 0x904140a1 1 8 (121934801418028) box17503_4_gram1102 box17503_4_gram1103
private theorem box17503_4_gram1101_checked : box17503_4_gram1101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1085_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1101_run box17503_4_gram1101_left_eq box17503_4_gram1101_right_eq box17503_4_gram1102_checked box17503_4_gram1103_checked

def box17503_4_gram1085 : Tree 11 := .split 1 0xa041 8 10 (-16944069611683) box17503_4_gram1086 box17503_4_gram1101
private theorem box17503_4_gram1085_checked : box17503_4_gram1085.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1071_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1085_run box17503_4_gram1085_left_eq box17503_4_gram1085_right_eq box17503_4_gram1086_checked box17503_4_gram1101_checked

def box17503_4_gram1071 : Tree 11 := .split 0 0x0 1 10 (170735203596235) box17503_4_gram1072 box17503_4_gram1085
theorem box17503_4_gram1071_checked : box17503_4_gram1071.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1070_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1071_run box17503_4_gram1071_left_eq box17503_4_gram1071_right_eq box17503_4_gram1072_checked box17503_4_gram1085_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
